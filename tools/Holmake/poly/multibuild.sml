structure multibuild =
struct

open ProcessMultiplexor HM_DepGraph Holmake_tools

type 'a mosml_build_command = 'a HM_GraphBuildJ1.mosml_build_command
datatype buildresult =
         BR_OK
       | BR_ClineK of { cline : string * string list,
                        job_kont : (string -> unit) -> OS.Process.status ->
                                   bool,
                        other_nodes : HM_DepGraph.node list,
                        cache_dir : string option,
                        cachekey : HM_Cachekey.compute_result,
                        search_dirs : string list,
                        prep_for_build : unit -> unit }
       | BR_Failed

val RealFail = Failed{needed=true}
structure Map = Binarymap

fun fupdkey m f k dflt =
    case Map.peek (m,k) of
        NONE => Map.insert(m,k,dflt)
      | SOME v => Map.insert(m,k,f v)

infix ++
fun p1 ++ p2 = OS.Path.concat(p1, p2)
fun K x y = x

fun graph_dirinfo g =
    let
      fun foldthis (_, nI) A =
          case #status nI of
              Pending {needed=true} => fupdkey A (fn n => n + 1) (#dir nI) 1
            | _ => A
    in
      HM_DepGraph.fold foldthis g (Map.mkDict Holmake_tools.hmdir.compare)
    end

fun is_multidir gdi =
    Map.numItems gdi > 1 orelse
    (Map.numItems gdi = 1 andalso
     Binarymap.peek(gdi, hmdir.curdir()) = NONE)

(* Does the build span more than one source tree?  A directory's tree
   is its holpathdb registration -- the thing the monitor's directory
   column displays -- and not the holproject.toml project that owns
   it; the two need not coincide.  Directories under no registered
   directory share the empty key.  That lumping is deliberate: such
   directories have no abbreviation to display anyway, and mixing them
   with registered ones still yields more than one key. *)
fun is_multitree gdi =
    let
      fun foldthis (d,_,A) = Binaryset.add(A, hmdir.tree_key d)
      val keys = Map.foldl foldthis (Binaryset.empty String.compare) gdi
    in
      Binaryset.numItems keys > 1
    end




fun graphbuild optinfo g =
  let
    val { build_command,
          mosml_build_command : GraphExtra.t mosml_build_command,
          diag,
          keep_going, quiet, hmenv, jobs, time_limit, maxheap,
          relocbuild, thmsrc, retry_oos, strict_outputs, recheck_mtime,
          outs : Holmake_tools.output_functions } = optinfo
    val {warn, info, tgtfatal, ...} = outs
    (* `info' is shadowed below by the monitor's two-column version *)
    val plain_info = info
    val _ = diag "Starting graphbuild"
    (* Per-target locking: track locks for active build targets *)
    type lockkey = hmdir.t * string
    fun lockkey_compare ((d1,s1),(d2,s2)) =
        case hmdir.compare(d1,d2) of
            EQUAL => String.compare(s1,s2)
          | x => x
    val target_locks : (lockkey, HM_BuildLock.lockhandle) Map.dict ref =
        ref (Map.mkDict lockkey_compare)
    fun lock_key_for (nI : GraphExtra.t nodeInfo) =
        case #command nI of
            BuiltInCmd (BIC_BuildScript thyname, _) =>
              SOME (OS.Path.file thyname ^ "Script")
          | BuiltInCmd (BIC_Compile, _) =>
              SOME (fromFile (hm_target.filepart (#target nI)))
          | SomeCmd c => SOME (fromFile (hm_target.filepart (#target nI)))
          | NoCmd => NONE
    fun acquire_target_lock nI =
        case lock_key_for nI of
            NONE => HM_BuildLock.nolock
          | SOME key =>
            let val dir = #dir nI
                val lk = (dir, key)
                val lh = HM_BuildLock.acquire
                           {dir = hmdir.toAbsPath dir, key = key,
                            warn = warn, diag = diag}
            in
              target_locks := Map.insert(!target_locks, lk, lh);
              lh
            end
    fun release_target_lock nI =
        case lock_key_for nI of
            NONE => ()
          | SOME key =>
            let val lk = (#dir nI, key)
            in
              case Map.peek(!target_locks, lk) of
                  NONE => ()
                | SOME lh =>
                  (HM_BuildLock.release lh;
                   target_locks := #1 (Map.remove(!target_locks, lk)))
            end
    fun release_all_locks () =
        (Map.app (fn (_, lh) => HM_BuildLock.release lh) (!target_locks);
         target_locks := Map.mkDict lockkey_compare)
    val dirmap = graph_dirinfo g
    fun dropthySuffix s =
        if List.exists
             (fn sfx => String.isSuffix ("Theory." ^ sfx) s)
             ["dat", "sml", "sig"]
        then String.substring(s,0,String.size s - 4)
        else s
    fun safetag d t =
        String.map (fn #"/" => #"-" | c => c) (dropthySuffix t)
    (* Under a layout, <objroot>/logs/<rel> also holds the log
       directories of rel's subdirectories, so a target named after a
       subdirectory would collide with it: add a suffix. *)
    fun genLF {tag, dir} =
        let
          val ldir = HFS_NameMunge.logdir_for dir
          val _ = Holmake_tools.createDirIfNecessary ldir
          val sfx = if HFS_NameMunge.owned_by_layout dir then ".log" else ""
        in
          ldir ++ (safetag dir tag ^ sfx)
        end

    (* --- retrying out-of-store failures -------------------------------
       Poly/ML writes these to stderr (its polyStderr is plain stderr on
       every non-Windows build) when it cannot grow the ML heap.  The
       first is printed when the runtime interrupts its threads to try
       to recover; the ML-level symptom is an Interrupt exception in
       whichever thread was allocating, so the theory build dies through
       an ordinary non-zero exit and looks like any other failure from
       the outside.  Since the shortage is a property of the machine at
       that moment and not of the target, running the same job again
       often succeeds.  A job's stdout and stderr both land in the log
       file the monitor opens for it (see genLF above), which is the
       only place the message survives, so that is what we search. *)
    val oos_markers = ["Run out of store - interrupting threads",
                       "Failed to recover - exiting"]
    fun log_shows_oos logfile =
        let
          val strm = TextIO.openIn logfile
          fun loop () =
              case TextIO.inputLine strm of
                  NONE => false
                | SOME line =>
                  List.exists (fn m => String.isSubstring m line) oos_markers
                  orelse loop ()
        in
          loop () before TextIO.closeIn strm
          handle e => (TextIO.closeIn strm; raise e)
        end handle IO.Io _ => false
                 | OS.SysErr _ => false

    (* Attempts still available for a node, counting down from retry_oos.
       Keyed by node so that a target whose every attempt hits the same
       problem gives up after retry_oos extra tries rather than looping. *)
    val oos_budget : (node, int) Map.dict ref = ref (Map.mkDict node_compare)
    val oos_retried = ref 0
    fun oos_left n = case Map.peek(!oos_budget, n) of
                         NONE => retry_oos
                       | SOME k => k
    (* Called with a job that has just failed; true means its targets have
       been handed back for another attempt.  A job the scheduler killed
       comes through here too, since ProcessMultiplexor runs `update' for
       those as well: one killed by --time_limit while Poly was thrashing
       on memory is worth another attempt on the same grounds as one that
       exited by itself, and one killed because the build as a whole is
       giving up is never offered again whatever we say here. *)
    fun oos_retry {node, tag, dir} =
        if retry_oos <= 0 orelse oos_left node <= 0 then false
        else if not (log_shows_oos (genLF {tag = tag, dir = dir})) then false
        else
          let
            val remaining = oos_left node - 1
          in
            oos_budget := Map.insert(!oos_budget, node, remaining);
            oos_retried := !oos_retried + 1;
            diag ("Out-of-store failure building " ^ tag ^ " in " ^ dir ^
                  "; retrying (" ^ Int.toString remaining ^
                  " further attempt(s) available)");
            true
          end
    fun oos_report () =
        if !oos_retried = 0 then ()
        else plain_info (Int.toString (!oos_retried) ^
                         " job(s) were re-run after Poly/ML reported\
                         \ running out of store")
    val retrying_result = {marker = NONE, retrying = true}

    val (monitor0, {bold,green,red,coloured_info = info,dirname,
                    final_report}) =
        MB_Monitor.new {info = info, warn = warn, genLogFile = genLF,
                        time_limit = time_limit,
                        keep_going = keep_going,
                        multidir = is_multidir dirmap,
                        multitree = is_multitree dirmap}

    fun dircomplete dir (good, bad) t =
        let
          val pfx0 = bold ("Finished " ^ dirname (hmdir.toAbsPath dir))
          val timetaken = "(" ^ Time.toString t ^ "s)"
          val pfx = if good > 0 orelse bad > 0 then
                      pfx0 ^ " [" ^
                      (if good > 0 then
                         "#theories: " ^ green (Int.toString good) ^
                         (if bad > 0 then "; " else "")
                       else "") ^
                      (if bad > 0 then
                         "#fails: " ^ red (Int.toString bad)
                       else "") ^ "]"
                    else pfx0
        in
          info (pfx,timetaken)
        end

    (* A directory's report is queued rather than printed at the point
       its last target is accounted for.  ProcessMultiplexor runs a
       job's `update' -- which is where the count is usually crossed --
       before handing the Terminated message to the monitor, so printing
       from there would put "Finished <dir>" above the completion line
       of the very target that finished the directory.  Draining once
       the monitor has had the message keeps the two in the order they
       happened, and makes the in-process compiles that cross the count
       elsewhere (see the `needed' case in genjob) agree. *)
    val pending_dirreports : (unit -> unit) list ref = ref []
    fun queue_dirreport th = pending_dirreports := th :: !pending_dirreports
    fun drain_dirreports () =
        case !pending_dirreports of
            [] => ()
          | ths => (pending_dirreports := [];
                    List.app (fn th => th ()) (List.rev ths))
    fun monitor msg =
        let
          val cmd = monitor0 msg
        in
          drain_dirreports (); cmd
        end

    fun tgtcompletion_cb dirmap =
        if not (is_multidir dirmap) then fn _ => ()
        else
          let
            fun foldthis (d,n,A) =
                (diag (dirname (hmdir.toAbsPath d) ^ " has " ^
                       Int.toString n ^
                       " targets to build");
                 Map.insert(A, d, {good = ref 0, bad = ref 0, tgt = n,
                                   goodthys = ref 0, reported = ref false,
                                   elapsed = ref Time.zeroTime}))
            val dirprogress_map =
                Map.foldl foldthis (Map.mkDict hmdir.compare) dirmap
          in
            fn (dir, n, nthys, goodp, t) =>
               let
                 val {tgt,good,bad,goodthys,reported,elapsed} =
                     Map.find(dirprogress_map, dir)
                 val _ = if goodp then (good := !good + n;
                                        goodthys := !goodthys + nthys)
                         else bad := !bad + n
                 val _ = elapsed := Time.+(!elapsed, t)
               in
                 (* the counts can be pushed past tgt more than once: a
                    theory rescan can return an already-Succeeded node to
                    Pending, so report only the first crossing, on the
                    figures as they stood then *)
                 if not (!reported) andalso !good + !bad >= tgt then
                   let
                     val thys = !goodthys and fails = !bad
                     and taken = !elapsed
                   in
                     reported := true;
                     queue_dirreport
                       (fn () => dircomplete dir (thys,fails) taken)
                   end
                 else ()
               end
          end



    (* Pass the layout to children, replacing inherited root variables. *)
    val (layout_env, inherited_env) =
        case HFS_NameMunge.current_layout () of
            NONE => ([], Posix.ProcEnv.environ())
          | SOME {objroot, srcroot} =>
            (["HOLOBJROOT=" ^ objroot, "HOLSRCROOT=" ^ srcroot],
             List.filter
               (fn s => not (String.isPrefix "HOLOBJROOT=" s orelse
                             String.isPrefix "HOLSRCROOT=" s))
               (Posix.ProcEnv.environ()))
    val env =
        (if relocbuild then [Systeml.build_after_reloc_envvar^"=1"] else []) @
        (case thmsrc of SOME s => ["HOL_THMSRC="^s] | NONE => []) @
        layout_env @ inherited_env
    fun cline_to_command (s, args) = {executable = s, nm_args = args, env = env}
    fun shell_command s =
      {executable = "/bin/sh", nm_args = ["/bin/sh", "-c", s], env = env}

    val tgtcomplete = tgtcompletion_cb dirmap

    val project_root = HMProject.find_root { start = OS.FileSys.getDir() }

    (* No cost data at all -- no seed, no cache -- means cost_of
       answers 0.0 everywhere, every cp_weight is 0.0, and
       find_best_runnable_pred ties on node_id: exactly the pre-HLFET
       picker. *)
    val times = target_times.load { root = project_root }
    fun key_of (nI : GraphExtra.t nodeInfo) =
        HM_DepGraph.cost_key {root = project_root} nI
    fun cost_of (nI : GraphExtra.t nodeInfo) =
        target_times.cost times (key_of nI)
    val cp_weight = HM_DepGraph.compute_cp_weights cost_of g

    (* What this run timed, merged once at the end.  `ProcessMultiplexor'
       hands over the child-CPU delta for every job, theories included,
       so Holmake records them all under one key scheme and the
       scheduler no longer depends on `Theory.sml' having logged
       anything.  Child CPU, so a target that only waits still reads as
       cheap while a selftest that works reads as what it costs.

       `note_time' runs once per *job*, not once per node: a theory's
       three Theory.{dat,sml,sig} siblings share one BIC_BuildScript
       command, and `key_of' gives them one key; and a recipe of
       several command lines runs as one job per line.  A key can
       therefore be timed more than once in a run, and the times are
       summed -- each of those jobs is part of what the node cost.
       Accumulating here rather than handing `merge_entries' a list
       with repeats is what makes that so: it inserts left to right,
       so repeats would have left the *first* line's time standing
       and thrown the rest away. *)
    val timed : (string, real) Binarymap.dict ref =
        ref (Binarymap.mkDict String.compare)
    fun note_time nI ok t =
        if not ok orelse t = Time.zeroTime then ()
        else
          let
            val k = key_of nI
            val sofar = case Binarymap.peek (!timed, k) of
                            NONE => 0.0
                          | SOME v => v
          in
            timed := Binarymap.insert (!timed, k, Time.toReal t + sofar)
          end
    fun record_times () =
        case project_root of
            NONE => ()
          | SOME r =>
            target_times.merge_entries
              {root = r, entries = Binarymap.listItems (!timed)}

    fun really_needed nI = #status nI = Pending{needed=true}
    fun b2n true = 1 | b2n false = 0
    fun count_theories_needed0 (A as (thys,nd)) ns =
        case ns of
            [] => A
          | n::rest =>
            (case peeknode g n of
                 NONE => count_theories_needed0 A rest
               | SOME nI =>
                 count_theories_needed0
                   (thys +
                    b2n (String.isSuffix "Theory.dat"
                                         (hm_target.toString (#target nI))),
                    nd + b2n (really_needed nI))
                   rest)
    val count_theories_needed = count_theories_needed0 (0,0)

    fun genjob (sctx as {jobs_running}) (g,ok) =
      let
        fun has_capacity (nI : GraphExtra.t nodeInfo) =
            case #local_parallelism_limit nI of
                NONE => true
              | SOME n => jobs_running < n
      in
      case (ok,find_best_runnable_pred cp_weight has_capacity g) of
          (false, _) => (release_all_locks(); GiveUpAndDie (g, false))
       |  (true, NONE) =>
          (* Do NOT release_all_locks here: NoMoreJobs fires after every
             dispatch cycle when the picker has nothing more to
             hand out *for now* -- either because no node's deps are
             ready, or because every ready node's LOCAL_PARALLELISM_LIMIT
             is at its cap.  Workers we already dispatched are still
             holding their target locks for the duration of their own
             work.  Each worker's own update closure will release its
             lock when that worker completes; bulk-releasing here would
             yank the locks out from under in-flight peer Holmakes that
             are blocked waiting on them. *)
          NoMoreJobs (g, ok)
       |  (true, SOME (n,nI : GraphExtra.t nodeInfo)) =>
          let
            val _ = diag ("Found runnable node "^node_toString n)
            val extra = #extra nI
            val needed = #status nI = Pending{needed=true}
            fun eCompile ds = Compile(ds, extra)
            fun eBuildScript (s,deps) = BuildScript(s,deps,extra)
            fun eBuildArticle (s,deps) = BuildArticle(s,deps,extra)
            fun eProcessArticle s = ProcessArticle(s,extra)
            val dir = Holmake_tools.hmdir.toAbsPath (#dir nI)
            val updnode = updnode_tgtstatus
            fun k b g =
                (if needed then tgtcomplete (#dir nI, 1, 0, b, Time.zeroTime)
                 else ();
                 release_target_lock nI;
                 if b orelse keep_going then
                   genjob sctx
                          (updnode(n, if b then Succeeded else RealFail) g,
                           true)
                 else (release_all_locks(); GiveUpAndDie (g, ok)))
            val deps = map #2 (#dependencies nI)
            val _ = is_pending (#status nI) orelse
                    raise Fail "runnable not pending"
            val target_s = tgt_toString (#target nI)
            val tag = if OS.Path.dir target_s = dir then OS.Path.file target_s
                      else target_s
            val _ = acquire_target_lock nI
            fun stdprocess() =
              case #command nI of
                  NoCmd => (release_target_lock nI;
                            genjob sctx (updnode (n,Succeeded) g, true))
                | cmd as SomeCmd c =>
                  let
                    val hypargs as {noecho,ignore_error,command=c} =
                        process_hypat_options c
                    val hypargs =
                        {noecho=true,ignore_error=ignore_error,command=c}
                    fun error b =
                      if b then Succeeded
                      else if ignore_error then
                        (warn ("Ignoring error executing: " ^ c);
                         Succeeded)
                      else RealFail
                    (* A command that exits 0 without writing its target
                       leaves the failure to be found by whatever reads
                       the file next -- which under -j is minutes away
                       and in another directory, with nothing left to
                       say where it came from.  A rule whose errors the
                       Holmakefile already said to ignore is left
                       alone. *)
                    fun error_chk g ns b =
                        error (b andalso
                               (ignore_error orelse
                                HM_DepGraph.check_outputs
                                  {outs = outs, strict = strict_outputs} g ns))
                  in
                    case pushdir dir
                                 (mosml_build_command hmenv extra hypargs) deps
                     of
                        SOME r =>
                          k (error_chk g [n] (OS.Process.isSuccess r) =
                             Succeeded)
                            g
                          (* lock released via k *)
                      | NONE =>
                        let
                          val others = find_nodes_by_command g (#dir nI, cmd)
                          val _ = diag ("Found nodes " ^
                                        String.concatWith ", "
                                           (map node_toString others) ^
                                        " with duplicate commands")
                          fun updall (g, st) =
                            List.foldl (fn (n, g) => updnode (n, st) g)
                                       g
                                       others
                          val (thycount,neededi) = count_theories_needed others
                          fun update ((g,ok), b, t) =
                              let
                                val status = error_chk g (n::others) b
                              in
                                if status <> Succeeded andalso
                                   oos_retry {node = n, tag = tag, dir = dir}
                                then
                                  (release_target_lock nI;
                                   ((updall (g, Pending{needed=true}), true),
                                    retrying_result))
                                else
                                  let
                                    val g' = updall (g, status)
                                    val ok' = status = Succeeded orelse
                                              keep_going
                                    val _ = note_time nI ok t
                                    val _ =
                                        tgtcomplete(#dir nI, neededi, thycount,
                                                    ok, t)
                                    val _ = release_target_lock nI
                                  in
                                    ((g',ok'), job_done)
                                  end
                              end
                        in
                          NewJob ({tag = tag, command = shell_command c,
                                   update = update, try_cache = K false,
                                   dir = dir,
                                   ignore_error = ignore_error},
                                  (updall(g, Running), true))
                        end
                  end
                | BuiltInCmd (bic,incinfo) =>
                  let
                    val _ = diag ("Setting up for target >" ^ target_s ^
                                  "< with bic " ^ bic_toString bic)
                    (* Deps induced by `local open ... in end` in a
                       generated `<name>Theory.sml` (e.g. from
                       `add_ML_dependency`) can only be discovered once
                       the BuildScript has produced the file.  Rescan
                       on completion and add edges to `<name>Theory.uo`
                       so downstream compiles wait for the runtime-loaded
                       module before dispatching. *)
                    val resolve = hm_target.filestr_to_tgt_in_dir (#dir nI)
                    fun rescan_from s g =
                        case HM_DepGraph.target_node g (resolve (s ^ "Theory.uo")) of
                            NONE => g
                          | SOME uo_n =>
                            let
                              val {preincludes, includes} = incinfo
                              val {deps = extras, ...} =
                                  Holdep.main
                                    {assumes = [], includes = preincludes @ includes,
                                     diag = fn f => diag (f ()),
                                     fname = s ^ "Theory.sml"}
                                (* Holdep.main HFS-munges internally, so
                                   pass the un-munged pathname. *)
                            in
                              List.foldl
                                (fn (str, g_acc) =>
                                    let val dt = resolve str
                                    in case HM_DepGraph.target_node g_acc dt of
                                           NONE => g_acc
                                         | SOME dn =>
                                           HM_DepGraph.add_dependency
                                             uo_n (dn, dt) g_acc
                                    end)
                                g extras
                            end
                    fun rescan_theory_deps g =
                        case bic of
                            BIC_BuildScript s =>
                              (rescan_from s g
                               handle IO.Io _ => g
                                    | OS.SysErr _ => g
                                    | Holdep.Holdep_Error _ => g)
                          | _ => g
                    fun bresk bres g =
                      case bres of
                        BR_OK =>
                        (case bic of
                             BIC_Compile => k true g
                           | BIC_BuildScript _ =>
                             let
                               val nodes =
                                   find_nodes_by_command g
                                     (#dir nI, #command nI)
                               val (thys, needed) =
                                   count_theories_needed nodes
                               val g = pushdir dir rescan_theory_deps g
                               val g = List.foldl
                                   (fn (n, g) => updnode (n, Succeeded) g)
                                   g nodes
                               val _ = tgtcomplete (#dir nI, needed, thys,
                                                   true, Time.zeroTime)
                               val _ = release_target_lock nI
                             in genjob sctx (g, true) end)
                        | BR_Failed => k false g
                        | BR_ClineK{cline, job_kont, other_nodes, cache_dir, cachekey,
                                    search_dirs, prep_for_build} =>
                          let
                            val (thyc,ndi) = count_theories_needed other_nodes
                            fun b2res b = if b then OS.Process.success
                                          else OS.Process.failure
                            val other_nodes =
                                case hm_target.filepart (#target nI) of
                                    ART _ => n::other_nodes
                                  | _ => other_nodes
                            fun updall s g =
                              List.foldl (fn (n,g) => updnode(n,s) g)
                                         g
                                         other_nodes
                            fun update ((g,ok), b, t) =
                              let
                                (* job_kont must run BEFORE release_target_lock:
                                   for BIC_BuildScript it contains the post-
                                   script safedelete that removes
                                   <thy>Script.{ui,uo}, and a concurrent peer
                                   Holmake that acquires the lock before this
                                   cleanup runs will find its freshly-compiled
                                   <thy>Script.ui yanked out from under
                                   Poly's load step. *)
                                val ok2 = job_kont (fn s => ()) (b2res b)
                                val _ = release_target_lock nI
                              in
                                (* Returning the nodes to Pending is all a
                                   retry takes: their dependencies are still
                                   Succeeded, so the picker offers the target
                                   again on a later cycle, and the failed
                                   run's own prep_for_build has already
                                   removed the products it was to write, so
                                   the "can skip work" test cannot mistake
                                   the target for done. *)
                                if not ok2 andalso
                                   oos_retry {node = n, tag = tag, dir = dir}
                                then
                                  ((updall (Pending{needed=true}) g, true),
                                   retrying_result)
                                else
                                  let
                                    val g' =
                                        if ok2 then
                                          updall Succeeded
                                                 (rescan_theory_deps g)
                                        else updall RealFail g
                                    val marker = HM_Progress.note_completion
                                                     g' ok2 (#command nI)
                                    val _ = note_time nI ok2 t
                                    val _ = tgtcomplete(#dir nI, ndi, thyc,
                                                        ok2, t)
                                  in
                                    ((g', if ok2 then true else keep_going),
                                     {marker = marker, retrying = false})
                                  end
                              end
                            fun cline_str (c,l) = "["^c^"] " ^
                                                  String.concatWith " " l
                            fun try_cache () =
                              let
                                val fetched =
                                    case cache_dir of
                                        NONE => false
                                      | SOME url =>
                                        HM_CacheFetch.fetch url cachekey
                                          search_dirs outs
                              in
                                if fetched then true
                                else (prep_for_build (); false)
                              end
                          in
                            diag ("New graph job for "^target_s^
                                  " with c/line: " ^ cline_str cline);
                            diag ("All nodes are: "^
                                  String.concatWith ", "
                                        (map node_toString other_nodes));
                            NewJob({tag = tag, dir = dir,
                                    command = cline_to_command cline,
                                    try_cache = try_cache,
                                    update = update,
                                    ignore_error = false},
                                   (updall Running g, true))
                          end
                    fun bc c f = pushdir dir (build_command g incinfo c) f
                    val _ = diag ("Handling builtin command " ^
                                  bic_toString bic ^ " for "^target_s)
                  in
                    case bic of
                        BIC_Compile =>
                        (case toFile target_s of
                             UI c => bresk (bc (eCompile deps) (SIG c)) g
                           | UO c => bresk (bc (eCompile deps) (SML c)) g
                           | ART (RawArticle s) =>
                               bresk (bc (eBuildArticle(s,deps))
                                         (SML (Script s)))
                                     g
                           | ART (ProcessedArticle s) =>
                               bresk (bc (eProcessArticle s)
                                         (ART (RawArticle s)))
                                     g
                           | _ => raise Fail ("bg tgt = " ^ target_s))
                      | BIC_BuildScript thyname =>
                          bresk (bc (eBuildScript(thyname, deps))
                                    (SML (Script thyname)))
                                g
                  end
          in
            if recheck_mtime nI andalso not (#phony nI) andalso
               hm_target.tgtexists_readable (#target nI) andalso
               #seqnum nI = 0
               (* necessary to avoid dropping out of a multi-command execution
                  part way through *)
            then
              let
                val _ = diag ("May not need to rebuild "^target_s)
              in
                case List.find
                       (fn (_, d) => depforces_update_of(d,#target nI))
                       (#dependencies nI)
                 of
                    NONE => (diag ("Can skip work on "^target_s);
                             release_target_lock nI;
                             genjob sctx (updnode (n, Succeeded) g, true))
                  | SOME (_,d) =>
                    (diag ("Dependency " ^ tgt_toString d ^
                           " forces rebuild of "^ target_s);
                     stdprocess())
              end
            else
              stdprocess()
          end
      end
    val worklist =
        new_worklist {worklimit = jobs,
                      provider = { initial = (g,true), genjob = genjob }}
  in
    do_work(worklist, monitor)
    before (drain_dirreports(); release_all_locks(); oos_report();
            final_report(); record_times();
            (* Worth a diagnostic because it is the one measure of the
               work loop that does not move with the machine: see
               ProcessMultiplexor's rounds_last_run. *)
            diag ("work loop rounds: " ^ Int.toString (rounds_last_run())))
  end

end
