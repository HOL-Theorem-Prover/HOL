structure BuildCommand :> BuildCommand =
struct

open Systeml Holmake_tools Holmake_types
structure FileSys = HOLFileSys
structure Path = OS.Path
structure Process = OS.Process

infix ++
fun p1 ++ p2 = Path.concat(p1,p2)
val SIGOBJ = Systeml.HOLDIR ++ "sigobj"



infix |>
fun x |> f = f x

val default_holstate = Systeml.DEFAULT_STATE

val _ = holpathdb.extend_db {vname = "HOLDIR", path = Systeml.HOLDIR}

open HM_GraphBuildJ1

datatype cmd_line = Mosml_compile of string list * string
                  | Mosml_link of string * string list
                  | Mosml_error

datatype buildresult = datatype multibuild.buildresult

fun process_mosml_args (outs:Holmake_tools.output_functions) c = let
  val {diag,...} = outs
  val diag = fn s => diag "mosml_args" (fn _ => s)
  fun isSource t = OS.Path.ext t = SOME "sig" orelse OS.Path.ext t = SOME "sml"
  fun isObj t = OS.Path.ext t = SOME "uo" orelse OS.Path.ext t = SOME "ui"
  val toks = String.tokens (fn c => c = #" ") c
  val c = ref false
  val q = ref false
  val obj = ref NONE
  val I = ref []
  val obj_files = ref ([] : string list)
  val src_file = ref NONE
  fun process_args [] = ()
    | process_args ("-c"::rest) = (c := true; process_args rest)
    | process_args ("-q"::rest) = process_args rest
    | process_args ("-toplevel"::rest) = process_args rest
    | process_args ("-o"::arg::rest) = (obj := SOME arg; process_args rest)
    | process_args ("-I"::arg::rest) = (I := arg::(!I); process_args rest)
    | process_args (file::rest) = let
      in
        if file = HM_BaseEnv.mosml_indicator then ()
        else if isSource file then
          src_file := SOME file
        else if isObj file then
          obj_files := file :: !obj_files
        else ();
        process_args rest
      end
in
  process_args toks;
  ((case (!c, !src_file, !obj_files, !obj) of
         (true, SOME f, ofs, NONE) => Mosml_compile (List.rev ofs, f)
       | (false, NONE, ofs, SOME f) => Mosml_link (f, List.rev ofs)
       | _ => let
           fun ostring NONE = "NONE"
             | ostring (SOME s) = "SOME "^s
         in
           diag ("mosml error: c = "^Bool.toString (!c)^", src_file = "^
                 ostring (!src_file) ^ ", obj = "^ostring (!obj));
           Mosml_error
         end),
   List.rev (!I))
end;




fun posix_diagnostic stat = let
  open Posix.Process
in
  case fromStatus stat of
    W_EXITSTATUS w8 => "exited with code "^Word8.toString w8
  | W_EXITED => "exited normally"
  | W_SIGNALED sg => "with signal " ^
                     SysWord.toString (Posix.Signal.toWord sg)
  | W_STOPPED sg => "stopped with signal " ^
                    SysWord.toString (Posix.Signal.toWord sg)
end

fun addPath incs (file : string) : dep =
    let
      val dir = FileSys.getDir()
      open hm_target
    in
      if OS.Path.dir file <> "" then filestr_to_tgt file
      else let
        val p = List.find (fn p =>
                              FileSys.access (p ++ (file ^ ".ui"), []))
                          (dir :: incs)
      in
        case p of
            NONE => mk(hmdir.curdir(), toFile file)
          | SOME p => mk(hmdir.fromPath {origin = dir, path = p}, toFile file)
      end
    end

fun time_max(t1,t2) = if Time.<(t1,t2) then t2 else t1

fun finish_compilation warn depMods0 filename tgt =
  case OS.Process.getEnv Systeml.build_after_reloc_envvar of
      NONE => OS.Process.success
    | SOME "1" =>
      let
        val filename_base = OS.Path.base filename
        val depMods = List.filter (fn s => s <> filename_base) depMods0
        fun getFTime fname =
          SOME (FileSys.modTime fname) handle OS.SysErr _ => NONE
        fun combine fname t =
          case getFTime fname of NONE => t | SOME t0 => time_max(t0,t)
        fun foldthis (modn, t) =
          t |> combine (modn ^ ".uo") |> combine (modn ^ ".ui")
        val startTime =
            case getFTime filename of
                NONE => (warn("Can't see base file " ^ filename ^
                              " though I just compiled it??");
                         Time.zeroTime)
              | SOME t => t
      in
        FileSys.setTime (tgt, SOME (List.foldl foldthis startTime depMods));
        OS.Process.success
      end
    | SOME s =>
      (warn ("Ignoring strange value (" ^ s ^ ") in " ^
             Systeml.build_after_reloc_envvar ^ " environment variable");
       OS.Process.success)

fun compile_inputs diag file includes deps objs = let
  open hm_target
  val {deps = extra_deps, ...} =
      Holdep.main {assumes = [], includes = includes, diag = diag,
                   fname = fromFile file}
  val deps =
      Binaryset.listItems
        (Binaryset.addList (empty_tgtset, deps @ map filestr_to_tgt extra_deps))
  fun mod_path (Unhandled _) = NONE
    | mod_path (DAT _) = NONE
    | mod_path f = SOME (fromFileNoSuf f)
  val depfiles = map (toFile o tgt_toString) deps
  val mods = List.mapPartial mod_path depfiles
  val objMods = map (addPath includes)
                    (List.mapPartial mod_path (map toFile objs))
  val _ = diag (fn _ => "Depfiles are " ^
             String.concatWith ", " (map HOLFS_dtype.fileToString depfiles))
in
  (deps, mods @ map tgt_toString objMods)
end

fun has_interface ct deps =
    let val ui = UI (HOLFileSys.map_CodeType OS.Path.file ct)
    in List.exists (fn d => hm_target.filepart d = ui) deps end

fun script_cachekey proof_startup g (extra : GraphExtra.t) thy deps
                    (compile_deps, modules) =
    let
      val script = thy ^ "Script"
      val interface = if has_interface (Script thy) compile_deps
                      then SOME (script ^ ".ui") else NONE
      val cwd = FileSys.getDir ()
      val heap_path = Option.map tgt_toString (#holheap extra)
      fun load_path () =
          let
            val paths = ref [SIGOBJ]
            val _ = ReadHMF.extend_path_with_includes_quietly paths
            val project_dirs =
                case HMProject.find_root {start = cwd} of
                    NONE => []
                  | SOME root =>
                      (let val cfg = HMProject.load {root = root}
                       in (if #holmake cfg then HMProject.discover_dirs cfg
                           else []) @ #external_includes cfg
                       end handle Fail _ => [])
          in cwd :: (project_dirs @ !paths) end
    in
      if not (#keyable extra) then
        (HM_Cachekey.Unavailable "theory startup inputs are not cacheable", g)
      else
        case HM_HeapKey.identify heap_path of
          SOME heap =>
            (* A custom heap can restore an unknown load path for the
               named proof startup module. *)
            if isSome proof_startup andalso
               Option.map HM_HeapKey.is_standard heap_path = SOME false
            then
              (HM_Cachekey.Unavailable
                 ("cannot determine the proof startup load path " ^
                  "for a custom heap"),
               g)
            else
              HM_Cachekey.compute_for_loads proof_startup g deps
                (#holheap extra)
                {script = OS.Path.file script, interface = interface,
                 modules = modules, load_path = load_path,
                 preloaded = polyBootstrapModules,
                 heap_key = HM_HeapKey.key heap,
                 may_replay = HM_HeapKey.may_replay heap}
        | NONE =>
            (case #holheap extra of
                 NONE =>
                   (HM_Cachekey.Unavailable "cannot identify HOL installation",
                    g)
               | SOME d =>
                   let val path = tgt_toString d
                   in (HM_Cachekey.Missing
                         [{name = OS.Path.file path, path = path}], g)
                   end)
    end

fun cachekey proof_startup g {preincludes, includes} extra thy deps =
    script_cachekey proof_startup g extra thy deps
      (compile_inputs (fn _ => ()) (SML (Script thy))
                      (preincludes @ includes) deps [])

fun poly_compile warn diag quietp file (deps, modules) = let
  open hm_target
  val modName = fromFileNoSuf file
  fun usePathVars p = holpathdb.reverse_lookup {path = p}
  val depMods = map usePathVars modules
  val say = if quietp then (fn s => ())
            else (fn s => FileSys.output(FileSys.stdOut, s ^ "\n"))
  val _ = say ("HOLMOSMLC -c " ^ fromFile file)
  val filename = tgt_toString (filestr_to_tgt (fromFile file))
  val _ = diag (fn _ => "Compiling " ^ HOLFS_dtype.fileToString file ^
                        "; writing target with dependencies: " ^
                        String.concatWith ", " depMods)
in
case file of
  SIG _ =>
    (let
      val tgt = modName ^ ".ui"
      val outUi = FileSys.openOut tgt
     in
       FileSys.output (outUi, String.concatWith "\n" depMods);
       FileSys.output (outUi, "\n");
       FileSys.output (outUi, usePathVars filename ^ "\n");
       FileSys.closeOut outUi;
       finish_compilation warn depMods filename tgt
     end
     handle IO.Io _ => OS.Process.failure)
| SML ct =>
    (let
      val tgt = modName ^ ".uo"
      val outUo = FileSys.openOut tgt
     in
       FileSys.output (outUo, String.concatWith "\n" depMods);
       FileSys.output (outUo, "\n");
       FileSys.output (outUo, usePathVars filename ^ "\n");
       FileSys.closeOut outUo;
       if has_interface ct deps then ()
       else
         let
           val _ = diag (fn _ => "Creating empty " ^ modName ^
                                 ".ui file as it is not a dependency")
           val outUi = FileSys.openOut (modName ^ ".ui")
         in
           FileSys.closeOut outUi;
           ignore (finish_compilation warn depMods filename (modName ^ ".ui"))
         end;
       finish_compilation warn depMods filename tgt
     end
     handle IO.Io _ => OS.Process.failure)
| _ => raise Match
end

fun list_delete x [] = []
  | list_delete x (y::ys) = if x = y then ys else y :: list_delete x ys

type 'a build_command = 'a HM_DepGraph.t ->
                        {preincludes : string list, includes : string list} ->
                        (dep,'a) Holmake_tools.buildcmds ->
                        File -> bool

fun make_build_command (buildinfo : HM_Cline.t buildinfo_t) = let
  val {optv,actual_overlay,envlist,proof_startup,outs,...} =
      buildinfo
  val hmenv = #hmenv buildinfo
  val {warn,diag,tgtfatal,...} = outs
  val keep_going = #keep_going (#core optv)
  val debug = #debug (#core optv)
  val opentheory = #opentheory (#core optv)
  val polynothol = #poly_not_hol optv
  val relocbuild = #relocbuild optv orelse
                   (case OS.Process.getEnv Systeml.build_after_reloc_envvar of
                        SOME "1" => true
                      | _ => false)
  val thmsrc = #thmsrc (#core optv)
  (* Pass the layout to hol as command-line options.  The -j1 builder
     uses Systeml.systeml, which cannot add environment entries. *)
  val layout_args =
      case HFS_NameMunge.current_layout () of
          NONE => []
        | SOME {objroot, srcroot} =>
          ["--objroot=" ^ objroot, "--srcroot=" ^ srcroot]
  val interactive_flag = #interactive (#core optv)
  val quiet_flag = #quiet (#core optv)
  val cmdl_HOLSTATE = #holstate optv
  val jobs = #jobs (#core optv)
  val time_limit = #time_limit optv
  val maxheap = #maxheap optv
  val retry_oos = #retry_oos optv
  val cache_dir = #cache_dir (#core optv)
  val chatty = if jobs = 1 then #chatty outs else (fn _ => ())
  val info = if jobs = 1 then #info outs else (fn _ => ())

  fun poly_link quietp (extra : GraphExtra.t) result files =
  let
    open hm_target
    val _ = if not quietp then
              FileSys.output(FileSys.stdOut,
                             "HOLMOSMLC -o " ^ result ^ " " ^
                             String.concatWith " "
                                               (map (fn s => s ^ ".uo") files) ^
                             "\n")
            else ()
    val out = FileSys.openOut result
    fun p s =
        (FileSys.output (out, s); FileSys.output (out, "\n"))
  in
    p "#!/bin/sh";
    p ("set -e");
    (* Poly/ML runtime options (--gcthreads) must come before subcommand *)
    p (protect(fullPath [HOLDIR, "bin", "hol"]) ^ " --gcthreads=1 run " ^
       String.concat (map (fn s => protect s ^ " ") layout_args) ^
       #heap_arg extra ^ " " ^
       (if isSome debug then "--dbg " else "") ^
       String.concatWith " " (#poly_args extra) ^ " " ^
       String.concatWith " " (map protect files));
    p ("exit 0");
    FileSys.closeOut out;
    Systeml.mk_xable result;
    OS.Process.success
  end handle IO.Io _ => OS.Process.failure

  fun build_command initial_graph g {preincludes,includes} c arg = let
    val diag = diag "build_command"
    val _ = diag (fn _ => "build_command on "^fromFile arg)
    val include_flags = preincludes @ includes
    val overlay_stringl = case actual_overlay of NONE => [] | SOME s => [s]
    exception CompileFailed
    exception FileNotFound
    val isSuccess = OS.Process.isSuccess
    fun get_compile_inputs file deps =
      let
        val name = fromFile file
        val _ = exists_readable name orelse
                (warn ("Wanted to compile "^name^", but it wasn't there\n");
                 raise FileNotFound)
      in
        compile_inputs diag file include_flags deps []
      end
    val compile = poly_compile warn diag true
    fun setup_script s inputs extras = let
      val script = s^"Script"
      val scriptuo = script^".uo"
      val scriptui = script^".ui"
      val status = compile (SML (Script s)) inputs
      val _ = isSuccess status orelse raise CompileFailed
      val _ = info ("Linking "^scriptuo^" to produce theory-builder executable")
      val objectfiles0 =
          extras @ (case proof_startup of
               NONE => [scriptuo]
             | SOME m => [m ^ ".uo", scriptuo])
      val objectfiles =
        if polynothol then
          objectfiles0
        else if interactive_flag then
          (SIGOBJ ++ "holmake_interactive.uo") :: objectfiles0
        else (SIGOBJ ++ "holmake_not_interactive.uo") :: objectfiles0
    in
        ((script,[scriptuo,scriptui,script]), objectfiles)
    end
    fun script_nodes g thy =
        HM_DepGraph.find_nodes_by_command g
          (hmdir.curdir(),
           HM_DepGraph.BuiltInCmd (HM_DepGraph.BIC_BuildScript thy,
                                  empty_incinfo))
    fun run_script cache_dir ck g (extra:GraphExtra.t) (script, intermediates) objectfiles
                   expecteds on_success =
      let
        fun safedelete s =
            (diag (fn _ => "cleaning up " ^ s ^ " for script " ^ script);
             FileSys.remove s handle OS.SysErr _ => ())
        val script_part =
            if String.isSuffix "Script" script then
              String.substring(script, 0, size script - 6)
            else raise Fail "Invariant failure in run_script"
        (* Sweep stale <theory>.<thmname>.dumpedheap files left by a
           prior failing run of this script: with the rebuild imminent
           those snapshots no longer correspond to the current sources.
           Anchor on "<script_part>." prefix + ".dumpedheap" suffix so
           sibling theories whose names start with the same letters
           are not affected. *)
        fun sweep_dumpedheaps () =
            let
              val prefix = OS.Path.file script_part ^ "."
              val suffix = ".dumpedheap"
              val minlen = size prefix + size suffix
              fun matches f =
                  size f > minlen andalso
                  String.isPrefix prefix f andalso
                  String.isSuffix suffix f
            in
              FileSys.read_files {dirname = "."} matches safedelete
            end handle HOLFileSys.DirNotFound => ()
        (* The safedelete pass is defensive: with the build about to run
           and write fresh outputs, deleting any pre-existing copies first
           guards against a theory script that fails part-way through and
           leaves stale half-outputs lying around.  We could probably do
           without it.  But if we keep it, it must only fire on the
           cache-miss path: on a cache hit the expected files have just
           been put in place (possibly by a concurrent peer Holmake whose
           lock we inherited) and we must not delete them.  The
           dumpedheap sweep above shares this cache-miss-only invariant. *)
        fun prep_for_build () =
            (app safedelete expecteds; sweep_dumpedheaps ())
        val useScript = fullPath [HOLDIR, "bin", "hol"]
        (* Poly/ML runtime options (--gcthreads, --maxheap) must come before subcommand *)
        val cline =
            useScript::"--gcthreads=1"::
            (case maxheap of
                 NONE => []
               | SOME n => ["--maxheap", Int.toString n]) @
            ["run"] @ layout_args @
            (case #multithread optv of
                 NONE => []
               | SOME i => ["--mt=" ^ Int.toString i]) @
            (#heap_arg extra :: #poly_args extra) @
            ((if isSome debug then ["--dbg"] else []) @ objectfiles) @
            ["-e",
             "  check that export_theory call exists, and that new_theory\n\
             \  call is of the right name"] @
            List.concat (map (fn f => ["-c", f]) expecteds)
        fun cont wn res =
          let
            val _ =
                if not (isSuccess res) then
                  wn ("Failed script build for "^script^" - "^
                      posix_diagnostic res)
                else ()
            val _ = if isSuccess res orelse debug = NONE then
                      app safedelete (script :: intermediates)
                    else ()
            val _ = if isSuccess res then on_success () else ()
          in
            isSuccess res
          end
        val other_nodes = script_nodes g script_part
        (* Directories where parent Theory.dat files might live --
           every directory that has appeared as a target or dep in the
           graph.  HM_CacheFetch uses this to find current parents
           when validating cached .dat files; this lets downstream
           projects (with their own theory hierarchies outside core
           HOL's sigobj) benefit from the cache. *)
        val search_dirs = let
          open HM_DepGraph
          val ns = listNodes g
          fun add_dir (d, acc) =
              let val s = hmdir.toAbsPath d
              in if List.exists (fn x => x = s) acc then acc
                 else s :: acc
              end
          fun add_node ((_, nI), acc) =
              let val acc = add_dir (hm_target.dirpart (#target nI), acc)
              in
                List.foldl
                  (fn ((_,d),acc) => add_dir (hm_target.dirpart d, acc))
                  acc
                  (#dependencies nI)
              end
        in
          List.foldl add_node [] ns
        end
      in
          BR_ClineK { cline = (useScript, cline), job_kont = cont,
                      other_nodes = other_nodes,
                      cache_dir = cache_dir,
                      cachekey = ck,
                      search_dirs = search_dirs,
                      prep_for_build = prep_for_build }
      end
  in
    let
    in
      case (c : (dep,GraphExtra.t) buildcmds) of
          Compile (deps,_) =>
            if isSuccess (compile arg (get_compile_inputs arg deps))
            then BR_OK else BR_Failed
        | BuildScript (s, deps, extra : GraphExtra.t) =>
          let
            val inputs = get_compile_inputs (SML (Script s)) deps
            val expecteds = map (fn ext => s ^ "Theory." ^ ext)
                                ["sml", "sig", "dat"]
            val datFS =
                case HFS_NameMunge.HOLtoFS (s ^ "Theory.dat") of
                    SOME {fullfile, ...} => fullfile
                  | NONE => s ^ "Theory.dat"
            val stamp_path = HM_Cachekey.stamp_path_for_datfile datFS
            val nodes = script_nodes g s
            (* A peer can finish the script while we wait for its lock.
               Keep the graph's rebuild decision when a prerequisite
               was unbuilt. The stamp may omit that prerequisite. *)
            val stamp =
                if #rebuild (#core optv) = HM_Cachekey_dtype.Cachekey andalso
                   List.all
                     (fn (n, _) => HM_DepGraph.nodeStatus initial_graph n =
                                    HM_DepGraph.Succeeded)
                     (HM_DepGraph.outside_deps initial_graph nodes) andalso
                   List.all exists_readable expecteds andalso
                   null (HM_DepGraph.missing_outputs g nodes)
                then HM_Cachekey.read_stamp stamp_path else NONE
            val rechecked =
                Option.map (fn _ => #1 (script_cachekey proof_startup
                  (HM_DepGraph.clear_file_hashes g) extra s deps inputs)) stamp
            val current =
                case (stamp, rechecked) of
                    (SOME old, SOME (HM_Cachekey.Key now)) => old = now
                  | _ => false
          in
            if current then
              (diag (fn _ => s ^ ": cachekey matches stamp after locking");
               BR_OK)
            else let
              val (scriptetc, objectfiles) = setup_script s inputs []
              val _ = HM_Cachekey.remove_stamp stamp_path
              val ck = case rechecked of
                           SOME ck => ck
                         | NONE => #1 (script_cachekey proof_startup
                                               g extra s deps inputs)
              val cache_upload_dir = hmdir.toAbsPath (hmdir.curdir())
              fun on_success () =
                  (case ck of
                       HM_Cachekey.Key k => HM_Cachekey.write_stamp stamp_path k
                     | _ => ();
                   case cache_dir of
                       NONE => ()
                     | SOME url =>
                       let
                         val names = List.mapPartial
                           (Option.map (fromFile o hm_target.filepart o #target)
                            o HM_DepGraph.peeknode g) nodes
                       in
                         ignore (HM_CacheFetch.upload url ck cache_upload_dir
                                   names outs)
                       end)
            in
              run_script cache_dir ck g extra scriptetc objectfiles
                         expecteds on_success
            end
          end
        | BuildArticle (s0, deps : dep list, extra) =>
          let
            open hm_target
            val s = s0 ^ ".art"
            val dep_set = Binaryset.addList(empty_tgtset, deps)
            val oldscript_str = s0 ^ "Script.sml"
            val fakescript_str = s ^ "Script.sml"
            val _ = Posix.FileSys.link {old = oldscript_str,
                                        new = fakescript_str }
            val loggingextras =
                case opentheory of SOME uo => [uo]
                                 | NONE => ["loggingHolKernel.uo"]
            val deps =
                (Binaryset.delete(dep_set, filestr_to_tgt oldscript_str)
                                 |> Binaryset.listItems) @
                [filestr_to_tgt fakescript_str]
            val inputs = get_compile_inputs (SML (Script s)) deps
            val ((script,inters),objectfiles) =
                setup_script s inputs loggingextras
          in
            run_script NONE (HM_Cachekey.Unavailable "article build") g extra
                       (script,fakescript_str :: inters) objectfiles
                       [s] (fn () => ())
          end
        | ProcessArticle (s,extra) =>
          let
            val raw_art_file = ART (RawArticle s)
            val art_file = ART (ProcessedArticle s)
            val raw_art = fromFile raw_art_file
            val art = fromFile art_file
            val cline =
                ("/bin/sh",
                 ["/bin/sh", "-c",
                  "opentheory info --article -o " ^ art ^ " " ^ raw_art])
          in
            BR_ClineK {cline = cline, job_kont = (fn _ => OS.Process.isSuccess),
                       other_nodes = [], cache_dir = NONE,
                       cachekey = HM_Cachekey.Unavailable "article processing",
                       search_dirs = [],
                       prep_for_build = fn () => ()}
          end
    end handle CompileFailed => BR_Failed
             | FileNotFound  => BR_Failed
  end
  fun mosml_build_command hm_env extra {noecho, ignore_error, command = c} deps=
    let
      open Holmake_types
      val isHolmosmlcc =
          String.isPrefix (perform_substitution internal_functions.default_diags
                                                hm_env [VREF "HOLMOSMLC-C"]) c
      val isHolmosmlc =
          String.isPrefix (perform_substitution internal_functions.default_diags
                                                hm_env [VREF "HOLMOSMLC"]) c
      val isMosmlc =
          String.isPrefix (perform_substitution internal_functions.default_diags
                                                hm_env [VREF "MOSMLC"]) c
      val {diag,...} = outs
      val diag = diag "mosml_build"
    in
      if isHolmosmlcc orelse isHolmosmlc orelse isMosmlc then let
        val _ = diag (fn _ => "Processing mosml build command: "^c)
      in
        case process_mosml_args outs (if isHolmosmlcc then " -c " ^ c else c) of
            (Mosml_compile (objs, src), I) =>
            let val file = toFile src
                val inputs = compile_inputs diag file I deps objs
            in SOME (poly_compile warn diag (noecho orelse quiet_flag)
                                  file inputs)
            end
          | (Mosml_link (result, objs), I) =>
            let
            in
              diag (fn _ => "Moscow ML command is link -o "^result^" ["^
                            String.concatWith ", " objs ^ "]");
              SOME (poly_link (noecho orelse quiet_flag) extra result
                              (map OS.Path.base objs))
            end
          | (Mosml_error, _) =>
            (warn ("*** Couldn't interpret Moscow ML command: "^c);
             SOME (OS.Process.failure))
      end
      else NONE
    end
  val jobs = #jobs (#core optv)
  fun recheck_mtime (nI : GraphExtra.t HM_DepGraph.nodeInfo) =
      case #command nI of
          HM_DepGraph.BuiltInCmd (HM_DepGraph.BIC_BuildScript _, _) =>
            #rebuild (#core optv) = HM_Cachekey_dtype.Mtime
        | _ => true
  val strict_outputs = #strict_outputs (#core optv)
  open HM_DepGraph
  fun pr s = s
  fun interpret_graph (g,ok) =
      (if ok then OS.Process.success else OS.Process.failure, g)
  (* Export the layout to a job's process, as the parallel builder
     does, so that a Holmake it starts (from a script, say) keeps it. *)
  fun run_job cl =
      case layout_exports () of
          "" => Systeml.systeml cl
        | exports =>
          Systeml.system_ps
            (exports ^ String.concatWith " " (map Systeml.protect cl))
  fun interpret_bres bres =
    case bres of
        BR_OK => true
      | BR_ClineK{cline = (_,cl), job_kont = k, cache_dir, cachekey,
                  search_dirs, prep_for_build, ...} =>
        let val fetched = case cache_dir of
                              SOME url => HM_CacheFetch.fetch url cachekey
                                            search_dirs outs
                            | NONE => false
        in if fetched then true
           else (prep_for_build (); k warn (run_job cl))
        end
      | BR_Failed => false


  (* Export the layout rather than prefix it, so that every command of
     a compound recipe (cd sub && $(HOLMAKE)) sees it. *)
  fun system s =
    let val pfx = (if relocbuild then Systeml.build_after_reloc_envvar ^ "=1 "
                   else "") ^
                  (case thmsrc of SOME v => "HOL_THMSRC=" ^ v ^ " "
                                | NONE => "")
    in Systeml.system_ps (layout_exports () ^ pfx ^ s)
    end

  (* The single-job builder runs each command with its output going
     straight to the terminal; there is no per-job log to look for
     Poly/ML's out-of-store message in. *)
  val _ = if jobs = 1 andalso retry_oos > 0 then
            warn "--retry-oos has no effect with -j1; ignoring it"
          else ()

  fun build_graph initial_graph =
      if jobs = 1 then
        graphbuildj1 {
          build_command = (fn g => fn ii => fn cmds => fn f =>
              build_command initial_graph g ii cmds f |> interpret_bres),
          mosml_build_command = mosml_build_command,
          recheck_mtime = recheck_mtime,
          outs = outs,
          keep_going = keep_going,
          quiet = quiet_flag,
          hmenv = hmenv,
          strict_outputs = strict_outputs,
          system = system } initial_graph
      else
        multibuild.graphbuild {
          build_command = build_command initial_graph,
          relocbuild = relocbuild,
          thmsrc = thmsrc,
          mosml_build_command = mosml_build_command,
          recheck_mtime = recheck_mtime,
          keep_going = keep_going,
          diag = (fn s => diag "multibuild" (fn _ => s)),
          time_limit = time_limit,
          maxheap = maxheap,
          retry_oos = retry_oos,
          strict_outputs = strict_outputs,
          quiet = quiet_flag, hmenv = hmenv,
          jobs = jobs,
          outs = outs } initial_graph |> interpret_graph
in
  {extra_impl_deps = [],
   build_graph = build_graph}
end

end (* struct *)
