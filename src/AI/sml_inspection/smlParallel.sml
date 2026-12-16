(* ========================================================================  *)
(* FILE          : smlParallel.sml                                           *)
(* DESCRIPTION   : Internal (shared memory) and external                     *)
(* (starting new buildheap process) parallel calls                           *)
(* AUTHOR        : (c) Thibault Gauthier, Czech Technical University         *)
(* DATE          : 2019                                                      *)
(* ========================================================================= *)

structure smlParallel :> smlParallel =
struct

open HolKernel Abbrev boolLib aiLib

val ERR = mk_HOL_ERR "smlParallel"

(* -------------------------------------------------------------------------
   Force usage of a thread even when using one core
   ------------------------------------------------------------------------- *)

val use_thread_flag = ref false

(* -------------------------------------------------------------------------
   Capturing and releasing exceptions
   ------------------------------------------------------------------------- *)

datatype 'a result = Res of 'a | Exn of exn;

fun capture f x = Res (f x) handle e => Exn e

fun release (Res y) = y
  | release (Exn x) = raise x

fun is_res (Res y) = true
  | is_res (Exn x) = false

fun is_exn (Res y) = false
  | is_exn (Exn x) = true

val attrib =
    [Thread.InterruptState Thread.InterruptAsynch,
     Thread.EnableBroadcastInterrupt true]

(* -------------------------------------------------------------------------
   Simplest parmap (probably the same behavior as Parmap.parmap)
   Todo: use conditional variables instead of busy waiting.
   ------------------------------------------------------------------------- *)

fun parmap_exact ncores forg lorg =
  if length lorg <> ncores then raise ERR "parmap_exact" "" else
  if ncores = 1 andalso not (!use_thread_flag) then map forg lorg else
  let
    val ain = Vector.fromList (List.map ref lorg)
    val aout = Vector.fromList (List.map (fn _ => ref NONE) lorg)
    fun process pi =
      let
        val inref = Vector.sub (ain,pi)
        val outref = Vector.sub (aout,pi)
      in
        outref := SOME (capture forg (!inref))
      end
    fun fork_on pi = Thread.fork (fn () => process pi, attrib)
    val threadl = map fork_on (List.tabulate (ncores,I))
    fun loop () =
      (if exists Thread.isActive threadl then loop () else ())
  in
    loop ();
    map (release o valOf o !) (vector_to_list aout)
  end

(* -------------------------------------------------------------------------
   Regrouping input in batches before giving it to parmap_exact.
   ------------------------------------------------------------------------- *)

fun parmap_batch ncores f l =
  if ncores = 1 andalso not (!use_thread_flag)
  then map f l
  else List.concat (parmap_exact ncores (map f) (cut_n ncores l))

(* -------------------------------------------------------------------------
   The function parmap_gen start n threads, and generate a parmap function
   relying on this threads and a function to close this threads.
   This makes repeated calls of parmap f on different lists faster.
   Otherwise it behaves like parmap_batch.
   ------------------------------------------------------------------------- *)

fun parmap_gen ncore =
  if ncore = 1 andalso not (!use_thread_flag)
  then (fn f => (fn l => map f l), fn () => ()) else
  let
    val endflag = ref false
    val inv = Vector.tabulate (ncore, fn _ => ref NONE)
    val outv = Vector.tabulate (ncore, fn _ => ref NONE)
    val endv = Vector.tabulate (ncore, fn _ => ref false)
    val waitv = Vector.tabulate (ncore, fn _ => ref false)
    val f_ref = ref NONE
      fun reset_outv () =
       let fun init_one pi =
         let val outref = Vector.sub (outv,pi) in outref := NONE end
       in
         ignore (List.tabulate (ncore, init_one))
       end
    fun process pi =
      if !endflag then
        let val endref = Vector.sub (endv,pi) in endref := true end
      else
      let val inref = Vector.sub (inv,pi) in
        case !inref of
          NONE => process pi
        | SOME x =>
          let val outref = Vector.sub (outv,pi) in
            inref := NONE; outref := SOME (map (valOf (!f_ref)) x);
            process pi
          end
      end
    fun fork_on pi = Thread.fork (fn () => process pi, attrib)
    val threadl = List.tabulate (ncore,fork_on)
    fun wait_resultl () =
      if Vector.all (isSome o !) outv then () else wait_resultl ()
    fun parmap_loc f l =
      let
        val _ = f_ref := SOME f
        val _ = reset_outv ()
        val inv_loc = Vector.fromList (cut_n ncore l)
        fun assign pi =
          let val inref = Vector.sub (inv,pi) in
            inref := SOME (Vector.sub (inv_loc,pi))
          end
        val _ = List.tabulate (ncore, assign)
        val _ = wait_resultl ()
        val ll = vector_to_list (Vector.map (valOf o !) outv)
      in
        reset_outv (); List.concat ll
      end
    fun wait_close () =
      if exists Thread.isActive threadl then wait_close () else ()
    fun close_threadl () = (endflag := true; wait_close ())
  in
    (parmap_loc, close_threadl)
  end

(* -------------------------------------------------------------------------
   Smart allocation of inputs to waiting threads
   ------------------------------------------------------------------------- *)

fun parmap_queue_err ncores forg lorg =
  let
    val end_flag = ref false
    (* input *)
    val sizeorg = length lorg
    val lin = List.tabulate (ncores,(fn x => (x, ref NONE)))
    val din = dnew Int.compare lin
    fun fi xi x = (x,xi)
    val queue = ref (mapi fi lorg)
    (* update process inputs *)
    fun update_from_queue lineref =
      if null (!queue) then ()
      else (lineref := SOME (hd (!queue)); queue := tl (!queue))
    fun is_refnone x = (not o isSome o ! o snd) x
    fun dispatcher () =
      app (update_from_queue o snd) (filter is_refnone lin)
    (* output *)
    val lout = List.tabulate (ncores,(fn x => (x, ref [])))
    val dout = dnew Int.compare lout
    val lcount = List.tabulate (ncores,(fn x => (x, ref 0)))
    val dcount = dnew Int.compare lcount
    (* process *)
    fun process pi =
      if !end_flag then () else
      let val inref = dfind pi din in
        case !inref of
          NONE => process pi
        | SOME (x,xi) =>
          let
            val oldl = dfind pi dout
            val oldn = dfind pi dcount
            val y = capture forg x
          in
            oldl := (y,xi) :: (!oldl);
            incr oldn;
            inref := NONE;
            process pi
          end
      end
    fun fork_on pi = Thread.fork (fn () => process pi, attrib)
    val threadl = map fork_on (List.tabulate (ncores,I))
    fun loop () =
      (
      dispatcher ();
      if null (!queue) andalso sum_int (map (! o snd) lcount) >= sizeorg
      then end_flag := true
      else loop ()
      )
    fun wait_close () =
      if exists Thread.isActive threadl then wait_close () else ()
    fun compare_imin (a,b) = Int.compare (snd a, snd b)
  in
    loop ();
    wait_close ();
    map fst (dict_sort compare_imin (List.concat (map (! o snd) lout)))
  end

fun parmap_queue ncores f l =
  if ncores = 1 andalso not (!use_thread_flag)
  then map f l
  else map release (parmap_queue_err ncores f l)

fun parapp_queue ncores f l = ignore (parmap_queue ncores f l)

(* -------------------------------------------------------------------------
   Specification of the external parmap
   ------------------------------------------------------------------------- *)

type ('a,'b,'c) extspec =
  {
  self_dir : string,
  self: string,
  parallel_dir : string,
  reflect_globals : string,
  function : 'a -> 'b -> 'c,
  write_param : string -> 'a -> unit,
  read_param : string -> 'a,
  write_arg : string -> 'b -> unit,
  read_arg : string -> 'b,
  write_result : string ->'c -> unit,
  read_result : string -> 'c
  }

(* -------------------------------------------------------------------------
   Communication channels between boss and workers
   ------------------------------------------------------------------------- *)

fun mini_sleep () = OS.Process.sleep (Time.fromReal 0.01)

val default_parallel_dir = HOLDIR ^ "/src/AI/sml_inspection/parallel"

fun wid_dir pd wid = pd ^ "/" ^ its wid
fun widin_file pd wid = wid_dir pd wid ^ "/in"
fun widarg_file pd wid = wid_dir pd wid ^ "/arg"
fun widout_file pd wid = wid_dir pd wid ^ "/out"
fun widpid_file pd wid = wid_dir pd wid ^ "/pid"
fun widscript_file pd wid = wid_dir pd wid ^ "/script" ^ its wid ^ ".sml"
fun widholmake_file pd wid = wid_dir pd wid ^ "/Holmakefile"

fun param_file pd = pd ^ "/param"
fun result_file pd wid = wid_dir pd wid ^ "/result"

(* -------------------------------------------------------------------------
   Worker
   ------------------------------------------------------------------------- *)

(* A worker whose boss has died must stop of its own accord.  It inherited
   the boss's stderr, and a build captures that through a pipe, so a
   worker left polling holds that pipe open and the harness waits on an
   end-of-file that cannot arrive -- a boss that crashes hangs the build
   instead of failing it, for as long as the worker lives.  Being
   reparented is the signal, and it needs no co-operation from a boss that
   is no longer there to co-operate.

   Testing for pid 1 as well as for a change covers a boss that died
   while the worker was still loading its heap, in which case the worker
   never saw the real one. *)
fun boss_alive bosspid =
  let val ppid = Posix.Process.pidToWord (Posix.ProcEnv.getppid ()) in
    ppid = bosspid andalso ppid <> SysWord.fromInt 1
  end
  handle Interrupt => raise Interrupt | _ => true

fun worker_listen bosspid pd wid f =
  if exists_file (widin_file pd wid) then
    let val s = hd (readl_rm (widin_file pd wid)) in
      if s = "stop" then () else
        (f (); worker_listen bosspid pd wid f)
    end
  else if not (boss_alive bosspid) then
    print_endline ("worker " ^ its wid ^ ": boss has gone, stopping")
  else (mini_sleep (); worker_listen bosspid pd wid f)

(* -------------------------------------------------------------------------
   Closing workers and gathering results
   ------------------------------------------------------------------------- *)

fun boss_stop_workers pd threadl =
  let
    val ncore = length threadl
    val _ = print_endline ("stop " ^ its ncore ^ " workers")
    fun send_stop wid = writel_atomic (widin_file pd wid) ["stop"]
    fun loop threadl =
      (if exists Thread.isActive threadl
       then (mini_sleep (); loop threadl)
       else ())
  in
    app send_stop (List.tabulate (ncore,I));
    loop threadl;
    print_endline ("  " ^ its ncore ^ " workers stopped")
  end

(* A failed external process leaves its launcher thread inactive.  Abort
   still has to reach the actual HOL processes -- killing a launcher thread
   would merely orphan its child -- so each child records its own pid in a
   file as it starts, and abort reads it from there.  Reading the pid at
   cancellation time rather than registering it from the launcher thread
   leaves that thread free to sit inside OS.Process.system, which is what
   it now does: see the comment on smlExecScripts.run_in_dir for why it
   must no longer fork for itself. *)
type worker_control = {mutex : Mutex.mutex, pidfile : string}

fun new_worker_control pidfile : worker_control =
  {mutex = Mutex.mutex (), pidfile = pidfile}

fun with_deferred_interrupts f =
  let
    val attributes = Thread.getAttributes ()
    val _ = Thread.setAttributes
      [Thread.InterruptState Thread.InterruptDefer]
    fun restore () = Thread.setAttributes attributes
  in
    (let val result = f () in restore (); result end
     handle e => (restore (); raise e))
  end

fun with_control ({mutex,...} : worker_control) f =
  with_deferred_interrupts (fn () =>
    (Mutex.lock mutex;
     (let val r = f () in Mutex.unlock mutex; r end
      handle e => (Mutex.unlock mutex; raise e))))

fun signal_pid pid sigv =
  ((Posix.Process.kill (Posix.Process.K_GROUP pid,sigv) handle _ => ());
   Posix.Process.kill (Posix.Process.K_PROC pid,sigv) handle _ => ())

(* The file is absent until the child writes it, which it does immediately
   before exec'ing, so a cancellation during worker startup finds nothing
   to signal.  That is why the abort sequence below re-signals on every
   pass rather than once: a worker must not escape by being slow. *)
fun cancel_worker (ctl as {pidfile,...} : worker_control) sigv =
  with_control ctl (fn () =>
    case smlExecScripts.pid_in_file pidfile of
      NONE => ()
    | SOME child => signal_pid child sigv)

(* Every wait here is bounded.  This runs with interrupts deferred, so an
   unbounded one cannot be broken into by the caller's deadline, and a
   worker that never dies would hang the abort itself -- silently, since
   the boss has nothing left to report with. *)
fun boss_abort_workers pd threadl controll =
  with_deferred_interrupts (fn () => let
    fun send_stop wid =
      writel_atomic (widin_file pd wid) ["stop"] handle _ => ()
    (* Only signal a worker whose launcher thread is still waiting on it:
       once that thread has returned the child has been reaped, and its
       pid could by then belong to someone else. *)
    val pairl = combine (threadl,controll)
    fun signal_live sigv =
      app (fn (th,ctl) =>
             if Thread.isActive th then cancel_worker ctl sigv else ())
          pairl
    fun wait_for sigv n =
      if not (exists Thread.isActive threadl) then true
      else if n <= 0 then false
      else (signal_live sigv; mini_sleep (); wait_for sigv (n-1))
  in
    app send_stop (List.tabulate (length threadl,I));
    if wait_for Posix.Signal.int 50 then ()
    else if wait_for Posix.Signal.kill 500 then ()
    else Feedback.HOL_WARNING "smlParallel" "boss_abort_workers"
      "external workers did not terminate"
  end)

fun boss_end pd threadl completedl =
  let
    val ncore = length threadl
    val _ = boss_stop_workers pd threadl
    val l = dict_sort compare_imin (map swap completedl)
  in
    map fst l
  end

(* -------------------------------------------------------------------------
   Boss sends workers jobs and collects the results
   ------------------------------------------------------------------------- *)

fun stat_jobs (pendingl,freewidl,runningl,completedl) =
  print_endline
    ("target: " ^ its (length pendingl) ^ " "  ^
       its (length runningl) ^ " " ^ its (length completedl) ^
     " free core: " ^ String.concatWith " " (map its freewidl))

fun send_job pd arglv warg (wid,job) =
  (
  print_endline ("  send job " ^ its job ^ " to worker " ^ its wid);
  warg (widarg_file pd wid) (Vector.sub (arglv,job));
  writel_atomic (widin_file pd wid) [its job]
  )

fun boss_send pd threadl rr arglv warg (pendingl,runningl,completedl) =
  let
    fun is_running x = mem x (map fst runningl)
    val widl = List.tabulate (length threadl,I)
    val freewidl = filter (not o is_running) widl
    val _ = stat_jobs (pendingl,freewidl,runningl,completedl)
    val njob = Int.min (length freewidl, length pendingl)
    val (jobl,pendingl_new) = part_n njob pendingl
    val runningl_new = combine (first_n njob freewidl, jobl)
  in
    app (send_job pd arglv warg) runningl_new;
    boss_collect pd threadl rr arglv warg
      (pendingl_new, runningl_new @ runningl, completedl)
  end

and boss_collect pd threadl rr arglv warg (pendingl,runningl,completedl) =
  if null pendingl andalso null runningl
    then boss_end pd threadl completedl
  else
  let
    fun worker_alive wid = Thread.isActive (List.nth (threadl,wid))
    fun lost_worker (wid,_) =
      not (worker_alive wid) andalso not (exists_file (widout_file pd wid))
    fun f (wid,job) =
      if not (exists_file (widout_file pd wid)) then NONE else
      (
      print_endline ("  completed job " ^ its job ^ " by worker " ^ its wid);
      remove_file (widout_file pd wid);
      SOME (rr wid)
      )
    fun forget_wid ((wid,job),ro) = (job, valOf ro)
    val _ = case List.find lost_worker runningl of
        NONE => ()
      | SOME (wid,job) => raise ERR "boss_collect"
          ("external worker " ^ its wid ^
           " terminated during job " ^ its job)
    val (al,bl) = partition (isSome o snd) (map_assoc f runningl)
    val runningl_new = map fst bl
    val completedl_new = map forget_wid al
    val prc_new = (pendingl,runningl_new,completedl_new @ completedl)
  in
    if null completedl_new orelse null pendingl then
      (mini_sleep (); boss_collect pd threadl rr arglv warg prc_new)
    else boss_send pd threadl rr arglv warg prc_new
  end

(* -------------------------------------------------------------------------
   Starting threads and external calls
   ------------------------------------------------------------------------- *)

fun boss_start_worker pd selfd code_of wid =
  (
  writel (widholmake_file pd wid) ["INCLUDES = " ^ selfd];
  writel (widscript_file pd wid) (code_of wid);
  smlExecScripts.exec_script_with_pidfile (widpid_file pd wid)
    (widscript_file pd wid)
  )

val attrib = [Thread.InterruptState Thread.InterruptAsynch,
  Thread.EnableBroadcastInterrupt true]

(* Starting a worker costs a HOL heap load, so this wait is legitimately
   seconds long and must not have a deadline of its own.  It does report
   itself, though: a worker that never comes up used to leave the boss
   spinning here in complete silence, which says nothing about where the
   run got stuck. *)
fun boss_wait_upl pd threadl =
  let
    val t0 = Time.now ()
    val widl = List.tabulate (length threadl,I)
    fun is_up wid = hd (readl (widout_file pd wid)) = "up"
                    handle Io _ => false
    fun worker_alive wid = Thread.isActive (List.nth (threadl,wid))
    fun elapsed () = Time.toReal (Time.- (Time.now (), t0))
    fun report t =
      print_endline ("  still waiting for " ^
        its (length (filter (not o is_up) widl)) ^ " of " ^
        its (length widl) ^ " workers to start (" ^
        Real.fmt (StringCvt.FIX (SOME 0)) t ^ "s)")
    fun loop lastreport =
      case List.find (not o worker_alive) widl of
        SOME wid => raise ERR "boss_wait_upl"
          ("external worker " ^ its wid ^ " terminated during startup")
      | NONE =>
        if all is_up widl then app (remove_file o (widout_file pd)) widl
        else
          let val t = elapsed ()
              val lastreport =
                if t - lastreport >= 30.0 then (report t; t) else lastreport
          in mini_sleep (); loop lastreport end
  in
    loop 0.0
  end

fun clean_parallel_dirs pd widl =
  let fun f wid =
    (mkDir_err (wid_dir pd wid);
     app remove_file
       [widin_file pd wid, widout_file pd wid, widpid_file pd wid])
  in
    mkDir_err pd; app f widl
  end

fun worker_start wid es =
  let
    val bosspid = Posix.Process.pidToWord (Posix.ProcEnv.getppid ())
    val pd = #parallel_dir es
    val param = #read_param es (param_file pd)
    fun f () =
      let
        val arg = (#read_arg es) (widarg_file pd wid)
        val r = (#function es) param arg
      in
        (#write_result es) (result_file pd wid) r;
        writel_atomic (widout_file pd wid) ["done"]
      end
  in
    writel_atomic (widout_file pd wid) ["up"];
    worker_listen bosspid pd wid f
  end

fun code_of_extspec es wid =
  let val s = #self es in
    [
    "open smlParallel;",
    (* Put the worker in a session of its own, so that aborting it takes
       anything it started with it.  The boss cannot arrange this from
       outside -- doing so means forking, which is not safe from its
       launcher threads -- and from in here it is one syscall. *)
    "val _ = (ignore (Posix.ProcEnv.setsid ()) handle _ => ());",
    "val _ = " ^ #reflect_globals es ^ ";",
    "worker_start " ^ its wid ^ " " ^ s ^ ";"
    ]
  end

val attrib = [Thread.InterruptState Thread.InterruptAsynch,
  Thread.EnableBroadcastInterrupt true]

fun parmap_queue_extern ncore es param argl =
  let
    val widl = List.tabulate (ncore,I)
    val pd = #parallel_dir es
    val selfd = #self_dir es
    val _ = clean_parallel_dirs pd widl
    val _ = #write_param es (param_file pd) param
    val warg = #write_arg es
    fun rr wid = #read_result es (result_file pd wid)
    val arglv = Vector.fromList argl
    val pendingl = List.tabulate (Vector.length arglv,I)
    val _ = print_endline ("start " ^ its ncore ^ " workers")
    val controll = map (new_worker_control o widpid_file pd) widl
    fun fork wid = Thread.fork (fn () =>
      boss_start_worker pd selfd (code_of_extspec es) wid, attrib)
    val threadl = map fork widl
  in
    ((boss_wait_upl pd threadl;
      print_endline ("  " ^ its ncore ^ " workers started");
      boss_send pd threadl rr arglv warg (pendingl,[],[]))
     handle Interrupt =>
       (boss_abort_workers pd threadl controll; raise Interrupt)
          | e => (boss_abort_workers pd threadl controll; raise e))
  end

(* -------------------------------------------------------------------------
   Example
   ------------------------------------------------------------------------- *)

val examplespec : (unit,int,int) extspec =
  {
  self_dir = "$(HOLDIR)/src/AI/sml_inspection",
  self = "smlParallel.examplespec",
  parallel_dir = default_parallel_dir,
  reflect_globals = "()",
  function = let fun f _ (x:int) = 2 * x in f end,
  write_param = let fun f _ () = () in f end,
  read_param = let fun f _ = () in f end,
  write_arg = let fun f file arg = writel file [its arg] in f end,
  read_arg = let fun f file =
     string_to_int (singleton_of_list (readl file)) in f end,
  write_result = let fun f file r = writel file [its r] in f end,
  read_result = let fun f file = string_to_int (hd (readl_rm file)) in f end
  }

end
