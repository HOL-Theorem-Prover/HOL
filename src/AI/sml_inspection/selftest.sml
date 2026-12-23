open HolKernel boolLib
local open smlExecute smlInfix smlLexer smlOpen smlParser smlPrettify
  smlRedirect smlTimeout smlParallel in end

(*
local open smlParallel in
  val l1 = List.tabulate (10,I);
  val _ = parmap_queue_extern 2 examplespec () l1;
end
*)

local open aiLib smlTimeout in
  fun f () = 5;
  val (_,t1) = add_time (timeout 1.0 f) ();
  fun loop () = loop ();
  fun g () = (timeout 0.01 loop ()) handle FunctionTimeout => ();
  val (_,t2) = add_time g ();

  val cleanup_done = ref false;
  fun cleanup_worker () =
    (loop () handle Interrupt =>
      (OS.Process.sleep (Time.fromReal 0.05);
       cleanup_done := true;
       raise Interrupt));
  val _ = (timeout 0.01 cleanup_worker () handle FunctionTimeout => ());
  val _ = if !cleanup_done then ()
          else raise Fail "timeout interrupted worker cleanup";
end

(* is_tactic checks a text's type without running it: a tactic text that
   raises when run is still accepted *)
local open smlExecute in
  val _ = if is_tactic "Tactical.ALL_TAC" then ()
          else raise Fail "is_tactic: tactic rejected";
  val _ = if is_tactic "(raise Fail \"ran\"; Tactical.ALL_TAC)" then ()
          else raise Fail "is_tactic: tactic text ran";
  val _ = if is_tactic "boolTheory.TRUTH"
          then raise Fail "is_tactic: theorem accepted" else ();
end

(* Unless HOL4_SCRATCH names it, aiLib.scratch_dir is private to each
   process and removed when the process exits.  Probed in child HOL
   processes, so that the environment is under the test's control. *)
local open aiLib in
  val tmp = OS.FileSys.tmpName ()
  val _ = (remove_file tmp; mkDir_err tmp)
  val xdg = tmp ^ "/xdg"
  val scratch_root = xdg ^ "/hol4/scratch"
  fun fail s = raise Fail ("scratch_dir: " ^ s)

  (* A child records its scratch_dir, after doing [body] in it *)
  fun child_cmd env name body =
    let
      val script = tmp ^ "/" ^ name ^ ".sml"
      val _ = writel script
        [body,
         "val _ = aiLib.writel " ^ mlquote (tmp ^ "/" ^ name ^ ".out") ^
         " [!aiLib.scratch_dir];"]
    in
      "env -u HOL4_SCRATCH -u HOL4_TACTICTOE_CACHE XDG_CACHE_HOME=" ^
      shell_quote xdg ^ " " ^ env ^ " " ^
      shell_quote (HOLDIR ^ "/bin/hol") ^ " run aiLib " ^
      shell_quote script ^ " > " ^ shell_quote (tmp ^ "/" ^ name ^ ".log") ^
      " 2>&1"
    end
  fun result name = hd (readl (tmp ^ "/" ^ name ^ ".out"))
  fun run cmd = if OS.Process.isSuccess (OS.Process.system cmd) then ()
                else fail ("child failed: " ^ cmd)
  (* Two at once, so that they are distinct processes *)
  fun run2 c1 c2 = run (c1 ^ " & p=$!; " ^ c2 ^ " && wait $p")
  val mk = "val _ = aiLib.mkDir_err (aiLib.scratch_dir_of ());"
  fun under root d = String.isPrefix (root ^ "/") d

  val _ = run2 (child_cmd "" "a" mk) (child_cmd "" "b" mk)
  val (a, b) = (result "a", result "b")
  val _ = if a <> b then () else fail ("processes share " ^ a)
  val _ = if under scratch_root a andalso under scratch_root b then ()
          else fail ("not under " ^ scratch_root ^ ": " ^ a ^ ", " ^ b)
  val _ = if exists_file a orelse exists_file b
          then fail "left behind after exit" else ()

  val ttt = tmp ^ "/ttt"
  val _ = run (child_cmd ("HOL4_TACTICTOE_CACHE=" ^ shell_quote ttt) "c" "")
  val _ = if under (ttt ^ "/tmp/scratch") (result "c") then ()
          else fail ("HOL4_TACTICTOE_CACHE ignored: " ^ result "c")

  val given = tmp ^ "/given"
  val _ = run (child_cmd ("HOL4_SCRATCH=" ^ shell_quote given) "d" mk)
  val _ = if result "d" = given then ()
          else fail ("HOL4_SCRATCH ignored: " ^ result "d")
  val _ = if exists_file given then ()
          else fail "HOL4_SCRATCH directory removed"

  val _ = if exists_file scratch_root andalso
             not (null (listDir scratch_root))
          then fail ("files left in " ^ scratch_root) else ()
  val _ = run ("rm -rf " ^ shell_quote tmp)
end

(* smlExecute: a string that does not compile prints nothing, and two
   threads reading values at once each get their own. *)
local open aiLib smlExecute in
  fun fail s = raise Fail ("smlExecute: " ^ s)
  val output = OS.FileSys.tmpName ()
  val compiled = smlRedirect.hide_in_file output quse_string
    "val _ = smlExecute_selftest_unbound"
  val _ = if compiled then fail "an unbound name compiled" else ()
  val _ = if null (readl output) then ()
          else fail "a compiler error was printed"
  val _ = OS.FileSys.remove output
  fun reads s n = n = 0 orelse
    (string_of_sml (mlquote s) = s andalso reads s (n - 1))
  val other = ref NONE
  val thread = Thread.fork (fn () => other := SOME (reads "b" 200), [])
  val own = reads "a" 200
  fun wait () =
    if Thread.isActive thread
    then (OS.Process.sleep (Time.fromMilliseconds 10); wait ())
    else ()
  val _ = wait ()
  val _ = if own andalso !other = SOME true then ()
          else fail "concurrent reads got each other's values"
end

(* An external worker inherits its boss's stderr, and a build reads the
   boss's output through a pipe, so a worker that polls on after its boss
   has died keeps that pipe open and turns a crashed boss into a build
   that hangs rather than one that fails.  Orphan a worker deliberately --
   the shell that starts it exits at once, so the worker is reparented
   before it has even finished loading its heap -- and it should notice
   and stop.  Requiring the "up" file as well as the exit is what stops a
   worker that never started at all from passing this vacuously. *)
local open aiLib in
  val tmp = OS.FileSys.tmpName ()
  val _ = (remove_file tmp; mkDir_err tmp)
  (* the boss normally makes these; there is no boss here *)
  val pdir = tmp ^ "/parallel"
  val _ = (mkDir_err pdir; mkDir_err (pdir ^ "/0"))
  val upfile = pdir ^ "/0/out"
  val pidfile = tmp ^ "/boss.pid"
  val script = tmp ^ "/orphan.sml"
  fun fail s = raise Fail ("orphaned worker: " ^ s)

  (* examplespec, but working under pdir, so that this cannot collide
     with another directory's selftest running at the same time *)
  val spec = String.concat
    ["(let val e = smlParallel.examplespec in {self_dir = #self_dir e, ",
     "self = #self e, parallel_dir = ", mlquote pdir, ", ",
     "reflect_globals = #reflect_globals e, function = #function e, ",
     "write_param = #write_param e, read_param = #read_param e, ",
     "write_arg = #write_arg e, read_arg = #read_arg e, ",
     "write_result = #write_result e, read_result = #read_result e} end)"]
  val _ = writel script ["val _ = smlParallel.worker_start 0 " ^ spec ^ ";"]

  (* the shell exits immediately, leaving the worker with no parent *)
  val _ = run_cmd (String.concat
    [shell_quote (HOLDIR ^ "/bin/hol"), " run smlParallel ",
     shell_quote script, " > ", shell_quote (tmp ^ "/orphan.log"),
     " 2>&1 & echo $! > ", shell_quote pidfile])

  fun pid_of () = Option.map
    (fn n => Posix.Process.wordToPid (SysWord.fromInt n))
    (Int.fromString (hd (readl pidfile)))
    handle Interrupt => raise Interrupt | _ => NONE
  fun alive pid =
    (Posix.Process.kill (Posix.Process.K_PROC pid,
                         Posix.Signal.fromWord 0w0); true)
    handle Interrupt => raise Interrupt | _ => false

  (* generous: this waits out a heap load, so it is a hang detector
     rather than a deadline the worker could race *)
  val budget = 120
  fun wait pid n =
    if not (alive pid) then ()
    else if n <= 0 then
      ((Posix.Process.kill (Posix.Process.K_PROC pid, Posix.Signal.kill)
        handle _ => ());
       fail ("still running " ^ Int.toString budget ^ "s after being " ^
             "orphaned"))
    else (OS.Process.sleep (Time.fromReal 0.1); wait pid (n-1))

  val _ = case pid_of () of
      NONE => fail "no pid recorded for the worker"
    | SOME pid => wait pid (budget * 10)
  val _ = if exists_file upfile then ()
          else fail "never reported itself up, so it was not tested"
  val _ = run_cmd ("rm -rf " ^ shell_quote tmp)
end
