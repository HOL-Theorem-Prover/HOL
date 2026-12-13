structure InterruptibleProcess :> InterruptibleProcess =
struct
fun quote s =
  "'" ^ String.translate (fn #"'" => "'\\''" | c => str c) s ^ "'"
(* setsid, or perl's setpgrp where setsid is missing (stock macOS), makes the
   command lead a process group, so that stopping the group stops everything
   it started; with neither, only the shell running the command is stopped,
   and what that shell started may keep running. *)
fun script pidfile command =
  let val run = "/bin/sh -c " ^ quote command
  in
    String.concat ["echo $$ > ", quote pidfile, " || exit 127; ",
                   "command -v setsid >/dev/null && exec setsid ", run, "; ",
                   "command -v perl >/dev/null && ",
                   "exec perl -e 'setpgrp or die $!; exec @ARGV' ", run, "; ",
                   "exec ", run]
  end
fun recorded_pid pidfile =
  let
    val ins = TextIO.openIn pidfile
    val text = Exn.release (Exn.capture TextIO.inputAll ins
                            before TextIO.closeIn ins)
  in
    if String.isSuffix "\n" text then
      Option.map (Posix.Process.wordToPid o SysWord.fromInt)
                 (Int.fromString text)
    else NONE
  end
  handle IO.Io _ => NONE
fun kill pid =
  List.app (fn p => Posix.Process.kill (p, Posix.Signal.kill)
                    handle OS.SysErr _ => ())
           [Posix.Process.K_PROC pid, Posix.Process.K_GROUP pid]
fun read_result NONE = NONE
  | read_result (r as SOME status) = SOME (status, r)
fun await result =
  Synchronized.guarded_access result read_result
fun finished result =
  isSome (Synchronized.timed_access result
            (fn _ => SOME (Time.+ (Time.now (), Time.fromMilliseconds 1)))
            read_result)
(* The helper thread runs OS.Process.system with interrupts deferred, so the
   runtime always reaps the shell and the result always arrives.  An
   interrupt before the shell records its pid waits for the pid or for the
   result, so it cannot let the command go. *)
fun start command () =
  let
    val pidfile = OS.FileSys.tmpName ()
    val result = Synchronized.var "InterruptibleProcess" NONE
    fun run () =
      let val status = Exn.capture OS.Process.system (script pidfile command)
      in Synchronized.change result (fn _ => SOME status) end
  in
    ignore (Thread.fork (run, Thread_Attributes.convert_attributes
                                Thread_Attributes.no_interrupts))
    handle e => (OS.FileSys.remove pidfile; Exn.reraise e);
    (pidfile, result)
  end
fun stop (pidfile, result) =
  let
    fun signal () =
      if finished result then ()
      else case recorded_pid pidfile of
               NONE => signal ()
             | SOME pid => (kill pid; ignore (await result))
  in
    signal (); OS.FileSys.remove pidfile
  end
fun one_shot atts =
  List.exists (fn a => a = Thread.InterruptState Thread.InterruptAsynchOnce)
              (Thread_Attributes.convert_attributes atts)
fun system command =
  let
    val atts = Thread_Attributes.get_attributes ()
    val status = Exn.capture (MLSYSPortable.bracket (start command) stop)
                   (Exn.release o await o #2)
  in
    (* The wait restores the caller's attributes, so spend a one-shot
       interrupt here as OS.Process.system would. *)
    if Exn.is_interrupt_exn status andalso one_shot atts
    then Thread_Attributes.set_attributes
           (Thread_Attributes.sync_interrupts atts)
    else ();
    Exn.release status
  end
end
