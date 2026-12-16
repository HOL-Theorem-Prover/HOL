structure InterruptibleProcess :> InterruptibleProcess =
struct
fun quote s =
  "'" ^ String.translate (fn #"'" => "'\\''" | c => str c) s ^ "'"
(* The shell prints its pid, then execs the command.  setsid, or perl's
   setpgrp where setsid is missing (stock macOS), makes the command lead a
   process group, so that stopping the group stops everything it started;
   with neither, only the shell running the command is stopped, and what
   that shell started may keep running. *)
fun script command =
  let val run = "/bin/sh -c " ^ quote command
  in
    String.concat ["echo $$; ",
                   "command -v setsid >/dev/null && exec setsid ", run, "; ",
                   "command -v perl >/dev/null && ",
                   "exec perl -e 'setpgrp or die $!; exec @ARGV' ", run, "; ",
                   "exec ", run]
  end
fun kill pid =
  let val pid = Posix.Process.wordToPid (SysWord.fromInt pid)
  in
    List.app (fn p => Posix.Process.kill (p, Posix.Signal.kill)
                      handle OS.SysErr _ => ())
             [Posix.Process.K_PROC pid, Posix.Process.K_GROUP pid]
  end
fun copy ins =
  case TextIO.input ins of "" => () | s => (TextIO.print s; copy ins)
(* Startup defers interrupts but keeps the broadcast flag, so that a Ctrl-C
   arriving then is delivered once the wait starts rather than dropped. *)
fun run atts command =
  Thread_Attributes.with_attributes (Thread_Attributes.defer_interrupts atts)
    (fn _ =>
      let
        val proc = Unix.execute ("/bin/sh", ["-c", script command])
        val ins = Unix.textInstreamOf proc
        val () = TextIO.closeOut (Unix.textOutstreamOf proc)
        val pid = Option.mapPartial Int.fromString (TextIO.inputLine ins)
      in
        Thread_Attributes.with_attributes atts
          (fn _ => (copy ins; Unix.reap proc))
        handle e => (Option.app kill pid; ignore (Unix.reap proc);
                     Exn.reraise e)
      end)
fun one_shot atts =
  List.exists (fn a => a = Thread.InterruptState Thread.InterruptAsynchOnce)
              (Thread_Attributes.convert_attributes atts)
fun system command =
  let
    val atts = Thread_Attributes.get_attributes ()
    val status = Exn.capture (run atts) command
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
