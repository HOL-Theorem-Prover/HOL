structure InterruptibleProcess :> InterruptibleProcess =
struct

fun quote s =
  "'" ^ String.translate (fn #"'" => "'\\''" | c => str c) s ^ "'"

(* setsid makes the command lead a process group, so that stopping the group
   stops a pipeline too; without a setsid program (stock macOS) only the
   command's own process is stopped. *)
fun script pidfile command =
  let val run = "/bin/sh -c " ^ quote command
  in
    String.concat ["echo $$ > ", quote pidfile, " || exit 127; ",
                   "command -v setsid >/dev/null && exec setsid ", run,
                   "; exec ", run]
  end

fun recorded_pid pidfile =
  let
    val ins = TextIO.openIn pidfile
    val text = TextIO.inputAll ins before TextIO.closeIn ins
  in
    if String.isSuffix "\n" text then
      Option.map (Posix.Process.wordToPid o SysWord.fromInt)
                 (Int.fromString text)
    else NONE
  end

(* The shell exists, and records its pid first thing: wait for it rather
   than let a shell that has not written it yet run on. *)
fun stop pidfile =
  case recorded_pid pidfile of
      NONE => (OS.Process.sleep (Time.fromMilliseconds 1); stop pidfile)
    | SOME pid =>
        (Posix.Process.kill (Posix.Process.K_PROC pid, Posix.Signal.kill);
         Posix.Process.kill (Posix.Process.K_GROUP pid, Posix.Signal.kill)
           handle OS.SysErr _ => ();
         ignore (Posix.Process.waitpid (Posix.Process.W_CHILD pid, [])))

fun one_shot atts =
  List.exists (fn a => a = Thread.InterruptState Thread.InterruptAsynchOnce)
              (Thread_Attributes.convert_attributes atts)

fun system command =
  let
    open Thread_Attributes
    val atts = get_attributes ()
    fun run _ =
      let
        val pidfile = OS.FileSys.tmpName ()
        (* A synchronous interrupt reaches OS.Process.system only while it
           waits, after it has started the shell. *)
        val _ = set_attributes (sync_interrupts atts)
        val status = Exn.capture OS.Process.system (script pidfile command)
        val _ = set_attributes (defer_interrupts atts)
      in
        if Exn.is_interrupt_exn status then stop pidfile else ();
        OS.FileSys.remove pidfile;
        status
      end
    val status = with_attributes (defer_interrupts atts) run
  in
    if Exn.is_interrupt_exn status andalso one_shot atts
    then set_attributes (sync_interrupts atts)
    else ();
    Exn.release status
  end

end
