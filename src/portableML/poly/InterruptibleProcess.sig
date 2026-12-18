signature InterruptibleProcess =
sig
  (* Runs a command with /bin/sh through Unix.execute, so no ML runs in the
     child.  The command reads an empty stdin, and its stdout is copied to
     HOL's; the call returns once the command has exited and closed its
     stdout.  On interrupt, kills the command's process group (where setsid
     or perl exists; else only its shell) and reaps the shell before
     re-raising Interrupt.  The command inherits HOL's signal dispositions:
     Poly/ML ignores SIGPIPE. *)
  val system : string -> OS.Process.status
end
