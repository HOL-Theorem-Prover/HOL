signature InterruptibleProcess =
sig
  (* Runs a command with /bin/sh, as OS.Process.system does.  On interrupt,
     kills the command's process group (where setsid or perl exists; else
     only its shell), then waits for the shell to be reaped before
     re-raising Interrupt.  The command inherits HOL's signal dispositions:
     Poly/ML ignores SIGPIPE. *)
  val system : string -> OS.Process.status
end
