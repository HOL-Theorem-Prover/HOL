signature InterruptibleProcess =
sig
  (* Runs a command with /bin/sh, as OS.Process.system does.  When the caller
     is interrupted, the command and, where a setsid program exists, its
     process group are killed and reaped before Interrupt is re-raised.  The
     command inherits HOL's signal dispositions: Poly/ML ignores SIGPIPE. *)
  val system : string -> OS.Process.status
end
