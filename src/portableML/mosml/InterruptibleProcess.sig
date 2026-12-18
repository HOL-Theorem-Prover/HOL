signature InterruptibleProcess =
sig
  (* Systeml.system_ps, with no interrupt handling of its own. *)
  val system : string -> OS.Process.status
end
