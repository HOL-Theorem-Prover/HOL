signature InterruptibleProcess =
sig
  (* Run a shell command. On Unix with Poly/ML, an interrupt stops its
     process group and reaps HOL's child before it propagates. *)
  val system : string -> OS.Process.status
end
