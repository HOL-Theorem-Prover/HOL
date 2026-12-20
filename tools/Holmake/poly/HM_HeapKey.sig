signature HM_HeapKey =
sig
  type identity
  val identify : string option -> identity option
  val key : identity -> string
  val may_replay : identity -> bool
  val is_standard : string -> bool
  val encode : string list -> string
  val digest_bytes : Word8Vector.vector -> string
  val digest : string list -> string
  val clear_file_hashes : unit -> unit
  val invalidate : string -> unit
  val publish : string -> identity ->
      {key : string, may_replay : bool} -> unit
end
