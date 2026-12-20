signature ProofTraceReplay = sig
  val print_statistics: bool ref
  val quiet: bool ref
  val debug: bool ref
  exception NeedsAncestor of string
  val replay_with_input: (string * Word8Vector.vector -> unit) -> string -> unit
  val replay: string -> unit  (* takes a path to a .tr.gz or .tr file *)
  val replay_sequence: string list -> unit  (* takes thynames, looks in cwd *)
  val replayed_thms: string -> Thm.thm Symtab.table * Thm.thm list
end
