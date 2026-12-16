(* The link from a theorem to its proof in the tracing kernel: the proof
   itself. Without a mutable cell, theorems and proofs are immutable data,
   so the minor GC need not rescan them and the sharing passes can merge
   identical proof steps. *)
structure ProofLink =
struct
  type 'a t = 'a
  fun make x = x
  fun get x = x
  fun set _ _ = raise Fail "Thm.delete_proof: proofs are immutable in the \
                           \tracing kernel"
end
