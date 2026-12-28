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

  type ('thm, 'proof) premise = 'proof
  type ('thm, 'proof, 'a) premise_with = 'proof * 'a
  type ('a, 'b) with_payload = 'a * 'b
  fun premise _ p = p
  fun premise_with _ p data = (p, data ())
  fun with_payload x data = (x, data ())
  val map_premises = List.map
  fun delete_premise _ _ = set () ()
  fun with_statement keep wrap p = if keep () then wrap p else p
end
