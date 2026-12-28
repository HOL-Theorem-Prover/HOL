(* The link from a theorem to its proof in the OpenTheory kernel: a ref,
   so that Thm.delete_proof can drop the proof once it has been logged. *)
structure ProofLink =
struct
  type 'a t = 'a ref
  val make = ref
  val get = !
  fun set r x = r := x

  type ('thm, 'proof) premise = 'thm
  type ('thm, 'proof, 'a) premise_with = 'thm
  type ('a, 'b) with_payload = 'a
  fun premise th _ = th
  fun premise_with th _ _ = th
  fun with_payload x _ = x
  fun map_premises _ xs = xs
  fun delete_premise f th = f th
  fun with_statement _ _ p = p
end
