(* The link from a theorem to its proof in the OpenTheory kernel: a ref,
   so that Thm.delete_proof can drop the proof once it has been logged. *)
structure ProofLink =
struct
  type 'a t = 'a ref
  val make = ref
  val get = !
  fun set r x = r := x
end
