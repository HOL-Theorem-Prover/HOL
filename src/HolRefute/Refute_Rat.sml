(* Optional rational Quickcheck and model-finder support. *)
structure Refute_Rat :> Refute_Rat = struct
  local open Refute refuteRatTheory in end
  structure MFH = Refute_ModelFinder_HOL
  val dest_frac_atom = Refute_ModelFinder_Model.dest_frac_atom

  fun frac_atom_to_rat term =
    case dest_frac_atom term of
        NONE => term
      | SOME (numerator, denominator) =>
          (let
             val rat_cons = Term.prim_mk_const {Thy = "rat", Name = "rat_cons"}
             val denominator =
               if Arbint.compare
                    (intSyntax.int_of_term numerator, Arbint.zero) = EQUAL
               then intSyntax.term_of_int Arbint.one
               else denominator
           in
             Term.list_mk_comb (rat_cons, [numerator, denominator])
           end handle Feedback.HOL_ERR _ => term)

  (* rat_minv, rat_div and rat_cons reach [abs_frac (0, 0)], which HOL
     leaves open; their rows hold where it is [abs_frac (0, 1)], which
     frac's specification admits (README, "Replacement rows"). *)
  fun open_value row =
    MFH.OpenValue {admits = refuteRatTheory.abs_frac_admits_zero, row = row}

  val registration : MFH.frac_info =
    {tyop = {Thy = "rat", Tyop = "rat"},
     ersatz =
       map (fn (original, replacement, _ : MFH.argument) =>
         {original = {Thy = "rat", Name = original},
          replacement = {Thy = "refute", Name = replacement}})
       [("rat_0", "zero_frac", MFH.Equal refuteRatTheory.rat_0_of_frac),
        ("rat_1", "one_frac", MFH.Equal refuteRatTheory.rat_1_of_frac),
        ("rat_ainv", "uminus_frac",
         MFH.Equal refuteRatTheory.rat_ainv_of_frac),
        ("rat_minv", "inverse_frac",
         open_value refuteRatTheory.rat_minv_of_frac),
        ("rat_add", "plus_frac", MFH.Equal refuteRatTheory.rat_add_of_frac),
        ("rat_sub", "subtract_frac",
         MFH.Equal refuteRatTheory.rat_sub_of_frac),
        ("rat_mul", "times_frac", MFH.Equal refuteRatTheory.rat_mul_of_frac),
        ("rat_div", "divide_frac", open_value refuteRatTheory.rat_div_of_frac),
        ("rat_les", "less_frac", MFH.Equal refuteRatTheory.rat_les_of_frac),
        ("rat_leq", "less_eq_frac", MFH.Equal refuteRatTheory.rat_leq_of_frac),
        ("rat_of_num", "of_num_frac",
         MFH.Equal refuteRatTheory.rat_of_num_of_frac),
        ("rat_cons", "frac", open_value refuteRatTheory.rat_cons_of_frac)]}

  fun register () =
    (Refute_ModelFinder_Model.register_frac_type_with_display
       (registration, ratSyntax.rat_ty, frac_atom_to_rat);
     Refute_EvalRat.register ())

  val () = register ()
end
