Theory cvrepclashuse
Ancestors
  cv_std cvrepclash1 cvrepclash2
Libs
  cv_transLib

(* Both parents translate dbl differently.  Loading them is fine, but a
   translation that needs dbl fails until one of them is removed. *)

Definition quad_def:
  quad n = dbl (dbl n)
End

val _ = (cv_trans quad_def; raise Fail "used an ambiguous translation")
        handle HOL_ERR e =>
          if String.isSubstring "ambiguous" (Feedback.message_of e) then ()
          else raise HOL_ERR e

(* the other parts of the clashing theorems still work *)
val _ = assert (aconv “3:num” o rhs o concl) (cv_eval “inc1 2”)
val _ = assert (aconv “6:num” o rhs o concl) (cv_eval “tpl 2”)

val _ = cv_rep_delete "cvrepclash2.cv_dbl_tpl"

val _ = cv_trans quad_def

Theorem quad_3 = cv_eval “quad 3”

val _ = assert (aconv “12:num” o rhs o concl) quad_3
