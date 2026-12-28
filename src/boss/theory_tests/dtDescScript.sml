Theory dtDesc
Ancestors
  dtDeclared dtSide
Libs
  dtCheck

(* dtDeclared's ancestors reach its descendants; the library it lists doesn't *)
val _ = dtCheck.simp_gives “dt_f 0” “1n”
val _ = dtCheck.simp_stuck “dt_f y”

(* dtSide's ML dependency does *)
val _ = dtCheck.simp_gives “dt_h y” “y + 3”

(* IN's conversion, added with add_eval_convs, evaluates with the script's own
   definitions, made before the compset is built or after *)
Definition own1_def:
  own1 (n:num) = n + 5
End
val _ = dtCheck.eval_gives “4n IN (\n. own1 n = 9)” T
Definition own2_def:
  own2 (n:num) = own1 n + 1
End
val _ = dtCheck.eval_gives “4n IN (\n. own2 n = 10)” T
