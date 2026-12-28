Theory dtDeclared
Ancestors
  dtBase
Libs
  dtLeakLib dtCheck

(* the declared theory's rules, though dtLeakLib emptied the session's tables *)
val _ = dtCheck.simp_gives “dt_f 0” “1n”
val _ = dtCheck.eval_gives “dt_f 3” “4n”
val _ = dtCheck.eval_gives “Red = Blue” “F”

(* what the declared library added and removed *)
val _ = dtCheck.simp_gives “dt_f y” “y + 1”
val _ = dtCheck.eval_gives “dtSide$dt_g 3” “6n”
val _ = dtCheck.eval_stuck “dt_h 3”

(* dtLeakLib loads dtSide, which loads dtExtraLib: neither is declared *)
val _ = dtCheck.simp_stuck “dtSide$dt_g 0”
val _ = dtCheck.simp_stuck “dt_h y”

val _ = dtCheck.holds "a library called upd_compset" dtLeakLib.upd_refused
