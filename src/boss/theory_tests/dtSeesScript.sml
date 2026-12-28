Theory dtSees
Ancestors
  dtBase
Libs
  dtLeakLib dtCheck

(* the library is declared: its updates are visible *)
val _ = dtCheck.simp_gives “dtBase$dt_f y” “y + 1”
val _ = dtCheck.eval_gives “dtSide$dt_g 3” “6n”
(* its theories are not declared: their rules are not *)
val _ = dtCheck.simp_stuck “dtSide$dt_g 0”
val _ = dtCheck.simp_stuck “dtExtra$dt_h y”
(* the declared ancestor's rules are there, datatypes' included *)
val _ = dtCheck.simp_gives “dtBase$dt_f 0” “1n”
val _ = dtCheck.eval_gives “dtBase$dt_f 3” “4n”
val _ = dtCheck.eval_gives “Red = Blue” “F”
