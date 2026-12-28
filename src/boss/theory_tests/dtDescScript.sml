Theory dtDesc
Ancestors
  dtSees
Libs
  dtCheck

(* dtSees loaded dtLeakLib, which loaded dtSide and, through it,
   dtExtraLib; none of that reaches a descendant that doesn't declare it *)
val _ = dtCheck.simp_stuck “dtBase$dt_f y”
val _ = dtCheck.eval_stuck “dtSide$dt_g 3”
val _ = dtCheck.simp_stuck “dtSide$dt_g 0”
val _ = dtCheck.simp_stuck “dtExtra$dt_h y”
val _ = dtCheck.simp_gives “dtBase$dt_f 0” “1n”
val _ = dtCheck.eval_gives “dtBase$dt_f 3” “4n”
(* dtBase's simp rules can be left out by the theory's name *)
val _ = dtCheck.stuck "simp without dtBase's rules"
          (simpLib.SIMP_CONV (BasicProvers.srw_ss()) [ExclSF "dtBase"])
          “dtBase$dt_f 0”
