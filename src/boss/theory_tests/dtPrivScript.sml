Theory dtPriv
Ancestors
  dtBase
Libs
  dtPrivLib dtCheck

(* dtPrivLib loads dtLeakLib without re-exporting it *)
val _ = dtCheck.simp_stuck “dtBase$dt_f y”
val _ = dtCheck.eval_stuck “dtSide$dt_g 3”
val _ = dtCheck.simp_gives “dtBase$dt_f 0” “1n”
val _ = dtCheck.eval_gives “dtBase$dt_f 3” “4n”
