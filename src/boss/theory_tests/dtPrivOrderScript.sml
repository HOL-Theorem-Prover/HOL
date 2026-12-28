Theory dtPrivOrder
Ancestors
  dtBase
Libs
  dtPrivLib dtAltLib dtLeakLib dtCheck

(* dtLeakLib is listed last, so its rule is tried first, though dtPrivLib loads
   it too *)
val _ = dtCheck.simp_gives “dtBase$dt_f y” “y + 1”
