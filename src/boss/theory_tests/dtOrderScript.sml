Theory dtOrder
Ancestors
  dtBase
Libs
  dtLeakLib dtAltLib dtCheck

(* dtAltLib is listed last, so its rule is tried first, though it is loaded
   before dtLeakLib *)
val _ = dtCheck.simp_gives “dtBase$dt_f y” “SUC y”
