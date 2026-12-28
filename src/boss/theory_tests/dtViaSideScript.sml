Theory dtViaSide
Ancestors
  dtSide
Libs
  dtCheck

(* a declared ancestor's ML dependencies are visible *)
val _ = dtCheck.simp_gives “dtExtra$dt_h y” “y + 3”
val _ = dtCheck.simp_gives “dtSide$dt_g 0” “0n”
