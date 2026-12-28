Theory dtReexp
Ancestors
  dtBase
Libs
  dtReexpLib dtCheck

val _ = dtCheck.simp_gives “dt_f y” “y + 1”
val _ = dtCheck.simp_stuck “dt_h y”

(* only an Ancestors line makes a theory visible *)
val _ = dtCheck.holds "a theory was re-exported"
                      (not (can DeclaredTables.reexport ["dtSideTheory"]))
