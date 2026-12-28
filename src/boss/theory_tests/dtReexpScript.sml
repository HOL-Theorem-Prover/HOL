Theory dtReexp
Ancestors
  dtBase
Libs
  dtReexpLib dtCheck

(* does nothing outside a library's load *)
val () = DeclaredTables.reexport ["dtLeakLib"]

(* only an Ancestors line makes a theory visible *)
val _ = dtCheck.holds "a theory was re-exported"
                      (not (can DeclaredTables.reexport ["dtSideTheory"]))

(* dtReexpLib re-exports dtLeakLib and dtExtraLib *)
val _ = dtCheck.simp_gives “dtBase$dt_f y” “y + 1”
val _ = dtCheck.eval_gives “dtSide$dt_g 3” “6n”
val _ = dtCheck.simp_gives “dtExtra$dt_h y” “y + 3”
