Theory dtDel
Ancestors
  dtSide
Libs
  dtLeakLib

val () = computeLib.del_persistent_consts [“dt_g”]
val _ = add_ML_dependency "dtLeakLib"
