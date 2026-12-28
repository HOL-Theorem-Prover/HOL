Theory dtSide
Ancestors
  dtExtra
Libs
  dtExtraLib

Definition dt_g_def:
  dt_g (x:num) = x * 2
End

Theorem dt_g_0[simp]:
  dt_g 0 = 0
Proof
  simp[dt_g_def]
QED

val _ = add_ML_dependency "dtExtraLib"
