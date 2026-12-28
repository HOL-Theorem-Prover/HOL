Theory dtBase

Definition dt_f_def:
  dt_f (x:num) = x + 1
End

Theorem dt_f_0[simp]:
  dt_f 0 = 1
Proof
  simp[dt_f_def]
QED

Theorem dt_f_SUC:
  dt_f x = SUC x
Proof
  simp[dt_f_def]
QED

Definition dt_h_def:
  dt_h (x:num) = x + 3
End

Datatype:
  dtcol = Red | Green | Blue
End
