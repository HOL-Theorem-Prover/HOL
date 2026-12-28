Theory dtRefused
Ancestors
  dtSeal
Libs
  dtCheck dtRefusedLib

(* a rule of a declared theory is there even if the session's compset refused
   it as the theory was loaded *)
val _ = dtCheck.eval_gives “dt_f y” “SUC y”
