Theory dtClobber
Ancestors
  dtBase
Libs
  dtClobberLib dtCheck

(* the library put the tables back to before dtBase loaded; the
   script's tables follow its declarations regardless *)
val _ = dtCheck.simp_gives “dtBase$dt_f 0” “1n”
val _ = dtCheck.eval_gives “dtBase$dt_f 3” “4n”
val _ = dtCheck.eval_gives “Red = Blue” “F”
