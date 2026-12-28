Theory dtLoaded[loaded_rules]
Ancestors
  dtBase
Libs
  dtLeakLib dtCheck

(* the script gets the tables as dtLeakLib left them, without arithmetic *)
val _ = dtCheck.eval_stuck “dt_f 3”
val _ = dtCheck.eval_gives “dtSide$dt_g 3” “3n * 2”
