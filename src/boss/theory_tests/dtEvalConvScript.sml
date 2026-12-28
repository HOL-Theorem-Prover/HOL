Theory dtEvalConv
Ancestors
  dtBase
Libs
  dtAltLib dtCheck

(* IN's conversion, which bossLib brings, evaluates with rules added after it:
   those of a library and the script's own *)
val _ = dtCheck.eval_gives “4n IN (\n. dtSide$dt_g n = 8)” T

Definition own_def:
  own (n:num) = n + 5
End

val _ = dtCheck.eval_gives “4n IN (\n. own n = 9)” T
