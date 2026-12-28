Theory dtLate
Ancestors
  dtBase
Libs
  dtCheck

(* two contexts whose compsets wait for their first read, with the later
   one's rule for dt_f tried first in both; reading the older one doesn't
   change what the newer one gives *)
Theorem older_rule = dtBaseTheory.dt_f_def
Theorem newer_rule = dtBaseTheory.dt_f_SUC
val start = Context.snapshot ()
val () = computeLib.add_persistent_funs ["older_rule"]
val older = Context.snapshot ()
val () = Context.restore start
val () = computeLib.add_persistent_funs ["newer_rule"]
val newer = Context.snapshot ()
val _ = dtCheck.eval_gives “dt_f y” “SUC y”
val () = Context.restore older
val _ = computeLib.EVAL_CONV “dt_f y”
val () = Context.restore newer
val _ = dtCheck.eval_gives “dt_f y” “SUC y”
