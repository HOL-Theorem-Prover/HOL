Theory dtSaved
Ancestors
  dtBase
Libs
  dtCheck

(* a function that changes the compset can evaluate in a saved context whose
   own compset isn't built yet; IN's conversion evaluates in that one too *)
val saved = Context.snapshot ()
val () = computeLib.put_compset (computeLib.copy computeLib.bool_compset)
fun evaluate cs =
    (TAC_PROOF (([], “dt_f 1 IN {3; 2}”),
                fn g => fn _ => computeLib.EVAL_TAC g saved); cs)
val () = dtCheck.check (fn () => computeLib.upd_compset evaluate)
