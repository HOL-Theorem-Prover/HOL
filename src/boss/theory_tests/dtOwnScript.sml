Theory dtOwn
Ancestors
  dtBase
Libs
  dtRulesLib dtCheck

val _ = dtCheck.holds "a library called upd_compset" dtRulesLib.upd_refused
val _ = dtCheck.holds "a library's bad rule was accepted" dtRulesLib.bad_refused

(* a theorem that the compset can't take is refused when it is exported *)
val _ = dtCheck.holds "a bad [compute] theorem was accepted"
          (dtRulesLib.refused (fn () =>
             ignore (save_thm ("dt_bad[compute]", dtRulesLib.bad_rule))))

(* the script's own rules join those its header declares, before the compset
   is built and after; it may also change the compset with a function *)
Definition dt_k_def:
  dt_k x = dt_f x * 2
End
val _ = dtCheck.eval_gives “dt_k 3” “8n”
Definition dt_l_def:
  dt_l x = dt_k x + 1
End
val _ = dtCheck.eval_gives “dt_l 3” “9n”
val () = computeLib.upd_compset (fn cs => computeLib.scrub_const cs “dt_f”)
val _ = dtCheck.eval_stuck “dt_f 3”
