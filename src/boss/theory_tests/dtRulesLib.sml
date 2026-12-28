structure dtRulesLib =
struct
open HolKernel boolLib
fun refused f = (f (); false) handle HOL_ERR _ => true

(* As it loads, a library can't change the compset with a function *)
val upd_refused = refused (fn () => computeLib.upd_compset I)

(* nor add a rule that no compset takes: this one's head is a variable *)
val bad_rule = ASSUME (mk_eq (mk_comb (mk_var ("f", bool --> bool), T), F))
val bad_refused = refused (fn () => computeLib.add_funs [bad_rule])
end
