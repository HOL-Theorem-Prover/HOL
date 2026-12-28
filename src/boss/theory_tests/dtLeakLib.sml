structure dtLeakLib =
struct

(* Puts the session's tables back to a state from before dtBase, as a library
   that saves and restores them around its own loads does; a script that
   declares dtBase has its rules all the same *)
local open dtBaseTheory dtSideTheory in end
val () = BasicProvers.temp_setsimpset (BasicProvers.merge_simpsets ["bool"])
val () = computeLib.put_compset (computeLib.copy computeLib.bool_compset)

val () = BasicProvers.augment_srw_ss
           [simpLib.named_rewrites "dt_f" [dtBaseTheory.dt_f_def]]
val () = computeLib.add_funs [dtSideTheory.dt_g_def]
val () = computeLib.del_consts
           [Term.prim_mk_const {Thy = "dtBase", Name = "dt_h"}]

(* a library can't change the compset with a function as it loads *)
val upd_refused = (computeLib.upd_compset (fn cs => cs); false)
                  handle Feedback.HOL_ERR _ => true

end
