structure combinLib :> combinLib =
struct

open HolKernel combinTheory computeLib

val thms = [K_THM,S_DEF,I_THM,C_DEF,W_DEF,o_THM,K_o_THM,
            APP_DEF,APPLY_UPDATE_THM]

fun add_combin_compset compset =
  set_skip (add_thms thms compset) combinSyntax.K_tm (SOME 1)

val () = (add_funs thms; temp_set_EVAL_skip combinSyntax.K_tm (SOME 1))

end
