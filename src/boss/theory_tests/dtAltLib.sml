structure dtAltLib =
struct
(* rewrites dt_f to something other than dtLeakLib does, and evaluates dt_g *)
val () = BasicProvers.augment_srw_ss
           [simpLib.named_rewrites "dt_f_SUC" [dtBaseTheory.dt_f_SUC]]
val () = computeLib.add_funs [dtSideTheory.dt_g_def]
end
