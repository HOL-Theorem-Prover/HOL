structure dtLeakLib =
struct
(* As it loads, adds a simp rule for dtBase's dt_f and a compset rule for
   dtSide's dt_g; loading dtSide also loads dtExtraLib *)
val () = BasicProvers.augment_srw_ss
           [simpLib.named_rewrites "dt_f" [dtBaseTheory.dt_f_def]]
val () = computeLib.add_funs [dtSideTheory.dt_g_def]
end
