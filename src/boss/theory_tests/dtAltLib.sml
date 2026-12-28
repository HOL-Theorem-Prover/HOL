structure dtAltLib =
struct

(* rewrites dt_f to something other than dtLeakLib does *)
val () = BasicProvers.augment_srw_ss
           [simpLib.named_rewrites "dt_f_SUC" [dtBaseTheory.dt_f_SUC]]

end
