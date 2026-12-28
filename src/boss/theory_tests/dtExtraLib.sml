structure dtExtraLib =
struct

val () = BasicProvers.augment_srw_ss
           [simpLib.named_rewrites "dt_h" [dtBaseTheory.dt_h_def]]

end
