structure dtLib =
struct

val () = BasicProvers.augment_srw_ss
           [simpLib.named_rewrites "ADD1" [arithmeticTheory.ADD1]]
val () = computeLib.upd_compset (computeLib.add_thms [relationTheory.inv_DEF])

end
