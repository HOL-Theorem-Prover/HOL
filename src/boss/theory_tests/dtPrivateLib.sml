structure dtPrivateLib =
struct

local open delsimps1Theory in end
val () = BasicProvers.augment_srw_ss
           [simpLib.named_rewrites "bar" [localthATheory.bar]]

end
