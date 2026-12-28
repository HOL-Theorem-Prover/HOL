structure dtExtraLib =
struct
(* adds a rewrite for dt_h to the simpset as it loads; a theory loads it
   as an ML dependency *)
val () = BasicProvers.augment_srw_ss
           [simpLib.named_rewrites "dt_h" [dtExtraTheory.dt_h_def]]
end
