structure dtRefusedLib =
struct
(* has the compset sealed when dtSeal is loaded, so dtSeal's rule for dt_f is
   refused *)
local open dtBaseTheory dtSealLib dtSealTheory in end
end
