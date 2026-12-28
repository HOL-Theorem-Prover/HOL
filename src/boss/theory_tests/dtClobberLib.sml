structure dtClobberLib =
struct
(* Once dtBase has loaded, puts the simpset and compset back to a state
   from before it, as a library that snapshots the tables, loads its own
   dependencies (dtBase among them) and restores them does: a client
   then loses dtBase's rules unless its tables follow its declarations *)
local open dtBaseTheory in end
val () = BasicProvers.temp_setsimpset (BasicProvers.merge_simpsets ["bool"])
val () = computeLib.put_compset (computeLib.copy computeLib.bool_compset)
end
