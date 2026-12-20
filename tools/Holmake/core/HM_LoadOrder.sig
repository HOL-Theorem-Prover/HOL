signature HM_LoadOrder =
sig
  (* Source, include directories and module paths are absolute; module
     paths have no suffix. The explicit objects are checked, but only the
     dependencies are reordered. *)
  type order = {source : string, includes : string list,
                objects : string list, deps : string list} -> string list
  val sorter : {projects : HMProject.config list,
                owning_root : string -> string option,
                holdir : string} -> order
end
