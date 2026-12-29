signature HM_LoadOrder =
sig
  (* Source, explicit include directories and module paths are absolute;
     module paths have no suffix. NONE uses the source directory's own
     include inputs. Only the dependencies are reordered. *)
  type order = {source : string, includes : string list option,
                objects : string list, deps : string list,
                unambiguous : string list -> bool} -> string list
  val sorter : {projects : HMProject.config list,
                owning_root : string -> string option,
                source_includes : string -> string list option,
                holdir : string} -> order

  val read_record : string -> string list

  (* Check for multiple providers of one loaded basename. Interpret path
     variables in the caller's loader path database. *)
  val unambiguous : {source : string, modules : string list,
                     preloaded : string Binaryset.set} -> bool
end
