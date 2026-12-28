signature HM_LoadOrder =
sig
  (* Source, explicit include directories and module paths are absolute;
     module paths have no suffix. NONE uses the source directory's own
     include inputs. Only the dependencies are reordered. *)
  type order = {source : string, includes : string list option,
                objects : string list, deps : string list} -> string list
  val sorter : {projects : HMProject.config list,
                owning_root : string -> string option,
                source_includes : string -> string list option,
                directory_includes : string -> string list,
                project_dirs : string -> string list,
                generated_modules : string -> string list,
                holdir : string} -> order
end
