signature HM_LoadOrder =
sig
  (* Choose once for the build, before writing any load lists.  The inputs
     to the returned sorter are absolute module paths without suffixes. *)
  val sorter : {projects : HMProject.config list,
                owning_root : string -> string option,
                holdir : string,
                load_dirs : string list} -> string list -> string list
end
