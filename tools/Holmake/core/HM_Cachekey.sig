signature HM_Cachekey =
sig

  datatype rebuild_strategy = datatype HM_Cachekey_dtype.rebuild_strategy

  (* Result of computing a cachekey for a theory-target node.
       Key k      : the cachekey is k.
       Missing ds : at least one dependency file does not exist or is
                    unreadable; ds lists them (each as {name, path}).
       Unavailable msg : the build has inputs outside the key model.
     Callers should only reuse results when they have a Key. *)
  datatype compute_result =
           Key of string
         | Missing of {name : string, path : string} list
         | Unavailable of string

  (* Both functions memoise per-dependency file hashes on the returned graph. *)
  val compute_for_deps :
      string option -> 'a HM_DepGraph.t -> Holmake_tools.dep list ->
      compute_result * 'a HM_DepGraph.t

  (* Poly/ML load records carry ordered module and source references. *)
  val compute_for_loads :
      string option -> 'a HM_DepGraph.t -> Holmake_tools.dep list ->
      Holmake_tools.dep option ->
      {script : string, interface : string option, modules : string list,
       load_path : unit -> string list, preloaded : string list,
       heap_key : string, may_replay : bool} ->
      compute_result * 'a HM_DepGraph.t

  (* Filesystem helpers for cachekey stamp files.  Each theory-target
     .dat file has a sibling .cachekey file recording the cachekey of
     the inputs that produced it, written after a successful build.
     All paths here are real FS paths, not HOL paths. *)
  val stamp_path_for_datfile : string -> string
  val read_stamp  : string -> string option
  val write_stamp : string -> string -> unit
  val remove_stamp : string -> unit

end
