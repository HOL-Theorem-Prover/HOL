signature smlExecScripts =
sig

  (* scratch output lands under aiLib.scratch_dir *)
  val use_state0 : bool ref
  val script_includes : string list ref
  val find_heapname : string -> string
  val find_genscriptdep : string -> string list

  val buildheap_options : string ref (* see buildheap --help *)
  (* the first argument names a file the child writes its own pid to,
     before it execs, so that a caller can terminate it; pid_in_file
     reads one back, and is NONE while the child is still starting *)
  val exec_script_with_pidfile : string -> string -> unit
  val pid_in_file : string -> Posix.Process.pid option
  val exec_script_in_dir : string -> string -> unit
  val exec_script : string -> unit

  (* for tactictoe *)
  val exec_tttrecord_in_dir : string -> string -> unit
  val exec_tttrecord : string -> unit
  val exec_ttteval : string -> string -> unit

end
