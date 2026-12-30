signature ReadHMF =
sig

  type env = Holmake_types.env
  type ruledb = Holmake_types.ruledb
  type patrules = Holmake_types.patrules
  val read : string -> env -> env * ruledb * patrules * string option

  val diagread: internal_functions.diags ->
                string -> env -> env * ruledb * patrules * string option

  val find_includes : string -> string list
  val extend_path_with_includes :
      {verbosity : int, lpref : string list ref} -> unit
  val extend_path_with_includes_quietly : string list ref -> unit

end;

(*

   [find_includes dirname] reads the Holmakefile (if any) in directory
   dirname, and returns the list of directories (in canonical form)
   that are pointed to by INCLUDES variable declarations. If there is
   no Holmakefile, the empty list is returned. The directory name in
   dirname must be a absolute filename.

   [extend_path_with_includes {verbosity, lpref}] follows Holmakefile
   PRE_INCLUDES and INCLUDES from the current directory and adds them
   to lpref. Verbosity controls traversal diagnostics.

   [extend_path_with_includes_quietly lpref] also suppresses diagnostics
   from reading Holmakefiles.

*)
