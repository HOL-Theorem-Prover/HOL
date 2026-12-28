signature ProofTraceWalk = sig

  type 'a ptr = 'a ProofTraceParser.ptr

  val walk :
    { heap : ProofTraceParser.heap,
      thyname : string,
      const_name : ProofTraceParser.ident ptr -> string * string,
      type_name : ProofTraceParser.ident ptr -> string * string,
      roles : (string * Term.term) list ptr,
      require_full : bool,
      named_thms : (string * Thm.thm * 'thminfo) list ptr,
      anon_thms : Thm.thm list ptr,
      incr : unit ptr -> unit,
      on_def_thm : ProofTraceParser.proof ptr -> unit,
      on_fv : string -> unit } ->
    { tm_defs : ProofTraceParser.proof ptr list Symtab.table,
      ty_defs : ProofTraceParser.proof ptr list Symtab.table,
      is_closed : Term.term ptr -> bool,
      get_const_id : Term.term ptr -> string * string,
      get_type_id : Type.hol_type ptr -> string * string }

end
