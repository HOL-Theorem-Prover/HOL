signature Refute_Cert_Model = sig
  type term = Term.term

  datatype result =
      Certified of Thm.thm
    | NoCertificate of string
    | DiscardedByWholeFormulaEval

  datatype failure_kind =
      NoProof
    | MalformedInput
    | TrustRejected
    | FuelExhausted
    | DeadlineExhausted
    | MemoryExhausted
    | InternalFailure

  type failure =
    {kind : failure_kind,
     stage : string,
     depth : int,
     detail : string}

  type provenance = Refute_Skolem.info

  datatype replay_hint_source =
      SkolemValue
    | TypeValue
    | DirectHint

  type replay_hint =
    {term : term,
     source : replay_hint_source,
     provenance : provenance option}

  type policy =
    {total_fuel : int,
     max_generated_candidates : int,
     max_attempted_candidates : int,
     max_completion_candidates : int,
     max_completion_vectors : int,
     max_function_states : int,
     max_constructor_depth : int,
     max_constructor_width : int,
     max_constructor_size : int,
     max_split_depth : int,
     max_case_branches : int,
     max_inductions : int,
     max_leaf_rounds : int}

  type diagnostics =
    {generated_candidates : int,
     function_states : int,
     attempted_candidates : int,
     case_branches : int,
     induction_attempts : int,
     schematic_attempts : int,
     completion_attempts : int,
     candidate_trace : (int * term * term) list,
     consumed_fuel : int,
     failure : failure option}

  (* Optional real procedures; [applies] gates both the leaf formula and
     all assumptions of an induction obligation. *)
  val register_real_arithmetic :
    {applies : term -> bool, conv : Abbrev.conv, tactic : Abbrev.tactic} ->
    unit

  val replay_candidate_limit : int
  val default_policy : int -> policy
  type portfolio_request =
    {deadline : Time.time option,
     env : (term * term) list,
     hints : replay_hint list,
     holes : term list,
     original : term,
     policy : policy}
  val certify_portfolio_detailed_rich : portfolio_request ->
    result * diagnostics
  (* Calls its first argument when the schematic attempt finds the closed
     instance true, before any diagnostics, with interrupts deferred from the
     kernel's verdict until it returns; never for a chosen completion. *)
  val certify_portfolio_with_rejection : (unit -> unit) -> portfolio_request ->
    result * diagnostics

  (* A universe over 6 is cut to the elements free in the values, at least
     one; [restriction] names the universes the cut made smaller.  A cut
     universe over 10, the largest replay type, is [Oversized].
     [restricted_result] keeps a replay at a cut uncertified where it fails
     or the evaluation contradicts the cut model. *)
  datatype replay_universes =
      Within of {universes : (Type.hol_type * term list) list,
                 restriction : string option}
    | Oversized of string
  val replay_universes :
    term list -> (Type.hol_type * term list) list -> replay_universes
  val restricted_result : string option -> result -> result
end
