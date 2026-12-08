signature Refute_ModelFinder_Model = sig
  type term = Term.term
  type hol_type = Type.hol_type
  type nut = Refute_ModelFinder_Nut.nut
  type scope = Refute_ModelFinder_Scope.scope
  type raw_bound = Refute_Forl.raw_bound

  type replay_hint =
    {value : term,
     provenance : Refute_Cert_Model.provenance option}

  datatype replay_hole_display =
      DisplayUnknown
    | DisplayIrrelevant
    | DisplayUnrepresented
    | DisplayFunctionFallback
    | DisplayAtom of term

  datatype replay_hole_origin =
      AnyRepresentation
    | OptionalAbsent
    | IncompleteFunctionFallback
    | UnknownFunctionPoint
    | PartialSetMembership
    | UnrepresentedSetElement
    | FunctionDefault
    | AbstractAtom

  type replay_hole =
    {id : int,
     variable : term,
     display : replay_hole_display,
     origin : replay_hole_origin}

  (* [completed]: the certification view chose a value for an unspecified
     part of a binding itself (a finite map's base), so a model whose
     replay evaluates true is kept uncertified, not dropped. *)
  type replay_sidecar = {holes : replay_hole list, completed : bool}

  type reconstruction =
    {bindings : (term * term) list,
     evals : (term * term) list,
     skolems : (string * term) list,
     consts : (term * string * term) list,
     types : (hol_type * term list * bool) list,
     codatatypes_ok : bool}

  datatype verdict = Keep of Refute_Core.counterexample | Drop

  type term_postprocessor = term -> term
  type term_postprocessor_snapshot
  val register_term_postprocessor :
    hol_type -> term_postprocessor -> unit
  val lookup_term_postprocessor :
    hol_type -> term_postprocessor option
  val snapshot_term_postprocessors : unit -> term_postprocessor_snapshot
  val postprocess_term : term_postprocessor_snapshot -> term -> term
  (* Optional fraction support: display and untrusted replay hints. *)
  val dest_frac_atom : term -> (term * term) option
  val register_frac_type_with_display :
    Refute_ModelFinder_HOL.frac_info * hol_type * term_postprocessor -> unit
  val register_frac_replay : ((term * term) -> term option) -> unit
  (* Installed by default (see Refute.sml), valid at every fmap instance. *)
  val register_fmap_display : unit -> unit
  val has_literal_values : hol_type -> bool
  (* Installed by default (see Refute.sml).  Idempotent, like
     [register_fmap_display]; valid at every function type. *)
  val register_function_display : unit -> unit

  val reconstruct_both :
    {context : Refute_ModelFinder_HOL.mf_context,
     formats : (term option * int list) list,
     scope : scope,
     sound : bool,
     atoms : (hol_type option * string list) list,
     special_funs : Refute_ModelFinder_HOL.special_fun list,
     real_frees : term list,
     eval_terms : term list,
     free_names : nut list,
     sel_names : nut list,
     nonsel_names : nut list,
     rel_table : nut Refute_ModelFinder_Nut.NameTable.table,
     bounds : raw_bound list} ->
    {raw : reconstruction,
     certification : reconstruction,
     displayed : reconstruction,
     replay_hints : replay_hint list,
     replay_sidecar : replay_sidecar,
     postprocessors : term_postprocessor_snapshot}

  val model_report : reconstruction -> Refute_Core.model_report
  val certification_env_with_holes :
    replay_sidecar -> (term * term) list -> (term * term) list option
  val genuine_means_genuine :
    {got_all_mono_user_axioms : bool,
     no_poly_user_axioms : bool,
     wfs : bool list,
     sound_finitizes : bool,
     total_consts : bool option} -> bool
  val try_again_reasons : string list -> string list
  type certification_request =
    {executable : bool,
     original : term,
     eval_terms : term list,
     reconstruction : reconstruction,
     certification : reconstruction,
     replay_sidecar : replay_sidecar,
     replay_hints : replay_hint list,
     cex : Refute_Core.counterexample,
     sound : bool,
     genuine_means_genuine : bool,
     reasons : string list,
     deadline : Time.time option}
  type prepared_certification
  (* The verdict without replay, displayed, is ready before replay starts. *)
  val prepare_certification : certification_request -> prepared_certification
  (* Replay, then pass the verdict to the continuation with interrupts
     deferred until it returns.  Replay and a certificate's display stay
     interruptible: past [replay_deadline] a timeout, or past [deadline] an
     interrupt, gives the prepared verdict, or [Drop] when replay found the
     model false. *)
  val finish_certification :
    {deadline : Time.time, replay_deadline : Time.time} ->
    term_postprocessor_snapshot -> reconstruction -> prepared_certification ->
    (verdict -> 'a) -> 'a
  val certify : certification_request -> verdict
end
