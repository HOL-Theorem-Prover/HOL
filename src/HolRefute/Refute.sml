structure Refute :> Refute = struct
  (* [open], not one alias per name: the facade re-exports the whole of
     Refute_Core's configuration surface, so a new option costs an edit
     in Refute_Core and one in Refute.sig, and none here. *)
  open Refute_Core
  val op |> = Lib.|>
  val refuted_models = Private.refuted_models

  type goal = term list * term
  type custom_gen = Refute_Gen.custom_gen
  type rng = Refute_Gen.rng
  type term_postprocessor = term -> term

  datatype backend_choice =
      Exhaustive
    | Random
    | Narrowing
    | ModelFinder
    | RegisteredBackend of string

  datatype search =
      AllBackends
    | QuickcheckBackends
    | Only of backend_choice list

  (* Deliberately shadows [Refute_Core.config_update], the internal
     update descriptor: the user-facing update is a function. *)
  type config_update = config -> config

  (* The built-in backends register here only, through this public entry
     point.  Refute_QC passes the native extractor explicitly, making both
     implementation units dependencies of [load "Refute"]. *)
  val () = Refute_QC.register_backends ()
  val () = Refute_QC_Narrow.register_backend ()
  val () = Refute_ModelFinder.register_backends ()
  (* fmap's model-finder typedef (Refute_ModelFinder_HOL.sml) is itself
     unconditional, so its display is installed unconditionally too. *)
  val () = Refute_ModelFinder_Model.register_fmap_display ()
  (* Update-chain dedup applies to every function type, so it too is
     unconditional; see the comment on [dedup_update_chain]. *)
  val () = Refute_ModelFinder_Model.register_function_display ()
  (* Equality decision for ground finite maps: without it computeLib only
     decides [fm = fm'] for identical chains, and the Compute substrate
     can never confirm a candidate whose conclusion is such an equality. *)
  val () = Refute_EvalFmap.register ()
  (* Finite maps: FEMPTY/FUPDATE fit the same constructor-registration
     shape as an abstract type, generalized to fire for every concrete
     instance of the fmap type operator.  Unlike :rat/:real, this yields an
     ordinary GenDatatype (exhaustive = false, since the key type is
     generally infinite).  Both substrates generate fmap candidates from
     it; NativeSML reads a chain through its entries.
     FEMPTY |+ (1,2) |+ (1,3) and FEMPTY |+ (1,3) denote the same map, so
     an FUPDATE chain has no unique syntactic form.  [canonical_fmap_chain]
     removes an update iff a later update in the same chain has an [aconv]
     key, keeping every survivor at its original position.  This is
     denotation-preserving for any key type: a later [aconv] match shadows
     the earlier write completely, regardless of what the keys denote.  It
     is deliberately not a sort: sorting needs the keys known pairwise
     distinct as values, which [Term.compare] cannot decide, so two chains
     denoting the same map are not guaranteed to display identically. *)
  fun canonical_fmap_chain term =
    let
      val (base, pairs) = finite_mapSyntax.strip_fupdate term
    in
      if not (finite_mapSyntax.is_fempty base) then term
      else
        let
          val keyed = List.map pairSyntax.dest_pair pairs
          fun keep ((key, value), (kept, seen)) =
            if Refute_Util.aconv_member key seen
            then (kept, key :: seen)
            else ((key, value) :: kept, key :: seen)
          val (kept, _) = List.foldr keep ([], []) keyed
        in
          finite_mapSyntax.list_mk_fupdate
            (base, List.map pairSyntax.mk_pair kept)
        end
    end
  val () = Refute_Gen.register_generator_family
    {tyop = {Thy = "finite_map", Tyop = "fmap"},
     constructors = [finite_mapSyntax.fempty_tm, finite_mapSyntax.fupdate_tm],
     canonical = SOME canonical_fmap_chain}
  (* Finite sets the same way, from fEMPTY and fINSERT, which
     Refute_EvalFset makes the compset leave as they are. *)
  val () = Refute_EvalFset.register ()
  val () = Refute_Gen.register_generator_family
    {tyop = {Thy = "finite_set", Tyop = "fset"},
     constructors = [Term.prim_mk_const {Thy = "finite_set", Name = "fEMPTY"},
                     Term.prim_mk_const {Thy = "finite_set", Name = "fINSERT"}],
     canonical = SOME Refute_EvalFset.canonical_chain}

  fun apply_updates updates config =
    List.foldl (fn (update, current) => update current) config updates

  (* The session makes updates that read Refute state, such as
     [upd_search QuickcheckBackends], read it from [ctxt]. *)
  fun config_in ctxt updates =
    Refute_Session.run ctxt (fn () => apply_updates updates (config_of ctxt))

  fun current_config updates = config_in (Context.snapshot ()) updates

  (* Each entry point captures the context once; the call reads nothing
     else. *)
  fun refute cfg tm = Refute_Core.refute (Context.snapshot ()) cfg tm

  fun refute_with updates tm =
    let val ctxt = Context.snapshot ()
    in Refute_Core.refute ctxt (config_in ctxt updates) tm end

  fun refute_def tm = refute_with [] tm

  fun backend_name Exhaustive = "exhaustive"
    | backend_name Random = "random"
    | backend_name Narrowing = "narrowing"
    | backend_name ModelFinder = "kodkod"
    | backend_name (RegisteredBackend name) = name

  fun upd_search AllBackends = upd_backends NONE
    (* Resolved on application, so the registry read is the caller's. *)
    | upd_search QuickcheckBackends = (fn config => upd_backends
        (SOME (Refute_Core.family_backend_names Refute_Core.QuickcheckFamily))
        config)
    | upd_search (Only []) =
        raise Feedback.mk_HOL_ERR "Refute" "upd_search"
          "Only requires at least one backend"
    | upd_search (Only choices) =
        upd_backends (SOME (map backend_name choices))

  fun refute_goal_in ctxt cfg (assumptions, goal) =
    refute_problem ctxt cfg
      {goal = goal, assumptions = assumptions, evals = []}

  fun refute_goal cfg goal = refute_goal_in (Context.snapshot ()) cfg goal

  fun refute_goal_with updates goal =
    let val ctxt = Context.snapshot ()
    in refute_goal_in ctxt (config_in ctxt updates) goal end

  fun refute_top () = refute_goal_with [] (proofManagerLib.top_goal ())

  val try_seed = 42

  fun try_refute cfg (assumptions, goal) =
    let
      val try_config = cfg
        |> upd_sequential true
        |> upd_seed (SOME try_seed)
        |> upd_expect NoExpectation
        |> upd_quiet true
    in
      case refute_problem (Context.snapshot ()) try_config
             {goal = goal, assumptions = assumptions, evals = []} of
          outcome as Counterexample (cex :: _) =>
            SOME (#backend cex, outcome)
        | _ => NONE
    end
    handle Time.Time => NONE

  fun qc_only config = upd_search QuickcheckBackends config

  (* The option distinguishes the QC-only convenience from an explicitly
     supplied configuration whose [backends = NONE] means the full registry. *)
  fun unused_config NONE = qc_only (current_config [])
    | unused_config (SOME config) = config

  fun check_unused_assms config named_theorem =
    Refute_Unused.check_unused_assms (unused_config config) named_theorem

  fun find_unused_assms config theory =
    Refute_Unused.find_unused_assms (unused_config config) theory

  fun print_unused_assms config theory =
    Refute_Unused.print_unused_assms (unused_config config) theory

  fun quickcheck tm = refute_with [upd_search QuickcheckBackends] tm

  fun model_refute tm = refute_with [upd_search (Only [ModelFinder])] tm

  (* A tactic's context is its entry capture, configuration included. *)
  fun REFUTE_CONFIG_TAC config goal ctxt =
    (refute_goal_in ctxt config goal; Tactical.ALL_TAC goal ctxt)

  fun REFUTE_TAC_WITH updates goal ctxt =
    REFUTE_CONFIG_TAC (config_in ctxt updates) goal ctxt

  fun REFUTE_TAC goal =
    REFUTE_TAC_WITH [] goal

  fun QUICKCHECK_TAC goal =
    REFUTE_TAC_WITH [upd_search QuickcheckBackends] goal

  fun NARROWING_TAC goal =
    REFUTE_TAC_WITH [upd_search (Only [Narrowing])] goal

  fun MODEL_REFUTE_TAC goal =
    REFUTE_TAC_WITH [upd_search (Only [ModelFinder])] goal

  val register_generator = Refute_Gen.register_generator
  val register_generator_family = Refute_Gen.register_generator_family
  val register_term_postprocessor =
    Refute_ModelFinder_Model.register_term_postprocessor
  val register_codatatype = Refute_ModelFinder_HOL.register_codatatype
  val register_quotient = Refute_ModelFinder_HOL.register_quotient
  val register_typedef = Refute_ModelFinder_HOL.register_typedef
  val export_codatatype = Refute_ModelFinder_HOL.export_codatatype
  val export_typedef = Refute_ModelFinder_HOL.export_typedef
  val export_quotient = Refute_ModelFinder_HOL.export_quotient
  val export_registrations = Refute_ModelFinder_HOL.export_registrations
  val harvest_registrations = Refute_ModelFinder_HOL.harvest_registrations
  val register_frac_type = Refute_ModelFinder_HOL.register_frac_type
  val register_ersatz = Refute_ModelFinder_HOL.register_ersatz
  val abstract_generator = Refute_Gen.abstract_generator

  val export_refute_simp = #export refute_simp
  val export_refute_psimp = #export refute_psimp
  val export_refute_unfold = #export refute_unfold
end
