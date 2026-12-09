structure Refute_Core :> Refute_Core = struct

  type term = Term.term
  type thm = Thm.thm
  type hol_type = Type.hol_type

  (* The result of [ThmSetData.export_list]. *)
  type theorem_set =
    {merge : string list -> thm list option,
     DB : {thyname : string} -> thm list option,
     export : string -> unit,
     temp_export : string -> unit,
     temp_exclude : thm -> unit,
     getDB : unit -> thm list,
     temp_setDB : thm list -> unit}

  val refute_simp =
    ThmSetData.export_list {settype = "refute_simp", initial = []}

  val refute_psimp =
    ThmSetData.export_list {settype = "refute_psimp", initial = []}

  val refute_unfold =
    ThmSetData.export_list {settype = "refute_unfold", initial = []}

  datatype certainty =
      Genuine
    | QuasiGenuine of string list
    | Potential of string list

  type model_report =
    { skolems : (string * term) list,
      consts : (term * string * term) list,
      types : (hol_type * term list * bool) list }

  type counterexample =
    { backend : string,
      substrate : string,
      certainty : certainty,
      bindings : (term * term) list,
      evals : (term * term) list,
      cert : thm option,
      scope : (hol_type * int) list option,
      model : model_report option,
      stats : (string * int) list }

  datatype outcome =
      Counterexample of counterexample list
    | NoCounterexample
    | Model of counterexample list
    | NoModel
    | Unknown of string list

  type problem =
    { goal : term,
      assumptions : term list,
      evals : term list }

  datatype expectation =
      NoExpectation
    | ExpectNone
    | ExpectUnknown
    | ExpectCex
    | ExpectModel
    | ExpectNoModel
    | ExpectGenuine
    | ExpectQuasiGenuine
    | ExpectPotential

  datatype substrate_choice = Auto | Compute | NativeSML

  datatype bound_mode = FixedBound | IterativeDeepening

  type qc_config =
    { size : int,
      size_mode : bound_mode,
      iterations : int,
      depth : int,
      (* Rewrite steps one candidate's evaluation may take on the Compute
         substrate before it stops and the candidate counts as stuck
         (never as a counterexample or as exhausted).  At least 1;
         default 1000000. *)
      max_steps : int,
      finite_types : bool,
      finite_type_size : int,
      default_type : hol_type list,
      substrate : substrate_choice,
      seed : int option,
      allow_existentials : bool,
      finite_functions : bool,
      certify : bool,
      smart_quantifier : bool,
      smart_generators : bool,
      optimise_equality : bool,
      reorder_premises : bool,
      (* Function inversion: synthesise Horn clauses for a function's
         graph from its defining equations and run mode inference over
         them, so a premise recognising [f a b = z] drives an inverting
         generator ([Refute_QC]'s [graph_recognise] and
         [graph_positive_candidates]).  Off by default, matching Isabelle
         Quickcheck's [quickcheck_allow_function_inversion] flag: an
         under-approximating graph used as a generator is unsound. *)
      allow_function_inversion : bool,
      (* Per-type-variable pins for QC's monomorphizing substitution.  A
         [SOME tyvar] key pins that variable; [NONE] is the fallback for
         every non-width variable no [SOME] entry names.  A width type
         variable (a word's index) takes a pin only from its own [SOME]
         entry -- [NONE] never reaches it, because carriers and fcp-numeral
         widths are disjoint value spaces and a single fallback value
         cannot serve both.  A variable no entry reaches keeps taking the
         single carrier/width [monomorphic_types] indexes by instance,
         exactly as when this list is []. *)
      instantiate : (hol_type option * hol_type) list,
      (* Rep->abs transport for a variable at a typedef type with no
         generator: see [Refute_QC]'s [transport_instance], installed
         through [register_mono_instance_transform] below.  Off by
         default, matching the default of Isabelle's [use_subtype] flag;
         the transform itself is the dual of Isabelle's, which rewrites a
         representation-typed variable constrained by a registered subtype
         predicate into [Rep] of an abstract-typed one. *)
      use_subtype : bool }

  type mf_config =
    { card : (hol_type option * int list) list,
      card_mode : bound_mode,
      max : (term option * int list) list,
      mono : (hol_type option * bool option) list,
      wf : (term option * bool option) list,
      sat_solver : string,
      batch_size : int,
      falsify : bool,
      user_axioms : bool option,
      destroy_constrs : bool,
      total_consts : bool option,
      peephole_optim : bool,
      datatype_sym_break : int,
      kodkod_sym_break : int,
      max_potential : int,
      max_genuine : int,
      atoms : (hol_type option * string list) list,
      format : (term option * int list) list,
      show_types : bool,
      show_skolems : bool,
      show_consts : bool,
      debug : bool,
      overlord : bool,
      max_threads : int,
      (* Maximum size of each file written by Kodkodi, in MiB. *)
      max_file_size : int,
      tac_timeout : real,
      specialize : bool,
      box : (hol_type option * bool option) list,
      binary_ints : bool option,
      bits : int list,
      star_linear_preds : bool,
      iter : (term option * int list) list,
      bisim_depth : int list,
      finitize : (hol_type option * bool option) list,
      whack : term list,
      need : term list option,
      merge_type_vars : bool }

  type config =
    { timeout : real,
      backend_timeouts : (string * real) list,
      backends : string list option,
      sequential : bool,
      genuine_only : bool,
      abort_potential : bool,
      quiet : bool,
      no_assms : bool,
      evals : term list,
      expect : expectation,
      max_counterexamples : int,
      tag : string,
      (* Machine-word widths substituted for a type variable in a word's
         index position.  Unrelated to [mf.bits], which sizes binary
         integers. *)
      widths : int list,
      qc : qc_config,
      mf : mf_config }

  type instance =
    { original : term,
      goal : term,
      qc_gate : string list option,
      evals : term list,
      card : int,
      size_matters : bool,
      (* [use_subtype] rep->abs transport record, [(r, x, abs)]: [r]
         is the representation-typed variable [goal] now carries in
         place of the user's [x], and [abs] rebuilds [x]'s reported
         value from a candidate binding for [r].  Empty unless
         [Refute_QC]'s transform fired on this instance. *)
      transport : (term * term * term) list }

  datatype requirement =
      AnyGoal
    | ExecutableGoal
    | ExecutableGoalUnless of config -> instance list -> bool
  datatype goal_form = MonoInstances | PolyOriginal

  (* A ceiling must overestimate the best certainty [run] can return for
     the same configuration and instances.  Overestimates only miss an
     early stop; underestimates can suppress a stronger backend result.
     A backend with no tighter, configuration-sensitive bound declares
     the conservative [fn _ => fn _ => Genuine]. *)
  type certainty_ceiling = config -> instance list -> certainty

  datatype backend_family = QuickcheckFamily | ModelFinderFamily | OtherFamily

  (* A witness's backend-specific text, each part empty or starting with a
     newline: the scope, the bindings, and the model after the evaluated
     terms. *)
  type witness_text = {scope : string, bindings : string, model : string}

  type backend =
    { name : string,
      family : backend_family,
      weight : int,
      configured : unit -> bool,
      requires : requirement,
      input : goal_form,
      certainty_ceiling : certainty_ceiling,
      run : config -> instance list -> outcome,
      (* [NONE] shows the bindings with [format_term]. *)
      render : (mf_config -> counterexample -> witness_text) option }

  val default_qc_config : qc_config =
    { size = 10,
      size_mode = IterativeDeepening,
      iterations = 100,
      depth = 10,
      max_steps = 1000000,
      finite_types = true,
      finite_type_size = 3,
      default_type = [``:num``],
      substrate = Auto,
      seed = NONE,
      allow_existentials = true,
      finite_functions = true,
      certify = true,
      smart_quantifier = true,
      smart_generators = true,
      optimise_equality = true,
      reorder_premises = true,
      instantiate = [],
      use_subtype = false,
      allow_function_inversion = false }

  val default_mf_config : mf_config =
    { card = [(NONE, List.tabulate (10, fn n => n + 1))],
      card_mode = IterativeDeepening,
      max = [(NONE, [~1])],
      mono = [(NONE, NONE)],
      wf = [(NONE, NONE)],
      sat_solver = "smart",
      batch_size = 50,
      falsify = true,
      user_axioms = NONE,
      destroy_constrs = true,
      total_consts = NONE,
      peephole_optim = true,
      datatype_sym_break = 5,
      kodkod_sym_break = 15,
      max_potential = 1,
      max_genuine = 1,
      atoms = [(NONE, [])],
      format = [(NONE, [1])],
      show_types = false,
      show_skolems = true,
      show_consts = false,
      debug = false,
      overlord = false,
      max_threads = 0,
      max_file_size = 1024,
      tac_timeout = 0.5,
      specialize = true,
      box = [(NONE, NONE)],
      binary_ints = NONE,
      bits = List.tabulate (10, fn n => n + 1),
      star_linear_preds = true,
      iter = [(NONE, [0, 1, 2, 4, 8, 12, 16, 20, 24, 28])],
      bisim_depth = [9],
      finitize = [(NONE, NONE)],
      whack = [],
      need = NONE,
      merge_type_vars = false }

  val default_config : config =
    { timeout = 10.0,
      backend_timeouts = [],
      backends = NONE,
      sequential = false,
      genuine_only = false,
      abort_potential = false,
      quiet = false,
      no_assms = false,
      evals = [],
      expect = NoExpectation,
      max_counterexamples = 1,
      tag = "",
      widths = [1, 2, 3, 4],
      qc = default_qc_config,
      mf = default_mf_config }

  (* The configuration a Refute call starts from when none is given. *)
  val config_slot = Context.Data.new
    {name = "Refute.config", empty = default_config,
     pp = fn _ => "<Refute.config>"}

  fun config_of ctxt = Context.Data.get config_slot ctxt
  fun set_config cfg = Context.Data.write config_slot cfg
  fun with_config cfg f x = Context.Data.with_slot_value config_slot cfg f x

  datatype config_update =
      ConfigTimeout of real
    | ConfigBackendTimeouts of (string * real) list
    | ConfigBackends of string list option
    | ConfigSequential of bool
    | ConfigGenuineOnly of bool
    | ConfigAbortPotential of bool
    | ConfigQuiet of bool
    | ConfigNoAssms of bool
    | ConfigEvals of term list
    | ConfigExpect of expectation
    | ConfigMaxCounterexamples of int
    | ConfigTag of string
    | ConfigWidths of int list
    | ConfigQc of qc_config
    | ConfigMf of mf_config

  fun change_config update (cfg : config) =
    { timeout = (case update of ConfigTimeout value => value
                 | _ => #timeout cfg),
      backend_timeouts = (case update of ConfigBackendTimeouts value => value
                          | _ => #backend_timeouts cfg),
      backends = (case update of ConfigBackends value => value
                  | _ => #backends cfg),
      sequential = (case update of ConfigSequential value => value
                    | _ => #sequential cfg),
      genuine_only = (case update of ConfigGenuineOnly value => value
                      | _ => #genuine_only cfg),
      abort_potential = (case update of ConfigAbortPotential value => value
                         | _ => #abort_potential cfg),
      quiet = (case update of ConfigQuiet value => value | _ => #quiet cfg),
      no_assms = (case update of ConfigNoAssms value => value
                  | _ => #no_assms cfg),
      evals = (case update of ConfigEvals value => value | _ => #evals cfg),
      expect = (case update of ConfigExpect value => value
                | _ => #expect cfg),
      max_counterexamples =
        (case update of ConfigMaxCounterexamples value => value
         | _ => #max_counterexamples cfg),
      tag = (case update of ConfigTag value => value | _ => #tag cfg),
      widths = (case update of ConfigWidths value => value
                | _ => #widths cfg),
      qc = (case update of ConfigQc value => value | _ => #qc cfg),
      mf = (case update of ConfigMf value => value | _ => #mf cfg) }

  fun map_qc f (cfg : config) = change_config (ConfigQc (f (#qc cfg))) cfg
  fun map_mf f (cfg : config) = change_config (ConfigMf (f (#mf cfg))) cfg

  fun time_is_representable value =
    (ignore (Time.fromReal value); true) handle Time.Time => false

  fun valid_timeout function value =
    if Real.isFinite value andalso value >= 0.0 andalso
       time_is_representable value then value
    else
      raise Feedback.mk_HOL_ERR "Refute_Core" function
        "timeout: must be a nonnegative representable real"

  (* Every backend's limit: it also clears the limits
     [upd_backend_timeout] set. *)
  fun upd_timeout value =
    let val value = valid_timeout "upd_timeout" value
    in
      change_config (ConfigBackendTimeouts []) o
      change_config (ConfigTimeout value)
    end

  fun upd_backend_timeout name value (cfg : config) =
    let val value = valid_timeout "upd_backend_timeout" value
    in
      change_config (ConfigBackendTimeouts ((name, value) ::
        List.filter (fn (other, _) => other <> name)
          (#backend_timeouts cfg))) cfg
    end

  fun backend_timeout (cfg : config) name =
    case Lib.assoc1 name (#backend_timeouts cfg) of
        SOME (_, value) => value
      | NONE => #timeout cfg
  fun upd_backends value = change_config (ConfigBackends value)
  fun upd_sequential value = change_config (ConfigSequential value)
  fun upd_genuine_only value = change_config (ConfigGenuineOnly value)
  fun upd_abort_potential value = change_config (ConfigAbortPotential value)
  fun upd_quiet value = change_config (ConfigQuiet value)
  fun upd_no_assms value = change_config (ConfigNoAssms value)
  fun upd_evals value = change_config (ConfigEvals value)
  fun upd_expect value = change_config (ConfigExpect value)
  fun upd_max_counterexamples value =
    if value >= 1 then change_config (ConfigMaxCounterexamples value)
    else raise Feedback.mk_HOL_ERR "Refute_Core" "upd_max_counterexamples"
      "max_counterexamples: must be at least 1"
  fun upd_tag value = change_config (ConfigTag value)
  fun upd_widths value =
    if not (null value) andalso
       List.all (fn width => width >= 1 andalso width <= 32) value then
      change_config (ConfigWidths value)
    else raise Feedback.mk_HOL_ERR "Refute_Core" "upd_widths"
      "widths: must be nonempty with every entry between 1 and 32"

  datatype qc_update =
      QcSize of int * bound_mode
    | QcIterations of int
    | QcDepth of int
    | QcMaxSteps of int
    | QcFiniteTypes of bool
    | QcFiniteTypeSize of int
    | QcDefaultType of hol_type list
    | QcSubstrate of substrate_choice
    | QcSeed of int option
    | QcAllowExistentials of bool
    | QcFiniteFunctions of bool
    | QcCertify of bool
    | QcSmartQuantifier of bool
    | QcSmartGenerators of bool
    | QcOptimiseEquality of bool
    | QcReorderPremises of bool
    | QcInstantiate of (hol_type option * hol_type) list
    | QcUseSubtype of bool
    | QcAllowFunctionInversion of bool

  fun change_qc update (qc : qc_config) =
    { size = (case update of QcSize (value, _) => value | _ => #size qc),
      size_mode =
        (case update of QcSize (_, mode) => mode | _ => #size_mode qc),
      iterations = (case update of QcIterations value => value
                    | _ => #iterations qc),
      depth = (case update of QcDepth value => value | _ => #depth qc),
      max_steps = (case update of QcMaxSteps value => value
                   | _ => #max_steps qc),
      finite_types = (case update of QcFiniteTypes value => value
                      | _ => #finite_types qc),
      finite_type_size = (case update of QcFiniteTypeSize value => value
                          | _ => #finite_type_size qc),
      default_type = (case update of QcDefaultType value => value
                      | _ => #default_type qc),
      substrate = (case update of QcSubstrate value => value
                   | _ => #substrate qc),
      seed = (case update of QcSeed value => value | _ => #seed qc),
      allow_existentials =
        (case update of QcAllowExistentials value => value
         | _ => #allow_existentials qc),
      finite_functions =
        (case update of QcFiniteFunctions value => value
         | _ => #finite_functions qc),
      certify = (case update of QcCertify value => value | _ => #certify qc),
      smart_quantifier = (case update of QcSmartQuantifier value => value
                          | _ => #smart_quantifier qc),
      smart_generators = (case update of QcSmartGenerators value => value
                          | _ => #smart_generators qc),
      optimise_equality = (case update of QcOptimiseEquality value => value
                           | _ => #optimise_equality qc),
      reorder_premises = (case update of QcReorderPremises value => value
                          | _ => #reorder_premises qc),
      instantiate = (case update of QcInstantiate value => value
                     | _ => #instantiate qc),
      use_subtype = (case update of QcUseSubtype value => value
                     | _ => #use_subtype qc),
      allow_function_inversion =
        (case update of QcAllowFunctionInversion value => value
         | _ => #allow_function_inversion qc) }

  fun validate_qc_config (qc : qc_config) =
    let
      fun invalid field = raise Feedback.mk_HOL_ERR "Refute_Core"
        "validate_qc_config" (field ^ ": must be a bounded nonnegative integer")
      fun bounded field value =
        if value < 0 then invalid field
        else
          case Int.maxInt of
              SOME maximum =>
                if value > maximum div 2 then invalid field else ()
            | NONE => ()
      val _ = bounded "size" (#size qc)
      val _ =
        case #size_mode qc of
            FixedBound => ()
          | IterativeDeepening =>
              if #size qc >= 1 then ()
              else raise Feedback.mk_HOL_ERR "Refute_Core"
                "validate_qc_config"
                "size: iterative initial window must be at least 1"
      val _ = if #iterations qc < 0 then invalid "iterations" else ()
      val _ = bounded "depth" (#depth qc)
      val _ =
        if #max_steps qc >= 1 then ()
        else raise Feedback.mk_HOL_ERR "Refute_Core" "validate_qc_config"
          ("max_steps: must be at least 1; got " ^
           Int.toString (#max_steps qc))
      val _ =
        if #finite_type_size qc < 1 orelse #finite_type_size qc > 6 then
          raise Feedback.mk_HOL_ERR "Refute_Core" "validate_qc_config"
            "finite_type_size: must lie between 1 and 6"
        else ()
      (* An empty list would leave a goal with an unpinned carrier type
         variable with no instance at all, and the search would report a
         bare "search space not exhausted". *)
      val _ =
        if null (#default_type qc) then
          raise Feedback.mk_HOL_ERR "Refute_Core" "validate_qc_config"
            "default_type: must be nonempty"
        else ()
      val _ = List.app (fn (NONE, _) => ()
                 | (SOME key, _) =>
                     if Type.is_vartype key then ()
                     else raise Feedback.mk_HOL_ERR "Refute_Core"
                       "validate_qc_config"
                       ("instantiate row key must be a type variable; got: " ^
                        Parse.type_to_string key))
        (#instantiate qc)
      (* A pin naming a type that still carries type variables would
         "monomorphize" to a type that is not monomorphic; reject it here
         rather than let it through and rely on the polymorphic guard to
         paper over the incoherence downstream. *)
      val _ = List.app (fn (_, value) =>
                 if null (Type.type_vars value) then ()
                 else raise Feedback.mk_HOL_ERR "Refute_Core"
                   "validate_qc_config"
                   ("instantiate row value must be a ground type (no " ^
                    "type variables); got: " ^ Parse.type_to_string value))
        (#instantiate qc)
    in
      qc
    end

  (* Rebind the record replacement updater too, so callers cannot bypass
     the scalar updater checks with [upd_qc]. *)
  fun upd_qc value (cfg : config) =
    map_qc (fn _ => validate_qc_config value) cfg

  fun update_qc update = map_qc (validate_qc_config o change_qc update)

  fun upd_size value = update_qc (QcSize (value, FixedBound))
  fun upd_iterative_size value =
    update_qc (QcSize (value, IterativeDeepening))
  fun upd_iterations value = update_qc (QcIterations value)
  fun upd_depth value = update_qc (QcDepth value)
  fun upd_max_steps value = update_qc (QcMaxSteps value)
  fun upd_finite_types value = update_qc (QcFiniteTypes value)
  fun upd_finite_type_size value = update_qc (QcFiniteTypeSize value)
  fun upd_default_type value = update_qc (QcDefaultType value)
  fun upd_substrate value = update_qc (QcSubstrate value)
  fun upd_seed value = update_qc (QcSeed value)
  fun upd_allow_existentials value =
    update_qc (QcAllowExistentials value)
  fun upd_finite_functions value = update_qc (QcFiniteFunctions value)
  fun upd_certify value = update_qc (QcCertify value)
  fun upd_smart_quantifier value = update_qc (QcSmartQuantifier value)
  fun upd_smart_generators value = update_qc (QcSmartGenerators value)
  fun upd_optimise_equality value = update_qc (QcOptimiseEquality value)
  fun upd_reorder_premises value = update_qc (QcReorderPremises value)
  fun upd_instantiate value = update_qc (QcInstantiate value)
  fun upd_use_subtype value = update_qc (QcUseSubtype value)
  fun upd_allow_function_inversion value =
    update_qc (QcAllowFunctionInversion value)

  fun is_fallback_assign (pattern, _) = not (Option.isSome pattern)

  fun range_error field explanation =
    raise Feedback.mk_HOL_ERR "Refute_Core" "validate_mf_config"
      (field ^ ": " ^ explanation)

  fun validate_mf_config (mf : mf_config) =
    let
      fun valid_rows field minimum rows =
        if null rows orelse List.exists (fn (_, values) =>
             null values orelse List.exists (fn value => value < minimum)
               values) rows then
          range_error field "rows must be nonempty and values in range"
        else ()
      fun check_term_keys field rows =
        List.app (fn (NONE, _) => ()
                   | (SOME key, _) =>
            if Term.is_const key orelse Term.is_var key then ()
            else range_error field
              ("row key must be a constant or variable; got: " ^
               Parse.term_to_string key)) rows
      val _ = valid_rows "card" 1 (#card mf)
      (* [upd_mf] replaces the record wholesale, bypassing
         [card_with_fallback]: demand here the row it would build. *)
      val _ = if List.exists is_fallback_assign (#card mf) then ()
              else range_error "card"
                "must contain a (NONE, _) fallback row"
      fun is_prefix values =
        values = List.tabulate (length values, fn index => index + 1)
      val _ =
        case #card_mode mf of
            FixedBound => ()
          | IterativeDeepening =>
              if List.all (is_prefix o #2) (#card mf) then ()
              else range_error "card"
                "iterative rows must be consecutive prefixes [1, ..., n]"
      val _ = valid_rows "max" (~1) (#max mf)
      val _ = check_term_keys "max" (#max mf)
      val _ = check_term_keys "wf" (#wf mf)
      val _ = if null (#bits mf) orelse
                     List.exists (fn bits => bits < 1 orelse bits > 31)
                       (#bits mf) then
                range_error "bits" "values must lie between 1 and 31"
              else ()
      fun can_increment value =
        case Int.maxInt of
            SOME maximum => value < maximum
          | NONE => true
      val _ = if null (#iter mf) orelse
                     List.exists (fn (_, values) => null values orelse
                       List.exists (fn value =>
                         value < 0 orelse not (can_increment value)) values)
                         (#iter mf)
              then range_error "iter"
                "rows must contain values with a representable successor"
              else ()
      val _ = check_term_keys "iter" (#iter mf)
      val _ = if null (#bisim_depth mf) orelse
                     List.exists (fn depth => depth < ~1 orelse
                       (depth >= 0 andalso not (can_increment depth)))
                       (#bisim_depth mf)
              then range_error "bisim_depth"
                "values must be -1 or have a representable successor"
              else ()
      (* A disabled depth requires a context without bisimulation axioms,
         whereas a nonnegative depth requires one with them.  They cannot
         share the preprocessing context used for one MF invocation. *)
      val _ = if List.exists (fn depth => depth < 0) (#bisim_depth mf) andalso
                     List.exists (fn depth => depth >= 0) (#bisim_depth mf)
              then range_error "bisim_depth"
                "do not mix -1 with nonnegative depths"
              else ()
      (* A zero genuine budget makes the model finder return without ever
         calling the solver, which would otherwise be reported as "no
         counterexample" -- indistinguishable from an exhausted search. *)
      val _ = if #max_genuine mf < 1 then
                range_error "max_genuine" "must be at least 1"
              else ()
      val _ = if #max_potential mf < 0 then
                range_error "max_potential" "must not be negative"
              else ()
      val _ =
        case Int.maxInt of
            SOME maximum =>
              if IntInf.fromInt (#max_potential mf) +
                 IntInf.fromInt (#max_genuine mf) > IntInf.fromInt maximum
              then range_error "max_potential"
                "combined solution budget is too large"
              else ()
          | NONE => ()
      val _ = if not (Real.isFinite (#tac_timeout mf)) orelse
                     #tac_timeout mf < 0.0 orelse
                     not (time_is_representable (#tac_timeout mf)) then
                range_error "tac_timeout"
                  "must be a nonnegative representable real"
              else ()
      val _ = if #batch_size mf < 1 then
                range_error "batch_size" "must be at least 1"
              else ()
      val _ = if #datatype_sym_break mf < 0 then
                range_error "datatype_sym_break" "must not be negative"
              else ()
      val _ = if #kodkod_sym_break mf < 0 then
                range_error "kodkod_sym_break" "must not be negative"
              else ()
      val _ = if #max_file_size mf < 1 then
                range_error "max_file_size"
                  ("must be at least 1 MiB; got " ^
                   Int.toString (#max_file_size mf))
              else ()
      val _ = if #max_threads mf < 0 then
                range_error "max_threads" "must not be negative"
              else ()
    in
      mf
    end

  datatype mf_update =
      MfCard of (hol_type option * int list) list * bound_mode
    | MfMax of (term option * int list) list
    | MfMono of (hol_type option * bool option) list
    | MfWf of (term option * bool option) list
    | MfSatSolver of string
    | MfBatchSize of int
    | MfFalsify of bool
    | MfUserAxioms of bool option
    | MfDestroyConstrs of bool
    | MfTotalConsts of bool option
    | MfPeepholeOptim of bool
    | MfDatatypeSymBreak of int
    | MfKodkodSymBreak of int
    | MfMaxPotential of int
    | MfMaxGenuine of int
    | MfAtoms of (hol_type option * string list) list
    | MfFormat of (term option * int list) list
    | MfShowTypes of bool
    | MfShowSkolems of bool
    | MfShowConsts of bool
    | MfDebug of bool
    | MfOverlord of bool
    | MfMaxThreads of int
    | MfMaxFileSize of int
    | MfTacTimeout of real
    | MfSpecialize of bool
    | MfBox of (hol_type option * bool option) list
    | MfBinaryInts of bool option
    | MfBits of int list
    | MfStarLinearPreds of bool
    | MfIter of (term option * int list) list
    | MfBisimDepth of int list
    | MfFinitize of (hol_type option * bool option) list
    | MfWhack of term list
    | MfNeed of term list option
    | MfMergeTypeVars of bool

  (* A card list without a [(NONE, _)] entry leaves every type the user did
     not name unassigned, which aborts the backend in [lookup_ints_assign].
     Retain the current fallback; the lookup prefers exact and pattern
     entries, so appending it cannot shadow a user entry. *)
  fun card_with_fallback current value =
    if List.exists is_fallback_assign value then value
    else value @ List.filter is_fallback_assign current

  fun change_mf update (mf : mf_config) =
    { card = (case update of MfCard (value, _) =>
                card_with_fallback (#card mf) value
              | _ => #card mf),
      card_mode =
        (case update of MfCard (_, mode) => mode | _ => #card_mode mf),
      max = (case update of MfMax value => value | _ => #max mf),
      mono = (case update of MfMono value => value | _ => #mono mf),
      wf = (case update of MfWf value => value | _ => #wf mf),
      sat_solver = (case update of MfSatSolver value => value
                    | _ => #sat_solver mf),
      batch_size = (case update of MfBatchSize value => value
                    | _ => #batch_size mf),
      falsify = (case update of MfFalsify value => value
                 | _ => #falsify mf),
      user_axioms = (case update of MfUserAxioms value => value
                     | _ => #user_axioms mf),
      destroy_constrs = (case update of MfDestroyConstrs value => value
                         | _ => #destroy_constrs mf),
      total_consts = (case update of MfTotalConsts value => value
                      | _ => #total_consts mf),
      peephole_optim = (case update of MfPeepholeOptim value => value
                        | _ => #peephole_optim mf),
      datatype_sym_break =
        (case update of MfDatatypeSymBreak value => value
         | _ => #datatype_sym_break mf),
      kodkod_sym_break =
        (case update of MfKodkodSymBreak value => value
         | _ => #kodkod_sym_break mf),
      max_potential = (case update of MfMaxPotential value => value
                       | _ => #max_potential mf),
      max_genuine = (case update of MfMaxGenuine value => value
                     | _ => #max_genuine mf),
      atoms = (case update of MfAtoms value => value | _ => #atoms mf),
      format = (case update of MfFormat value => value | _ => #format mf),
      show_types = (case update of MfShowTypes value => value
                    | _ => #show_types mf),
      show_skolems = (case update of MfShowSkolems value => value
                      | _ => #show_skolems mf),
      show_consts = (case update of MfShowConsts value => value
                     | _ => #show_consts mf),
      debug = (case update of MfDebug value => value | _ => #debug mf),
      overlord = (case update of MfOverlord value => value
                  | _ => #overlord mf),
      max_threads = (case update of MfMaxThreads value => value
                     | _ => #max_threads mf),
      max_file_size = (case update of MfMaxFileSize value => value
                       | _ => #max_file_size mf),
      tac_timeout = (case update of MfTacTimeout value => value
                     | _ => #tac_timeout mf),
      specialize = (case update of MfSpecialize value => value
                    | _ => #specialize mf),
      box = (case update of MfBox value => value | _ => #box mf),
      binary_ints = (case update of MfBinaryInts value => value
                     | _ => #binary_ints mf),
      bits = (case update of MfBits value => value | _ => #bits mf),
      star_linear_preds =
        (case update of MfStarLinearPreds value => value
         | _ => #star_linear_preds mf),
      iter = (case update of MfIter value => value | _ => #iter mf),
      bisim_depth = (case update of MfBisimDepth value => value
                     | _ => #bisim_depth mf),
      finitize = (case update of MfFinitize value => value
                  | _ => #finitize mf),
      whack = (case update of MfWhack value => value | _ => #whack mf),
      need = (case update of MfNeed value => value | _ => #need mf),
      merge_type_vars =
        (case update of MfMergeTypeVars value => value
         | _ => #merge_type_vars mf) }

  fun upd_mf value = map_mf (fn _ => validate_mf_config value)

  fun update_mf update = map_mf (validate_mf_config o change_mf update)

  fun upd_card value = update_mf (MfCard (value, FixedBound))
  fun upd_iterative_card value =
    update_mf (MfCard (value, IterativeDeepening))
  fun upd_max value = update_mf (MfMax value)
  fun upd_mono value = update_mf (MfMono value)
  fun upd_wf value = update_mf (MfWf value)
  fun upd_sat_solver value = update_mf (MfSatSolver value)
  fun upd_batch_size value = update_mf (MfBatchSize value)
  fun upd_falsify value = update_mf (MfFalsify value)
  fun upd_user_axioms value = update_mf (MfUserAxioms value)
  fun upd_destroy_constrs value = update_mf (MfDestroyConstrs value)
  fun upd_total_consts value = update_mf (MfTotalConsts value)
  fun upd_peephole_optim value = update_mf (MfPeepholeOptim value)
  fun upd_datatype_sym_break value = update_mf (MfDatatypeSymBreak value)
  fun upd_kodkod_sym_break value = update_mf (MfKodkodSymBreak value)
  fun upd_max_potential value = update_mf (MfMaxPotential value)
  fun upd_max_genuine value = update_mf (MfMaxGenuine value)
  fun upd_atoms value = update_mf (MfAtoms value)
  fun upd_format value = update_mf (MfFormat value)
  fun upd_show_types value = update_mf (MfShowTypes value)
  fun upd_show_skolems value = update_mf (MfShowSkolems value)
  fun upd_show_consts value = update_mf (MfShowConsts value)
  fun upd_debug value = update_mf (MfDebug value)
  fun upd_overlord value = update_mf (MfOverlord value)
  fun upd_max_threads value = update_mf (MfMaxThreads value)
  fun upd_max_file_size value = update_mf (MfMaxFileSize value)
  fun upd_tac_timeout value = update_mf (MfTacTimeout value)
  fun upd_specialize value = update_mf (MfSpecialize value)
  fun upd_box value = update_mf (MfBox value)
  fun upd_binary_ints value = update_mf (MfBinaryInts value)
  fun upd_bits value = update_mf (MfBits value)
  fun upd_star_linear_preds value = update_mf (MfStarLinearPreds value)
  fun upd_iter value = update_mf (MfIter value)
  fun upd_bisim_depth value = update_mf (MfBisimDepth value)
  fun upd_finitize value = update_mf (MfFinitize value)
  fun upd_whack value = update_mf (MfWhack value)
  fun upd_need value = update_mf (MfNeed value)
  fun upd_merge_type_vars value = update_mf (MfMergeTypeVars value)

  fun strip_outer_forall_body tm = #2 (boolSyntax.strip_forall tm)

  (* [Refute_Cert.eval_original] and [Refute_Extract.definition_body_conv]
     use this list directly; [Refute_Cert.normalize_to_pnf],
     [Refute_Core.normalize] and [rebuild_instance] reach it only via
     [bounded_conv] in [normal_pass] below, never among the prenex
     rewrites.  Ablating any
     one consumer is not decisive; only disabling entries here cuts them
     all. *)
  val bounded_rewrites =
    [ refuteTheory.bounded_forall_less,
      refuteTheory.bounded_exists_less,
      refuteTheory.bounded_forall_leq,
      refuteTheory.bounded_exists_leq,
      refuteTheory.bounded_forall_in_count,
      refuteTheory.bounded_exists_in_count,
      refuteTheory.bounded_forall_mem,
      refuteTheory.bounded_exists_mem,
      refuteTheory.bounded_forall_interval_leq_lt,
      refuteTheory.bounded_exists_interval_leq_lt,
      refuteTheory.bounded_forall_interval_leq_lt_swap,
      refuteTheory.bounded_exists_interval_leq_lt_swap,
      refuteTheory.bounded_forall_interval_leq_leq,
      refuteTheory.bounded_exists_interval_leq_leq,
      refuteTheory.bounded_forall_interval_leq_leq_swap,
      refuteTheory.bounded_exists_interval_leq_leq_swap,
      refuteTheory.bounded_forall_interval_lt_lt,
      refuteTheory.bounded_exists_interval_lt_lt,
      refuteTheory.bounded_forall_interval_lt_lt_swap,
      refuteTheory.bounded_exists_interval_lt_lt_swap,
      refuteTheory.bounded_forall_interval_lt_leq,
      refuteTheory.bounded_exists_interval_lt_leq,
      refuteTheory.bounded_forall_interval_lt_leq_swap,
      refuteTheory.bounded_exists_interval_lt_leq_swap ]

  val prenex_rewrites =
    [ boolTheory.NOT_EXISTS_THM,
      boolTheory.NOT_FORALL_THM,
      boolTheory.AND_IMP_INTRO,
      boolTheory.FUN_EQ_THM,
      (* A deterministic existential, [?x. x = e /\ P x], is not a
         search: unwound here, so that the binder gate below does not
         reject it *)
      boolTheory.UNWIND_THM1,
      boolTheory.UNWIND_THM2,
      pairTheory.PAIR_EQ,
      optionTheory.SOME_11 ] @
    Drule.CONJUNCTS boolTheory.PULL_EXISTS @
    Drule.CONJUNCTS boolTheory.PULL_FORALL

  fun has_bounded_quantifier tm =
    let
      (* Every bound predicate excludes [variable] from the other side:
         e.g. [f n <= n] or [n < f n] put [variable] on the expected side
         syntactically, but the rewrite these predicates predict needs
         [lo]/[e] free of [variable] to instantiate under the binder. *)
      fun bound_left dest variable guard =
        case Lib.total dest guard of
            SOME (left, right) =>
              Term.aconv left variable andalso
              not (Term.free_in variable right)
          | NONE => false
      fun bound_right dest variable guard =
        case Lib.total dest guard of
            SOME (left, right) =>
              Term.aconv right variable andalso
              not (Term.free_in variable left)
          | NONE => false
      fun in_count variable guard =
        case Lib.total pred_setSyntax.dest_in guard of
            SOME (element, set) =>
              Term.aconv element variable andalso
              (case Lib.total pred_setSyntax.dest_count set of
                   SOME bound => not (Term.free_in variable bound)
                 | NONE => false)
          | NONE => false
      fun in_list variable guard =
        case Lib.total listSyntax.dest_mem guard of
            SOME (element, list) =>
              Term.aconv element variable andalso
              not (Term.free_in variable list)
          | NONE => false
      (* An upper bound has [variable] on the left ([n < e], [n <= e]) or
         as the tested element ([n IN count e], [MEM n l]) -- the shape
         the plain, non-interval rewrites already recognise. *)
      fun upper_bound variable guard =
        bound_left numSyntax.dest_less variable guard orelse
        bound_left numSyntax.dest_leq variable guard orelse
        in_count variable guard orelse in_list variable guard
      (* An interval's upper bound is numeric-only: [in_count]/[in_list]
         have no interval rewrite ([bounded_forall_mem] needs its
         antecedent to be exactly [MEM n l], and every interval theorem
         needs both conjuncts to be [numSyntax] comparisons), so mixing
         them into [interval_pair] would admit shapes no rewrite covers. *)
      fun interval_upper_bound variable guard =
        bound_left numSyntax.dest_less variable guard orelse
        bound_left numSyntax.dest_leq variable guard
      (* A lower bound has [variable] on the right ([lo < n], [lo <= n]),
         the new half of an offset interval. *)
      fun lower_bound variable guard =
        bound_right numSyntax.dest_less variable guard orelse
        bound_right numSyntax.dest_leq variable guard
      fun interval_pair variable g1 g2 =
        (lower_bound variable g1 andalso
         interval_upper_bound variable g2) orelse
        (interval_upper_bound variable g1 andalso
         lower_bound variable g2)
      (* Forall's guard is one conjunction after [AND_IMP_INTRO] merges
         nested implications; exists' guard is the first conjunct of a
         three-way [g1 /\ g2 /\ P n], so its interval pair sits one level
         deeper, behind [rest]. *)
      fun bounded variable body universal =
        if universal then
          case Lib.total boolSyntax.dest_imp body of
              SOME (guard, _) =>
                upper_bound variable guard orelse
                (case Lib.total boolSyntax.dest_conj guard of
                     SOME (g1, g2) => interval_pair variable g1 g2
                   | NONE => false)
            | NONE => false
        else
          case Lib.total boolSyntax.dest_conj body of
              SOME (g1, rest) =>
                upper_bound variable g1 orelse
                (case Lib.total boolSyntax.dest_conj rest of
                     SOME (g2, _) => interval_pair variable g1 g2
                   | NONE => false)
            | NONE => false
      fun search tm =
        if boolSyntax.is_forall tm orelse boolSyntax.is_exists tm then
          let
            val universal = boolSyntax.is_forall tm
            val (variable, body) =
              if universal then boolSyntax.dest_forall tm
              else boolSyntax.dest_exists tm
          in
            bounded variable body universal orelse search body
          end
        else if Term.is_comb tm then
          let val (left, right) = Term.dest_comb tm
          in search left orelse search right end
        else if Term.is_abs tm then
          search (Term.body tm)
        else
          false
    in
      search tm
    end

  (* Alongside the rewrites, the simplifier's unwinding conversions substitute
     a deterministic existential (or, once a negation has been pushed through
     it, universal) wherever its equation sits in a conjunction (a pair, a
     nested tuple, under a negation), which single rewrite rules cannot.  They
     run under the goal's leading universals, whose variables a counterexample
     binds: at the top, the universal half would turn [!c. c <> #"z"] into [F]
     and leave no variable to bind, which is why they are not among the
     rewrites, which do reach the top.  A goal that is itself a
     deterministic existential, [?n. n = 4], becomes [T].  The passes
     repeat until nothing changes, since unwinding a pair component can
     expose an option equation, and vice versa. *)
  (* A constructor equation under a binder prefix,
     [?x y. e = C x y /\ P x y], is a shape test on [e], not a search, for
     any TypeBase constructor [C] (SOME, INL, a pair, a user datatype's
     own), with or without other conjuncts:

       ?xs. e = C xs /\ P xs        becomes  case e of C xs => P xs | _ => F
       !xs. e = C xs /\ P ==> Q     becomes  case e of C xs => P ==> Q | _ => T
       !xs. ~(e = C xs /\ P)        becomes  case e of C xs => ~P | _ => T

     where [xs] are distinct binders of the prefix and [e] mentions none
     of them; binders outside [xs] are quantified in the branch, where a
     later step (a plain equation, a second constructor equation, a pair,
     a nested pattern's test) may unwind them, and [unwind_conv]'s last
     pass lifts any left at the head of the branch out of the case, so
     the prefix stays prenex.  A pair
     equation whose binder sits inside a component, [?a. p = (a, f b)],
     has no constructor match; it is split into [FST p = a /\ SND p = f b]
     for [UNWIND_ss] to substitute.  Each rewrite is proved by a case
     split on [e]. *)
  local
    fun is_binder binders tm = List.exists (Term.aconv tm) binders
    fun mentions binders tm = List.exists (fn b => Term.free_in b tm) binders
    (* [C a1 .. an], [C] a TypeBase constructor applied fully, at a
       datatype that is neither a type variable nor a function. *)
    fun constructor_application pattern =
      let
        val (constructor, arguments) = boolSyntax.strip_comb pattern
      in
        if Term.is_const constructor andalso not (null arguments) andalso
           not (Type.is_vartype (Term.type_of pattern)) andalso
           not (Lib.can Type.dom_rng (Term.type_of pattern)) andalso
           Refute_TypeBase.is_constructor constructor
        then SOME (constructor, arguments)
        else NONE
      end
    (* A binder, a term that mentions no binder, or a constructor
       applied to such patterns. *)
    fun is_pattern binders tm =
      is_binder binders tm orelse not (mentions binders tm) orelse
      (case constructor_application tm of
           SOME (_, arguments) => List.all (is_pattern binders) arguments
         | NONE => false)
    (* [e = C p1 .. pn] matches with case variables [vs] and tests: a
       binder's first occurrence among the [pi] is its own case variable;
       any other [pi] (a nested pattern, a binder-free term, a repeated
       binder) gets a fresh case variable [v] and the test [v = pi], or
       [pi = v] when [flipped] (the pattern on the equation's left), so
       that the case split leaves it as the test reads.  An outer pair
       with such an argument is left to [pair_split_equation]. *)
    fun constructor_match avoid binders flipped (e, pattern) =
      case constructor_application pattern of
          NONE => NONE
        | SOME (constructor, arguments) =>
            if mentions binders e orelse not (mentions binders pattern) orelse
               not (List.all (is_pattern binders) arguments)
            then NONE
            else
              let
                val avoid = ref (avoid @ binders)
                fun variable (argument, (vs, tests)) =
                  if is_binder binders argument andalso
                     not (is_binder vs argument)
                  then (vs @ [argument], tests)
                  else
                    let
                      val v = Term.variant (!avoid)
                                (Term.mk_var ("v", Term.type_of argument))
                    in
                      avoid := v :: !avoid;
                      (vs @ [v],
                       tests @ [if flipped then boolSyntax.mk_eq (argument, v)
                                else boolSyntax.mk_eq (v, argument)])
                    end
                val (vs, tests) = List.foldl variable ([], []) arguments
              in
                if not (null tests) andalso pairSyntax.is_pair pattern
                then NONE
                else SOME (e, constructor, vs, tests)
              end
    fun constructor_equation avoid binders conj =
      case Lib.total boolSyntax.dest_eq conj of
          NONE => NONE
        | SOME (left, right) =>
            (case constructor_match avoid binders false (left, right) of
                 NONE => constructor_match avoid binders true (right, left)
               | found => found)
    fun pair_split_equation binders conj =
      case Lib.total boolSyntax.dest_eq conj of
          NONE => false
        | SOME (left, right) =>
            let
              fun splits (p, pair) =
                pairSyntax.is_pair pair andalso not (pairSyntax.is_pair p)
                andalso List.exists (fn b => Term.free_in b pair) binders
                andalso not (List.exists (fn b => Term.free_in b p) binders)
            in
              splits (left, right) orelse splits (right, left)
            end
    fun split_at index others =
      (List.nth (others, index),
       List.take (others, index) @ List.drop (others, index + 1))
    (* [conv] on the first conjunct satisfying [predicate], found by
       walking the conjunction tree as it is, nested either way. *)
    fun first_conj_conv predicate conv tm =
      if boolSyntax.is_conj tm then
        if List.exists predicate (boolSyntax.strip_conj (boolSyntax.lhand tm))
        then Conv.LAND_CONV (first_conj_conv predicate conv) tm
        else Conv.RAND_CONV (first_conj_conv predicate conv) tm
      else conv tm
    fun pair_split_conv tm =
      Conv.FIRST_CONV
        (map (fn th => Conv.REWR_CONV th)
           (Drule.CONJUNCTS refuteTheory.pair_eq_split)) tm
    (* [case e of C xs => branch | _ => default], every other constructor
       applied to fresh variables. *)
    fun case_term e (constructor, arguments) branch default =
      let
        val ty = Term.type_of e
        val avoid = ref (Term.free_varsl [e, branch, default] @ arguments)
        fun fresh arg_ty =
          let val v = Term.variant (!avoid) (Term.mk_var ("v", arg_ty))
          in avoid := v :: !avoid; v end
        fun clause k =
          let
            val (_, range) = boolSyntax.strip_fun (Term.type_of k)
            val k = Term.inst (Type.match_type range ty) k
          in
            if Term.same_const k constructor then
              (Term.list_mk_comb (k, arguments), branch)
            else
              (Term.list_mk_comb (k,
                 map fresh (#1 (boolSyntax.strip_fun (Term.type_of k)))),
               default)
          end
      in
        Refute_TypeBase.mk_case
          (e, map clause (Refute_TypeBase.constructors_of ty))
      end
    (* The split is on a variable standing for [e]: substituting a
       compound [e] is not reliable.  Only the boolean rules and those of
       [e]'s type are used, so the user's simp rules never run on the
       matrix.  Like certification, it needs a current theory. *)
    fun prove_by_cases e goal =
      let
        val ty = Term.type_of e
        val v = Term.genvar ty
        val general = Term.subst [{redex = e, residue = v}] goal
        val ss = simpLib.++ (boolSimps.bool_ss, simpLib.type_ssfrag ty)
        val th = Tactical.TAC_PROOF (([], general),
          Tactical.THEN
            (Tactic.STRUCT_CASES_TAC
               (Drule.ISPEC v (Refute_TypeBase.nchotomy_of ty)),
             (* conjunctions nested one way: unwinding a repeated binder
                flattens the tests it leaves *)
             simpLib.SIMP_TAC ss [Conv.GSYM boolTheory.CONJ_ASSOC]))
      in
        Thm.INST [{redex = v, residue = e}] th
      end
    (* [body = middle], where [body] is a quantifier's matrix: a
       conjunction (an existential), or an implication from one or the
       negation of one (a universal), of [equation] and [rest] in any
       order; [middle] is [equation /\ branch] or [equation ==> branch],
       with [branch] built from [rest] as [shape]'s [assemble] builds it.
       Proved by the laws of conjunction alone, in this process. *)
    fun rearrange existential body equation rest middle =
      if Term.aconv body middle then Thm.REFL body
      else
        let
          fun reorder conjunction =
            Drule.EQT_ELIM
              (Conv.AC_CONV (boolTheory.CONJ_ASSOC, boolTheory.CONJ_COMM)
                 (boolSyntax.mk_eq
                    (conjunction,
                     boolSyntax.mk_conj
                       (equation, boolSyntax.list_mk_conj rest))))
          fun clause n th = List.nth (Drule.CONJUNCTS th, n)
        in
          if existential then
            if null rest then
              (* [equation = equation /\ T] *)
              Thm.SYM (clause 1 (Thm.SPEC equation boolTheory.AND_CLAUSES))
            else reorder body
          else if boolSyntax.is_neg body then
            if null rest then
              (* [~equation = (equation ==> F)] *)
              Thm.SYM (clause 4 (Thm.SPEC equation boolTheory.IMP_CLAUSES))
            else
              let
                val others = boolSyntax.list_mk_conj rest
              in
                (* [~(equation /\ others) = (equation ==> ~others)] *)
                Thm.TRANS
                  (Thm.AP_TERM boolSyntax.negation
                     (reorder (boolSyntax.dest_neg body)))
                  (Thm.TRANS
                     (clause 0
                        (Drule.SPECL [equation, others]
                           boolTheory.DE_MORGAN_THM))
                     (Thm.SYM
                        (Drule.SPECL [equation, boolSyntax.mk_neg others]
                           boolTheory.IMP_DISJ_THM)))
              end
          else
            let
              val (antecedent, consequent) = boolSyntax.dest_imp body
            in
              (* [(equation /\ others ==> c) = (equation ==> others ==> c)] *)
              Thm.TRANS
                (Thm.AP_THM
                   (Thm.AP_TERM boolSyntax.implication (reorder antecedent))
                   consequent)
                (Thm.SYM
                   (Drule.SPECL
                      [equation, boolSyntax.list_mk_conj rest, consequent]
                      boolTheory.AND_IMP_INTRO))
            end
        end
    (* [tm = target], where [tm] quantifies [binders] over a matrix
       holding [equation], [e = C ps], [branch] is the matrix without it
       and [make tested] is [target].  Proving [tm = target] by cases
       itself could unwind an argument of [C] by another equation of the
       matrix ([n = f y] beside [e = C n]) on the left side only, and
       leave the sides different.  So the split is proved with the branch
       a variable [P], where [equation] is the only equation to unwind
       by, and [P] is then instantiated to the branch; [tm] is the
       instance's left side up to rearranging its matrix ([rearrange]).
       With [tests] (a nested pattern's), the split's branch is [tests]
       connected to [P], under the binders [inner] left in the branch,
       and is rearranged to [tested] once [P] is instantiated. *)
    fun prove_case existential binders equation rest branch tests inner
                   tested make e tm target =
      let
        val (connect, quantify, strip) =
          if existential then
            (boolSyntax.mk_conj, boolSyntax.list_mk_exists,
             boolSyntax.strip_exists)
          else
            (boolSyntax.mk_imp, boolSyntax.list_mk_forall,
             boolSyntax.strip_forall)
        val P = Term.variant (binders @ Term.free_varsl [tm, target])
          (Term.mk_var ("P", boolSyntax.list_mk_fun
                               (map Term.type_of binders, Type.bool)))
        val applied = Term.list_mk_comb (P, binders)
        fun connect_tests body =
          if null tests then body
          else connect (boolSyntax.list_mk_conj tests, body)
        val schema =
          prove_by_cases e (boolSyntax.mk_eq
            (quantify (binders, connect (equation, applied)),
             make (connect_tests applied)))
        val instance =
          Thm.INST [{redex = P, residue = Term.list_mk_abs (binders, branch)}]
            schema
        (* Both sides beta-normalised, so a redex [tm] holds already is
           reduced alike and never told apart from the instance's. *)
        val normalise = Conv.QCONV (Conv.REDEPTH_CONV Thm.BETA_CONV)
        val middle = connect (equation, branch)
        val expected =
          boolSyntax.mk_eq (quantify (binders, middle),
                            make (connect_tests branch))
        val instance =
          Thm.EQ_MP
            (Thm.TRANS (normalise (Thm.concl instance))
               (Thm.SYM (normalise expected)))
            instance
        val instance =
          if null tests then instance
          else
            let
              fun quantify_inner t =
                if null inner then t else quantify (inner, t)
              val quantify_eq =
                if existential then Drule.EXISTS_EQ else Drule.FORALL_EQ
              val bridge =
                List.foldr (fn (v, th) => quantify_eq v th)
                  (Thm.SYM (rearrange existential tested
                              (boolSyntax.list_mk_conj tests) rest
                              (connect_tests branch)))
                  inner
              val from = quantify_inner (connect_tests branch)
              fun replace t =
                if Term.aconv t from then Thm.TRANS (Thm.ALPHA t from) bridge
                else Conv.NO_CONV t
            in
              Conv.CONV_RULE (Conv.RAND_CONV (Conv.ONCE_DEPTH_CONV replace))
                instance
            end
        val body = #2 (strip tm)
        val rearranged =
          List.foldr (fn (v, th) =>
              (if existential then Drule.EXISTS_EQ else Drule.FORALL_EQ) v th)
            (rearrange existential body equation rest middle) binders
      in
        Thm.TRANS rearranged instance
      end
    (* The binders of [tm]'s prefix, its matrix, and how to rebuild a
       branch: [conjuncts] are the matrix's conjuncts that the equation
       is drawn from, [assemble rest] the branch from the others. *)
    fun shape tm =
      if boolSyntax.is_exists tm then
        let val (binders, body) = boolSyntax.strip_exists tm
        in
          SOME (binders, boolSyntax.strip_conj body,
                fn rest => if null rest then boolSyntax.T
                           else boolSyntax.list_mk_conj rest,
                boolSyntax.F, boolSyntax.list_mk_exists)
        end
      else if boolSyntax.is_forall tm then
        let val (binders, body) = boolSyntax.strip_forall tm
        in
          if boolSyntax.is_neg body then
            let val inner = boolSyntax.dest_neg body
            in
              SOME (binders, boolSyntax.strip_conj inner,
                    fn rest => if null rest then boolSyntax.F
                               else boolSyntax.mk_neg
                                      (boolSyntax.list_mk_conj rest),
                    boolSyntax.T, boolSyntax.list_mk_forall)
            end
          else if boolSyntax.is_imp_only body then
            let val (antecedent, consequent) = boolSyntax.dest_imp body
            in
              SOME (binders, boolSyntax.strip_conj antecedent,
                    fn rest => if null rest then consequent
                               else boolSyntax.mk_imp
                                      (boolSyntax.list_mk_conj rest,
                                       consequent),
                    boolSyntax.T, boolSyntax.list_mk_forall)
            end
          else NONE
        end
      else NONE
    val under_exists = Conv.STRIP_BINDER_CONV (SOME boolSyntax.existential)
    val under_forall = Conv.STRIP_BINDER_CONV (SOME boolSyntax.universal)
    fun matrix_conv tm =
      if boolSyntax.is_exists tm then under_exists
      else if boolSyntax.is_neg (#2 (boolSyntax.strip_forall tm)) then
        fn c => under_forall (Conv.RAND_CONV c)
      else fn c => under_forall (Conv.LAND_CONV c)
  in
    fun constructor_unwind_conv tm =
      case shape tm of
          NONE => raise Conv.UNCHANGED
        | SOME (binders, conjuncts, assemble, default, requantify) =>
            let
              val avoid = Term.free_vars tm
              val found =
                List.mapPartial (fn (index, conj) =>
                    Option.map (fn found => (index, found))
                      (constructor_equation avoid binders conj))
                  (Lib.enumerate 0 conjuncts)
              (* a flat match first: it unwinds without tests *)
              val (flat, nested) =
                List.partition (fn (_, (_, _, _, tests)) => null tests) found
            in
              case flat @ nested of
                 (index, (e, constructor, variables, tests)) :: _ =>
                   let
                     val (equation, rest) = split_at index conjuncts
                     val others =
                       List.filter (not o is_binder variables) binders
                     fun make body =
                       case_term e (constructor, variables)
                         (if null others then body
                          else requantify (others, body))
                         default
                     val branch = assemble rest
                     val tested = assemble (tests @ rest)
                   in
                     prove_case (boolSyntax.is_exists tm) binders equation
                       rest branch tests others tested make e tm
                       (make tested)
                   end
               | [] =>
                   if List.exists (pair_split_equation binders) conjuncts
                   then
                     matrix_conv tm
                       (first_conj_conv (pair_split_equation binders)
                          pair_split_conv) tm
                   else raise Conv.UNCHANGED
            end
  end

  local
    val x = Term.mk_var ("x", Type.alpha)
    val P = Term.mk_var ("P", Type.bool)
    fun entry name conv key =
      {name = name, trace = 1, key = SOME ([], key),
       conv = Lib.K (Lib.K conv)}
    fun both name conv =
      [entry name conv (boolSyntax.mk_exists (x, P)),
       entry name conv (boolSyntax.mk_forall (x, P))]
  in
    val constructor_unwind_ss =
      simpLib.SSFRAG
        {name = SOME "CONSTRUCTOR_UNWIND",
         convs = both "constructor_unwind_conv" constructor_unwind_conv,
         rewrs = [], filter = NONE, ac = [], dprocs = [], congs = []}
  end

  (* A binder the unwinding leaves quantified at the head of a case
     branch is lifted out of the case, so the prefix stays prenex for
     narrowing, which turns a quantifier under a case into a choice:

       case e of C xs => ?y. P xs y | D => Q
         becomes  ?y. case e of C xs => P xs y | D => Q

     since the other branches don't mention [y] and HOL types are
     nonempty; [!] alike.  Bottom-up, so the lifted quantifier reaches an
     enclosing case's branch head and is lifted from there too.  Each
     lift is proved by a case split on [e] of a schema with the branches
     as variables; a lift that fails leaves the case as it is.

     A case over literals, [literal_case (\v. ?y. P v y) e], has one
     branch: it becomes [?y. literal_case (\v. P v y) e], proved from
     [literal_case]'s definition. *)
  local
    (* a case constant applied to its scrutinee and one branch per
       constructor, no more *)
    fun case_parts tm =
      let
        val (constant, arguments) = boolSyntax.strip_comb tm
      in
        if Term.type_of tm = Type.bool andalso Term.is_const constant andalso
           not (null arguments) andalso
           (case Option.mapPartial (Lib.total TypeBasePure.case_const_of)
                   (Refute_TypeBase.fetch (Term.type_of (hd arguments))) of
              SOME case_const =>
                Term.same_const constant case_const andalso
                length arguments =
                  length (#1 (boolSyntax.strip_fun
                                (Term.type_of case_const)))
            | NONE => false)
        then SOME (constant, hd arguments, tl arguments)
        else NONE
      end
    fun leading_quantifier branch =
      let val body = #2 (boolSyntax.strip_abs branch)
      in boolSyntax.is_exists body orelse boolSyntax.is_forall body end
    (* lift the quantifier heading branch [index] *)
    fun lift_at (constant, e, branches) tm index =
      let
        val (xs, body) = boolSyntax.strip_abs (List.nth (branches, index))
        val (quantify, (y, _)) =
          if boolSyntax.is_exists body
          then (boolSyntax.mk_exists, boolSyntax.dest_exists body)
          else (boolSyntax.mk_forall, boolSyntax.dest_forall body)
        (* apart from the branch's own variables, which [y] may shadow *)
        val y = Term.variant xs y
        val ty = Term.type_of e
        val e' = Term.genvar ty
        val branches' = map (Term.genvar o Term.type_of) branches
        val P = Term.genvar
          (boolSyntax.list_mk_fun
             (map Term.type_of xs @ [Term.type_of y], Type.bool))
        val applied = Term.list_mk_comb (P, xs @ [y])
        fun case_with branch =
          Term.list_mk_comb (constant, e' ::
            Lib.mapi (fn i => fn b => if i = index then branch else b)
              branches')
        val schema =
          Tactical.prove
            (boolSyntax.mk_eq
               (case_with (Term.list_mk_abs (xs, quantify (y, applied))),
                quantify (y, case_with (Term.list_mk_abs (xs, applied)))),
             Tactical.THEN
               (Tactic.STRUCT_CASES_TAC
                  (Drule.ISPEC e' (Refute_TypeBase.nchotomy_of ty)),
                simpLib.SIMP_TAC
                  (simpLib.++ (boolSimps.bool_ss, simpLib.type_ssfrag ty))
                  []))
      in
        Conv.HO_REWR_CONV schema tm
      end
    (* lift [Q y] out of [literal_case (\v. Q y. P v y) e] *)
    fun lift_literal tm =
      let
        val (f, e) = boolSyntax.dest_literal_case tm
        val (v, body) = Term.dest_abs f
        val (quantify, (y, _)) =
          if boolSyntax.is_exists body
          then (boolSyntax.mk_exists, boolSyntax.dest_exists body)
          else (boolSyntax.mk_forall, boolSyntax.dest_forall body)
        val y = Term.variant [v] y
        val e' = Term.genvar (Term.type_of e)
        val P = Term.genvar
          (boolSyntax.list_mk_fun ([Term.type_of v, Term.type_of y],
                                  Type.bool))
        val applied = Term.list_mk_comb (P, [v, y])
        fun case_with body =
          boolSyntax.mk_literal_case (Term.mk_abs (v, body), e')
        (* both sides unfold [literal_case] to [Q y. P e y] *)
        val unfold =
          Conv.THENC (Conv.REWR_CONV boolTheory.literal_case_THM,
                      Thm.BETA_CONV)
        val schema =
          Thm.TRANS (unfold (case_with (quantify (y, applied))))
            (Thm.SYM (Conv.QUANT_CONV unfold
                        (quantify (y, case_with applied))))
      in
        Conv.HO_REWR_CONV schema tm
      end
    (* the first quantified branch whose lift succeeds *)
    fun lift tm =
      case case_parts tm of
          NONE =>
            if boolSyntax.is_literal_case tm andalso
               Term.type_of tm = Type.bool andalso
               leading_quantifier (#1 (boolSyntax.dest_literal_case tm))
            then lift_literal tm
                 handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
            else raise Conv.UNCHANGED
        | SOME (parts as (_, _, branches)) =>
            Lib.tryfind (lift_at parts tm)
              (List.filter
                 (fn i => leading_quantifier (List.nth (branches, i)))
                 (List.tabulate (length branches, Lib.I)))
            handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
    (* after a lift the case sits under the new binder, where the next
       branch's quantifier (or the next binder of [?y z. P]) is lifted *)
    fun lift_top tm =
      Conv.TRY_CONV (Conv.THENC (lift, Conv.BINDER_CONV lift_top)) tm
    fun lift_conv tm = Conv.THENC (Conv.SUB_CONV lift_conv, lift_top) tm
  in
    val lift_case_quantifiers_conv = lift_conv
  end

  val unwind_conv =
    Conv.THENC
      (simpLib.SIMP_CONV
         (simpLib.++ (simpLib.++ (pureSimps.pure_ss, boolSimps.UNWIND_ss),
                      constructor_unwind_ss))
         [pairTheory.PAIR_EQ, optionTheory.SOME_11],
       lift_case_quantifiers_conv)

  fun has_unexpanded_binder tm =
    if boolSyntax.is_forall tm orelse boolSyntax.is_exists tm orelse
       boolSyntax.is_select tm then
      true
    else if Term.is_abs tm then
      has_unexpanded_binder (Term.body tm)
    else if Term.is_comb tm then
      let
        val (left, right) = Term.dest_comb tm
      in
        has_unexpanded_binder left orelse has_unexpanded_binder right
      end
    else
      false

  (* Expanding a quantifier copies its body once
     per value, so quantifiers in a chain multiply the copies: the 31
     boolean variables that [pairTheory.EXISTS_PROD] makes of one
     existential over a 31-tuple would be 2^31 copies.  A quantifier is
     expanded only while the copies it makes, times those of the quantifiers
     around it, stay within [expansion_cap]; one past the cap is left for the
     model finder, which does not enumerate. *)
  val expansion_cap = 4096

  fun expand_quantifiers tm =
    let
      fun expand budget tm =
        if boolSyntax.is_forall tm then
          let
            val (variable, body) = boolSyntax.dest_forall tm
          in
            case Refute_Gen.enumerate (Term.type_of variable) of
                SOME values =>
                  if length values <= budget then
                    let val body = expand (budget div Int.max (1, length
                      values)) body
                    in
                      boolSyntax.list_mk_conj
                        (map (fn value => Term.subst
                          [{redex = variable, residue = value}] body)
                          values)
                    end
                  else boolSyntax.mk_forall (variable, expand budget body)
              | NONE => boolSyntax.mk_forall (variable, expand budget body)
          end
        else if boolSyntax.is_exists tm then
          let
            val (variable, body) = boolSyntax.dest_exists tm
          in
            case Refute_Gen.enumerate (Term.type_of variable) of
                SOME values =>
                  if length values <= budget then
                    let val body = expand (budget div Int.max (1, length
                      values)) body
                    in
                      boolSyntax.list_mk_disj
                        (map (fn value => Term.subst
                          [{redex = variable, residue = value}] body)
                          values)
                    end
                  else boolSyntax.mk_exists (variable, expand budget body)
              | NONE => boolSyntax.mk_exists (variable, expand budget body)
          end
        else if Term.is_comb tm then
          let
            val (left, right) = Term.dest_comb tm
          in
            Term.mk_comb (expand budget left, expand budget right)
          end
        else if Term.is_abs tm then
          let
            val (variable, body) = Term.dest_abs tm
          in
            Term.mk_abs (variable, expand budget body)
          end
        else
          tm
    in
      expand expansion_cap tm
    end

  (* The definition [finite_set_conv] unfolds a constant by, if no other
     constant is defined with it (mutually recursively): set further down,
     from [normalized_definition] and [theory_definition_group]. *)
  val set_definition : (term -> thm option) ref = ref (fn _ => NONE)

  (* [tm] rewritten by the equation of its head's [set_definition] that
     matches it, when no equation calls the head again: the one unfolding
     [finite_set_conv] and [finite_argument_conv] make. *)
  fun unfold_nonrecursive_conv tm =
    let
      fun ERR message =
        Feedback.mk_HOL_ERR "Refute_Core" "unfold_nonrecursive_conv" message
      val (head, _) = boolSyntax.strip_comb tm
      val _ = Term.is_const head orelse raise ERR "no constant to unfold"
      val definition =
        case Lib.total (!set_definition) head of
          SOME (SOME definition) => definition
        | _ => raise ERR "no definition to unfold"
      val equations =
        map Drule.SPEC_ALL (Drule.CONJUNCTS (Drule.SPEC_ALL definition))
      val _ =
        List.exists (fn equation =>
          Lib.can (HolKernel.find_term (Term.same_const head))
            (boolSyntax.rhs (Thm.concl equation))) equations andalso
        raise ERR "a recursive definition"
    in
      Conv.FIRST_CONV (map Conv.REWR_CONV equations) tm
    end

  (* A quantifier over the members of a set the goal or a non-recursive
     definition spells out, [!x. x IN S ==> P x] or [?x. x IN S /\ P x],
     is a finite conjunction or disjunction.  The native substrate
     represents a set by its characteristic function, so no run-time
     search can enumerate [S]: the expansion is syntactic.  [S] is followed
     through [{}], [INSERT], [set l], beta-redexes, [UNCURRY],
     [if]-[then]-[else] and datatype cases (the quantifier is distributed
     into each branch), and constants a non-recursive definition gives;
     anything else (a set variable, [UNIV], a set comprehension) fails, so
     a quantifier over it stays unexpanded and the gate still refuses it.
     A membership that is the first of a conjunction of guards, as a
     normalized definition folds them, is separated from the rest first. *)
  local
    fun ERR message = Feedback.mk_HOL_ERR "Refute_Core" "finite_set_conv"
      message
    (* how many definitions one expansion may unfold *)
    val unfold_limit = 32
    val curry_conv =
      Conv.REPEATC (Conv.REWR_CONV (Conv.GSYM boolTheory.AND_IMP_INTRO))
    val associate_conv =
      Conv.REPEATC (Conv.REWR_CONV (Conv.GSYM boolTheory.CONJ_ASSOC))
    (* [(x, S, B)] of [!x. x IN S ==> B] or [?x. x IN S /\ B] *)
    fun parts tm =
      let
        val (variable, body) =
          if boolSyntax.is_forall tm then boolSyntax.dest_forall tm
          else boolSyntax.dest_exists tm
        val (guard, rest) =
          if boolSyntax.is_forall tm then boolSyntax.dest_imp_only body
          else boolSyntax.dest_conj body
        val (element, set) = pred_setSyntax.dest_in guard
      in
        if Term.aconv element variable andalso
           not (Term.free_in variable set)
        then (variable, set, rest)
        else raise ERR "not a membership in a set without the bound variable"
      end
    fun set_conv conv =
      Conv.BINDER_CONV (Conv.LAND_CONV (Conv.RAND_CONV conv))
    fun under_abs conv tm =
      if Term.is_abs tm then Conv.ABS_CONV (under_abs conv) tm else conv tm
    (* [conv] on every argument of [tm]'s head but the first *)
    fun branches_conv conv tm =
      let
        fun last 0 = Conv.ALL_CONV
          | last k = Conv.THENC (Conv.RATOR_CONV (last (k - 1)),
                                 Conv.RAND_CONV conv)
      in
        last (length (#2 (boolSyntax.strip_comb tm)) - 1) tm
      end
    fun is_uncurry set =
      case boolSyntax.strip_comb set of
        (head, [_, _]) => Term.same_const head pairSyntax.uncurry_tm
      | _ => false
    (* [distribution] is [f (K ..) = K' .. (f ..) ..] for the [K] heading
       [set]: [COND_RAND], or a datatype's case distribution *)
    fun distribution set =
      if boolSyntax.is_cond set then SOME boolTheory.COND_RAND
      else if Refute_TypeBase.is_case set then
        let
          (* the scrutinee is the first argument; [dest_case] would also
             read the rows, and refuses one that is not an abstraction,
             such as a pair pattern's [UNCURRY] *)
          val ty = Term.type_of (hd (#2 (boolSyntax.strip_comb set)))
        in
          SOME (Prim_rec.prove_case_rand_thm
                  {case_def = Refute_TypeBase.case_def_of ty,
                   nchotomy = Refute_TypeBase.nchotomy_of ty})
        end
      else NONE
    fun expand budget tm =
      let
        val (variable, set, rest) = parts tm
        val forall = boolSyntax.is_forall tm
        fun again conv = Conv.THENC (set_conv conv, expand budget)
      in
        if pred_setSyntax.is_empty set then
          Conv.HO_REWR_CONV
            (if forall then refuteTheory.bounded_forall_in_empty
             else refuteTheory.bounded_exists_in_empty) tm
        else if pred_setSyntax.is_insert set then
          Conv.THENC
            (Conv.HO_REWR_CONV
               (if forall then pred_setTheory.FORALL_IN_INSERT
                else pred_setTheory.EXISTS_IN_INSERT),
             Conv.RAND_CONV (expand budget)) tm
        else if listSyntax.is_list_to_set set then
          (* [x IN set l] is [MEM x l] *)
          Conv.HO_REWR_CONV
            (if forall then refuteTheory.bounded_forall_mem
             else refuteTheory.bounded_exists_mem) tm
        else if Term.is_comb set andalso
                Term.is_abs (#1 (boolSyntax.strip_comb set)) then
          again Drule.LIST_BETA_CONV tm
        else if is_uncurry set then
          again (Conv.THENC
                   (Conv.REWR_CONV pairTheory.UNCURRY,
                    Conv.TRY_CONV (Conv.RATOR_CONV Thm.BETA_CONV))) tm
        else if boolSyntax.is_literal_case set then
          (* a case over literals: [literal_case f x] is [f x], a tree of
             [if]s once beta-reduced *)
          again (Conv.REWR_CONV boolTheory.literal_case_THM) tm
        else
          case distribution set of
            SOME theorem =>
              let
                val hole = Term.genvar (Term.type_of set)
                val guard = pred_setSyntax.mk_in (variable, hole)
                val predicate = Term.mk_abs (hole,
                  if forall then
                    boolSyntax.mk_forall (variable,
                      boolSyntax.mk_imp (guard, rest))
                  else
                    boolSyntax.mk_exists (variable,
                      boolSyntax.mk_conj (guard, rest)))
                val applied = Term.mk_comb (predicate, set)
                val generic = Drule.SPEC_ALL theorem
                val distributed = Drule.INST_TY_TERM
                  (Term.match_term (boolSyntax.lhs (Thm.concl generic))
                     applied) generic
                fun reduce t =
                  if Term.is_comb t andalso
                     Term.aconv (Term.rator t) predicate
                  then Thm.BETA_CONV t
                  else raise Conv.UNCHANGED
              in
                Conv.THENC
                  (Lib.K (Thm.TRANS (Thm.SYM (Thm.BETA_CONV applied))
                                    distributed),
                   Conv.THENC
                     (Conv.QCONV (Conv.DEPTH_CONV reduce),
                      branches_conv (under_abs (expand budget)))) tm
              end
          | NONE =>
              if budget > 0 then
                Conv.THENC (set_conv unfold_nonrecursive_conv,
                            expand (budget - 1)) tm
              else raise ERR "the unfolding limit is reached"
      end
  in
    fun finite_set_conv tm =
      let
        val shape =
          if boolSyntax.is_forall tm then curry_conv
          else if boolSyntax.is_exists tm then associate_conv
          else raise ERR "not a quantifier"
      in
        Conv.THENC (Conv.BINDER_CONV shape, expand unfold_limit) tm
      end
  end

  (* A predicate applied to a set the goal spells out, [separated {a; b}],
     whose definition quantifies over that argument: unfolded when that
     makes the quantifier finite, so that [finite_set_conv] can expand it.
     [normalize] is the bounded pass applied to the unfolded body; the
     unfolding is kept only if it changed that body, and [bounded_conv]'s
     guard keeps it only if no binder is left. *)
  fun finite_argument_conv normalize tm =
    let
      fun ERR message =
        Feedback.mk_HOL_ERR "Refute_Core" "finite_argument_conv" message
      fun is_literal set =
        pred_setSyntax.is_empty set orelse
        (pred_setSyntax.is_insert set andalso
         is_literal (#2 (pred_setSyntax.dest_insert set)))
      val (head, arguments) = boolSyntax.strip_comb tm
      (* a membership is no predicate to unfold, and looking its
         definition up would read all of bool's at every [x IN {..}] *)
      val _ =
        Term.type_of tm = Type.bool andalso Term.is_const head andalso
        not (Term.same_const head pred_setSyntax.in_tm) andalso
        List.exists is_literal arguments orelse
        raise ERR "no set literal argument"
      val unfolded = unfold_nonrecursive_conv tm
      val normalized = Conv.RIGHT_CONV_RULE normalize unfolded
    in
      if Term.aconv (boolSyntax.rhs (Thm.concl unfolded))
                    (boolSyntax.rhs (Thm.concl normalized))
      then raise ERR "the unfolded body is unchanged"
      else normalized
    end

  (* A bounded quantifier becomes a list search only when its body is
     left with no binder that [visible] still shows:
     [EVERY (\x. ?y:num. P x y) l] traps [?y] where no prenexing reaches
     it, and its extraction meets [@].  Bottom-up, so an inner bound is
     expanded before the guard looks at the outer one.
     [has_unexpanded_binder] looks through [?!]'s abstraction, so [?!] is
     refused on its own.  The same guard keeps a finite-set expansion
     ([finite_set_conv], [finite_argument_conv]), after the bounded pass
     has run on its result; these nest at most [depth] deep.  Without
     [numeric], only a set is expanded. *)
  fun bounded_conv_within numeric depth visible =
    let
      val rewrite = Ho_Rewrite.GEN_REWRITE_CONV Lib.I bounded_rewrites
      fun guarded conv tm =
        let
          val th = conv tm
          val body = boolSyntax.rhs (Thm.concl th)
        in
          if has_unexpanded_binder (visible body) orelse
             Lib.can (HolKernel.find_term boolSyntax.is_exists1) body
          then
            raise Feedback.mk_HOL_ERR "Refute_Core" "bounded_conv"
              "the body keeps a binder"
          else th
        end
      val inner =
        if depth <= 0 then Conv.ALL_CONV
        else
          Conv.QCONV
            (Conv.DEPTH_CONV
               (bounded_conv_within true (depth - 1) visible))
      val unfold =
        if depth <= 0 then
          fn _ => raise Feedback.mk_HOL_ERR "Refute_Core" "bounded_conv"
            "the unfolding depth is reached"
        else finite_argument_conv inner
      (* an inner quantifier whose set the expansion substituted, as in
         [?s. s IN {{0}} /\ ?x. x IN s /\ P x], is bounded only now *)
      val expand = Conv.THENC (finite_set_conv, inner)
    in
      Conv.FIRST_CONV
        ((if numeric then [guarded rewrite] else []) @
         [guarded expand, guarded unfold])
    end

  fun bounded_conv visible = bounded_conv_within true 8 visible

  (* The quantifiers are pulled into the prefix first, so that none is
     left inside a case split the unwinding makes; one under a
     disjunction is not pulled out, so it stays in the branch.  The
     unwinding comes before [bounded_conv], so that a bounded existential
     whose bound is not its first conjunct is unwound rather than turned
     into a list search over its bound.  The bounded rewrites run once
     the antecedents are folded, and again after the prenexing the
     unwinding may have enabled.  A quantifier over a finite set is
     expanded before any of this, while it still sits where the goal
     puts it: the prenexing would pull an inner binder out past it, or
     a conjunct in front of its membership guard. *)
  fun normal_pass visible tm =
    let
      val bounded = Conv.QCONV (Conv.DEPTH_CONV (bounded_conv visible))
      val sets =
        Conv.QCONV (Conv.DEPTH_CONV (bounded_conv_within false 8 visible))
    in
      Conv.EVERY_CONV
        [sets,
         Ho_Rewrite.REWRITE_CONV prenex_rewrites,
         Conv.STRIP_BINDER_CONV (SOME boolSyntax.universal) unwind_conv,
         bounded,
         (* built per call, so that implicit rewrites registered
            after this module loaded count *)
         Ho_Rewrite.REWRITE_CONV prenex_rewrites,
         bounded] tm
    end

  (* Narrowing and the certificates search a prenex form, so no binder
     may stay inside a list search.  An instance's goal, which exhaustive
     and random search test, keeps a list search whose binders
     [expand_quantifiers] enumerates ([EVERY (\x. ?b:bool. P x b) l]), as
     [rebuild_instance] expands them. *)
  fun normal_conv_with visible =
    Conv.QCONV (Conv.REPEATC (Conv.CHANGED_CONV (normal_pass visible)))
  val normal_conv = normal_conv_with Lib.I
  val instance_conv = normal_conv_with expand_quantifiers

  fun normalize_with conv tm =
    #2 (boolSyntax.dest_eq (Thm.concl (conv tm)))
    handle Interrupt => raise Interrupt
         | _ => tm

  val normalize = normalize_with normal_conv

  (* Optional literal support returns the constants that still need an
     evaluator; SOME [] denotes an already-decided value. *)
  val literal_constants = Refute_Session.state "literal_constants"
    (fn (_ : term) => NONE : term list option)

  fun register_literal_constants classify =
    Refute_Session.publish literal_constants (fn _ => classify)

  fun term_constants tm =
    let
      val classify = Refute_Session.read literal_constants
      fun add (constant, seen) =
        if List.exists (fn old => Term.same_const old constant) seen
        then seen else constant :: seen
      fun collect seen tm =
        if Literal.is_literal tm then seen
        else case classify tm of
            SOME constants => List.foldl add seen constants
          | NONE => collect_term seen tm
      and collect_term seen tm =
        if Term.is_const tm then add (tm, seen)
        else if Term.is_comb tm then
          let
            val (left, right) = Term.dest_comb tm
          in
            collect (collect seen left) right
          end
        else if Term.is_abs tm then
          collect seen (Term.body tm)
        else
          seen
    in
      collect [] tm
    end

  (* [{}] is a value, as a datatype constructor is, so the compset keys
     no rule on it.  [INSERT] has [INSERT_CONV], and [FEMPTY]/[FUPDATE]
     are family constructors.  Integers are built from [&] the same way:
     [&n] over a numeral is a literal the integer rules evaluate, and
     native code compiles [&] as the identity ([Refute_Extract]). *)
  val data_constants = [pred_setSyntax.empty_tm, intSyntax.int_injection]

  (* Bounded quantifiers inside a definition's right-hand side, read the
     same way by extraction and by [definition_closure] below.
     [normalize] rewrites a goal's bounded quantifiers into
     list searches, but a definition's equations reach the clause compiler
     as [DefnBase] presents them, so [!x. MEM x l ==> P x] in a body
     compiled through [FORALL_DEF] as a function equality.  The same
     rewrites are applied to each equation's right side here, after
     currying the antecedents ([a /\ b ==> c] to [a ==> b ==> c]) and
     pushing a binder past the antecedents and conjuncts that do not
     mention it, so that [!x y. MEM x l /\ MEM y (f x) ==> P] becomes
     [!x. MEM x l ==> !y. MEM y (f x) ==> P] before the bound of each
     binder is read.  The two-index shape [!i j. i < j ==> j < n ==> P i j]
     is a nested count, [refuteTheory.forall_lt_lt_count_list].  Patterns
     on the left side are untouched. *)
  fun definition_body_conv tm =
    let
      fun pass theorems = Ho_Rewrite.REWRITE_CONV theorems
    in
      (* Curried first: the pair lemma needs [i < j] and [j < n] as
         separate antecedents, and an interval rule applied to the raw
         conjunction would consume the inner binder and leave [!i] with
         no bound.  The bounded rules run on the curried form, where
         [n < e ==> P n] takes any P, then again refolded, where the
         interval shapes are conjunctions. *)
      Conv.EVERY_CONV
        [pass [Conv.GSYM boolTheory.AND_IMP_INTRO],
         pass [refuteTheory.forall_lt_lt_count_list],
         pass [boolTheory.RIGHT_FORALL_IMP_THM,
               boolTheory.RIGHT_EXISTS_AND_THM],
         pass bounded_rewrites,
         pass [boolTheory.AND_IMP_INTRO],
         pass bounded_rewrites] tm
    end

  (* Only a right side with a quantifier is rewritten; any other equation
     stays as [DefnBase] presents it. *)
  fun normalize_definition theorem =
    let
      fun quantified tm =
        boolSyntax.is_forall tm orelse boolSyntax.is_exists tm
      fun rhs_of tm =
        case Lib.total boolSyntax.dest_eq tm of
            SOME (_, right) => right
          | NONE => boolSyntax.T
      fun equations tm =
        if boolSyntax.is_forall tm then
          Conv.STRIP_QUANT_CONV equations tm
        else if boolSyntax.is_conj tm then
          Conv.BINOP_CONV equations tm
        else if Lib.can (HolKernel.find_term quantified) (rhs_of tm) then
          Conv.RAND_CONV definition_body_conv tm
        else Conv.ALL_CONV tm
    in
      Conv.CONV_RULE (Conv.QCONV equations) theorem
    end

  type constant_key = string * string

  fun constant_key constant =
    let val {Name, Thy, ...} = Term.dest_thy_const constant
    in (Name, Thy) end

  fun executable_keys compset =
    List.foldl (fn ((key, transforms), keys) =>
      if null transforms then keys else Redblackset.add (keys, key))
      (Redblackset.empty
        (Portable.pair_compare (String.compare, String.compare)))
      (computeLib.listItems compset)

  (* The definitions of [constant] in the theory
     that created it, oldest first, at their own types and cut to the
     conjuncts headed by [constant]: what [Definition.new_definition] and
     [Prim_rec.new_recursive_definition] leave there without adding the
     constant to [DefnBase] or the compset.  A recursive definition with
     no termination proof has only its [WFREC] primitive there, which
     nothing evaluates, so none. *)
  fun stored_theory_entries constant =
    let
      val {Name, Thy, ...} = Term.dest_thy_const constant
      val entries =
        (* A script run with [hol run] has no current theory. *)
        if Lib.total Theory.current_theory () = SOME Thy then
          Theory.current_definitions ()
        else DB.definitions Thy
      fun is_primitive equation =
        case Lib.total Term.dest_thy_const (#1 (boolSyntax.strip_comb
               (boolSyntax.rhs (#2 (boolSyntax.strip_forall
                  (Thm.concl equation)))))) of
          SOME {Name = "WFREC", Thy = "relation", ...} => true
        | _ => false
      fun usable (_, theorem) =
        if not (Theory.uptodate_thm theorem) then NONE
        else
          let
            val equations = DefnBase.defn_eqns theorem
              handle DefnBase.nonstdform => []
          in
            if List.exists (fn (key, _) => key = {Name = Name, Thy = Thy})
                 equations andalso
               not (List.exists (is_primitive o #2) equations)
            then SOME equations
            else NONE
          end
    in
      List.mapPartial usable entries
    end

  (* Executable equations read in place of a constant's theory
     definition, which nothing evaluates: [OWHILE_def] reads [?] and
     [LEAST].  Only Refute's own evaluation reads them; added to the
     global compset, [OWHILE_THM] would make [EVAL] loop on a symbolic or
     non-ending loop. *)
  val executable_equations =
    [({Name = "OWHILE", Thy = "While"}, "OWHILE_THM")]

  fun theory_entries constant =
    let
      val {Name, Thy, ...} = Term.dest_thy_const constant
      val key = {Name = Name, Thy = Thy}
    in
      case Lib.assoc1 key executable_equations of
        SOME (_, name) => [[(key, DB.fetch Thy name)]]
      | NONE => stored_theory_entries constant
    end

  (* The executable equations of the theories loaded; evaluation adds them
     to its own compset ([Refute_Cert.default_compset]), so a constant
     reached through a compset rule (a [Define]d wrapper) evaluates too. *)
  fun executable_equation_theorems () =
    List.mapPartial (fn ({Thy, ...}, name) => Lib.total (DB.fetch Thy) name)
      executable_equations

  fun theory_definitions constant =
    let val {Name, Thy, ...} = Term.dest_thy_const constant
    in
      map (fn equations =>
             Drule.LIST_CONJ (map #2 (List.filter
               (fn (key, _) => key = {Name = Name, Thy = Thy}) equations)))
        (theory_entries constant)
    end

  (* The constants the theorem behind [theory_definition constant] defines
     together with [constant], at its type instance: those that call it
     and that it calls, through that theorem's equations.  A
     [Prim_rec.new_recursive_definition] over a mutually recursive
     datatype defines several at once; one that neither calls the other
     is compiled on its own. *)
  fun theory_definition_group constant =
    case theory_entries constant of
      [] => [constant]
    | entries =>
        let
          val equations =
            map (#2 o boolSyntax.strip_forall o Thm.concl o #2)
              (List.last entries)
          fun head equation =
            #1 (boolSyntax.strip_comb (boolSyntax.lhs equation))
          fun member c = List.exists (Term.same_const c)
          val heads = List.foldl (fn (equation, heads) =>
              if member (head equation) heads then heads
              else heads @ [head equation]) [] equations
          fun calls c =
            List.filter (fn h => List.exists (fn equation =>
                Term.same_const c (head equation) andalso
                Lib.can (HolKernel.find_term (Term.same_const h))
                  (boolSyntax.rhs equation)) equations) heads
          fun reach seen [] = seen
            | reach seen (c :: rest) =
                if member c seen then reach seen rest
                else reach (c :: seen) (calls c @ rest)
          val generic = valOf (List.find (Term.same_const constant) heads)
          val called = reach [] [generic]
          val group = List.filter (fn h =>
              member h called andalso member generic (reach [] [h])) heads
          val theta =
            Type.match_type (Term.type_of generic) (Term.type_of constant)
        in
          map (Term.inst theta) group
        end

  fun theory_definition constant =
    case theory_definitions constant of
      [] => NONE
    | definitions => SOME (List.last definitions)

  (* [theory_definition] and its normalization, kept per constant until a
     theory changes.  Finding a constant's definition reads every definition
     of its theory ([theory_entries]), a quarter of a second on a large one,
     and evaluation asks for the same constants for every candidate
     ([Refute_Cert.default_compset]).  The definition depends only on the
     constant's name and theory and on the theories, so it is session state: a
     restored context brings back the entries made in it, and a pinned proof's
     entries stay in its pin.  Normalizing also reads the implicit rewrites,
     so a normalized theorem is reused only under the same set, and is redone
     from the stored one otherwise.  A lookup that began before a theory
     changed is not stored. *)
  local
    type entry =
      {stored : thm option, rewrites : thm list, normalized : thm option}
    type table =
      {generation : unit ref,
       entries : (constant_key, entry) Redblackmap.dict}
    fun empty () : table =
      {generation = ref (),
       entries = Redblackmap.mkDict
         (Portable.pair_compare (String.compare, String.compare))}
    val table = Refute_Session.state "theory_definitions" (empty ())
    val _ = Theory.register_hook ("Refute_Core.normalized_definition",
      fn _ => Refute_Session.publish table (fn _ => empty ()))
  in
    fun normalized_definition constant =
      let
        val key = constant_key constant
        val {generation, entries} = Refute_Session.read table
        val rewrites = Ho_Rewrite.implicit_rewrites ()
        fun keep stored =
          let
            val normalized = Option.map normalize_definition stored
            val entry =
              {stored = stored, rewrites = rewrites, normalized = normalized}
          in
            Refute_Session.update table (fn current : table =>
              if #generation current = generation then
                {generation = generation,
                 entries = Redblackmap.insert (#entries current, key, entry)}
              else current);
            normalized
          end
      in
        case Redblackmap.peek (entries, key) of
          SOME (entry : entry) =>
            if PolyML.pointerEq (#rewrites entry, rewrites) then
              #normalized entry
            else keep (#stored entry)
        | NONE => keep (theory_definition constant)
      end
  end

  val _ = set_definition := (fn constant =>
    case normalized_definition constant of
      NONE => NONE
    | SOME definition =>
        (case theory_definition_group constant of
           [_] => SOME definition
         | _ => NONE))

  (* The constants [terms] reach that [known]
     doesn't hold: those with a theory definition ([defined], with
     [definitions]), whose right sides are followed in turn, and those
     with none ([missing]).  A definition is read as extraction reads it,
     its bounded quantifiers rewritten ([normalize_definition]), so a
     binder left on a right side is one nothing bounds.  [known] holds the
     compset's keys, so a
     constant evaluation already reduces is never unfolded.  The binders
     are never unfolded either: [bool] defines [!] as [\P. P = \x. T],
     which nothing evaluates, and the search handles them itself. *)
  fun definition_closure known terms =
    let
      val binders =
        [boolSyntax.universal, boolSyntax.existential, boolSyntax.exists1,
         boolSyntax.select]
      fun definition constant =
        if List.exists (fn binder => Term.same_const binder constant) binders
        then NONE
        else normalized_definition constant
      fun executable constant =
        Refute_TypeBase.is_constructor constant orelse
        List.exists (fn data => Term.same_const data constant)
          data_constants orelse
        Refute_Gen.is_family_constructor constant
      fun right_constants theorem =
        List.concat (map (term_constants o boolSyntax.rhs o #2 o
                          boolSyntax.strip_forall)
                       (boolSyntax.strip_conj (Thm.concl theorem)))
      fun visit (constant, state as (seen, defined, definitions, missing)) =
        if Redblackset.member (seen, constant_key constant) orelse
           executable constant then state
        else
          let val seen = Redblackset.add (seen, constant_key constant)
          in
            case definition constant of
              SOME theorem =>
                List.foldl visit
                  (seen, constant :: defined, theorem :: definitions, missing)
                  (right_constants theorem)
            | NONE => (seen, defined, definitions, constant :: missing)
          end
      val (_, defined, definitions, missing) =
        List.foldl visit (known, [], [], [])
          (List.concat (map term_constants terms))
    in
      {defined = List.rev defined, definitions = List.rev definitions,
       missing = List.rev missing}
    end

  fun nonexecutable_constants terms =
    #missing (definition_closure
      (executable_keys (computeLib.the_compset ())) terms)

  fun show_constants constants =
    String.concatWith ", "
      (Listsort.sort String.compare
        (map Parse.term_to_string constants))

  (* A type variable in the index position of a [cart] - the width slot of
     a machine word - cannot take an [rf] carrier: nothing computes
     [dimindex (:rf1)], so every substrate declines.  Such a variable is
     instantiated to an fcp numeral type instead.  Index occurrence wins
     over a value-position occurrence of the same variable. *)
  fun width_type_vars tys =
    let
      fun collect (ty, found) =
        let
          val found =
            case Lib.total fcpSyntax.dest_cart_type ty of
                SOME (_, index_ty) =>
                  Lib.union (Type.type_vars index_ty) found
              | NONE => found
        in
          List.foldl collect found
            (#2 (Type.dest_type ty) handle Feedback.HOL_ERR _ => [])
        end
    in
      List.foldl collect [] tys
    end

  fun monomorphic_types qc =
    if #finite_types qc then
      List.tabulate (#finite_type_size qc,
        fn index => Refute_Util.rf_type (index + 1))
    else
      #default_type qc

  fun add_equation_eval_terms goal evals =
    let
      val (_, conclusion) = boolSyntax.strip_imp goal
    in
      case Lib.total boolSyntax.dest_eq conclusion of
          SOME (left, right) =>
            if Term.is_var left orelse Term.is_var right then evals
            else evals @ [left, right]
        | NONE => evals
    end

  fun instance_size_matters goal =
    List.exists (fn variable =>
      not (Option.isSome (Refute_Gen.enumerate (Term.type_of variable))))
      (Term.free_vars_lr goal)

  (* A syntactic executability scan, not a claim about what testing does
     at a concrete value. *)
  fun compute_qc_gate goal evals =
    let
      val binders_remain = has_unexpanded_binder goal
      val constants =
        if binders_remain then []
        else nonexecutable_constants (goal :: evals)
    in
      if binders_remain then SOME ["not executable: unexpanded binder"]
      else if null constants then NONE
      else SOME ["not executable: " ^ show_constants constants]
    end

  (* Normalise [raw_goal] into an instance goal and derive the fields that
     depend on it.  Shared by [make_instance] and [Refute_QC]'s
     [use_subtype] transform, so a transported goal gets the same
     simplification as its hand-written equivalent. *)
  fun rebuild_instance {original, raw_goal, evals_for, card, transport} =
    let
      val goal = expand_quantifiers
        (strip_outer_forall_body (normalize_with instance_conv raw_goal))
      val evals = evals_for goal
    in
      {original = original, goal = goal,
       qc_gate = compute_qc_gate goal evals, evals = evals, card = card,
       size_matters = instance_size_matters goal,
       transport = transport} : instance
    end

  type preprocessed_forms =
    {mono_instances : instance list, poly_original : instance list}

  (* Installed by [Refute_QC] at load time with the [use_subtype] rewrite:
     [Refute_ModelFinder_HOL] owns the typedef harvest the transform needs
     and already depends on this structure, so [Refute_Core] cannot call
     into it directly; the transform is threaded in as a callback instead,
     on the same precedent as [register_backend] below.  Applied only to
     [MonoInstances] instances, in [preprocess_forms]; [PolyOriginal]
     instances (the model finder's input) never reach it. *)
  val mono_instance_transform =
    Refute_Session.state "mono_instance_transform"
      (fn (_ : config) => fn (instance : instance) => instance)

  fun register_mono_instance_transform f =
    Refute_Session.publish mono_instance_transform (fn _ => f)

  (* A configuration error diagnosed while building the instances, e.g. an
     [upd_instantiate] pin naming a type variable absent from the goal.
     Its own exception, on the [Refute_Gen.NoGenerator] precedent, so the
     handler in [attempt] can render one clean line instead of letting it
     fall to the generic [exception_reason] dump. *)
  exception InstantiateError of string

  fun preprocess_forms (cfg : config) (problem : problem) =
    let
      val assumptions =
        if #no_assms cfg then [] else #assumptions problem
      val unrenamed_goal =
        boolSyntax.list_mk_imp (assumptions, #goal problem)
      val unrenamed_evals = #evals problem @ #evals cfg
      (* `_` is the shared model/narrowing marker.  Vary a colliding user
         free once for every backend, before any marker can be introduced. *)
      val (renamed, _) = Refute_ModelFinder_Names.rename_irrelevant_collisions
        (unrenamed_goal :: unrenamed_evals)
      val original_goal = hd renamed
      val input_evals = tl renamed
      val types = monomorphic_types (#qc cfg)
      val input_terms = original_goal :: input_evals
      val tyvars = Lib.U (map Term.type_vars_in_term input_terms)
      val width_vars = width_type_vars
        (map Term.type_of
          (List.concat (map (HolKernel.find_terms (Lib.K true)) input_terms)))
      val widths = #widths cfg
      val instantiate = #instantiate (#qc cfg)
      fun instantiate_error message = raise InstantiateError message
      val () = List.app (fn (NONE, _) => ()
                 | (SOME tyvar, _) =>
                     if Lib.mem tyvar tyvars then ()
                     else instantiate_error
                       ("type variable " ^ Parse.type_to_string tyvar ^
                        " does not occur in the goal")) instantiate
      (* [Refute_ModelFinder_Util.double_lookup] is the same SOME-then-NONE
         shape, but does not fit: its NONE branch is unconditional, and a
         width variable must never take the NONE fallback (see
         [resolved_pin] below), which needs a guard double_lookup has no
         room for. *)
      fun instantiate_lookup tyvar =
        case List.find (fn (SOME key, _) => Refute_Util.same_type key tyvar
                          | (NONE, _) => false) instantiate of
            SOME (_, pin) => SOME pin
          | NONE =>
              if Lib.mem tyvar width_vars then NONE
              else Option.map #2
                (List.find (fn (NONE, _) => true | _ => false) instantiate)
      (* Resolved once per tyvar, independently of [card]: a pin never
         varies across instances, so this also catches a malformed width
         pin before any instance is built. *)
      fun resolved_pin tyvar =
        case instantiate_lookup tyvar of
            NONE => NONE
          | SOME pin =>
              if Lib.mem tyvar width_vars andalso
                 not (fcpSyntax.is_numeric_type pin) then
                instantiate_error
                  ("width type variable " ^ Parse.type_to_string tyvar ^
                   " must be pinned to a concrete word-width type " ^
                   "(:1, :2, ...), not " ^ Parse.type_to_string pin)
              else SOME pin
      val pin_table = List.mapPartial
        (fn tyvar => Option.map (fn pin => (tyvar, pin)) (resolved_pin tyvar))
        tyvars
      val pinned_vars = map #1 pin_table
      val unpinned_tyvars =
        List.filter (fn tyvar => not (Lib.mem tyvar pinned_vars)) tyvars
      val unpinned_width_vars =
        List.filter (fn tyvar => Lib.mem tyvar unpinned_tyvars) width_vars
      val unpinned_carrier_vars =
        List.filter (fn tyvar => not (Lib.mem tyvar width_vars))
          unpinned_tyvars
      fun make_instance card theta =
        let val original = Term.inst theta original_goal
        in
          rebuild_instance
            {original = original,
             raw_goal = strip_outer_forall_body original,
             evals_for = fn goal => add_equation_eval_terms goal
               (map (Term.inst theta) input_evals),
             card = card, transport = []}
        end
      (* One replacement interprets every *unpinned* type variable at once
         (see [upd_instantiate]), so [card] is the index of the single
         carrier/width pair the instance uses for them.  That identity is
         what lets [Refute_QC.schedule] order work by [card + size] and
         lets every report name the cardinality it tested.  Interpreting
         the variables independently would instead normalize
         [finite_type_size] raised to the number of type variables
         instances before any backend runs, and leave [card] a bare
         dispatch index.  For the same reason the two roles are paired by
         clamped index rather than crossed.  A pinned variable is fixed to
         its own type in every instance and never participates in this
         indexing; a fully pinned goal ([unpinned_tyvars] empty) therefore
         collapses to exactly one instance -- unless the goal has a
         symbolic word width, since [NONE] never pins one (see
         [instantiate_lookup]), so an otherwise fully-[SOME]-pinned goal
         with an unpinned width variable still varies over [widths]. *)
      val instance_count =
        if null unpinned_tyvars then 1
        else if null unpinned_carrier_vars then length widths
        else if null unpinned_width_vars then length types
        else Int.max (length types, length widths)
      fun monomorphic_instance card =
        let
          (* Thunked, not [val]: a fully pinned goal needs no carrier or
             width lookup at all, and both are forced only for an unpinned
             type variable.  [types] and [widths] are nonempty
             ([validate_qc_config], [upd_widths]), so neither [List.nth]
             can raise. *)
          fun carrier () = List.nth (types, Int.min (card, length types) - 1)
          fun width () = fcpSyntax.mk_int_numeric_type
            (List.nth (widths, Int.min (card, length widths) - 1))
          fun residue tyvar =
            case List.find (fn (pinned, _) => Refute_Util.same_type pinned
                              tyvar) pin_table of
                SOME (_, pin) => pin
              | NONE => if Lib.mem tyvar width_vars then width ()
                        else carrier ()
        in
          make_instance card
            (map (fn tyvar => {redex = tyvar, residue = residue tyvar})
               tyvars)
        end
      val raw_mono_instances =
        if null tyvars then [make_instance 1 []]
        else
          List.tabulate (instance_count, fn index =>
            monomorphic_instance (index + 1))
      (* A monomorphic goal hands both forms the same instance list, read
         off [raw_mono_instances] before the [use_subtype] transform: the
         model finder handles typedefs natively and must never see the
         rewrite, so [poly_original] keeps the untransported goal. *)
      val poly_original =
        if null tyvars then raw_mono_instances else [make_instance 0 []]
      val mono_instances =
        map (Refute_Session.read mono_instance_transform cfg)
          raw_mono_instances
    in
      {mono_instances = mono_instances, poly_original = poly_original}
    end

  fun instances_for_form MonoInstances
        ({mono_instances, ...} : preprocessed_forms) = mono_instances
    | instances_for_form PolyOriginal {poly_original, ...} = poly_original

  (* Exhausting the finitely many monomorphic QC proxies does not exhaust a
     polymorphic HOL type.  Keep that miss bounds-relative at the common
     backend boundary, before it can become a decisive whole-space result. *)
  fun forms_are_polymorphic
        ({poly_original, ...} : preprocessed_forms) =
    List.exists (fn (instance : instance) =>
      List.exists (not o null o Term.type_vars_in_term)
        (#original instance :: #evals instance)) poly_original

  fun preserve_polymorphic_bounds (backend : backend)
        (forms : preprocessed_forms)
        (instances : instance list) result =
    case (#input backend, forms_are_polymorphic forms, result) of
        (MonoInstances, true, NoCounterexample) =>
          let
            val cards = map (Int.toString o #card) instances
          in
            Unknown
              ["polymorphic search covered only configured monomorphic " ^
               "proxies" ^
               (if null cards then ""
                else " at indices " ^
                  String.concatWith ", " cards)]
          end
      | _ => result

  structure Private = struct
    val {get = trace_level, flag = trace, ...} =
      HOLFlags.create_trace ({group = "Refute", name = "trace"},
                             {initial = 1, max = 4})

    fun enabled level = trace_level () >= level

    (* Backends trace from their own workers, so two of them can be inside
       [HOL_MESG] at once.  [Feedback.MESG_outstream] is a plain callback
       and a consumer accumulating into a ref -- which is what the hook
       invites -- silently loses one of two concurrent updates.  Refute
       owns the worker pool, so it owns delivering one whole message at a
       time.  Every emission reachable from a backend goes through [emit];
       [warn] is its [HOL_WARNING] counterpart. *)
    val message_mutex = Mutex.mutex ()

    fun emit send =
      Multithreading.synchronized "Refute message output" message_mutex send

    fun say level message =
      if enabled level then emit (fn () => Feedback.HOL_MESG message)
      else ()

    fun warn origin function message =
      emit (fn () => Feedback.HOL_WARNING origin function message)

    (* Counted whatever the trace level, so a quiet caller can read it: a
       model the encoding rates Genuine that kernel evaluation refutes can
       only come from an unsound encoding. *)
    val refuted = ref 0
    val refuted_lock = Mutex.mutex ()

    fun count_refuted_model () =
      (Mutex.lock refuted_lock;
       refuted := !refuted + 1;
       Mutex.unlock refuted_lock)

    fun refuted_models () = !refuted

    fun expectation_to_string NoExpectation = "NoExpectation"
      | expectation_to_string ExpectNone = "ExpectNone"
      | expectation_to_string ExpectUnknown = "ExpectUnknown"
      | expectation_to_string ExpectCex = "ExpectCex"
      | expectation_to_string ExpectModel = "ExpectModel"
      | expectation_to_string ExpectNoModel = "ExpectNoModel"
      | expectation_to_string ExpectGenuine = "ExpectGenuine"
      | expectation_to_string ExpectQuasiGenuine =
          "ExpectQuasiGenuine"
      | expectation_to_string ExpectPotential = "ExpectPotential"

    fun substrate_to_string Auto = "Auto"
      | substrate_to_string Compute = "Compute"
      | substrate_to_string NativeSML = "NativeSML"

    fun bound_mode_to_string FixedBound = "FixedBound"
      | bound_mode_to_string IterativeDeepening = "IterativeDeepening"

    fun option_to_string f NONE = "NONE"
      | option_to_string f (SOME x) = "SOME " ^ f x
  end

  fun show_config () =
    let
      val {timeout, backend_timeouts, backends, sequential, genuine_only,
           abort_potential,
           quiet, no_assms, evals, expect, max_counterexamples, tag, widths,
           qc, mf} =
        config_of (Context.snapshot ())
      val q = qc
      val m = mf
      val show = Private.say 1
      val types = String.concatWith ", " (map Parse.type_to_string
        (#default_type q))
      fun list_to_string f values =
        "[" ^ String.concatWith ", " (map f values) ^ "]"
      val ints = list_to_string Int.toString
      val strings = list_to_string (fn value => "\"" ^ value ^ "\"")
      val terms = list_to_string Parse.term_to_string
      fun assignments key_to_string value_to_string rows =
        list_to_string
          (fn (key, value) =>
            Private.option_to_string key_to_string key ^ " => " ^
              value_to_string value)
          rows
      val type_ints = assignments Parse.type_to_string ints
      val term_ints = assignments Parse.term_to_string ints
      val type_bools = assignments Parse.type_to_string
        (Private.option_to_string Bool.toString)
      val term_bools = assignments Parse.term_to_string
        (Private.option_to_string Bool.toString)
      val type_strings = assignments Parse.type_to_string strings
      val type_types = assignments Parse.type_to_string Parse.type_to_string
      fun optional_terms NONE = "NONE"
        | optional_terms (SOME values) = "SOME " ^ terms values
    in
      List.app show
        [ "timeout = " ^ Real.toString timeout ^ "\n",
          "backend_timeouts = " ^ list_to_string (fn (name, value) =>
            name ^ " => " ^ Real.toString value) backend_timeouts ^ "\n",
          "backends = " ^ Private.option_to_string
            (String.concatWith ", ") backends ^ "\n",
          "sequential = " ^ Bool.toString sequential ^ "\n",
          "genuine_only = " ^ Bool.toString genuine_only ^ "\n",
          "abort_potential = " ^ Bool.toString abort_potential ^ "\n",
          "quiet = " ^ Bool.toString quiet ^ "\n",
          "no_assms = " ^ Bool.toString no_assms ^ "\n",
          "evals = " ^ Int.toString (length evals) ^ " terms\n",
          "expect = " ^ Private.expectation_to_string expect ^ "\n",
          "max_counterexamples = " ^ Int.toString max_counterexamples ^ "\n",
          "tag = " ^ tag ^ "\n",
          "widths = " ^ ints widths ^ "\n",
          "size = " ^ Int.toString (#size q) ^ "\n",
          "size_mode = " ^ Private.bound_mode_to_string (#size_mode q) ^
            "\n",
          "iterations = " ^ Int.toString (#iterations q) ^ "\n",
          "depth = " ^ Int.toString (#depth q) ^ "\n",
          "max_steps = " ^ Int.toString (#max_steps q) ^ "\n",
          "finite_types = " ^ Bool.toString (#finite_types q) ^
            "\n",
          "finite_type_size = " ^ Int.toString (#finite_type_size q) ^
            "\n",
          "default_type = " ^ types ^ "\n",
          "instantiate = " ^ type_types (#instantiate q) ^ "\n",
          "substrate = " ^ Private.substrate_to_string (#substrate q) ^
            "\n",
          "seed = " ^ Private.option_to_string Int.toString (#seed q) ^
            "\n",
          "allow_existentials = " ^
            Bool.toString (#allow_existentials q) ^ "\n",
          "finite_functions = " ^
            Bool.toString (#finite_functions q) ^ "\n",
          "certify = " ^ Bool.toString (#certify q) ^ "\n",
          "smart_quantifier = " ^
            Bool.toString (#smart_quantifier q) ^ "\n",
          "smart_generators = " ^
            Bool.toString (#smart_generators q) ^ "\n",
          "optimise_equality = " ^
            Bool.toString (#optimise_equality q) ^ "\n",
          "reorder_premises = " ^
            Bool.toString (#reorder_premises q) ^ "\n",
          "use_subtype = " ^ Bool.toString (#use_subtype q) ^ "\n",
          "allow_function_inversion = " ^
            Bool.toString (#allow_function_inversion q) ^ "\n",
          "mf.card = " ^ type_ints (#card m) ^ "\n",
          "mf.card_mode = " ^
            Private.bound_mode_to_string (#card_mode m) ^ "\n",
          "mf.max = " ^ term_ints (#max m) ^ "\n",
          "mf.mono = " ^ type_bools (#mono m) ^ "\n",
          "mf.wf = " ^ term_bools (#wf m) ^ "\n",
          "mf.sat_solver = " ^ #sat_solver m ^ "\n",
          "mf.batch_size = " ^ Int.toString (#batch_size m) ^ "\n",
          "mf.falsify = " ^ Bool.toString (#falsify m) ^ "\n",
          "mf.user_axioms = " ^ Private.option_to_string Bool.toString
            (#user_axioms m) ^ "\n",
          "mf.destroy_constrs = " ^ Bool.toString (#destroy_constrs m) ^
            "\n",
          "mf.total_consts = " ^ Private.option_to_string Bool.toString
            (#total_consts m) ^ "\n",
          "mf.peephole_optim = " ^ Bool.toString (#peephole_optim m) ^
            "\n",
          "mf.datatype_sym_break = " ^
            Int.toString (#datatype_sym_break m) ^ "\n",
          "mf.kodkod_sym_break = " ^
            Int.toString (#kodkod_sym_break m) ^ "\n",
          "mf.max_potential = " ^ Int.toString (#max_potential m) ^ "\n",
          "mf.max_genuine = " ^ Int.toString (#max_genuine m) ^ "\n",
          "mf.atoms = " ^ type_strings (#atoms m) ^ "\n",
          "mf.format = " ^ term_ints (#format m) ^ "\n",
          "mf.show_types = " ^ Bool.toString (#show_types m) ^ "\n",
          "mf.show_skolems = " ^ Bool.toString (#show_skolems m) ^ "\n",
          "mf.show_consts = " ^ Bool.toString (#show_consts m) ^ "\n",
          "mf.debug = " ^ Bool.toString (#debug m) ^ "\n",
          "mf.overlord = " ^ Bool.toString (#overlord m) ^ "\n",
          "mf.max_threads = " ^ Int.toString (#max_threads m) ^ "\n",
          "mf.max_file_size = " ^ Int.toString (#max_file_size m) ^ "\n",
          "mf.tac_timeout = " ^ Real.toString (#tac_timeout m) ^ "\n",
          "mf.specialize = " ^ Bool.toString (#specialize m) ^ "\n",
          "mf.box = " ^ type_bools (#box m) ^ "\n",
          "mf.binary_ints = " ^ Private.option_to_string Bool.toString
            (#binary_ints m) ^ "\n",
          "mf.bits = " ^ ints (#bits m) ^ "\n",
          "mf.star_linear_preds = " ^
            Bool.toString (#star_linear_preds m) ^ "\n",
          "mf.iter = " ^ term_ints (#iter m) ^ "\n",
          "mf.bisim_depth = " ^ ints (#bisim_depth m) ^ "\n",
          "mf.finitize = " ^ type_bools (#finitize m) ^ "\n",
          "mf.whack = " ^ terms (#whack m) ^ "\n",
          "mf.need = " ^ optional_terms (#need m) ^ "\n",
          "mf.merge_type_vars = " ^ Bool.toString (#merge_type_vars m) ^
            "\n" ]
    end

  val backend_registry =
    Refute_Session.state "backends" ([] : (string * backend) list)

  (* Deciding whether a backend is eligible can compile and park resources
     (the QC smart-generator gate compiles a trial test).  A backend that is
     never run, or is killed by the parallel race, cannot release them
     itself, so holders register a run-scoped release here; it runs on every
     exit path of [refute_problem_unquiet]. *)
  val run_releases =
    Refute_Session.state "run_releases" ([] : (string * (unit -> unit)) list)

  (* Registrations are made when implementation units are loaded, so give
     releases stable names and replace an old registration on reload. *)
  fun release_actions actions =
    let
      fun release ((_, close), NONE) =
            (case Exn.capture close () of
                 Exn.Res _ => NONE
               | Exn.Exn error => SOME error)
        | release ((_, close), first) =
            (ignore (Exn.capture close ()); first)
    in
      case List.foldl release NONE actions of
          NONE => ()
        | SOME error => raise error
    end

  fun register_run_release name release =
    Refute_Session.publish run_releases (fn releases =>
      List.filter (fn (old_name, _) => old_name <> name) releases @
      [(name, release)])

  fun release_run_resources () =
    release_actions (Refute_Session.read run_releases)

  fun backend_before (left : string * backend) (right : string * backend) =
    #weight (#2 left) < #weight (#2 right) orelse
    (#weight (#2 left) = #weight (#2 right) andalso #1 left < #1 right)

  fun insert_backend entry [] = [entry]
    | insert_backend entry (other :: rest) =
        if backend_before entry other then entry :: other :: rest
        else other :: insert_backend entry rest

  fun register_backend (backend : backend) =
    Refute_Session.publish backend_registry (fn registry =>
      insert_backend (#name backend, backend)
        (List.filter (fn (name, _) => name <> #name backend) registry))

  fun family_backend_names family =
    List.mapPartial
      (fn (name, backend : backend) =>
         if #family backend = family then SOME name else NONE)
      (Refute_Session.read backend_registry)

  fun resolve_backend_registrations names =
    let
      val snapshot = Refute_Session.read backend_registry
      (* Explicit selection also specifies order. *)
      fun lookup name = Option.map #2
        (List.find (fn (registered, _) => registered = name) snapshot)
      val registrations =
        case names of
            NONE => map #2 snapshot
          | SOME wanted =>
              List.mapPartial lookup (rev (Lib.mk_set (rev wanted)))
      val unknown =
        case names of
            NONE => []
          | SOME wanted => List.filter (not o Option.isSome o lookup) wanted
    in
      (registrations, unknown)
    end

  fun lookup_stat key stats =
    Option.map #2 (List.find (fn (name, _) => name = key) stats)

  type qc_counters = {generated : int, satisfied : int, evaluated : int}

  val no_counters : qc_counters = {generated = 0, satisfied = 0, evaluated = 0}

  fun add_counters (left : qc_counters) (right : qc_counters) : qc_counters =
    {generated = #generated left + #generated right,
     satisfied = #satisfied left + #satisfied right,
     evaluated = #evaluated left + #evaluated right}

  fun counter_stats ({generated, satisfied, evaluated} : qc_counters) =
    [("assumption_satisfied", satisfied),
     ("conclusion_evaluated", evaluated),
     ("candidates_generated", generated)]

  fun is_counter_stat key =
    List.exists (fn (name, _) => name = key) (counter_stats no_counters)

  (* [NONE] unless all three are present: a substrate reports either all
     of them or none. *)
  fun counters_of_stats stats =
    case (lookup_stat "candidates_generated" stats,
          lookup_stat "assumption_satisfied" stats,
          lookup_stat "conclusion_evaluated" stats) of
        (SOME generated, SOME satisfied, SOME evaluated) =>
          SOME {generated = generated, satisfied = satisfied,
                evaluated = evaluated}
      | _ => NONE

  fun substrate_stats {tests, match_failures, counters} =
    [("tests", tests), ("match_failures", match_failures)] @
    counter_stats counters

  fun format_counters ({generated, satisfied, evaluated} : qc_counters) =
    "candidates generated " ^ Int.toString generated ^
    ", assumptions satisfied " ^ Int.toString satisfied ^
    ", conclusions evaluated " ^ Int.toString evaluated

  fun format_stats stats =
    let
      val msec =
        case lookup_stat "msec" stats of
            NONE => NONE
          | SOME value => SOME
              (Real.toString (Real.fromInt value / 1000.0) ^ "s")
      val fields =
        [ Option.map (fn value => "size " ^ Int.toString value)
            (lookup_stat "size" stats),
          msec,
          Option.map format_counters (counters_of_stats stats) ]
      val present = List.mapPartial (fn value => value) fields
    in
      if null present then "" else ", " ^ String.concatWith ", " present
    end

  (* [refute$Quot x] shows as [«x»]; the printer is added to a copy of the
     grammar, so the global one never changes. *)
  fun format_term term =
    let
      fun delimit value =
        if HOLFlags.get_bflag Parse.avoid_unicode then
          "<<" ^ value ^ ">>"
        else
          "«" ^ value ^ "»"
      val quotient = Term.mk_comb
        (Term.mk_thy_const {Thy = "refute", Name = "Quot",
                            Ty = Type.-->(Type.alpha, Type.beta)},
         Term.mk_var ("x", Type.alpha))
      fun print_quotient _ _ _ (ppfns : term_pp_types.ppstream_funs) _ _
            candidate =
        #add_string ppfns (delimit (format_term (Term.rand candidate)))
      val (type_grammar, term_grammar) = Parse.current_grammars ()
      val grammars =
        (type_grammar,
         term_grammar.add_user_printer
           ("Refute_Core.format_term", quotient, print_quotient)
           term_grammar)
      (* Suppressing free-variable annotations also prevents line wrapping
         from splitting an annotation away from its marker. *)
      val string = HOLFlags.with_bflags [(Parse.show_types, false)]
        (Parse.term_to_string_by_grammar grammars) term
      val length = size string
      fun clean index parts =
        if index >= length then String.concat (rev parts)
        else if index + 1 < length andalso
                String.substring (string, index, 2) = "$?" then
          clean (index + 2) ("?" :: parts)
        else if index + 3 < length andalso
                String.substring (string, index, 4) = "$..." then
          clean (index + 4) ("..." :: parts)
        else
          clean (index + 1)
            (String.substring (string, index, 1) :: parts)
    in
      clean 0 []
    end

  fun format_pairs show_value pairs =
    String.concatWith "\n" (map (fn (name, value) =>
      "  " ^ format_term name ^ " = " ^ show_value value) pairs)

  val format_bindings = format_pairs format_term

  fun boolean_value_for_display term =
    if Term.type_of term <> Type.bool then NONE
    else
      let
        val theorem =
          simpLib.SIMP_CONV (BasicProvers.srw_ss ()) [] term
        val value = #2 (boolSyntax.dest_eq (Thm.concl theorem))
      in
        if Term.aconv value boolSyntax.T orelse
           Term.aconv value boolSyntax.F then SOME value
        else NONE
      end
      handle Interrupt => raise Interrupt
           | e as Refute_RegistrationData.Invalid _ => raise e
           | _ => NONE

  val format_evals = format_pairs (fn value =>
    format_term (Option.getOpt (boolean_value_for_display value, value)))

  fun format_reasons title reasons =
    if null reasons then "" else
      "\n" ^ title ^ "\n" ^ String.concatWith "\n"
        (map (fn reason => "  " ^ reason) reasons)

  fun type_name ty =
    let val printed = Parse.type_to_string ty
    in
      if String.isPrefix ":" printed then
        String.extract (printed, 1, NONE)
      else
        printed
    end

  fun render_of name =
    case List.find (fn (registered, _) => registered = name)
           (Refute_Session.read backend_registry) of
        SOME (_, backend : backend) => #render backend
      | NONE => NONE

  fun format_witness noun (mf : mf_config) (cex : counterexample) =
    let
      val {backend, substrate, certainty, bindings, evals, cert, stats, ...} =
        cex
      val candidate_word =
        case certainty of Potential _ => "candidate " | _ => ""
      val header = "Refute found a " ^ candidate_word ^ noun ^
        " (backend: " ^ backend ^ ", substrate: " ^ substrate ^
        format_stats stats ^ "):"
      val {scope = scope_text, bindings = binding_text, model = model_text} =
        case render_of backend of
            SOME render => render mf cex
          | NONE =>
              {scope = "", model = "",
               bindings = if null bindings then ""
                          else "\n" ^ format_bindings bindings}
      val eval_text =
        if null evals then "" else "\nEvaluated terms:\n" ^ format_evals evals
      val cert_text =
        case (certainty, cert) of
            (Genuine, NONE) => "\nCertification: uncertified"
          | (_, NONE) => ""
          | (_, SOME theorem) =>
              "\nCertified: " ^ Parse.thm_to_string theorem
      val certainty_text =
        case certainty of
            Genuine => ""
          | QuasiGenuine reasons => format_reasons "Quasi-genuine:" reasons
          | Potential reasons =>
              format_reasons "Why this candidate is unconfirmed:" reasons ^
              "\n…continuing search for a confirmed " ^ noun
    in
      header ^ scope_text ^ binding_text ^ eval_text ^ model_text ^
      cert_text ^ certainty_text
    end

  fun format_outcome (cfg : config) result =
    let
      val body =
        case result of
            Counterexample cexs =>
              String.concatWith "\n\n"
                (map (format_witness "counterexample" (#mf cfg)) cexs)
          | NoCounterexample =>
              "Refute searched the whole space: no counterexample is " ^
              "possible"
          | Model models =>
              String.concatWith "\n\n"
                (map (format_witness "model" (#mf cfg)) models)
          | NoModel =>
              "Refute searched the whole space: no model is possible"
          | Unknown reasons =>
              "Refute search was inconclusive" ^
              format_reasons "Reasons:" reasons
    in
      body ^ #tag cfg
    end

  fun report_outcome (cfg : config) result =
    Private.say 1 (format_outcome cfg result ^ "\n")

  fun certainty_rank Genuine = 3
    | certainty_rank (QuasiGenuine _) = 2
    | certainty_rank (Potential _) = 1

  fun best_certainty [] = NONE
    | best_certainty (cex :: cexs) =
        SOME (#certainty (List.foldl (fn (candidate, best) =>
          if certainty_rank (#certainty candidate) >
             certainty_rank (#certainty best)
          then candidate
          else best) cex cexs))

  fun decisive cfg ceiling (Counterexample cexs) =
        not (null cexs) andalso
        (#abort_potential cfg orelse
         (case best_certainty cexs of
              SOME certainty =>
                certainty_rank certainty >= certainty_rank ceiling
            | NONE => false))
    (* Totality outranks an in-flight Potential candidate.  A Genuine
       counterexample racing this result would expose a soundness bug in one
       of the backends; the ordinary first decisive result still wins. *)
    | decisive _ _ NoCounterexample = true
    (* Model search is auxiliary when it is selected alongside refutation.
       In particular, it must not preempt a QC counterexample or proof of
       whole-space exhaustion. *)
    | decisive _ _ _ = false

  (* The highest-ranked witness list among the jobs' results of the shape
     [select] accepts; a lighter backend wins ties. *)
  fun best_result select make jobs =
    let
      fun candidate (backend : backend, result_ref) =
        case Option.mapPartial select (!result_ref) of
            SOME cexs =>
              Option.map (fn certainty =>
                (backend, cexs, certainty_rank certainty))
                (best_certainty cexs)
          | NONE => NONE
      fun better ((backend, _, rank), (best_backend, _, best_rank)) =
        rank > best_rank orelse
        (rank = best_rank andalso
         #weight backend < #weight best_backend)
      fun choose (candidate, NONE) = SOME candidate
        | choose (candidate, SOME best) =
            SOME (if better (candidate, best) then candidate else best)
    in
      case List.foldl choose NONE (List.mapPartial candidate jobs) of
          SOME (_, cexs, _) => SOME (make cexs)
        | NONE => NONE
    end

  val best_counterexample_result =
    best_result (fn Counterexample cexs => SOME cexs | _ => NONE)
      Counterexample

  fun has_no_counterexample jobs =
    List.exists (fn (_, result_ref) =>
      case !result_ref of
          SOME NoCounterexample => true
        | _ => false) jobs

  val best_model_result =
    best_result (fn Model models => SOME models | _ => NONE) Model

  fun has_no_model jobs =
    List.exists (fn (_, result_ref) =>
      case !result_ref of SOME NoModel => true | _ => false) jobs

  fun exception_reason (Refute_RegistrationData.Invalid error) =
        exception_reason (Feedback.HOL_ERR error)
    | exception_reason e = Feedback.exn_to_string e

  fun no_generator_reason (ty, reason) =
    "no generator for " ^ Parse.type_to_string ty ^ ": " ^ reason

  (* A context's clock stops while its backend waits for another's
     compile ([off_the_clock]).  [deadline] is the deadline moved by the
     waits that ended; [waits] counts those under way, the first started
     at [since]; [timer] is the thread [within] runs and its pending
     interrupt, cancelled while a wait lasts; [fired] says the interrupt
     went off before a wait could cancel it. *)
  type clock =
    { deadline : Time.time, waits : int, since : Time.time,
      timer : (Thread.thread * Event_Timer.request option) option,
      fired : bool }

  type search_context =
    { started : Time.time,
      deadline : unit -> Time.time,
      expired : unit -> bool,
      remaining : unit -> Time.time,
      memo : Universal.universal list Synchronized.var,
      clock : clock Synchronized.var }

  fun clock_deadline ({deadline, waits, since, ...} : clock) =
    if waits > 0 then deadline + (Time.now () - since) else deadline

  fun make_search_context_with memo timeout : search_context =
    let
      val started = Time.now ()
      val budget =
        if timeout <= 0.0 then Time.zeroTime else Time.fromReal timeout
      val clock = Synchronized.var "search_clock"
        {deadline = started + budget, waits = 0, since = started,
         timer = NONE, fired = false}
      fun deadline () = clock_deadline (Synchronized.value clock)
      fun expired () = Time.now () >= deadline ()
      fun remaining () = Refute_Util.remaining (deadline ())
    in
      {started = started, deadline = deadline, expired = expired,
       remaining = remaining, memo = memo, clock = clock}
    end

  fun make_search_context timeout =
    make_search_context_with (Synchronized.var "call_memo" []) timeout

  fun interrupt_at deadline thread =
    SOME (Event_Timer.request deadline
      (fn () => Standard_Thread.interrupt_unsynchronized thread))

  (* Timeout.apply, with the pending interrupt kept in the context's
     clock, where [off_the_clock] cancels it and requests it again. *)
  fun within (context : search_context) f x =
    Thread_Attributes.with_attributes Thread_Attributes.no_interrupts
      (fn orig_atts =>
    let
      val self = Thread.self ()
      val start = Time.now ()
      val _ = Synchronized.change (#clock context)
        (fn {deadline, waits, since, ...} =>
          {deadline = deadline, waits = waits, since = since,
           timer = SOME (self, if waits > 0 then NONE
                               else interrupt_at deadline self),
           fired = false})
      val result = Exn.capture (fn () =>
        Thread_Attributes.with_attributes orig_atts (fn _ => f x)) ()
      val stop = Time.now ()
      val was_timeout = Synchronized.change_result (#clock context)
        (fn {deadline, waits, since, timer, fired} =>
          (fired orelse
           (case timer of
                SOME (_, SOME request) => not (Event_Timer.cancel request)
              | _ => false),
           {deadline = deadline, waits = waits, since = since,
            timer = NONE, fired = false}))
      val test = Exn.capture Thread_Attributes.expose_interrupt ()
    in
      if was_timeout andalso
         (Exn.is_interrupt_exn result orelse Exn.is_interrupt_exn test)
      then raise Timeout.TIMEOUT (stop - start)
      else (Exn.release test; Exn.release result)
    end)

  val active_search_context : search_context Thread_Data.var =
    Thread_Data.var ()
  val active_backend_result : outcome option ref Thread_Data.var =
    Thread_Data.var ()
  val active_backend_diagnostics :
      ((unit -> string list) * (outcome -> outcome)) ref Thread_Data.var =
    Thread_Data.var ()
  (* In a backend's run, the backends its call runs at once with it, its
     own included. *)
  val active_concurrent_backends : string list Thread_Data.var =
    Thread_Data.var ()
  val active_backend_name : string Thread_Data.var = Thread_Data.var ()

  (* [off_the_clock wait] runs [wait], a wait for another backend's
     work, with the running backend's clock stopped; outside a backend it
     just runs it.  A clock whose deadline has passed is not stopped: its
     interrupt ends the wait. *)
  fun off_the_clock wait =
    case Thread_Data.get active_search_context of
        NONE => wait ()
      | SOME (context : search_context) =>
        let
          fun pause (clock as {deadline, waits, since, timer, fired}) =
            let
              val now = Time.now ()
              fun stop timer =
                (true, {deadline = deadline, waits = waits + 1,
                        since = if waits = 0 then now else since,
                        timer = timer, fired = false})
            in
              if fired orelse (waits = 0 andalso now >= deadline)
              then (false, clock)
              else
                case timer of
                    SOME (thread, SOME request) =>
                      if Event_Timer.cancel request
                      then stop (SOME (thread, NONE))
                      else (false, {deadline = deadline, waits = waits,
                                    since = since,
                                    timer = SOME (thread, NONE),
                                    fired = true})
                  | _ => stop timer
            end
          fun resume {deadline, waits, since, timer, fired} =
            if waits > 1 then
              {deadline = deadline, waits = waits - 1, since = since,
               timer = timer, fired = fired}
            else
              let val moved = deadline + (Time.now () - since)
              in
                {deadline = moved, waits = 0, since = since,
                 timer = Option.map (fn (thread, _) =>
                   (thread, interrupt_at moved thread)) timer,
                 fired = fired}
              end
        in
          Thread_Attributes.uninterruptible (fn restore => fn () =>
            if Synchronized.change_result (#clock context) pause then
              Exn.release (Exn.capture (restore wait) ()
                before Synchronized.change (#clock context) resume)
            else restore wait ()) ()
        end

  fun set_backend_diagnostics reasons report =
    case Thread_Data.get active_backend_diagnostics of
        NONE => ()
      | SOME current => current := (reasons, report)

  fun publish_found make_result found =
    if null found then ()
    else
      case Thread_Data.get active_backend_result of
          NONE => ()
        | SOME published =>
            let
              fun rank values =
                Option.getOpt (Option.map certainty_rank
                  (best_certainty values), 0)
              fun better old =
                rank found > rank old orelse
                (rank found = rank old andalso
                 length found >= length old)
              val replace =
                case (!published, make_result found) of
                    (SOME (Counterexample old), Counterexample _) =>
                      better old
                  | (SOME (Model old), Model _) => better old
                  | _ => true
            in
              if replace then published := SOME (make_result found)
              else ()
            end

  fun publish_counterexamples cexs = publish_found Counterexample cexs
  fun publish_models models = publish_found Model models

  (* A substrate that hands its problem on takes back what it published:
     its candidates are not the backend's. *)
  fun withdraw_published () =
    case Thread_Data.get active_backend_result of
        NONE => ()
      | SOME published => published := NONE

  (* Outside a call, the backend [name] runs on its own limit. *)
  fun search_context_for (cfg : config) name =
    case Thread_Data.get active_search_context of
        SOME context => context
      | NONE => make_search_context (backend_timeout cfg name)

  fun with_search_context (cfg : config) name action argument =
    case Thread_Data.get active_search_context of
        SOME _ => action argument
      | NONE => Thread_Data.setmp active_search_context
          (SOME (make_search_context (backend_timeout cfg name)))
          action argument

  fun search_expired cfg name = #expired (search_context_for cfg name) ()

  datatype 'a memo_slot = Unclaimed | Building | Built of 'a
  type 'a call_key = 'a memo_slot Synchronized.var Universal.tag
  fun call_key () : 'a call_key = Universal.tag ()

  (* Concurrent callers wait for the first; if its build fails, the next
     one builds. *)
  fun call_memo key build =
    case Thread_Data.get active_search_context of
        NONE => build ()
      | SOME {memo, ...} =>
          let
            val slot = Synchronized.change_result memo (fn entries =>
              case List.find (Universal.tagIs key) entries of
                  SOME entry => (Universal.tagProject key entry, entries)
                | NONE =>
                    let val slot = Synchronized.var "call_memo" Unclaimed
                    in (slot, Universal.tagInject key slot :: entries) end)
            val claimed = Synchronized.guarded_access slot
              (fn Built value => SOME (SOME value, Built value)
                | Unclaimed => SOME (NONE, Building)
                | Building => NONE)
          in
            case claimed of
                SOME value => value
              | NONE =>
                  let
                    val value = build ()
                      handle e as Refute_RegistrationData.Invalid _ =>
                        (Synchronized.change slot (fn _ => Unclaimed);
                         raise e)
                           | e =>
                        (Synchronized.change slot (fn _ => Unclaimed);
                         raise e)
                  in
                    Synchronized.change slot (fn _ => Built value);
                    value
                  end
          end

  (* A list of names the running call keeps under [key], made in one
     step, so an interrupt can't leave it half made; outside a call, a
     fresh one. *)
  fun call_names (key : 'a list Synchronized.var Universal.tag) =
    let fun make () = Synchronized.var "call names" []
    in
      case Thread_Data.get active_search_context of
          NONE => make ()
        | SOME {memo, ...} => Synchronized.change_result memo (fn entries =>
            case List.find (Universal.tagIs key) entries of
                SOME entry => (Universal.tagProject key entry, entries)
              | NONE =>
                  let val names = make ()
                  in (names, Universal.tagInject key names :: entries) end)
    end

  (* The backends of the call that let the others waiting on them go. *)
  val settled_key : string list Synchronized.var Universal.tag =
    Universal.tag ()
  fun settled () = call_names settled_key

  fun settle_backend name =
    Synchronized.change (settled ()) (fn names => name :: names)

  fun await_backend name =
    if Thread_Data.get active_backend_name <> SOME name andalso
       Lib.mem name
         (Option.getOpt (Thread_Data.get active_concurrent_backends, []))
    then
      off_the_clock (fn () => Synchronized.guarded_access (settled ())
        (fn names =>
           if Lib.mem name names then SOME ((), names) else NONE))
    else ()

  (* The backends whose replay refuted a model of a sound problem in the
     running call.  Their encoding is unsound for this goal, so none of
     their models without a certificate counts as more than Potential,
     whether it came before the refutation or after it.  Kept with the
     call's memo, so a backend still running after its call was ended
     records its refutations in that call alone. *)
  val refuted_key : string list Synchronized.var Universal.tag =
    Universal.tag ()

  (* Recorded, as a settled backend is, before it is counted: once the
     count has moved, the call's list holds the backend.  The count's lock
     is taken with interrupts deferred rather than masked, so a Ctrl-C
     during replay's rejection is not dropped there. *)
  fun note_refuted_model backend =
    (Synchronized.change (call_names refuted_key) (Lib.insert backend);
     ParList.uninterruptible_defer (fn _ => Private.count_refuted_model) ())

  fun refuted_in_call backend =
    Lib.mem backend (Synchronized.value (call_names refuted_key))

  (* The facts each backend of the running call used from a theorem the
     kernel did not prove ([Refute_Util.trusted]), each by its refusal.
     A backend's answer rests on them ([without_refuted]); outside a
     backend nothing is kept. *)
  val refused_key : (string * string) list Synchronized.var Universal.tag =
    Universal.tag ()

  fun refuse_fact reason =
    case Thread_Data.get active_backend_name of
        NONE => ()
      | SOME backend =>
          Synchronized.change (call_names refused_key) (fn refused =>
            if Lib.mem (backend, reason) refused then refused
            else refused @ [(backend, reason)])

  fun refused_facts backend =
    List.mapPartial (fn (name, reason) =>
        if name = backend then SOME reason else NONE)
      (Synchronized.value (call_names refused_key))

  (* An eligible backend carries its certainty ceiling, computed in its
     admission. *)
  datatype admission =
      Eligible of backend * certainty
    | Excluded of backend
    | Unconfigured of backend
    | AdmissionTimeout of string
    | AdmissionError of string * exn

  (* Append-if-absent, order preserved: the shared spelling for every
     Refute reason list, whether held plainly or behind a ref. *)
  fun add_reason (reason, reasons) =
    if Lib.mem reason reasons then reasons else reasons @ [reason]

  fun add_reasons (more, reasons) = List.foldl add_reason reasons more

  (* [cex], unless it has a certificate, at most Potential, with
     [reasons] first. *)
  fun cap_uncertified reasons (cex : counterexample) =
    let
      fun capped more =
        {backend = #backend cex, substrate = #substrate cex,
         certainty = Potential (add_reasons (more, reasons)),
         bindings = #bindings cex, evals = #evals cex, cert = #cert cex,
         scope = #scope cex, model = #model cex,
         stats = #stats cex} : counterexample
    in
      if Option.isSome (#cert cex) orelse null reasons then cex
      else
        case #certainty cex of
            Genuine => capped []
          | QuasiGenuine more => capped more
          | Potential more =>
              if List.all (fn reason => Lib.mem reason more) reasons then cex
              else capped more
    end

  fun refutation_cap (cex : counterexample) =
    if refuted_in_call (#backend cex) then
      cap_uncertified
        ["kernel replay refuted another model " ^ #backend cex ^
         " found for this goal, so its encoding is unsound here"] cex
    else cex

  (* The answer of the backend [name], once its run has ended, with its
     models capped by [refutation_cap] (every refutation of its own models
     was made in that run) and by the facts it refused, and its claim that
     no counterexample or no model exists resting on those facts: Unknown,
     saying so.  [genuine_only] drops the models a cap demoted, as the
     backends drop their own Potential ones. *)
  fun without_refuted (cfg : config) name result =
    let
      val refused = refused_facts name
      fun potential_reasons (cex : counterexample) =
        case #certainty cex of Potential reasons => SOME reasons | _ => NONE
      val is_potential = Option.isSome o potential_reasons
      fun settle make found =
        let
          val capped =
            map (cap_uncertified refused o refutation_cap) found
          fun wanted (original, cex) =
            not (#genuine_only cfg) orelse is_potential original orelse
            not (is_potential cex)
          val kept =
            map #2 (List.filter wanted (ListPair.zip (found, capped)))
        in
          if null kept andalso not (null found) then
            Unknown (add_reasons
              (List.concat (List.mapPartial potential_reasons capped), []))
          else make kept
        end
    in
      case result of
          Counterexample cexs => settle Counterexample cexs
        | Model models => settle Model models
        | NoCounterexample =>
            if null refused then result
            else
              Unknown (refused @ ["no counterexample, resting on the above"])
        | NoModel =>
            if null refused then result
            else Unknown (refused @ ["no model, resting on the above"])
        | Unknown reasons => Unknown (add_reasons (reasons, refused))
    end

  (* Each backend's run has its own clock, started when it starts,
     whatever the others or the work before it took; it shares only the
     call's memo. *)
  fun run_backend context memo (cfg : config) ceiling forms selected
        (backend, result_ref) =
    let
      val search_context =
        make_search_context_with memo (backend_timeout cfg (#name backend))
      val concurrent =
        if #sequential cfg then [#name backend] else selected
    in
    Refute_Session.bind context (fn () =>
    Thread_Data.setmp active_concurrent_backends (SOME concurrent) (fn () =>
    Thread_Data.setmp active_backend_name (SOME (#name backend)) (fn () =>
    Thread_Data.setmp active_search_context (SOME search_context)
      (Portable.finally (fn () => settle_backend (#name backend)) (fn () =>
    let
      val name = #name backend
      val instances = instances_for_form (#input backend) forms
      fun timed_run () = within search_context (#run backend cfg) instances
      val backend_diagnostics = ref ((fn () => [] : string list), Lib.I)
      val raw_result = Thread_Data.setmp active_backend_diagnostics
        (SOME backend_diagnostics) (Thread_Data.setmp active_backend_result
        (SOME result_ref) (fn () =>
          timed_run ()
          handle Timeout.TIMEOUT _ =>
            (#2 (!backend_diagnostics))
              (case !result_ref of
                   SOME (published as Counterexample _) => published
                 | SOME (published as Model _) => published
                 | _ => Unknown [name ^ " timed out"])
               | Refute_Gen.NoGenerator pair =>
                   (#2 (!backend_diagnostics))
                     (Unknown [name ^ ": " ^ no_generator_reason pair])
               | Interrupt => raise Interrupt
               | e => (#2 (!backend_diagnostics))
                   (Unknown [name ^ ": " ^ exception_reason e]))) ()
      (* A backend that polls its clock stops on its own at the deadline,
         often before the timer interrupts it; it ran out its limit all
         the same. *)
      val raw_result =
        case raw_result of
            Unknown reasons =>
              if #expired search_context () then
                Unknown (add_reason (name ^ " timed out", reasons))
              else raw_result
          | _ => raw_result
      val _ = case raw_result of
          Unknown _ => ()
        | _ => List.app (fn reason => Private.say 2
            ("Refute backend " ^ name ^ ": " ^ reason ^ "\n"))
            ((#1 (!backend_diagnostics)) ())
      val result = without_refuted cfg name
        (preserve_polymorphic_bounds backend forms instances raw_result)
      val _ = result_ref := SOME result
    in
      if decisive cfg ceiling result then SOME result else NONE
    end)) ()) ()) ()) ()
    end

  fun unknown_results jobs =
    let
      fun one (backend, result_ref) =
        case !result_ref of
            SOME (Unknown reasons) =>
              map (fn reason => #name backend ^ ": " ^ reason) reasons
          | SOME _ => []
          | NONE => [#name backend ^ " was interrupted"]
    in
      List.concat (map one jobs)
    end

  fun instance_gate_reasons instances =
    List.foldl (fn (instance : instance, reasons) =>
      case #qc_gate instance of
          NONE => reasons
        | SOME more => add_reasons (more, reasons)) [] instances

  fun instance_is_executable (instance : instance) =
    not (Option.isSome (#qc_gate instance))

  fun instances_are_executable instances =
    List.all instance_is_executable instances

  fun meets_requirement cfg executable (backend : backend) instances =
    case #requires backend of
        AnyGoal => true
      | ExecutableGoal => executable
      | ExecutableGoalUnless predicate =>
          executable orelse predicate cfg instances

  (* Admission has a clock of its own, with the backend's limit: the
     backends' runs start only once every admission has ended.  The
     backend's certainty ceiling is computed on that clock too, so a slow
     ceiling costs only its own backend. *)
  fun admit_backend context memo (cfg : config) forms (backend : backend) =
    let
      val search_context =
        make_search_context_with memo (backend_timeout cfg (#name backend))
    in
    Refute_Session.bind context (fn () =>
    Thread_Data.setmp active_search_context (SOME search_context) (fn () =>
      let
        val name = #name backend
        fun attempt () =
          if not (#configured backend ()) then Unconfigured backend
          else
            let
              val instances = instances_for_form (#input backend) forms
            in
              if meets_requirement cfg
                   (instances_are_executable instances) backend instances
              then
                Eligible
                  (backend, #certainty_ceiling backend cfg instances)
              else Excluded backend
            end
      in
        within search_context attempt ()
        handle Timeout.TIMEOUT _ => AdmissionTimeout name
             | Interrupt => raise Interrupt
             | error => AdmissionError (name, error)
      end) ()) ()
    end

  fun certainty_expectation Genuine = ExpectGenuine
    | certainty_expectation (QuasiGenuine _) = ExpectQuasiGenuine
    | certainty_expectation (Potential _) = ExpectPotential

  fun actual_name (Counterexample cexs) =
        (case best_certainty cexs of
             SOME certainty => Private.expectation_to_string
               (certainty_expectation certainty)
           | NONE => "ExpectCex")
    | actual_name NoCounterexample = "ExpectNone"
    | actual_name (Model _) = "ExpectModel"
    | actual_name NoModel = "ExpectNoModel"
    | actual_name (Unknown _) = "ExpectUnknown"

  fun expectation_holds NoExpectation _ = true
    | expectation_holds ExpectNone NoCounterexample = true
    | expectation_holds ExpectUnknown (Unknown _) = true
    | expectation_holds ExpectCex (Counterexample (_ :: _)) = true
    | expectation_holds ExpectModel (Model (_ :: _)) = true
    | expectation_holds ExpectNoModel NoModel = true
    | expectation_holds expectation (Counterexample cexs) =
        (case best_certainty cexs of
             SOME certainty =>
               expectation = certainty_expectation certainty
           | NONE => false)
    | expectation_holds expectation (Model models) =
        (case best_certainty models of
             SOME certainty =>
               expectation = certainty_expectation certainty
           | NONE => false)
    | expectation_holds _ _ = false

  fun check_expect cfg result =
    if expectation_holds (#expect cfg) result then ()
    else raise Feedback.mk_HOL_ERR "Refute" "expect"
      ("expected " ^ Private.expectation_to_string (#expect cfg) ^
       ", got " ^ actual_name result ^ "\n" ^
       format_outcome cfg result)

  (* TAC_PROOF refuses every proof while no theory is current (a bare
     [hol run] script sets none), unless the trace
     [Tactics.TAC_PROOF-requires-CT] is off.  The case lifts, the
     unwinding and the certificates are tactic proofs whose failure is
     caught, so in that case those steps are silently left undone.  A
     call says so instead: in its output, and among an Unknown result's
     reasons.  Nothing is refused. *)
  val no_current_theory_reason =
    "no current theory, so HOL refuses Refute's proofs (case lifts, \
    \unwinding, certificates); set one first (new_theory)"

  fun refute_problem_unquiet (cfg : config) (problem : problem) =
    let
      val memo = Synchronized.var "call_memo" []
      val (candidates, unknown) =
        resolve_backend_registrations (#backends cfg)
      (* A call has no deadline of its own.  Preprocessing, which every
         backend waits for, runs on a clock with the longest of their
         limits. *)
      val preprocessing = make_search_context_with memo
        (case map (backend_timeout cfg o #name) candidates of
             [] => #timeout cfg
           | limits => List.foldl Real.max 0.0 limits)
      val theory_missing =
        let val context = Refute_Session.context ()
        in
          not (Option.isSome (Context.current_thy context)) andalso
          HOLFlags.gen_get_trace_C context
            {group = "Tactics", name = "TAC_PROOF-requires-CT"} <> 0
        end
      val _ =
        if theory_missing then
          Private.say 1 ("Refute: " ^ no_current_theory_reason ^ "\n")
        else ()
      fun finish result =
        let
          val result =
            case result of
                Unknown reasons =>
                  if theory_missing then
                    Unknown (add_reason (no_current_theory_reason, reasons))
                  else result
              | _ => result
        in
          report_outcome cfg result; check_expect cfg result; result
        end
      fun execute () =
          if not (null unknown) then
            Unknown (map (fn name => "unknown requested backend: " ^ name)
              unknown)
          else
            let
          val forms = within preprocessing (preprocess_forms cfg) problem
          fun registration_instances registration =
            instances_for_form (#input registration) forms
          val context = Refute_Session.current ()
          fun admit registration =
            admit_backend context memo cfg forms registration
          (* Admission only checks eligibility; compilation happens in the
             backend's run.  In the default profile every registration gets
             its own local worker, independently of the process-global
             thread count. *)
          val admissions =
            if #sequential cfg then map admit candidates
            else
              case candidates of
                  [] => []
                | _ => ParList.map_with_workers (length candidates) admit
                    candidates
          val eligible = List.mapPartial (fn admission =>
            case admission of Eligible eligible => SOME eligible
                            | _ => NONE) admissions
          val selected = map #1 eligible
          val configured = List.exists
            (fn Unconfigured _ => false | _ => true) admissions
          fun gate_reasons registration reasons =
            add_reasons
              (instance_gate_reasons (registration_instances registration),
               reasons)
          fun admission_reasons (admission, reasons) =
            case admission of
                Excluded registration => gate_reasons registration reasons
              | Unconfigured registration =>
                  gate_reasons registration reasons
              | AdmissionTimeout name =>
                  add_reason (name ^ " admission timed out", reasons)
              | _ => reasons
          val excluded_reasons =
            List.foldl admission_reasons [] admissions
          fun admission_error admission =
            case admission of
                AdmissionError (name, error) =>
                  SOME (name ^ ": " ^ exception_reason error)
              | _ => NONE
          val admission_errors =
            List.mapPartial admission_error admissions
          val _ = List.app (fn reason => Private.say 2
            ("Refute: QC backends excluded: " ^ reason ^ "\n"))
            excluded_reasons
        in
          if not (null admission_errors) then
            Unknown (admission_errors @ excluded_reasons)
          else if not configured then Unknown ["no configured backend"]
          else if null selected then Unknown excluded_reasons
          else
            let
              fun higher ((_, candidate), best) =
                if certainty_rank candidate > certainty_rank best then
                  candidate
                else best
              val ceiling = List.foldl higher
                (Potential ["no selected backend"]) eligible
              val jobs = map (fn registration =>
                (registration, ref NONE : outcome option ref)) selected
              fun noncounterexample_result () =
                if has_no_counterexample jobs then NoCounterexample
                else
                  case best_model_result jobs of
                      SOME result => result
                    | NONE =>
                        if has_no_model jobs then NoModel
                        else
                          let
                            val reasons = excluded_reasons @
                              unknown_results jobs
                          in
                            if null reasons then
                              Unknown
                                ["all selected backends returned no result"]
                            else Unknown reasons
                          end
              fun announce (backend : backend) = Private.say 2
                ("Refute backend started (weight " ^
                 Int.toString (#weight backend) ^ "): " ^ #name backend ^
                 "\n")
              (* Announced before forking: a worker that announced itself
                 could be interrupted by a faster winner before its line. *)
              val run = run_backend (Refute_Session.current ()) memo cfg
                ceiling forms (map #name selected)
              val winner =
                if #sequential cfg then
                  ParList.get_first (fn job => (announce (#1 job); run job))
                    jobs
                else
                  (List.app announce selected;
                   ParList.get_some_with_workers (length jobs) run jobs)
            in
              case winner of
                  SOME result => result
                | NONE =>
                    (case best_counterexample_result jobs of
                         SOME result => result
                       | NONE => noncounterexample_result ())
            end
            end
      fun attempt () =
        execute ()
        handle Refute_Gen.NoGenerator pair =>
          Unknown [no_generator_reason pair]
             | InstantiateError message => Unknown [message]
             | Timeout.TIMEOUT _ => Unknown ["preprocessing timed out"]
             | Interrupt => raise Interrupt
             | e => Unknown [exception_reason e]
      val result = Thread_Data.setmp active_search_context
        (SOME preprocessing)
        (Portable.finally release_run_resources attempt) ()
    in
      finish result
    end

  (* The output scope is owned by one thread for a
     whole call, but a call the caller's timeout cannot stop is ended with
     [Thread.kill], which neither unwinds a mutex held across the call nor
     restores [Feedback]'s output flags.  A mutex held that way stayed
     locked for good, and every later call in the process waited on it until
     its own timeout.  The owner is recorded under a mutex held only for the
     check, and a call that finds its owner dead takes the scope over and
     puts the flags back as the owner found them. *)
  val quiet_guard = Mutex.mutex ()
  val quiet_owner =
    ref (NONE : {thread : Thread.thread, messages : bool, warnings : bool}
                option)

  fun claim_quiet_scope () =
    Multithreading.synchronized "Refute quiet output" quiet_guard (fn () =>
      let
        fun take () =
          (quiet_owner :=
             SOME {thread = Thread.self (), messages = !Feedback.emit_MESG,
                   warnings = !Feedback.emit_WARNING};
           true)
      in
        case !quiet_owner of
            NONE => take ()
          | SOME {thread, messages, warnings} =>
              if Thread.isActive thread then false
              else (Feedback.emit_MESG := messages;
                    Feedback.emit_WARNING := warnings;
                    take ())
      end)

  (* The scope is claimed and its release installed with interrupts
     masked, so an interrupt can't leave a claim nobody releases; the wait
     for the scope and [f] itself stay interruptible. *)
  fun with_quiet_scope f =
    let
      fun release () =
        Multithreading.synchronized "Refute quiet output" quiet_guard
          (fn () => quiet_owner := NONE)
      fun attempt () =
        Thread_Attributes.uninterruptible (fn restore => fn () =>
          if claim_quiet_scope () then
            SOME (Portable.finally release (restore f) ())
          else NONE) ()
      fun wait () =
        case attempt () of
            SOME result => result
          | NONE => (OS.Process.sleep (Time.fromMilliseconds 10); wait ())
    in
      wait ()
    end

  fun refute_problem ctxt (cfg : config) problem =
    let
      fun run () =
        if not (#quiet cfg) then refute_problem_unquiet cfg problem
        else
          HOLFlags.with_traces [("Refute.trace", 0)]
            (Feedback.quiet_messages
              (Feedback.quiet_warnings
                (refute_problem_unquiet cfg))) problem
      (* Output settings in Feedback are process-global, so one call owns
         the output scope for its whole duration. *)
      fun in_context () =
        Refute_Session.run ctxt run
    in
      case Refute_Session.current () of
          (* The session reaches backend workers, so this catches a
             backend calling back into Refute.  Such a call would compile a
             second substrate test inside the enclosing call's open theory
             bracket and then wait on a theory lock its own caller holds.
             Refused here, where the caller still has a stack to report on. *)
          SOME _ =>
            raise Feedback.mk_HOL_ERR "Refute" "refute"
              "Refute was called from a backend of a running Refute call"
        | NONE =>
            with_quiet_scope in_context
    end

  fun refute ctxt cfg tm =
    refute_problem ctxt cfg {goal = tm, assumptions = [], evals = []}
end
