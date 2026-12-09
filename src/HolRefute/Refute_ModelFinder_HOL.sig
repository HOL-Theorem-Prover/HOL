signature Refute_ModelFinder_HOL = sig
  type term = Term.term
  type thm = Thm.thm
  type hol_type = Type.hol_type

  type kname = KernelSig.kernelname

  type const_table = term list KNametab.table

  type special_fun = (term * int list * term list) * term

  (* The caches of one context are maps. *)
  type wf_cache =
    {entries : (term, int * (bool * bool)) Redblackmap.dict, next : int}

  type special_funs =
    {entries : special_fun list, count : int,
     index : (term, ((int list * term list) * term) list) Redblackmap.dict}

  type iterator_info =
    {pred : term, preds : term list, arg_tys : hol_type list,
     arg_tyss : hol_type list list, gfp : bool, token : string}

  type iterator_table = (hol_type * iterator_info) list ref

  type skolem_dependency = Refute_Skolem.dependency

  type skolem_info = Refute_Skolem.info

  datatype fixpoint_kind = Lfp | Gfp | NoFp

  type fixpoint_group =
    {kind : fixpoint_kind,
     stem : string,
     members : kname list,
     rules : term list,
     cases : term list,
     derived : bool}

  type fixpoint_cache = fixpoint_group option KNametab.table

  type type_operator = {Thy : string, Tyop : string}

  type ersatz = {original : kname, replacement : kname}

  type codatatype_registration =
    {tyop : type_operator, case_const : term, constructors : term list,
     witness : thm option}

  type quotient_registration =
    {qty : hol_type, rty : hol_type, abs : term, rep : term,
     equiv_thm : thm}

  type typedef_info =
    {ty : hol_type, rty : hol_type, abs : term, rep : term,
     pred : term, univ : bool}

  type frac_info = {tyop : type_operator, ersatz : ersatz list}

  (* The stored theorem a built-in replacement row rests on, by its class
     (README, "Replacement rows"). *)
  datatype argument =
      Equal of thm
    | Spec of thm
    | OpenValue of {admits : thm, row : thm}
    | Guarded of thm list
    | Structural of thm

  (* How often a definition was looked up in the
     tables, how often a registry was enumerated and how often the
     properties of a constant were searched for. *)
  type lookup_counts =
    {definitions : int ref, registry_scans : int ref,
     equational_checks : int ref}

  (* The questions the unfolding asks per constant occurrence; a context
     answers them from tables built once, and a test can put others in its
     cell. *)
  type lookups =
    {case_info : term -> (int * int) option,
     whacked : term -> bool,
     replacement : term -> term option,
     ersatz_call : term -> term -> bool,
     record_get : term -> int option,
     record_update : term -> int option,
     definition : term -> (bool * term * int) option}

  type mf_context =
    {max_bisim_depth : int,
     boxes : (hol_type option * bool option) list,
     wfs : (term option * bool option) list,
     user_axioms : bool option,
     debug : bool,
     whacks : term list,
     binary_ints : bool option,
     destroy_constrs : bool,
     specialize : bool,
     star_linear_preds : bool,
     total_consts : bool option,
     needs : term list option,
     tac_timeout : Time.time,
     evals : term list,
     case_names : (kname * (int * int)) list,
     def_tables : const_table * const_table,
     nondef_table : const_table,
     nondefs : term list,
     simp_table : const_table ref,
     psimp_table : const_table,
     choice_spec_table : const_table,
     intro_table : const_table ref,
     case_table : const_table ref,
     fixpoint_cache : fixpoint_cache ref,
     iterator_table : iterator_table,
     ersatz_table : ersatz list,
     whack_weakening : bool ref,
     (* each condition an encoding of a fixpoint group relies on (cases
        bodies monotone, least or greatest fixpoint): the group's first
        member, the condition, and whether it was proved *)
     fixpoint_checks : (term * string * bool) list ref,
     (* the assigned constants whose recursion has no evidence that it is
        well-founded (Refute_ModelFinder_Assign) *)
     underdetermined : term list ref,
     (* the constants sent with no definition, specification or axiom
        (Refute_ModelFinder_Preproc) *)
     unsent_constants : term list ref,
     choice_empty_cache : (term, bool) Redblackmap.dict ref,
     choice_predicate_attempts : int ref,
     prefix_origins : (string * hol_type) list ref,
     skolems : skolem_info list ref,
     special_funs : special_funs ref,
     wf_cache : wf_cache ref,
     constr_cache : (hol_type, term list) Redblackmap.dict ref,
     (* the goal's word literals per width, and the operations
        met as unknown values *)
     word_literals : (hol_type * IntInf.int list) list ref,
     unknown_ops : string list ref,
     counts : lookup_counts,
     lookups : lookups ref,
     equational_memo : (term, unit) Redblackmap.dict ref}

  val const_key : term -> {Name : string, Thy : string}
  val original_const_key : term -> {Name : string, Thy : string}
  val same_key : KernelSig.kernelname -> KernelSig.kernelname -> bool
  val add_simps : 'a list KNametab.table ref -> term -> 'a list -> unit
  val term_under_def : term -> term
  val num_type : hol_type
  val int_type : hol_type
  val unsigned_bit_type : hol_type
  val signed_bit_type : hol_type
  val bisim_iterator_type : hol_type
  val unsigned_bitword_type : hol_type
  val signed_bitword_type : hol_type
  val is_bit_type : hol_type -> bool
  val is_bitword_type : hol_type -> bool
  val binarize_nat_and_int_in_type : hol_type -> hol_type
  val retype_constant : string -> term -> hol_type -> term
  val restore_retyped_constant : term -> term
  val numeric_type_card : hol_type -> int option
  val word_dimension : hol_type -> int option
  val word_width : hol_type -> int
  val is_word_type : hol_type -> bool
  val is_word_literal : term -> bool
  val word_op_dimension : hol_type -> int option
  val char_card : int
  val is_char_type : hol_type -> bool
  val is_exact_carrier_type : hol_type -> bool
  val is_char_literal : term -> bool
  val is_char_op_type : hol_type -> bool
  (* width of a value-list carrier: a word's, 8 for char *)
  val carrier_width : hol_type -> int option
  val char_literal_code : term -> int option
  val order_consts : (KernelSig.kernelname * hol_type * bool) list
  val order_const_names : string list
  val word_built_in_consts : (KernelSig.kernelname * int) list
  val char_built_in_consts : (KernelSig.kernelname * int) list
  val arity_of_built_in_const : term -> int option
  val is_built_in_const : term -> bool
  val raw_fixpoint_kind : term -> fixpoint_kind
  val nondef_props_for_const : term list KNametab.table -> term -> term list
  val def_of_const : mf_context -> term -> term option
  val fixpoint_kind_of_rhs : term -> fixpoint_kind
  val all_nondefs_of : unit -> term list
  (* The theory-wide tables are kept across calls;
     how often they were built from the theory ancestry. *)
  val ancestry_scans : int ref
  val is_poly_term : term -> bool
  val choice_spec_props_for_const : mf_context -> term -> term list
  val is_choice_spec_fun : mf_context -> term -> bool
  val fixpoint_kind_of_const : mf_context -> term -> fixpoint_kind
  val is_fixpoint_bound_const : term -> bool
  val is_raw_inductive_pred : mf_context -> term -> bool
  val instantiated_fixpoint_group :
    mf_context -> term ->
    {cases : term list,
     kind : fixpoint_kind,
     members : term list,
     rules : term list,
     stem : string} option
  val is_raw_equational_fun : mf_context -> term -> bool
  val raw_def_of_const_ext :
    const_table * const_table -> term -> (bool * term) option
  val indexed_lookups :
    lookup_counts -> const_table * const_table ->
    (kname * (int * int)) list -> term list -> ersatz list -> lookups
  val is_equational_fun : mf_context -> term -> bool
  val equational_fun_axioms : mf_context -> term -> term list

  type intro_triple =
    {variables : term list, side : term list,
     main : term list, conclusion : term}

  val tuple_type : hol_type list -> hol_type
  val joint_intro_triple_for : term list -> term -> intro_triple option
  val const_match : term * term -> bool
  val is_well_founded_inductive_pred : mf_context -> term -> bool
  val fixpoint_refusal_reason : mf_context -> term -> string option
  val first_fixpoint_refusal : mf_context -> term -> string option
  val print_wf_cache : mf_context -> unit
  val register_codatatype : codatatype_registration -> unit
  val register_quotient : quotient_registration -> unit
  val register_typedef :
    {abs : term, absrep_thms : thm list, rep : term, ty : hol_type} -> unit
  val export_codatatype : codatatype_registration -> unit
  val export_quotient : quotient_registration -> unit
  val export_typedef :
    {abs : term, absrep_thms : thm list, rep : term, ty : hol_type} -> unit
  val export_registrations : hol_type list -> unit
  val register_frac_type : frac_info -> unit
  val is_fun_type : hol_type -> bool
  val is_pair_type : hol_type -> bool
  val is_higher_order_type : hol_type -> bool
  val factor_types : hol_type -> hol_type list
  val int_of_numeral : Arbint.int -> int option
  val is_funbox_type : hol_type -> bool
  val is_pairbox_type : hol_type -> bool
  val is_fp_iterator_type : hol_type -> bool
  val is_bisim_iterator_type : hol_type -> bool
  val is_lfp_iterator_type : hol_type -> bool
  val is_gfp_iterator_type : hol_type -> bool
  val is_iterator_type : hol_type -> bool
  val iterator_info_for_type : mf_context -> hol_type -> iterator_info option
  val refresh_iterator_arg_types : mf_context -> term list -> unit

  datatype iterator_marker = IteratorZero | IteratorSuc

  val iterator_marker_of_term : mf_context -> term -> iterator_marker option
  val unrolled_inductive_pred_const : mf_context -> bool -> term -> term
  val fixpoint_bound_const : mf_context -> bool -> term -> term
  val boxed_type_args : hol_type -> hol_type list
  val unbox_type : hol_type -> hol_type
  val unarize_unbox_etc_type : hol_type -> hol_type
  val uniterize_unarize_unbox_etc_type : hol_type -> hol_type
  val type_matches_unboxed : hol_type * hol_type -> bool

  datatype box_position =
      InConstr | InSel | InConstrArg | InExpr | InPair | InFunLHS |
      InFunRHS1 | InFunRHS2

  val is_boolean_type : hol_type -> bool
  val is_integer_type : hol_type -> bool
  val boxes_anything : mf_context -> bool
  val box_type : mf_context -> box_position -> hol_type -> hol_type
  val is_codatatype : hol_type -> bool
  val builtin_codatatype_constructors : hol_type -> term list option
  val is_quot_type : hol_type -> bool
  val typedef_for_type : hol_type -> typedef_info option
  val is_typedef : hol_type -> bool
  val is_univ_typedef : hol_type -> bool
  val binarization_veto_test : unit -> term -> bool
  val is_data_type : hol_type -> bool
  val harvest_typedef : hol_type -> bool
  (* Harvests each unregistered typedef among the terms' types: the reason
     the first that cannot be harvested is refused, and whether one was. *)
  val harvest_typedefs : term list -> string option * bool
  val harvest_registrations :
    unit ->
    {quotients : hol_type list,
     theories_scanned : string list,
     typedefs : hol_type list}
  val data_type_constrs : mf_context -> hol_type -> term list
  val binarized_and_boxed_data_type_constrs :
    mf_context -> bool -> hol_type -> term list
  val raw_constructor_name : term -> string
  val is_nonfree_constr : term -> bool
  val is_constructor_pattern_gen : ('a -> term -> bool) -> 'a -> term -> bool
  val is_constructor_pattern_formula_gen :
    (term list -> term -> bool) -> term -> bool
  val has_free_constructors : hol_type -> bool
  val is_free_constr : term -> bool
  val is_constr : term -> bool
  val is_datatype_type : hol_type -> bool
  val is_datatype_constructor : term -> bool
  val is_rep_fun : term -> bool
  val mate_of_rep_fun : term -> term
  val is_record_get : mf_context -> term -> bool
  val tick : int ref -> unit
  val is_named_const : KernelSig.kernelname -> term -> bool
  val is_descr : term -> bool
  val numeral_value : term -> Arbint.int option
  val register_ersatz : ersatz -> unit
  val constructor_name : term -> string
  val constructor_arg_types : term -> hol_type list
  val constructor_result_type : term -> hol_type
  val is_pair_constructor : term -> bool
  val binarized_and_boxed_nth_sel_for_constr :
    mf_context -> bool -> term -> int -> term
  val binarized_and_boxed_constr_for_sel : mf_context -> bool -> term -> term
  val is_suc_constructor : term -> bool
  val destructible_constructor : term -> (term * term list) option
  val s_betapply : term * term -> term
  val s_betapplys : term * term list -> term
  val constructors_for : mf_context -> hol_type -> term list
  val unknown_value : hol_type -> term
  val discriminate_value : mf_context -> term -> term -> term
  val select_nth_constr_arg :
    mf_context -> term -> term -> int -> hol_type -> term
  val generated_selector_argument : term -> term -> term option
  (* Sharing in the boxing pass: how often each
     of its memos was asked (entries) and how often it had to compute
     (distinct subterms). *)
  type sharing_counts = {lookups : int ref, entered : int ref}
  val box_counts : sharing_counts
  val coerce_counts : sharing_counts
  val eta_counts : sharing_counts
  val binder_checked : int ref
  val binder_unboxed : int ref
  val strict_binder_check : bool ref
  val unboxed_binders : term -> term list
  val check_boxed_binders : term list -> unit
  val reset_sharing_counts : unit -> unit
  val sharing_summary : unit -> string
  val tally : sharing_counts -> unit
  val enter : sharing_counts -> unit
  val with_sharing_memo : (unit -> 'a) -> 'a
  val eta_contract : term -> term
  val constr_expand : mf_context -> hol_type -> term -> term
  val boxed_constructor : mf_context -> hol_type -> term
  val coerce_term : mf_context -> hol_type -> hol_type -> term -> term
  (* a box constructor applied to its arguments
     as the value it boxes: [FunBox f] as [f], [PairBox a b] as [(a, b)] *)
  val unbox_application : term * term list -> term option
  val unarize_unbox_etc_term : term -> term
  val optimized_quot_type_axioms : mf_context -> hol_type -> term list
  val optimized_typedef_axioms : hol_type -> term list
  val codatatype_bisim_axioms : mf_context -> hol_type -> term list
  (* A fact a problem uses that names a reserved name, or a refute name
     (Refute_ModelFinder_Names) and is not one of the finder's own
     statements, declines the problem: NOT_SUPPORTED.  Own statements are
     the closed statements HOL's database holds for the finder's theories,
     their top-level conjuncts, and what the finder derives from one alone.
     [use_registration] applies it to the theorems registering a type. *)
  val use_fact : term -> unit
  val use_registration : hol_type -> unit
  val assignment_lookup : (''a * 'b) list -> ''a -> 'b option
  val card_of_type : (hol_type * int) list -> hol_type -> int
  val bounded_card_of_type :
    int -> int -> (hol_type * int) list -> hol_type -> int
  val bounded_exact_card_of_type :
    mf_context -> hol_type list -> int -> int -> (hol_type * int) list ->
    hol_type -> int
  val typical_card_of_type : hol_type -> int
  (* value-list carriers of words *)
  val is_word_fragment : (hol_type * int) list -> hol_type -> bool
  val set_word_literals : mf_context -> term list -> term list -> unit
  val word_literals_of : mf_context -> hol_type -> IntInf.int list
  val note_unknown_op : mf_context -> string -> unit
  val is_infinite_base_type : hol_type -> bool
  val is_finite_type : mf_context -> hol_type -> bool
  val is_certainly_infinite_type : mf_context -> hol_type -> bool
  val eta_expand : term -> int -> term
  val unfold_defs_in_term : mf_context -> term -> term
  val make_context : Refute_Core.mf_config -> term list -> mf_context
end
