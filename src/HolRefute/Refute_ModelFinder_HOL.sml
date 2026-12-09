structure Refute_ModelFinder_HOL :> Refute_ModelFinder_HOL = struct
  open Portable Feedback
  infix |>

  structure Util = Refute_ModelFinder_Util

  type term = Term.term
  type thm = Thm.thm
  type hol_type = Type.hol_type
  type kname = KernelSig.kernelname

  type const_table = term list KNametab.table
  type special_fun = (term * int list * term list) * term
  (* The caches of one context are maps; the
     well-foundedness cache numbers its entries, so that they are reported
     in the order they were proved. *)
  type wf_cache =
    {entries : (term, int * (bool * bool)) Redblackmap.dict, next : int}

  (* Every special function made so far, newest first, and the same by the
     function each specializes. *)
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
     (* Derived from a [p = lfp F] (or [gfp]) definition, whose leastness
        is the definition's. *)
     derived : bool}
  type fixpoint_cache = fixpoint_group option KNametab.table
  type type_operator = {Thy : string, Tyop : string}
  type ersatz = {original : kname, replacement : kname}
  datatype registration_origin = Explicit | Harvested
  type persisted_history = (string * Refute_RegistrationData.descriptor) list
  type codatatype_registration =
    {tyop : type_operator, case_const : term, constructors : term list,
     witness : thm option}
  type codatatype_info =
    {tyop : type_operator, case_const : term, constructors : term list}
  (* What a caller supplies to register_quotient.  The stored registry
     entry additionally carries the encoding bit inferred from the
     theorem shape. *)
  type quotient_registration =
    {qty : hol_type, rty : hol_type, abs : term, rep : term,
     equiv_thm : thm}
  type quotient_info =
    {qty : hol_type, rty : hol_type, abs : term, rep : term,
     equiv_thm : thm, partial : bool}
  type typedef_info =
    {ty : hol_type, rty : hol_type, abs : term, rep : term,
     pred : term, univ : bool}
  type frac_info = {tyop : type_operator, ersatz : ersatz list}

  datatype argument =
      Equal of thm
    | Spec of thm
    | OpenValue of {admits : thm, row : thm}
    | Guarded of thm list
    | Structural of thm
  (* A type operator's classification.  The registry holds at most one per
     operator; [Fmap] and the built-in codatatypes are never stored. *)
  datatype type_class =
      Codatatype of codatatype_info
    | Quotient of quotient_info
    | Typedef of typedef_info
    | Frac of frac_info
    | Fmap

  fun operator_key ({Thy, Tyop} : type_operator) =
    {Thy = Thy, Name = Tyop}

  (* Registrations and the harvest indices are one context state.  A
     change runs as a transaction: the state is thawed into mutable cells
     bound on the changing thread and frozen back when it ends, so an
     exception or interrupt leaves no partial change.  Outside a
     transaction every cell is a fresh copy of the state, and writing it
     changes nothing.  Registering a codatatype, quotient, typedef, or frac
     type never extends the current HOL theory.  Functions suffixed
     "_staged" change the cells, so they run only inside a transaction.

     Successful harvests live in the class registry itself.  The session
     index records only theories directly mentioned by relevant theorem
     conclusions: the theorem's own theory and the owning theories of its
     constants.  Apart from seeding the pending list once with the theories
     loaded before this module, neither index maintenance nor lookup walks
     a theory ancestry or enumerates the session's constants. *)
  type harvest_fingerprint = int * (string * int) list
  type harvest_miss = harvest_fingerprint KNametab.table
  type harvest_index_entry =
    {operator : type_operator,
     theorem_theories : string list,
     constant_theories : string list}
  type harvest_binding =
    {theory : string,
     name : string,
     theorem_operators : type_operator list,
     constant_operators : (type_operator * string) list}

  type registry_entry =
    {class : type_class, origin : registration_origin,
     input : Refute_RegistrationData.descriptor option}

  type registrations =
    {entries : registry_entry KNametab.table,
     replay : (persisted_history * type_class) KNametab.table,
     ersatz : ersatz list,
     quotient_misses : harvest_miss,
     typedef_misses : harvest_miss,
     session_index : harvest_index_entry KNametab.table,
     session_index_stale : bool,
     binding_index : harvest_binding KNametab.table,
     theory_bindings : string list Symtab.table,
     operator_generations : int KNametab.table,
     operator_generation : int,
     indexed_theories : unit Symtab.table,
     pending_theories : string list,
     db_generation : int,
     theory_generations : int Symtab.table}

  type cells =
    {entries : registry_entry KNametab.table ref,
     replay : (persisted_history * type_class) KNametab.table ref,
     ersatz : ersatz list ref,
     quotient_misses : harvest_miss ref,
     typedef_misses : harvest_miss ref,
     session_index : harvest_index_entry KNametab.table ref,
     session_index_stale : bool ref,
     binding_index : harvest_binding KNametab.table ref,
     theory_bindings : string list Symtab.table ref,
     operator_generations : int KNametab.table ref,
     operator_generation : int ref,
     indexed_theories : unit Symtab.table ref,
     pending_theories : string list ref,
     db_generation : int ref,
     theory_generations : int Symtab.table ref}

  fun thaw (value : registrations) : cells =
    {entries = ref (#entries value),
     replay = ref (#replay value),
     ersatz = ref (#ersatz value),
     quotient_misses = ref (#quotient_misses value),
     typedef_misses = ref (#typedef_misses value),
     session_index = ref (#session_index value),
     session_index_stale = ref (#session_index_stale value),
     binding_index = ref (#binding_index value),
     theory_bindings = ref (#theory_bindings value),
     operator_generations = ref (#operator_generations value),
     operator_generation = ref (#operator_generation value),
     indexed_theories = ref (#indexed_theories value),
     pending_theories = ref (#pending_theories value),
     db_generation = ref (#db_generation value),
     theory_generations = ref (#theory_generations value)}

  fun freeze (cells : cells) : registrations =
    {entries = !(#entries cells),
     replay = !(#replay cells),
     ersatz = !(#ersatz cells),
     quotient_misses = !(#quotient_misses cells),
     typedef_misses = !(#typedef_misses cells),
     session_index = !(#session_index cells),
     session_index_stale = !(#session_index_stale cells),
     binding_index = !(#binding_index cells),
     theory_bindings = !(#theory_bindings cells),
     operator_generations = !(#operator_generations cells),
     operator_generation = !(#operator_generation cells),
     indexed_theories = !(#indexed_theories cells),
     pending_theories = !(#pending_theories cells),
     db_generation = !(#db_generation cells),
     theory_generations = !(#theory_generations cells)}

  val registrations = Refute_Session.state "model_registrations"
    ({entries = KNametab.empty,
      replay = KNametab.empty,
      ersatz = [],
      quotient_misses = KNametab.empty,
      typedef_misses = KNametab.empty,
      session_index = KNametab.empty,
      session_index_stale = false,
      binding_index = KNametab.empty,
      theory_bindings = Symtab.empty,
      operator_generations = KNametab.empty,
      operator_generation = 0,
      indexed_theories = Symtab.empty,
      (* Theories loaded before this module never reach the TheoryLoaded
         hook below, so they start out pending: the first harvest indexes
         them like the ones the hook reports. *)
      pending_theories = Theory.ancestry "-",
      db_generation = 0,
      theory_generations = Symtab.empty} : registrations)

  val transaction : cells Thread_Data.var = Thread_Data.var ()

  fun cell (from_cells : cells -> 'a ref) (from_value : registrations -> 'a)
        () =
    case Thread_Data.get transaction of
        SOME cells => from_cells cells
      | NONE => ref (from_value (Refute_Session.read registrations))

  val registry_entries = cell #entries #entries
  val replay_cache = cell #replay #replay
  val ersatz_registry = cell #ersatz #ersatz
  val quotient_harvest_misses = cell #quotient_misses #quotient_misses
  val typedef_harvest_misses = cell #typedef_misses #typedef_misses
  val harvest_session_index = cell #session_index #session_index
  val harvest_session_index_stale =
    cell #session_index_stale #session_index_stale
  val harvest_binding_index = cell #binding_index #binding_index
  val harvest_theory_bindings = cell #theory_bindings #theory_bindings
  val harvest_operator_generations =
    cell #operator_generations #operator_generations
  val harvest_operator_generation =
    cell #operator_generation #operator_generation
  val harvest_indexed_theories = cell #indexed_theories #indexed_theories
  val harvest_pending_theories = cell #pending_theories #pending_theories
  val harvest_db_generation = cell #db_generation #db_generation
  val harvest_theory_generations = cell #theory_generations #theory_generations

  fun run_transaction cells body =
    Thread_Data.setmp transaction (SOME cells) body ()

  fun in_transaction () = Option.isSome (Thread_Data.get transaction)

  (* A lazy harvest: a change of the running Refute call's own. *)
  fun with_harvest body =
    if in_transaction () then body ()
    else
      Refute_Session.transact registrations (fn value =>
        let val cells = thaw value
        in (run_transaction cells body, freeze cells) end)

  (* A registration or a theory event: authoritative for every call. *)
  fun with_registration body =
    if in_transaction () then body ()
    else
      let
        val result = ref NONE
        fun apply value =
          let val cells = thaw value
          in result := SOME (run_transaction cells body); freeze cells end
      in
        Refute_Session.publish registrations apply;
        valOf (!result)
      end

  fun registered_entry operator =
    KNametab.lookup (!(registry_entries ())) (operator_key operator)

  fun registered_class operator = Option.map #class (registered_entry operator)

  fun is_explicit operator =
    Option.map #origin (registered_entry operator) = SOME Explicit

  fun set_entry operator class origin input =
    registry_entries () := KNametab.update
      (operator_key operator, {class = class, origin = origin, input = input})
      (!(registry_entries ()))

  fun set_class operator class = set_entry operator class Explicit NONE

  fun install_input origin descriptor class =
    set_entry (Refute_RegistrationData.operator descriptor) class origin
      (SOME descriptor)
  (* How often a definition was looked up in the
     tables, how often a registry was enumerated and how often the properties
     of a constant were searched for, which the selftests
     read. *)
  type lookup_counts =
    {definitions : int ref, registry_scans : int ref,
     equational_checks : int ref}

  (* The questions the unfolding asks per constant occurrence.  A context
     answers them from tables built once ([indexed_lookups]); a test can
     put others in the context's cell. *)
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
     (* The word and char literals of the problem by
        type, and the word operations that had no table row at a fragment
        carrier, which became unknown values. *)
     word_literals : (hol_type * IntInf.int list) list ref,
     unknown_ops : string list ref,
     counts : lookup_counts,
     lookups : lookups ref,
     equational_memo : (term, unit) Redblackmap.dict ref}

  (* Upstream's ground theorem hash and vestigial unrolled-predicate ref are
     deliberately absent: nothing in this port reads either. *)

  fun err function message =
    Feedback.mk_HOL_ERR "Refute_ModelFinder_HOL" function message

  fun const_key constant =
    case Lib.total Term.dest_thy_const constant of
        SOME {Thy, Name, ...} => {Thy = Thy, Name = Name}
      | NONE =>
          (case Lib.total Term.dest_var constant of
               SOME (name, _) =>
                 if Refute_ModelFinder_Names.is_reserved_name name then
                   {Thy = "refute.generated", Name = name}
                 else
                   raise err "const_key" "ordinary variable is not a constant"
             | NONE => raise err "const_key" "term is not a constant")

  fun same_key left right =
    KernelSig.name_compare (left, right) = EQUAL

  (* Retyping a monomorphic HOL4 constant can turn it into a reserved free
     variable.  Semantic recognizers must nevertheless keep using the
     original theory/name carried by that variable. *)
  fun original_const_key constant =
    case Lib.total Term.dest_thy_const constant of
        SOME {Thy, Name, ...} => {Thy = Thy, Name = Name}
      | NONE =>
          let
            val (name, _) = Term.dest_var constant
            val original = Refute_ModelFinder_Names.original_name name
            val (theory, const_name) =
              Refute_ModelFinder_Names.strip_first_name_sep original
          in
            if Refute_ModelFinder_Names.is_reserved_name name andalso
               const_name <> "" then
              {Thy = theory, Name = const_name}
            else
              const_key constant
          end

  (* Buckets are stored newest-first (KNametab.cons_list); table_lookup
     restores insertion order. *)
  fun table_lookup table constant =
    case Lib.total const_key constant of
        SOME key => rev (KNametab.lookup_list table key)
      | NONE => []

  (* The statements HOL's database holds for the finder's own theories,
     closed, each whole and each top-level conjunct, per theory once it is
     loaded.  They are trusted as the finder's: they may name its own
     vocabulary. *)
  val catalogue =
    Synchronized.var "Refute_ModelFinder_HOL.catalogue"
      ([] : (string * term HOLset.set) list)

  fun statements theory =
    HOLset.addList (HOLset.empty Term.compare,
      List.concat (map (fn (_, (theorem, _)) =>
        map Refute_Util.close_free
          (Thm.concl theorem :: boolSyntax.strip_conj (Thm.concl theorem)))
        (DB.thy theory)))

  fun catalogued term =
    List.exists (fn theory =>
      HOLset.member (
        case Lib.assoc1 theory (Synchronized.value catalogue) of
            SOME (_, set) => set
          | NONE =>
              let val set = statements theory
              in
                if HOLset.isEmpty set then ()
                else Synchronized.change catalogue (fn sets =>
                       (theory, set) :: sets);
                set
              end, term)) Refute_ModelFinder_Names.tool_theories

  (* Terms [derive] made from the finder's own statements alone. *)
  val derived =
    Synchronized.var "Refute_ModelFinder_HOL.derived"
      (HOLset.empty Term.compare)

  fun own term =
    catalogued term orelse HOLset.member (Synchronized.value derived, term)

  (* The binders a split of [term] strips: its universal quantifiers and
     those of its conjuncts, at any depth. *)
  fun spine_binders term =
    let val (binders, body) = boolSyntax.strip_forall term
    in
      if boolSyntax.is_conj body then
        binders @ List.concat (map spine_binders (boolSyntax.strip_conj body))
      else binders
    end

  fun shorten text =
    if size text <= 160 then text else String.substring (text, 0, 160) ^ "..."

  (* What [theorem] lacks to be a proof ([Refute_Util.trusted]). *)
  fun describe theorem =
    let
      val (oracles, axioms) = Tag.dest_tag (Thm.tag theorem)
      val hypotheses = length (Thm.hyp theorem)
      val why =
        (if hypotheses = 0 then []
         else if hypotheses = 1 then ["1 hypothesis"]
         else [Int.toString hypotheses ^ " hypotheses"]) @
        map (fn oracle => "oracle " ^ oracle)
          (List.filter (fn oracle => oracle <> "DISK_THM") oracles) @
        map (fn axiom => "axiom " ^ axiom) axioms
    in
      "refused fact (" ^ String.concatWith ", " why ^ "): " ^
      shorten (Parse.term_to_string (Thm.concl theorem))
    end

  (* The tables read every definition, and a problem uses few, so a term
     read from a theorem the kernel did not prove is held with its refusal
     until a problem uses it ([use_fact]).  The call keeps what is held;
     the innermost [kept] build running on this thread keeps it too, so a
     table cached across calls is held again in each call that finds it. *)
  val pending_key :
      (term * string) list Synchronized.var Refute_Core.call_key =
    Refute_Core.call_key ()

  fun pending () =
    Refute_Core.call_memo pending_key (fn () =>
      Synchronized.var "Refute_ModelFinder_HOL.pending" [])

  val deferring : (term * string) list ref Thread_Data.var =
    Thread_Data.var ()

  fun pending_reason term =
    Option.map #2
      (List.find (fn (other, _) => Term.aconv other term)
         (Option.getOpt (Option.map ! (Thread_Data.get deferring), []) @
          Synchronized.value (pending ())))

  fun hold entry =
    (Option.app (fn held => held := entry :: !held)
       (Thread_Data.get deferring);
     Synchronized.change (pending ()) (fn entries => entry :: entries))

  fun defer theorem term =
    (if Refute_Util.trusted theorem then () else hold (term, describe theorem);
     term)

  fun carry from to =
    (Option.app (fn reason => hold (to, reason)) (pending_reason from); to)

  (* [build ()] with what it held, which an enclosing [kept] holds too. *)
  fun kept build =
    let
      val outer = Thread_Data.get deferring
      val held = ref []
      val value = Thread_Data.setmp deferring (SOME held) build ()
    in
      Option.app (fn outer => outer := !held @ !outer) outer;
      (value, !held)
    end

  (* [to], computed from [from] alone by a split of [spine] (the closed
     statement [from] is read from) or a rewrite, as a fact: own when
     [from] is.  A binder of [spine] that [to] drops and that names a
     reserved name, or a refute name when [from] is not own, is put back
     on [to], so the use of [to] is refused as the use of [from] is. *)
  fun derive_with spine from to =
    let
      val is_own = own from
      val kept = #1 (boolSyntax.strip_forall to)
      val dropped = List.filter (fn binder =>
          not (Refute_Util.aconv_member binder kept) andalso
          (Option.isSome (Refute_ModelFinder_Names.reserved_name binder)
           orelse not is_own andalso
           Option.isSome (Refute_ModelFinder_Names.tool_name binder)))
        (Refute_Util.distinct_terms (spine_binders spine))
    in
      if not (null dropped)
      then carry from (boolSyntax.list_mk_forall (dropped, to))
      else
        (if is_own
         then Synchronized.change derived (fn terms => HOLset.add (terms, to))
         else ();
         carry from to)
    end

  fun derive from to = derive_with from from to

  (* A fact the problem uses that names a reserved name, or a refute name
     and is not one of the finder's own statements, says nothing the finder
     can read by its HOL meaning: the problem is declined.  One read from a
     theorem the kernel did not prove is refused for the running backend
     ([Refute_Core.refuse_fact]). *)
  fun use_fact term =
    let
      val closed = Refute_Util.close_free term
      fun refuse kind name =
        raise Refute_ModelFinder_Util.NOT_SUPPORTED
          ("refused fact (" ^ kind ^ " " ^ name ^ "): " ^
           shorten (Parse.term_to_string term))
    in
      Option.app Refute_Core.refuse_fact (pending_reason closed);
      Option.app (refuse "reserved name")
        (Refute_ModelFinder_Names.reserved_name closed);
      if own closed then ()
      else
        Option.app (refuse "refute name")
          (Refute_ModelFinder_Names.tool_name closed)
    end

  (* An entry the finder keyed by a reserved variable of its own names its
     own vocabulary. *)
  fun use_entry key term =
    if Term.is_var key andalso
       Refute_ModelFinder_Names.is_reserved_name (#1 (Term.dest_var key))
    then ()
    else use_fact term

  fun add_simps table constant axioms =
    let val key = const_key constant
    in table := List.foldl (fn (axiom, result) =>
         KNametab.cons_list (key, axiom) result) (!table) axioms
    end

  (* Closed, as Isabelle's close_form closes schematic Vars, so theorem
     frees are not mistaken for freely interpreted model constants. *)
  fun theorem_term theorem = defer theorem (Refute_Util.theorem_term theorem)

  fun use_theorem theorem = use_fact (theorem_term theorem)

  (* The clauses [split] makes of [theorem], each derived from [source],
     the theorem [theorem] was read from. *)
  fun split_clauses_from source split theorem =
    let
      val from = theorem_term source
      val spine = Refute_Util.close_free (Thm.concl source)
    in
      map (derive_with spine from o theorem_term) (split theorem)
    end

  fun split_clauses split theorem = split_clauses_from theorem split theorem

  val clauses_of = split_clauses Drule.CONJUNCTS

  (* Hol_reln puts parameters outside the conjunction for some mutual
     groups.  Split at term level and restore those parameters on every
     clause; Drule.CONJUNCTS only sees top-level conjunctions. *)
  fun quantified_conjuncts theorem =
    let
      val proposition = theorem_term theorem
      val (outer, body) = boolSyntax.strip_forall proposition
      fun close clause =
        let val (inner, core) = boolSyntax.strip_forall clause
        in boolSyntax.list_mk_forall (outer @ inner, core) end
    in
      map close (boolSyntax.strip_conj body)
    end

  fun term_under_def term =
    if boolSyntax.is_forall term then
      term_under_def (#2 (boolSyntax.dest_forall term))
    else if boolSyntax.is_imp_only term then
      term_under_def (#2 (boolSyntax.dest_imp term))
    else if boolSyntax.is_eq term then
      term_under_def (#1 (boolSyntax.dest_eq term))
    else if Term.is_abs term then
      term_under_def (Term.body term)
    else if Term.is_comb term then
      term_under_def (#1 (Term.dest_comb term))
    else
      term

  fun extensional_equal avoids left right =
    case Lib.total Type.dom_rng (Term.type_of left) of
        NONE => boolSyntax.mk_eq (left, right)
      | SOME (domain, _) =>
          let
            val free = List.concat (map Term.free_vars_lr
              (left :: right :: avoids))
            val variable = Term.variant free (Term.mk_var ("x", domain))
          in
            extensional_equal (variable :: avoids)
              (Term.mk_comb (left, variable))
              (Term.mk_comb (right, variable))
          end

  (* [deviation from upstream] A non-equational conclusion becomes
     [conclusion = T], which keys a negated one on a built-in that no
     lookup reaches -- upstream Nitpick loses such a [nitpick_psimp]
     clause the same way.  State it as [body = F] instead whenever that
     exposes a real head constant to key on.  [strip_imp_only] is what
     leaves the negation here to be seen: [strip_imp] reads [~c] as
     [c ==> F] and buries the head among the premises. *)
  fun positive_equation conclusion =
    case Lib.total boolSyntax.dest_neg conclusion of
        SOME body =>
          if Term.is_const (term_under_def body) then
            boolSyntax.mk_eq (body, boolSyntax.F)
          else boolSyntax.mk_eq (conclusion, boolSyntax.T)
      | NONE => boolSyntax.mk_eq (conclusion, boolSyntax.T)

  fun equationalize_term label term =
    let
      val (variables, body) = boolSyntax.strip_forall term
      val (premises, conclusion) = boolSyntax.strip_imp_only body
      val equation =
        case Lib.total boolSyntax.dest_eq conclusion of
            SOME (left, right) =>
              extensional_equal (variables @ premises) left right
          | NONE => positive_equation conclusion
      val new_variables = List.filter (fn variable =>
        not (List.exists (Term.aconv variable) variables))
        (Term.free_vars_lr equation)
    in
      SOME (derive term (boolSyntax.list_mk_forall
        (variables @ new_variables,
         boolSyntax.list_mk_imp (premises, equation))))
    end
    handle HOL_ERR _ =>
      (Refute_Core.Private.warn "Refute_ModelFinder_HOL"
         "equationalize_term" ("ignoring " ^ label ^ " non-equation");
       NONE)

  fun pair_for_prop prop =
    let val constant = term_under_def prop
    in
      if Term.is_const constant then (const_key constant, prop)
      else raise err "pair_for_prop" "no constant under definition"
    end

  fun def_table_for props =
    List.foldl (fn (prop, table) =>
      let val (key, value) = pair_for_prop prop
      in KNametab.cons_list (key, value) table end) KNametab.empty props

  fun matching_instantiations constant prop =
    let
      val key = const_key constant
      fun is_matching term =
        (Term.is_const term orelse
         (Term.is_var term andalso
          Refute_ModelFinder_Names.is_reserved_name
            (#1 (Term.dest_var term)))) andalso
        same_key (const_key term) key
      fun instantiate occurrence =
        let
          val theta = Type.match_type (Term.type_of occurrence)
            (Term.type_of constant)
          val result = Term.inst theta prop
        in
          if Term.aconv (term_under_def result) constant then SOME result
          else NONE
        end handle HOL_ERR _ => NONE
    in
      List.mapPartial instantiate
        (HolKernel.find_terms is_matching prop)
    end

  val built_in_consts =
    [({Thy = "bool", Name = "~"}, 1),
     ({Thy = "bool", Name = "F"}, 0),
     ({Thy = "bool", Name = "T"}, 0),
     ({Thy = "bool", Name = "!"}, 1),
     ({Thy = "bool", Name = "?"}, 1),
     ({Thy = "min", Name = "="}, 1),
     ({Thy = "bool", Name = "/\\"}, 2),
     ({Thy = "bool", Name = "\\/"}, 2),
     ({Thy = "min", Name = "==>"}, 2),
     ({Thy = "bool", Name = "COND"}, 3),
     ({Thy = "bool", Name = "LET"}, 2),
     ({Thy = "bool", Name = "literal_case"}, 2),
     ({Thy = "pair", Name = ","}, 2),
     ({Thy = "pair", Name = "FST"}, 1),
     ({Thy = "pair", Name = "SND"}, 1),
     ({Thy = "bool", Name = "IN"}, 2),
     ({Thy = "pred_set", Name = "FINITE"}, 1),
     ({Thy = "relation", Name = "TC"}, 1),
     ({Thy = "relation", Name = "inv"}, 1),
     ({Thy = "relation", Name = "O"}, 2),
     ({Thy = "refute", Name = "unknown"}, 0),
     ({Thy = "refute", Name = "is_unknown"}, 1),
     ({Thy = "refute", Name = "definite"}, 1),
     ({Thy = "refute", Name = "sound_definite"}, 1),
     ({Thy = "refute", Name = "assign"}, 1),
     ({Thy = "refute", Name = "assign_compat"}, 1),
     ({Thy = "refute", Name = "assign_within"}, 1),
     ({Thy = "refute", Name = "safe_The"}, 1),
     ({Thy = "refute", Name = "bisim_suc"}, 0),
     ({Thy = "refute", Name = "bisim_zero"}, 0),
     ({Thy = "gcd", Name = "gcd"}, 0),
     ({Thy = "gcd", Name = "lcm"}, 0),
     ({Thy = "refute", Name = "nat_gcd"}, 0),
     ({Thy = "refute", Name = "nat_lcm"}, 0),
     ({Thy = "refute", Name = "Frac"}, 0),
     ({Thy = "refute", Name = "norm_frac"}, 0),
     ({Thy = "num", Name = "SUC"}, 0),
     ({Thy = "integer", Name = "Num"}, 0),
     (* HOL4 numeral syntax is recognized directly.  Keeping its binary
        skeleton built in prevents accidental expansion to unary terms:
        unfolding, specialization, uncurrying, boxing and axiom collection
        all key off the built-in table, and a numeral that loses its
        skeleton is no longer a numeral to any of them.  A skeleton
        constructor that is not part of a fully formed numeral is expanded
        by the nut layer instead. *)
     ({Thy = "arithmetic", Name = "NUMERAL"}, 0),
     ({Thy = "arithmetic", Name = "BIT1"}, 0),
     ({Thy = "arithmetic", Name = "BIT2"}, 0),
     ({Thy = "arithmetic", Name = "ZERO"}, 0)]

  val num_type = Type.mk_thy_type
    {Thy = "num", Tyop = "num", Args = []}
  val int_type = Type.mk_thy_type
    {Thy = "integer", Tyop = "int", Args = []}
  val frac_type = Type.mk_thy_type
    {Thy = "frac", Tyop = "frac", Args = []}
  val frac_pair_type = pairSyntax.mk_prod (int_type, int_type)
  val unsigned_bit_type = Type.mk_thy_type
    {Thy = "refute", Tyop = "unsigned_bit", Args = []}
  val signed_bit_type = Type.mk_thy_type
    {Thy = "refute", Tyop = "signed_bit", Args = []}
  val bisim_iterator_type = Type.mk_thy_type
    {Thy = Refute_ModelFinder_Names.refute_theory,
     Tyop = Refute_ModelFinder_Names.bisim_iterator_tyop, Args = []}

  fun bisim_const ty = Term.mk_thy_const
    {Thy = "refute", Name = "bisim",
     Ty = Type.-->(bisim_iterator_type,
       Type.-->(ty, Type.-->(ty, Type.bool)))}

  val bisim_iterator_max_const = Term.mk_thy_const
    {Thy = "refute", Name = "bisim_iterator_max",
     Ty = bisim_iterator_type}
  val bisim_suc_const = Term.mk_thy_const
    {Thy = "refute", Name = "bisim_suc",
     Ty = Type.-->(bisim_iterator_type, bisim_iterator_type)}
  val bisim_zero_const = Term.mk_thy_const
    {Thy = "refute", Name = "bisim_zero", Ty = bisim_iterator_type}

  fun mk_bitword_type bit = Type.mk_thy_type
    {Thy = "refute", Tyop = "bitword", Args = [bit]}

  val unsigned_bitword_type = mk_bitword_type unsigned_bit_type
  val signed_bitword_type = mk_bitword_type signed_bit_type

  fun is_bit_type ty = ty = unsigned_bit_type orelse ty = signed_bit_type

  fun is_bitword_type ty =
    case Lib.total Type.dest_thy_type ty of
        SOME {Thy = "refute", Tyop = "bitword", ...} => true
      | _ => false

  fun binarize_nat_and_int_in_type ty =
    if ty = num_type then unsigned_bitword_type
    else if ty = int_type then signed_bitword_type
    else if Type.is_vartype ty then ty
    else
      let val {Thy, Tyop, Args} = Type.dest_thy_type ty
      in Type.mk_thy_type {Thy = Thy, Tyop = Tyop,
           Args = map binarize_nat_and_int_in_type Args}
      end

  fun unbinarize_nat_and_int_in_type ty =
    if ty = unsigned_bitword_type then num_type
    else if ty = signed_bitword_type then int_type
    else if Type.is_vartype ty then ty
    else
      let val {Thy, Tyop, Args} = Type.dest_thy_type ty
      in Type.mk_thy_type {Thy = Thy, Tyop = Tyop,
           Args = map unbinarize_nat_and_int_in_type Args}
      end

  fun retype_constant layer term ty =
    if Term.type_of term = ty then term
    else
      case Lib.total Term.dest_thy_const term of
          SOME {Thy, Name, ...} =>
            let
              val generic = Term.prim_mk_const {Thy = Thy, Name = Name}
              val legal = Lib.can
                (Type.match_type (Term.type_of generic)) ty
            in
              if legal then Term.mk_thy_const {Thy = Thy, Name = Name, Ty = ty}
              else Refute_ModelFinder_Names.mk_reserved_var
                (Refute_ModelFinder_Names.reserved_prefix ^ layer ^
                 Refute_ModelFinder_Names.name_sep ^ Thy ^
                 Refute_ModelFinder_Names.name_sep ^ Name) ty
            end
        | NONE =>
            let val (name, _) = Term.dest_var term
            in Term.mk_var (name, ty) end

  (* The inverse of the degradation above, for reconstruction: a monomorphic
     constant that binarization retyped into a reserved variable is a
     constant again once the type is restored, and a model that keeps the
     reserved name displays an internal identifier instead.  The name alone
     does not decide it -- a reserved name of the same shape may belong to no
     constant, or to one this type does not fit -- so the constant is rebuilt
     only where the kernel accepts it. *)
  fun restore_retyped_constant term =
    case Lib.total Term.dest_var term of
        NONE => term
      | SOME (name, ty) =>
          if not (Refute_ModelFinder_Names.is_reserved_name name) then term
          else
            let
              val original = Refute_ModelFinder_Names.original_name name
              val (thy, constant) =
                Refute_ModelFinder_Names.strip_first_name_sep original
            in
              if thy = "" orelse constant = "" then term
              else Term.mk_thy_const {Thy = thy, Name = constant, Ty = ty}
            end handle HOL_ERR _ => term

  fun registered_frac_type ty =
    case Lib.total Type.dest_thy_type ty of
        SOME {Thy, Tyop, Args = []} =>
          (case registered_class {Thy = Thy, Tyop = Tyop} of
               SOME (Frac _) => true
             | _ => false)
      | _ => false

  fun frac_target_for_constant constant =
    let
      val key = original_const_key constant
      val source = Term.prim_mk_const {Thy = #Thy key, Name = #Name key}
      fun merge (NONE, target) = target
        | merge (target, NONE) = target
        | merge (SOME left, SOME right) =
            if left = right then SOME left else raise Match
      fun descend source_ty target_ty =
        if source_ty = frac_type then
          if registered_frac_type target_ty then SOME target_ty else raise Match
        else if Type.is_vartype source_ty then NONE
        else
          let
            val source_parts = Type.dest_thy_type source_ty
            val target_parts = Type.dest_thy_type target_ty
            val _ = if #Thy source_parts = #Thy target_parts andalso
                           #Tyop source_parts = #Tyop target_parts andalso
                           length (#Args source_parts) =
                             length (#Args target_parts) then ()
                    else raise Match
          in
            ListPair.foldlEq (fn (source_arg, target_arg, result) =>
              merge (result, descend source_arg target_arg)) NONE
              (#Args source_parts, #Args target_parts)
          end
    in
      descend (Term.type_of source) (Term.type_of constant)
    end handle HOL_ERR _ => NONE | Match => NONE

  fun replace_frac_type target ty =
    if ty = frac_type then target
    else if Type.is_vartype ty then ty
    else
      let val {Thy, Tyop, Args} = Type.dest_thy_type ty
      in Type.mk_thy_type
        {Thy = Thy, Tyop = Tyop,
         Args = map (replace_frac_type target) Args}
      end

  (* A monomorphic Frac operation retyped to a registered carrier cannot be
     a HOL constant.  All such occurrences, including the synthetic typedef's
     abs/rep pair, must nevertheless denote one reserved constant layer.
     A different layer string here creates a second Kodkod relation with the
     same printed raw name and disconnects the carrier axioms from
     operations. *)
  fun retype_frac_constant term ty = retype_constant "frac" term ty

  fun specialize_frac_prop target wanted prop =
    let
      val wanted_key = original_const_key wanted
      fun transform candidate =
        if Term.is_var candidate then
          let val (name, ty) = Term.dest_var candidate
          in Term.mk_var (name, replace_frac_type target ty) end
        else if Term.is_const candidate then
          let
            val ty = replace_frac_type target (Term.type_of candidate)
          in
            if same_key (original_const_key candidate) wanted_key andalso
               ty = Term.type_of wanted then wanted
            else retype_frac_constant candidate ty
          end
        else if Term.is_abs candidate then
          let val (variable, body) = Term.dest_abs candidate
          in Term.mk_abs (transform variable, transform body) end
        else
          let val (function, argument) = Term.dest_comb candidate
          in Term.mk_comb (transform function, transform argument) end
    in
      transform prop
    end

  fun fun_type (domain, range) = Type.-->(domain, range)
  fun binary_type argument result =
    fun_type (argument, fun_type (argument, result))

  fun cart_type_parts ty = Lib.total fcpSyntax.dest_cart_type ty

  fun numeric_type_card ty =
    case Lib.total fcpLib.index_to_num ty of
        SOME card =>
          SOME (Arbnum.toInt card
            handle Overflow =>
              raise Refute_ModelFinder_Util.TOO_LARGE
                ("Refute_ModelFinder_HOL.numeric_type_card",
                 "finite type cardinality does not fit in int"))
      | NONE => NONE

  fun word_dimension ty =
    Option.mapPartial numeric_type_card
      (Lib.total wordsSyntax.dest_word_type ty)

  (* The same projection where the caller has already established that the
     type is a word one, so a miss is an internal error. *)
  fun word_width ty =
    case word_dimension ty of
        SOME width => width
      | NONE => raise err "word_width" "not a word type"

  (* A word of concrete width is a native numeric carrier: exactly [2^w]
     atoms, atom [j] denoting [n2w j].  That makes it interpreted rather
     than a datatype, even though it shares the [cart] operator with
     general finite Cartesian products, whose constructor [mk_cart] takes a
     function into [:'a finite_image]. *)
  fun is_word_type ty = Option.isSome (word_dimension ty)

  (* [n2w] of a numeral at a concrete width: the encoder folds it into the
     single carrier atom that denotes it. *)
  fun is_word_literal term =
    Lib.can wordsSyntax.dest_mod_word_literal term

  (* [type_has p ty]: [p] accepts [ty] or some type nested inside it.
     [term_mentions p]: some subterm's type does.  The carrier tests
     (word, char, num-typedef) differ only in the leaf predicate, so
     they share this walk rather than each getting one. *)
  fun type_has p ty =
    p ty orelse
    (List.exists (type_has p) (#Args (Type.dest_thy_type ty))
     handle HOL_ERR _ => false)

  fun term_mentions p term =
    Lib.can (HolKernel.find_term (type_has p o Term.type_of)) term

  (* The width of the word type a word operation acts on. *)
  fun word_op_dimension ty =
    get_first word_dimension
      (let val (domains, range) = boolSyntax.strip_fun ty
       in domains @ [range] end)

  (* [:char] is the same kind of carrier as a word: exactly 256 atoms, atom
     [j] denoting [CHR j].  Reading it as the typedef it is defined as costs a
     [num] carrier of 256 values and puts the numeral 256 in the axiom set,
     which is enough on its own to switch binarization on. *)
  val char_card = 256

  fun is_char_type ty =
    case Lib.total Type.dest_thy_type ty of
        SOME {Thy = "string", Tyop = "char", Args = []} => true
      | _ => false

  (* Word and char are the same kind of carrier: an atom's universe index is
     its value, so both need sequential integer bounds and both are atomic
     for the scope search. *)
  fun is_exact_carrier_type ty = is_word_type ty orelse is_char_type ty

  (* [CHR] of a numeral below 256: the encoder folds it into the single
     carrier atom that denotes it, so no [num] carrier holding the code is
     needed.  Above 255 [CHR] is unspecified and stays an application. *)
  fun is_char_literal term =
    case Lib.total Term.dest_comb term of
        SOME (head, argument) =>
          (case Lib.total Term.dest_thy_const head of
               SOME {Thy = "string", Name = "CHR", ...} =>
                 (case Lib.total numSyntax.int_of_term argument of
                      SOME value => value >= 0 andalso value < char_card
                    | NONE => false)
             | _ => false)
      | NONE => false

  (* Whether a char operation's type touches the carrier at all. *)
  fun is_char_op_type ty =
    let val (domains, range) = boolSyntax.strip_fun ty
    in List.exists is_char_type (domains @ [range]) end

  (* The width of a value-list carrier: a word
     type's own, and 8 for [:char], whose values are the codes below 256. *)
  fun carrier_width ty =
    case word_dimension ty of
        SOME width => SOME width
      | NONE => if is_char_type ty then SOME 8 else NONE

  (* The value a char literal stands for. *)
  fun char_literal_code term =
    if is_char_literal term then
      Lib.total numSyntax.int_of_term (#2 (Term.dest_comb term))
    else NONE

  (* The built-in orders on [num] and [int], with their carrier and
     whether they are strict. *)
  val order_consts =
    [({Thy = "prim_rec", Name = "<"}, num_type, true),
     ({Thy = "arithmetic", Name = "<="}, num_type, false),
     ({Thy = "integer", Name = "int_lt"}, int_type, true),
     ({Thy = "integer", Name = "int_le"}, int_type, false)]

  val order_const_names =
    map (fn ({Thy, Name}, _, _) => Thy ^ "$" ^ Name) order_consts

  val built_in_typed_consts =
    [(({Thy = "num", Name = "0"}, num_type), 0),
     (({Thy = "arithmetic", Name = "+"},
       binary_type num_type num_type), 0),
     (({Thy = "arithmetic", Name = "-"},
       binary_type num_type num_type), 0),
     (({Thy = "arithmetic", Name = "*"},
       binary_type num_type num_type), 0),
     (({Thy = "arithmetic", Name = "DIV"},
       binary_type num_type num_type), 0),
     (* MOD has no nut primitive: it unfolds through the refute_simp
        clause num_mod_simp (refuteScript.sml). *)
     (({Thy = "integer", Name = "int_of_num"},
       fun_type (num_type, int_type)), 0),
     (({Thy = "integer", Name = "int_add"},
       binary_type int_type int_type), 0),
     (({Thy = "integer", Name = "int_sub"},
       binary_type int_type int_type), 0),
     (({Thy = "integer", Name = "int_mul"},
       binary_type int_type int_type), 0),
     (({Thy = "integer", Name = "int_div"},
       binary_type int_type int_type), 0),
     (* int_mod, int_quot and int_rem have ersatz rows (builtin_ersatz). *)
     (({Thy = "integer", Name = "int_neg"},
       fun_type (int_type, int_type)), 0)] @
    map (fn (key, ty, _) => ((key, binary_type ty Type.bool), 2))
      order_consts

  (* [built_in_typed_consts] matches one exact type, which cannot express
     "at any concrete width", so the word family needs its own lookup.  The
     direct tier of D4: literals through [n2w]/[w2n], the modular ring, the
     unsigned and signed orders, and the bitwise/shift group.  Everything else
     at a word type is refused by name in [unfold_defs_in_term]. *)
  val word_tier_consts =
    [({Thy = "words", Name = "n2w"}, 0),
     ({Thy = "words", Name = "w2n"}, 0),
     ({Thy = "words", Name = "word_add"}, 0),
     ({Thy = "words", Name = "word_sub"}, 0),
     ({Thy = "words", Name = "word_mul"}, 0),
     ({Thy = "words", Name = "word_2comp"}, 0),
     ({Thy = "words", Name = "word_1comp"}, 0),
     ({Thy = "words", Name = "word_and"}, 0),
     ({Thy = "words", Name = "word_or"}, 0),
     ({Thy = "words", Name = "word_xor"}, 0),
     ({Thy = "words", Name = "word_lsl"}, 0),
     ({Thy = "words", Name = "word_lsr"}, 0),
     ({Thy = "words", Name = "word_asr"}, 0),
     ({Thy = "words", Name = "word_lo"}, 2),
     ({Thy = "words", Name = "word_ls"}, 2),
     ({Thy = "words", Name = "word_hi"}, 2),
     ({Thy = "words", Name = "word_hs"}, 2),
     ({Thy = "words", Name = "word_lt"}, 2),
     ({Thy = "words", Name = "word_le"}, 2),
     ({Thy = "words", Name = "word_gt"}, 2),
     ({Thy = "words", Name = "word_ge"}, 2)]

  (* Every row of the word operation registry is
     built in too: an operation with a row is encoded from its table, not
     unfolded and not an unknown value. *)
  val word_built_in_consts =
    word_tier_consts @
    List.mapPartial (fn (row : Refute_ModelFinder_Words.row) =>
      let val key = {Thy = #Thy row, Name = #Name row}
      in
        if #Thy row <> "words" orelse
           List.exists (fn (other, _) => same_key key other)
             word_tier_consts then NONE
        else SOME (key, 0)
      end) Refute_ModelFinder_Words.rows

  (* The direct tier at [:char]: the two morphisms, which are the carrier's
     numbering, and the four orders, which are that numbering's order.
     Everything else on characters is an ordinary definition and unfolds. *)
  val char_built_in_consts =
    [({Thy = "string", Name = "CHR"}, 0),
     ({Thy = "string", Name = "ORD"}, 0),
     ({Thy = "string", Name = "char_lt"}, 2),
     ({Thy = "string", Name = "char_le"}, 2),
     ({Thy = "string", Name = "char_gt"}, 2),
     ({Thy = "string", Name = "char_ge"}, 2)]

  (* The tables above are searched by key a few
     times per constant occurrence, so each is indexed once, at load; the
     first row of a key wins, as it did in the list. *)
  fun first_row_index rows =
    List.foldl (fn ((key, value), table) =>
      if KNametab.defined table key then table
      else KNametab.update (key, value) table) KNametab.empty rows

  val generic_index = first_row_index built_in_consts
  val word_index = first_row_index word_built_in_consts
  val char_index = first_row_index char_built_in_consts

  (* Buckets are newest-first, as [KNametab.cons_list] leaves them. *)
  val typed_index =
    List.foldl (fn (((key, ty), arity), table) =>
      KNametab.cons_list (key, (ty, arity)) table)
      KNametab.empty built_in_typed_consts

  fun keyed_built_in_arity index key = KNametab.lookup index key

  val generic_built_in_arity = keyed_built_in_arity generic_index

  fun typed_built_in_arity key ty =
    Option.map #2 (List.find (fn (other_ty, _) => ty = other_ty)
      (rev (KNametab.lookup_list typed_index key)))

  (* Both carriers' tables are single-theory, so the theory name decides
     before the type guard runs.  That matters: these two are reached
     only after the generic and typed tables miss -- i.e. for every
     ordinary constant -- and the type guards below each walk the
     constant's whole type. *)
  fun word_built_in_arity key ty =
    if #Thy key <> "words" then NONE
    else if Option.isSome (word_op_dimension ty) then
      keyed_built_in_arity word_index key
    else NONE

  fun char_built_in_arity key ty =
    if #Thy key <> "string" then NONE
    else if is_char_op_type ty then
      keyed_built_in_arity char_index key
    else NONE

  (* The four built-in tables searched in one order, first hit wins.  A
     new carrier table is added here rather than at each caller. *)
  fun any_built_in_arity key ty =
    Lib.get_first (fn lookup => lookup ())
      [fn () => generic_built_in_arity key,
       fn () => typed_built_in_arity key ty,
       fn () => word_built_in_arity key ty,
       fn () => char_built_in_arity key ty]

  (* Outside the direct tier a word operation is not unfolded: the
     definitions of width changes, bit fields and rotations run through
     [fcp] indexing, which no encoder reads, so unfolding them only
     replaces a precise complaint with an obscure one.  The net is every
     word-typed constant of the word and fcp theories that the tier omits.
     Such an operation is an unknown value named
     in the outcome's reasons, not a declined goal; it was refused by name. *)
  fun unencoded_word_op constant =
    let
      val {Thy, Name, ...} = Term.dest_thy_const constant
      val key = {Thy = Thy, Name = Name}
      val ty = Term.type_of constant
    in
      if (Thy = "words" orelse Thy = "fcp") andalso
         Option.isSome (word_op_dimension ty) andalso
         not (KNametab.defined word_index key) then
        (* the name only; the reason is worded where it is reported *)
        SOME (Thy ^ "$" ^ Name)
      else NONE
    end handle HOL_ERR _ => NONE

  fun result_type_after 0 ty = ty
    | result_type_after count ty =
        result_type_after (count - 1) (#2 (Type.dom_rng ty))

  fun arity_of_built_in_const constant =
    any_built_in_arity (original_const_key constant)
      (unbinarize_nat_and_int_in_type (Term.type_of constant))
    handle HOL_ERR _ => NONE

  fun is_built_in_const constant =
    Option.isSome (arity_of_built_in_const constant)

  fun is_registered_lfp constant =
    KNametab.defined (IndDefLib.rule_induction_map ())
      (original_const_key constant)
    handle HOL_ERR _ => false

  fun is_registered_gfp constant =
    KNametab.defined (CoIndDefLib.coinduction_map ())
      (original_const_key constant)
    handle HOL_ERR _ => false

  fun fixpoint_kind_from_memberships gfp lfp =
    if gfp then Gfp else if lfp then Lfp else NoFp

  fun raw_fixpoint_kind constant =
    fixpoint_kind_from_memberships
      (is_registered_gfp constant) (is_registered_lfp constant)

  fun is_never_unfold_const constant =
    let
      val key = const_key constant
      val ty = Term.type_of constant
    in
      Option.isSome (any_built_in_arity key ty) orelse
      raw_fixpoint_kind constant <> NoFp
    end handle HOL_ERR _ => false

  (* A generated unroll name is shared by all type instances of its source
     predicate.  Do not reuse a polymorphic equation after instantiation if
     its iterator marker still carries another instance's token. *)
  fun has_matching_iterator_markers constant prop =
    case Lib.total Term.dest_var constant of
        SOME (name, ty) =>
          if Refute_ModelFinder_Names.is_unrolled_name name then
            let
              val (iterator_ty, _) = Type.dom_rng ty
              val token = String.extract
                (Type.dest_vartype iterator_ty, 1, NONE)
              val zero = Refute_ModelFinder_Names.mk_iterator_zero
                token iterator_ty
              val successor = Refute_ModelFinder_Names.mk_iterator_suc
                token iterator_ty
              fun matches candidate =
                case Lib.total Term.dest_var candidate of
                    SOME (candidate_name, _) =>
                      if Refute_ModelFinder_Names.is_iterator_zero_name
                           candidate_name then
                        Term.aconv candidate zero
                      else if
                        Refute_ModelFinder_Names.is_iterator_suc_name
                          candidate_name then
                        Term.aconv candidate successor
                      else true
                  | NONE => true
            in
              List.all matches (HolKernel.find_terms Term.is_var prop)
            end
            handle HOL_ERR _ => false
          else true
      | NONE => true

  fun def_entries_for_const table constant =
    if is_built_in_const constant then []
    else
      let
        (* each with the table's own entry, which is the fact used *)
        val (props, use) =
          case frac_target_for_constant constant of
              NONE =>
                (map (fn prop => (prop, prop)) (table_lookup table constant),
                 use_entry constant)
            | SOME target =>
                let val key = original_const_key constant
                in
                  (rev (KNametab.lookup_list table key)
                   |> map (fn entry =>
                        (entry, specialize_frac_prop target constant entry)),
                   use_fact)
                end
      in
        props
        |> List.mapPartial (fn (entry, prop) =>
             case matching_instantiations constant prop of
                 first :: _ =>
                   if has_matching_iterator_markers constant first then
                     (use entry; SOME (entry, first))
                   else NONE
               | [] => NONE)
      end

  fun def_props_for_const table constant =
    map #2 (def_entries_for_const table constant)

  fun all_instantiations constant prop =
    let
      val key = const_key constant
      fun is_matching term =
        Term.is_const term andalso same_key (const_key term) key
      fun instantiate occurrence =
        SOME (Term.inst
          (Type.match_type (Term.type_of occurrence)
             (Term.type_of constant)) prop)
        handle HOL_ERR _ => NONE
    in
      HolKernel.find_terms is_matching prop
      |> List.mapPartial instantiate
      |> Util.distinct_terms
    end

  fun nondef_props_for_const table constant =
    List.concat (map (fn entry =>
        case all_instantiations constant entry of
            [] => []
          | instances => (use_entry constant entry; instances))
      (table_lookup table constant))
    |> Util.distinct_terms

  (* [deviation from upstream] Whether a list of arguments consists of
     distinct variables. *)
  fun distinct_vars [] = true
    | distinct_vars (variable :: rest) =
        Term.is_var variable andalso
        not (List.exists (Term.aconv variable) rest) andalso
        distinct_vars rest

  fun normalized_rhs_of prop =
    let
      val (_, body) = boolSyntax.strip_forall prop
      val (premises, conclusion) = boolSyntax.strip_imp body
      val (left, right) = boolSyntax.dest_eq conclusion
      val (_, arguments) = HolKernel.strip_comb left
    in
      if null premises andalso distinct_vars arguments then
        SOME (Term.list_mk_abs (arguments, right))
      else NONE
    end handle HOL_ERR _ => NONE

  fun get_def_of_const table constant =
    case rev (def_props_for_const table constant) of
        latest :: _ => normalized_rhs_of latest
      | [] => NONE

  fun tick counter = counter := !counter + 1

  fun raw_def_of_const_ext (unfold_table, fallback_table) constant =
    case Lib.total Term.dest_var constant of
        SOME (name, _) =>
          if Refute_ModelFinder_Names.is_reserved_name name andalso
             not (Option.isSome (frac_target_for_constant constant)) then NONE
          else Option.map (fn definition => (false, definition))
            (get_def_of_const fallback_table constant)
      | NONE =>
          (case get_def_of_const unfold_table constant of
               SOME definition => SOME (true, definition)
             | NONE => Option.map (fn definition => (false, definition))
                 (get_def_of_const fallback_table constant))

  (* The definition of a constant instance, whether it is inlined whatever
     its size, and its size; looked up in the tables once. *)
  fun def_info_of_const ({lookups, ...} : mf_context) constant =
    #definition (!lookups) constant

  fun def_of_const_ext context constant =
    Option.map (fn (force, definition, _) => (force, definition))
      (def_info_of_const context constant)

  fun def_of_const context = Option.map #2 o def_of_const_ext context

  fun fixpoint_kind_of_head head =
    if not (Term.is_const head) then NoFp
    else if same_key (const_key head) {Thy = "fixedPoint", Name = "gfp"}
    then Gfp
    else if same_key (const_key head) {Thy = "fixedPoint", Name = "lfp"}
    then Lfp
    else NoFp

  fun fixpoint_kind_of_rhs rhs =
    fixpoint_kind_of_head
      (#1 (HolKernel.strip_comb (#2 (Term.strip_abs rhs))))
    handle HOL_ERR _ => NoFp

  fun constants_in term =
    let
      fun step (constant, (seen, result)) =
        let val key = const_key constant
        in
          if KNametab.defined seen key then (seen, result)
          else (KNametab.update (key, ()) seen, (key, constant) :: result)
        end
    in
      List.foldl step (KNametab.empty, [])
        (HolKernel.find_terms Term.is_const term)
      |> rev o #2
    end

  fun nondef_table_for props =
    List.foldl (fn (prop, table) =>
      List.foldl (fn ((key, _), result) =>
        KNametab.cons_list (key, prop) result)
        table (constants_in prop)) KNametab.empty props

  fun oldest_first_theories () =
    Theory.ancestry "-" @ [Theory.current_theory ()]

  fun definitions_of theory =
    if theory = Theory.current_theory () then Theory.current_definitions ()
    else DB.definitions theory

  fun axioms_of theory =
    if theory = Theory.current_theory () then Theory.current_axioms ()
    else DB.axioms theory

  (* Bracketed tools may transiently register a DefnBase presentation and
     then delete its scratch constant.  The DefnBase store retains such
     entries, and current_userdefs reconstructs every presentation with
     prim_mk_const, so one stale entry makes an otherwise unrelated later
     MF run fail.  Discover presentations through the live constant table
     instead, so lookup_userdef is called only on constants that still
     exist. *)
  fun live_userdefs () =
    List.mapPartial (fn constant =>
      DefnBase.lookup_userdef constant handle HOL_ERR _ => NONE)
      (Term.all_consts ())

  fun presentation_key {const, ...} = const_key const

  (* Folded into a key set once per make_tables: raw_standard_props tests
     every equation of every ancestor definition against it. *)
  fun presentation_key_set presentations =
    List.foldl (fn (presentation, table) =>
      KNametab.update (presentation_key presentation, ()) table)
      KNametab.empty presentations

  fun has_presentation keys key = KNametab.defined keys key

  (* DefnBase keeps a registered theorem as each constant's clauses, each
     with only its own free variables.  A clause is derived from the
     theorem the database holds under the registered name when that holds
     every clause DefnBase kept of it, and from those clauses otherwise (a
     [local] or rebound name). *)
  fun standard_user_props presentations =
    let
      val stored = List.mapPartial (fn {thm, thmname, ...} =>
          case thm of
              DefnBase.STDEQNS theorem => SOME (thmname, theorem)
            | DefnBase.OTHER _ => NONE) presentations
      val registrations = List.foldl (fn ((thmname, theorem), table) =>
          KNametab.cons_list (thmname, theorem) table)
        KNametab.empty stored
      fun source (thmname as {Thy, Name}) =
        let
          val kept =
            Drule.LIST_CONJ (KNametab.lookup_list registrations thmname)
          fun holds theorem =
            let val clauses = map Thm.concl (Drule.CONJUNCTS theorem)
            in
              List.all (fn clause => Refute_Util.aconv_member clause clauses)
                (map Thm.concl (Drule.CONJUNCTS kept))
            end
        in
          case Lib.total (DB.fetch Thy) Name of
              SOME theorem => if holds theorem then theorem else kept
            | NONE => kept
        end
    in
      List.concat (map (fn (thmname, theorem) =>
          split_clauses_from (source thmname) Drule.CONJUNCTS theorem)
        stored)
    end

  (* Clean DefnBase equations take precedence.  In particular, this keeps
     TotalDefn functions on their STDEQNS rules instead of exposing WFREC;
     raw DB definitions fill only constants with no user presentation. *)
  fun raw_standard_props presentations =
    let
      val keys = presentation_key_set presentations
      fun from_theorem (_, theorem) =
        let
          fun usable (key, equation) =
            if has_presentation keys key then []
            else split_clauses_from theorem Drule.CONJUNCTS equation
        in
          List.concat (map usable (DefnBase.defn_eqns theorem))
        end handle DefnBase.nonstdform => []
    in
      List.concat (map (fn theory =>
        List.concat (map from_theorem (definitions_of theory)))
        (oldest_first_theories ()))
    end

  fun choice_spec_entries () =
    let
      fun same_conclusion left right =
        Term.aconv (Thm.concl left) (Thm.concl right)
      fun eligible theory theorem (_, constant) =
        #Thy (const_key constant) = theory andalso
        (case DefnBase.lookup_userdef constant of
             SOME {thm = DefnBase.STDEQNS _, ...} => false
           | SOME {thm = DefnBase.OTHER other, ...} =>
               same_conclusion theorem other
           | NONE => true)
      fun from_definition theory (_, theorem) =
        ((DefnBase.constants_of_defn theorem; [])
         handle DefnBase.nonstdform =>
           constants_in (theorem_term theorem)
           |> List.filter (eligible theory theorem)
           |> map (fn (key, _) => (key, theorem_term theorem)))
    in
      List.concat (map (fn theory =>
        List.concat (map (from_definition theory)
          (definitions_of theory))) (oldest_first_theories ()))
    end

  (* A conjunction under a user theorem's quantifiers is split into its
     clauses: kept whole it is keyed under [/\] and never used. *)
  val theorem_clauses = split_clauses Drule.BODY_CONJUNCTS

  fun raw_theorem_set_props set =
    List.concat (map clauses_of (rev (#getDB set ())))

  (* def_table_for raises on a clause with no constant under the
     definition, and that aborts harvesting for the whole call.  A user
     set must not be able to do that: name the clause and drop it. *)
  fun keyable_props label props =
    List.filter (fn prop =>
      Lib.can pair_for_prop prop orelse
      (Refute_Core.Private.warn "Refute_ModelFinder_HOL" "make_tables"
         ("ignoring unkeyable " ^ label ^ " clause"); false)) props

  (* Per theorem: the clauses kept, and those with no constant to key on. *)
  fun theorem_set_props set label =
    map (fn theorem =>
      let
        fun keyed clause =
          Option.mapPartial (Option.filter (Lib.can pair_for_prop))
            (equationalize_term label clause)
        val (kept, dropped) =
          List.foldr (fn (clause, (kept, dropped)) =>
            case keyed clause of
                SOME prop => (prop :: kept, dropped)
              | NONE => (kept, clause :: dropped))
            ([], []) (theorem_clauses theorem)
      in
        (kept, dropped)
      end) (rev (#getDB set ()))

  fun user_simp_props presentations =
    standard_user_props presentations
    |> List.mapPartial (equationalize_term "user definition")

  (* how often the theory ancestry was scanned *)
  val ancestry_scans : int ref = ref 0

  (* built once per theory state, see below *)
  fun build_tables () =
    let
      val _ = ancestry_scans := !ancestry_scans + 1
      val presentations = live_userdefs ()
      val fallback_props = standard_user_props presentations @
        raw_standard_props presentations
      val unfold_props = clauses_of (DB.fetch "bool"
        "EXISTS_UNIQUE_DEF") @
        keyable_props "refute_unfold"
          (raw_theorem_set_props Refute_Core.refute_unfold)
      val refute_simp_props =
        theorem_set_props Refute_Core.refute_simp "refute_simp"
      val refute_psimp_props =
        theorem_set_props Refute_Core.refute_psimp "refute_psimp"
      val choice_table = List.foldl (fn ((key, prop), table) =>
        KNametab.cons_list (key, prop) table) KNametab.empty
        (choice_spec_entries ())
    in
      {def_tables = (def_table_for unfold_props,
                     def_table_for fallback_props),
       user_simp_table = def_table_for (user_simp_props presentations),
       refute_simp_props = refute_simp_props,
       refute_psimp_props = refute_psimp_props,
       choice_spec_table = choice_table}
    end

  (* The theory-wide tables are built from the
     whole theory ancestry, which takes seconds on a large theory, so they
     are kept across calls.  What they were built from is the theory (every
     event of the theory database but a temporary binding gives
     [theory_generation] a fresh value) and the three theorem sets they
     read.  A call finds its tables again only when neither changed, and
     otherwise builds them anew.  The generation and the caches live in the
     context, so a restored or pinned context, which fires no theory event,
     reads only what was built in it.  [ancestry_scans] counts the builds,
     which the selftests read. *)
  val theory_generation : unit ref Refute_Session.state =
    Refute_Session.state "theory_generation" (ref ())

  val _ = Theory.register_hook
    ("Refute_ModelFinder_HOL.theory_generation", fn delta =>
      let
        val temporary =
          case delta of
              TheoryDelta.NewBinding (name, _) => Theory.is_temp_binding name
            | TheoryDelta.UpdBinding (name, _) => Theory.is_temp_binding name
            | TheoryDelta.DelBinding name => Theory.is_temp_binding name
            | _ => false
      in
        if temporary then ()
        else Refute_Session.publish theory_generation (fn _ => ref ())
      end)

  (* [userdefs] names each registered definition presentation: a
     [DefnBase.register_defn] on an existing theorem changes the tables
     without any theory delta.  It reads them through [live_userdefs],
     for the stale entries described there. *)
  type theory_stamp =
    {generation : unit ref, sets : thm list list,
     userdefs : KernelSig.kernelname list}

  fun theory_stamp () : theory_stamp =
    {generation = Refute_Session.read theory_generation,
     sets = map (fn set => #getDB set ())
       [Refute_Core.refute_unfold, Refute_Core.refute_simp,
        Refute_Core.refute_psimp],
     userdefs = map #thmname (live_userdefs ())}

  fun same_theory_stamp (left : theory_stamp) (right : theory_stamp) =
    #generation left = #generation right andalso
    #userdefs left = #userdefs right andalso
    ListPair.allEq (fn (lefts, rights) =>
      ListPair.allEq (fn (l, r) =>
        Portable.pointer_eq (l, r) orelse
        (Term.identical (Thm.concl l) (Thm.concl r) andalso
         ListPair.allEq (Lib.uncurry Term.identical)
           (Thm.hyp l, Thm.hyp r) andalso
         (* a theorem's tag decides whether its clauses are refused *)
         Tag.dest_tag (Thm.tag l) = Tag.dest_tag (Thm.tag r)))
        (lefts, rights))
      (#sets left, #sets right)

  (* Concurrent calls may build the same value twice; either is right for
     the stamp it was taken under, and the later store wins.  What the build
     held ([kept]) is stored with the value and held again by each call
     that finds it, so a cached table refuses as a fresh build would. *)
  type 'a theory_cache =
    (theory_stamp * ('a * (term * string) list)) option Refute_Session.state

  fun cached_over_theory (cell : 'a theory_cache) (build : unit -> 'a) : 'a =
    let
      val stamp = theory_stamp ()
      fun rebuild () =
        let val (value, held) = kept build
        in
          Refute_Session.update cell (fn _ => SOME (stamp, (value, held)));
          value
        end
    in
      case Refute_Session.read cell of
          SOME (stored, (value, held)) =>
            if same_theory_stamp stored stamp then (List.app hold held; value)
            else rebuild ()
        | NONE => rebuild ()
    end

  type tables =
    {def_tables : const_table * const_table,
     user_simp_table : const_table,
     refute_simp_props : (term list * term list) list,
     refute_psimp_props : (term list * term list) list,
     choice_spec_table : term list KNametab.table}

  val tables_cache : tables theory_cache =
    Refute_Session.state "tables_cache" NONE

  fun make_tables () = cached_over_theory tables_cache build_tables

  val core_theories = "bool" :: Theory.ancestry "bool"

  fun is_core_theory theory = Lib.mem theory core_theories

  val nondefs_key : term list Refute_Core.call_key = Refute_Core.call_key ()

  (* Shared by every backend of one Refute call. *)
  (* kept across calls, see [make_tables] *)
  val nondefs_cache : term list theory_cache =
    Refute_Session.state "nondefs_cache" NONE

  (* Not through the call's memo, so that an enclosing cached build holds
     what it holds. *)
  fun nondefs_over_theory () =
    cached_over_theory nondefs_cache (fn () =>
      (ancestry_scans := !ancestry_scans + 1;
       oldest_first_theories ()
       |> List.filter (not o is_core_theory)
       |> List.concat o map (map (theorem_term o #2) o axioms_of)))

  fun all_nondefs_of () =
    Refute_Core.call_memo nondefs_key nondefs_over_theory

  fun is_poly_term term = not (null (Term.type_vars_in_term term))

  val const_nondef_table = nondef_table_for

  fun choice_spec_props_for_const
        ({choice_spec_table, ...} : mf_context) constant =
    nondef_props_for_const choice_spec_table constant

  fun is_choice_spec_fun context constant =
    not (null (choice_spec_props_for_const context constant))

  fun prop_key prop = #1 (pair_for_prop prop)

  fun case_prop_key prop =
    let
      val (_, body) = boolSyntax.strip_forall prop
      val (premises, equation) = boolSyntax.strip_imp body
      val (left, _) = boolSyntax.dest_eq equation
      val (head, arguments) = HolKernel.strip_comb left
    in
      if null premises andalso Term.is_const head andalso
         List.all Term.is_var arguments then SOME (const_key head)
      else NONE
    end
    handle HOL_ERR _ => NONE

  fun same_conclusion left right =
    Term.aconv (Thm.concl left) (Thm.concl right)

  fun registered_stem Lfp key stem =
        (let
           val theorem = DB.fetch (#Thy key) (stem ^ "_strongind")
           val registered = Option.getOpt
             (KNametab.lookup (IndDefLib.rule_induction_map ()) key, [])
         in
           List.exists (same_conclusion theorem) registered
         end
         handle HOL_ERR _ => false)
    | registered_stem Gfp key stem =
        (let
           val theorem = DB.fetch (#Thy key) (stem ^ "_coind")
           val registered = Option.getOpt
             (KNametab.lookup (CoIndDefLib.coinduction_map ()) key, [])
         in
           List.exists (same_conclusion theorem) registered
         end
         handle HOL_ERR _ => false)
    | registered_stem NoFp _ _ = false

  fun theorem_has_member key theorem =
    List.exists (fn prop =>
      case case_prop_key prop of
          SOME head => same_key head key
        | NONE => false) (quantified_conjuncts theorem)
    handle HOL_ERR _ => false

  fun drop_cases_suffix name =
    String.substring (name, 0, size name - size "_cases")

  fun locate_cases_theorem kind ({Thy, Name} : kname) =
    let
      val key = {Thy = Thy, Name = Name}
      fun usable stem theorem =
        registered_stem kind key stem andalso
        theorem_has_member key theorem
      fun scan () =
        List.find (fn (binding, theorem) =>
          String.isSuffix "_cases" binding andalso
          usable (drop_cases_suffix binding) theorem)
          (DB.theorems Thy)
        |> Option.map (fn (binding, theorem) =>
             (drop_cases_suffix binding, theorem))
      val fast = Lib.total (DB.fetch Thy) (Name ^ "_cases")
    in
      case fast of
          SOME theorem => if usable Name theorem then
              SOME (Name, theorem) else scan ()
        | NONE => scan ()
    end
    handle HOL_ERR _ => NONE

  (* The conclusion of the cases theorem a fixpoint constant's encodings
     would read, unvalidated; [] for any other constant. *)
  fun candidate_cases constant =
    let val kind = raw_fixpoint_kind constant
    in
      if kind = NoFp then []
      else
        case locate_cases_theorem kind (original_const_key constant) of
            SOME (_, theorem) => [Thm.concl theorem]
          | NONE => []
    end
    handle HOL_ERR _ => []

  (* Whether a constant in the bodies of the cases equations [equations]
     ([!xs. p xs <=> B], one per member), other than the members, reaches
     a member through [definitions] (the theorems, as terms, the model
     finder would send for a constant), transitively.  Every encoding of
     a predicate assumes that its cases bodies depend on its group only
     through the members' own occurrences; an IndDefLib cases theorem
     passes, since every constant in it predates the predicate. *)
  fun cases_reach_members definitions equations =
    let
      val sides = map (boolSyntax.dest_eq o #2 o boolSyntax.strip_forall)
        equations
      val members = map (#1 o HolKernel.strip_comb o #1) sides
      fun is_member c = List.exists (Term.same_const c) members
      val constants = HolKernel.find_terms Term.is_const
      fun reach _ [] = false
        | reach seen (c :: rest) =
            is_member c orelse
            (if List.exists (Term.same_const c) seen then reach seen rest
             else reach (c :: seen)
                    (List.concat (map constants (definitions c)) @ rest))
    in
      reach [] (List.filter (not o is_member)
                  (List.concat (map (constants o #2) sides)))
    end

  (* The theorems, as terms, the model finder may send for a constant:
     its definitional equations from every table, its choice
     specification and its cases theorem. *)
  fun sent_definitions
        (context as {def_tables = (unfold_table, fallback_table),
                     simp_table, psimp_table, ...} : mf_context) constant =
    List.concat (map (fn table => def_props_for_const table constant)
      [unfold_table, fallback_table, !simp_table, psimp_table]) @
    choice_spec_props_for_const context constant @
    candidate_cases constant

  fun fixpoint_base_theorem_name Lfp = "lfp_fixedpoint"
    | fixpoint_base_theorem_name Gfp = "gfp_greatest_fixedpoint"
    | fixpoint_base_theorem_name NoFp =
        raise err "fixpoint_base_theorem_name" "not a fixpoint kind"

  (* The definitional theorem for a hand-rolled [p = lfp F], fetched
     rather than reconstructed.  The DefnBase presentation answers for
     anything made by [Definition]/[Define]; the ancestry scan is the
     fallback for a raw [new_definition]. *)
  fun fixpoint_definition_theorem constant =
    let
      val key = original_const_key constant
      fun presented () =
        case DefnBase.lookup_userdef constant of
            SOME {thm = DefnBase.STDEQNS theorem, ...} => SOME theorem
          | _ => NONE
      fun matching theorem =
        List.find (fn (kid, _) => same_key kid key)
          (DefnBase.defn_eqns theorem handle DefnBase.nonstdform => [])
      fun in_theory theory =
        List.mapPartial (matching o #2) (definitions_of theory)
      fun scanned () =
        case rev (List.concat (map in_theory (oldest_first_theories ()))) of
            (_, theorem) :: _ => SOME theorem
          | [] => NONE
    in
      case presented () handle HOL_ERR _ => NONE of
          SOME theorem => SOME theorem
        | NONE => scanned ()
    end
    handle HOL_ERR _ => NONE

  (* Only the zero-ary shape [p = lfp F] is derivable: the fold in
     [derived_fixpoint_case_theorem] rewrites [lfp F] back to [p].
     Reading both off the theorem rather than off [def_of_const] keeps
     them generic -- def-table entries are instantiated to the queried
     constant, and a group built at one instance matches no other. *)
  fun fixpoint_definition_parts def_thm =
    let
      val (left, right) = boolSyntax.dest_eq (Thm.concl def_thm)
      val (head, arguments) = HolKernel.strip_comb right
    in
      if not (Term.is_const left) then NONE
      else
        case (fixpoint_kind_of_head head, arguments) of
            (NoFp, _) => NONE
          | (kind, [functional]) => SOME (kind, left, functional)
          | _ => NONE
    end
    handle HOL_ERR _ => NONE

  (* Discharge [monotone F] with HOL4's own monotonicity prover -- the
     one IndDefLib uses for the same purpose -- after unfolding
     [monotone_def]/[SUBSET_DEF]/[IN_DEF] with a fixed conversion.  It
     is syntax-directed and terminating, so its cost is a function of the
     term, not of the machine. *)
  fun prove_fixpoint_monotone functional =
    let
      open Tactical Tactic Rewrite
      fun fetch (thy, name) = SOME (DB.fetch thy name)
        handle HOL_ERR _ => NONE
      val unfold_thms = List.mapPartial fetch
        [("fixedPoint", "monotone_def"), ("pred_set", "SUBSET_DEF"),
         ("bool", "IN_DEF")]
      val monotone_const =
        Term.prim_mk_const {Thy = "fixedPoint", Name = "monotone"}
      val goal = boolSyntax.mk_icomb (monotone_const, functional)
      (* MONO_TAC wants [body[X] ==> body[Y]] with [!x. X x ==> Y x] to
         hand, so the SUBSET premise has to be pointwise *and* in the
         assumptions before it runs. *)
      val tactic = PURE_REWRITE_TAC unfold_thms THEN REPEAT GEN_TAC THEN
        PURE_REWRITE_TAC unfold_thms THEN BETA_TAC THEN STRIP_TAC THEN
        InductiveDefinition.MONO_TAC (!IndDefLib.the_monoset)
    in
      SOME (Tactical.TAC_PROOF (([], goal), tactic))
    end
    handle HOL_ERR _ => NONE

  (* The unrolling equation, obtained by instantiating
     [fixedPointTheory.lfp_fixedpoint] / [gfp_greatest_fixedpoint] with
     the discharged [monotone F] premise and folding [def_thm] backwards
     to replace [lfp F] / [gfp F] with the defined constant.  Building
     [F p = p]'s beta-reduct by hand instead would ship a premise-free
     copy of a premised theorem: [p = lfp (\X x. ~ X x)] is UNIV, so its
     unconditional unrolling [p x = ~ p x] is false of the predicate it
     claims to characterize. *)
  fun derived_fixpoint_case_theorem kind constant functional
        def_thm mono_thm =
    let
      val base = DB.fetch "fixedPoint" (fixpoint_base_theorem_name kind)
      val fixed_eq = Thm.CONJUNCT1
        (Thm.MP (Drule.ISPEC functional base) mono_thm)
      (* fixed_eq : |- F (lfp F) = lfp F  (or the gfp dual) *)
      val folded = Rewrite.PURE_REWRITE_RULE [Thm.SYM def_thm] fixed_eq
      (* folded : |- F p = p, both sides of type ['a -> bool] *)
      val domain = #1 (Type.dom_rng (Term.type_of constant))
      val variable = Term.variant (Term.free_vars_lr (Thm.concl folded))
        (Term.mk_var ("x", domain))
      val applied = Conv.CONV_RULE
        (Conv.LHS_CONV (Conv.DEPTH_CONV Thm.BETA_CONV))
        (Thm.AP_THM folded variable)
      (* applied : |- F p x [reduced] = p x *)
      val equation = Drule.GEN_ALL (Thm.SYM applied)
      (* Every step above is inference, so the equation is a theorem --
         but the fold is a rewrite, and a [def_thm] shape it does not
         match leaves [lfp F] standing where the constant should be.
         [derived_fixpoint_group] would then file the equation under
         [fixedPoint$lfp].  Decline instead. *)
      val (left, _) = boolSyntax.dest_eq
        (#2 (boolSyntax.strip_forall (Thm.concl equation)))
      val (head, _) = HolKernel.strip_comb left
    in
      if Term.is_const head andalso
         same_key (const_key head) (const_key constant)
      then SOME equation else NONE
    end
    handle HOL_ERR _ => NONE

  (* The case equation is an iff, so the introduction rule follows
     immediately; [intro_table] and the wf prover both want it. *)
  fun derived_fixpoint_rule_theorem case_thm =
    SOME (Drule.GEN_ALL (snd (Thm.EQ_IMP_RULE (Drule.SPEC_ALL case_thm))))
    handle HOL_ERR _ => NONE

  (* The fallback branch of [fixpoint_group_of_const] for a constant the
     IndDefLib/CoIndDefLib registries do not answer for.  Recognition is
     gated on discharging [monotone F]; a functional that fails the gate
     is not refused -- the raw [p = lfp F] definition still characterizes
     it soundly, merely at the cost of encoding [lfp] itself -- it is
     only diagnosed, at the verbosity [print_wf_cache] uses. *)
  fun derived_fixpoint_group
        (context as {intro_table, case_table, ...} : mf_context) constant =
    let
      fun diagnose kind =
        Refute_Core.Private.say 2
          ("The " ^ (if kind = Gfp then "coinductive" else "inductive") ^
           " predicate \"" ^ Parse.term_to_string constant ^
           "\" is headed by fixedPoint$" ^
           (if kind = Gfp then "gfp" else "lfp") ^
           " but is not registered and its monotonicity could not be " ^
           "discharged; Refute cannot derive its unrolling equation\n")
      fun install kind case_thm =
        let
          val () = use_theorem case_thm
          val cases = quantified_conjuncts case_thm
          val rules =
            case derived_fixpoint_rule_theorem case_thm of
                SOME rule_thm => quantified_conjuncts rule_thm
              | NONE => []
          val group : fixpoint_group =
            {kind = kind, stem = #Name (original_const_key constant),
             members = [original_const_key constant],
             rules = rules, cases = cases, derived = true}
          fun extend table props = List.foldl
            (fn (prop, entries) =>
              let val (head, value) = pair_for_prop prop
              in KNametab.cons_list (head, value) entries end)
            table props
          (* Both tables are built before either is assigned, so a raise
             cannot leave one populated for a group the caller discards. *)
          val intro_entries = extend (!intro_table) rules
          val case_entries = extend (!case_table) cases
        in
          intro_table := intro_entries;
          case_table := case_entries;
          SOME group
        end
      fun derive def_thm =
        case fixpoint_definition_parts def_thm of
            NONE => NONE
          | SOME (kind, generic, functional) =>
              (case prove_fixpoint_monotone functional of
                   NONE => (diagnose kind; NONE)
                 | SOME mono_thm =>
                     (case derived_fixpoint_case_theorem kind generic
                             functional def_thm mono_thm of
                          NONE => NONE
                        | SOME case_thm => install kind case_thm))
      (* Generated bound/unrolled constants share their source
         predicate's key and reach this function too, but have no
         def-table entry of their own; the group is the source
         predicate's either way, and the cache is keyed by that key. *)
      val key = original_const_key constant
      val original =
        if Term.is_const constant andalso same_key (const_key constant) key
        then constant
        else Term.prim_mk_const {Thy = #Thy key, Name = #Name key}
      (* A def-table lookup, so the theorem search stays off every
         constant that is not [lfp]/[gfp]-headed. *)
      val headed =
        case def_of_const context original of
            SOME rhs => fixpoint_kind_of_rhs rhs <> NoFp
          | NONE => false
    in
      if headed then
        Option.mapPartial derive (fixpoint_definition_theorem original)
      else NONE
    end
    handle HOL_ERR _ => NONE

  fun fixpoint_group_of_const
        (context as {intro_table, case_table, fixpoint_cache, ...}
           : mf_context)
        constant =
    if is_built_in_const constant then NONE
    else
      let
        val key = original_const_key constant
        val kind = raw_fixpoint_kind constant
        (* A registry hit that turns out to be unusable falls back to the
           derived group too: a malformed _cases/_rules pair is no reason
           to ignore a definition the equation can be derived from. *)
        fun cache_derived () =
          let val derived = derived_fixpoint_group context constant
          in
            fixpoint_cache := KNametab.update (key, derived) (!fixpoint_cache);
            derived
          end
      in
        case KNametab.lookup (!fixpoint_cache) key of
            SOME result => result
          | NONE =>
              if kind = NoFp then cache_derived ()
              else
                (case locate_cases_theorem kind key of
                     NONE => cache_derived ()
                   | SOME (stem, cases_theorem) =>
                       let
                         val rules_theorem = DB.fetch (#Thy key)
                           (stem ^ "_rules")
                         val cases = quantified_conjuncts cases_theorem
                         val rules = quantified_conjuncts rules_theorem
                         val member_options = map case_prop_key cases
                         val members = List.mapPartial (fn value => value)
                           member_options
                         val rule_heads = map prop_key rules
                         val valid = length members = length cases andalso
                           not (null rules) andalso
                           List.all (fn member =>
                             registered_stem kind member stem) members andalso
                           List.all (fn head => List.exists
                             (same_key head) members) rule_heads andalso
                           (* A theorem whose bodies reach the predicate
                              through a definition hides recursion: the
                              predicate has no cases theorem. *)
                           not (cases_reach_members
                                  (sent_definitions context) cases)
                         val _ = if valid then () else
                           raise err "fixpoint_group_of_const"
                             "malformed fixpoint theorem group"
                         val () = List.app use_theorem
                           [cases_theorem, rules_theorem]
                         val group : fixpoint_group =
                           {kind = kind, stem = stem, members = members,
                            rules = rules, cases = cases, derived = false}
                         fun install (member, entries) =
                           KNametab.update (member, SOME group) entries
                         val _ = fixpoint_cache :=
                           List.foldl install (!fixpoint_cache) members
                         val _ = intro_table := List.foldl
                           (fn (prop, table) =>
                             let val (head, value) = pair_for_prop prop
                             in KNametab.cons_list (head, value) table end)
                           (!intro_table) rules
                         val _ = case_table := List.foldl
                           (fn (prop, table) =>
                             let val (head, value) = pair_for_prop prop
                             in KNametab.cons_list (head, value) table end)
                           (!case_table) cases
                       in
                         SOME group
                       end
                       handle HOL_ERR _ => cache_derived ())
      end
      handle HOL_ERR _ => NONE

  fun fixpoint_kind_of_const context constant =
    case fixpoint_group_of_const context constant of
        SOME {kind, ...} => kind
      | NONE => raw_fixpoint_kind constant

  fun generated_name constant =
    case Lib.total Term.dest_var constant of
        SOME (name, _) =>
          if Refute_ModelFinder_Names.is_reserved_name name then SOME name
          else NONE
      | NONE => NONE

  fun is_fixpoint_bound_const constant =
    case generated_name constant of
        SOME name => Refute_ModelFinder_Names.is_ubfp_name name orelse
                     Refute_ModelFinder_Names.is_lbfp_name name
      | NONE => false

  fun is_unrolled_const constant =
    case generated_name constant of
        SOME name => Refute_ModelFinder_Names.is_unrolled_name name
      | NONE => false

  fun is_iterator_marker_const constant =
    case generated_name constant of
        SOME name =>
          Refute_ModelFinder_Names.is_iterator_zero_name name orelse
          Refute_ModelFinder_Names.is_iterator_suc_name name
      | NONE => false

  fun is_raw_inductive_pred context constant =
    not (is_built_in_const constant) andalso
    not (is_fixpoint_bound_const constant) andalso
    not (is_unrolled_const constant) andalso
    not (is_iterator_marker_const constant) andalso
    fixpoint_kind_of_const context constant <> NoFp

  fun is_mutually_inductive_pred context constant =
    case fixpoint_group_of_const context constant of
        SOME {members, ...} => length members > 1
      | NONE => false

  fun case_prop_head prop =
    let
      val (_, body) = boolSyntax.strip_forall prop
      val (_, equation) = boolSyntax.strip_imp body
      val (left, _) = boolSyntax.dest_eq equation
    in
      #1 (HolKernel.strip_comb left)
    end

  (* One type substitution is shared by every theorem in a mutual group.
     Instantiating the members independently could break the cross-member
     occurrences that joint wf and unrolling must replace in lockstep. *)
  fun instantiated_fixpoint_group context constant =
    case fixpoint_group_of_const context constant of
        NONE => NONE
      | SOME {kind, stem, rules, cases, ...} =>
          let
            val key = original_const_key constant
            val raw_head =
              case List.find (fn prop =>
                     same_key (const_key (case_prop_head prop)) key) cases of
                  SOME prop => case_prop_head prop
                | NONE => raise err "instantiated_fixpoint_group"
                    "queried member has no cases equation"
            val theta = Type.match_type (Term.type_of raw_head)
              (Term.type_of constant)
            val cases = map (Term.inst theta) cases
            val rules = map (Term.inst theta) rules
            val members = map case_prop_head cases
          in
            SOME {kind = kind, stem = stem, members = members,
                  rules = rules, cases = cases}
          end
          handle HOL_ERR _ => NONE

  fun case_props_for_const context constant =
    (ignore (fixpoint_group_of_const context constant);
     def_props_for_const (!(#case_table context)) constant)

  (* Generated helpers (base/step/bound/unrolled) share their source
     predicate's key, so [is_raw_inductive_pred] answers for the source
     rather than for them; only a real constant is characterized by the
     fixpoint equation.  For one that is, the equation supersedes its
     def-table presentation: a hand-rolled [p = lfp F] is a [Definition]
     too, and its raw presentation says only that [p] is [lfp F], which
     leaves the encoder to encode [lfp]'s own BIGINTER and suppresses the
     polarity-correct unrolling (the guard in
     Refute_ModelFinder_Preproc.sml) that makes [Lfp] mean the *least*
     fixpoint rather than any fixpoint. *)
  fun is_fixpoint_pred_const context constant =
    Term.is_const constant andalso is_raw_inductive_pred context constant

  (* Most constants have no row in either table,
     so the key is looked up before the properties are searched for the
     ones that match this instance, which is what costs.  Both keys a
     lookup may use are tried, the constant's and its original's. *)
  fun has_entries table constant =
    (case Lib.total const_key constant of
         SOME key => KNametab.defined table key
       | NONE => false) orelse
    (case Lib.total original_const_key constant of
         SOME key => KNametab.defined table key
       | NONE => false)

  (* A constant instance that has such properties keeps them: tables only
     gain rows, so a yes is remembered. *)
  fun is_raw_equational_fun
        (context as {simp_table, psimp_table, counts, equational_memo, ...}
           : mf_context) constant =
    Redblackmap.peek (!equational_memo, constant) = SOME () orelse
    ((has_entries (!simp_table) constant orelse
      has_entries psimp_table constant) andalso
     (tick (#equational_checks counts);
      not (is_fixpoint_pred_const context constant)) andalso
     (not (null (def_props_for_const (!simp_table) constant)) orelse
      not (null (def_props_for_const psimp_table constant))) andalso
     (equational_memo :=
        Redblackmap.insert (!equational_memo, constant, ());
      true))

  fun is_equational_fun context constant =
    is_raw_equational_fun context constant orelse
    is_raw_inductive_pred context constant

  fun same_fixpoint_const left right =
    same_key (original_const_key left) (original_const_key right) andalso
    Lib.can (Type.match_type (Term.type_of right)) (Term.type_of left)
    handle HOL_ERR _ => false

  (* Each encoding condition a group's encoding rests on is proved once
     per group and recorded in [fixpoint_checks] as (first member,
     condition, proved); a model that relies on an unproved one is not
     Genuine. *)
  fun record_check ({fixpoint_checks, ...} : mf_context) condition members
                   prove =
    if List.exists (fn (member, other, _) => other = condition andalso
         List.exists (same_fixpoint_const member) members) (!fixpoint_checks)
    then ()
    else fixpoint_checks :=
      (hd members, condition, prove ()) :: !fixpoint_checks

  (* Whether the members [members] are the least (greatest, [Gfp])
     solution of their cases equations [equations] ([!xs. p xs <=> B], one
     per member): the kernel proves, within [timeout], [(!xs. B_i[Ps] xs
     ==> P_i xs) /\ ... ==> (!xs. p_i fixed xs ==> P_i xs) /\ ...]
     (coinductive: [P_i xs ==> B_i[Ps] xs] and [P_i xs ==> p_i fixed xs])
     for the very [B_i] the equations state, from one of [inductions].  An
     induction theorem is read by its shape, not by its name: no
     hypotheses, one conjunct per member, each member applied to its fixed
     parameters and the conjunct's own binders, pairwise distinct
     variables and none a predicate variable, the same fixed parameters in
     every conjunct; the members occur in each [B_i] only applied to
     those. *)
  fun cases_extremal timeout kind members equations inductions =
    let
      fun distinct vs = length (Lib.op_mk_set Term.aconv vs) = length vs
      fun shape () = raise err "cases_extremal" "unexpected shape"
      fun lemma induction =
        let
          val _ = if null (Thm.hyp induction) then () else shape ()
          val generic = HolKernel.find_term (fn t =>
            Term.is_const t andalso Term.same_const t (hd members))
            (Thm.concl induction)
          val induction = Thm.INST_TYPE (Type.match_type
            (Term.type_of generic) (Term.type_of (hd members))) induction
          val (outer, body) = boolSyntax.strip_forall (Thm.concl induction)
          val (_, conclusion) = boolSyntax.dest_imp body
          fun read conjunct =
            let
              val (xs, implication) = boolSyntax.strip_forall conjunct
              val (left, right) = boolSyntax.dest_imp implication
              val (applied, variable) =
                if kind = Gfp then (right, left) else (left, right)
              val (p, arguments) = HolKernel.strip_comb applied
              val (v, vargs) = HolKernel.strip_comb variable
              val (fixed, rest) =
                Lib.split_after (length arguments - length xs) arguments
            in
              if Lib.op_mem Term.aconv p members andalso
                 Lib.op_mem Term.aconv v outer andalso
                 Lib.all2 Term.aconv rest xs andalso
                 Lib.all2 Term.aconv vargs xs andalso
                 List.all (fn f => Lib.op_mem Term.aconv f outer) fixed
              then (p, v, fixed, xs) else shape ()
            end
          val read = map read (boolSyntax.strip_conj conclusion)
          val fixed = #3 (hd read)
          val variables = map #2 read
          val _ =
            if length read = length members andalso
               distinct (map #1 read) andalso distinct variables andalso
               List.all (fn (_, _, other, xs) =>
                 Lib.all2 Term.aconv other fixed andalso
                 distinct (fixed @ xs) andalso
                 not (List.exists (fn x => Lib.op_mem Term.aconv x variables)
                        (fixed @ xs))) read
            then () else shape ()
          val applied = map (fn (p, v, _, _) =>
            {redex = HolKernel.list_mk_comb (p, fixed), residue = v}) read
          fun closure (p, v, _, xs) =
            let
              val equation =
                case List.find (fn equation =>
                       Term.aconv p (#1 (HolKernel.strip_comb (boolSyntax.lhs
                         (#2 (boolSyntax.strip_forall equation))))))
                       equations of
                    SOME equation => equation
                  | NONE => shape ()
              val (left, right) =
                boolSyntax.dest_eq (#2 (boolSyntax.strip_forall equation))
              val arguments = #2 (HolKernel.strip_comb left)
              val parameters = fixed @ xs
              val _ =
                if List.all Term.is_var arguments andalso distinct arguments
                   andalso length arguments = length parameters andalso
                   List.all (fn z => Lib.op_mem Term.aconv z arguments orelse
                               not (Lib.op_mem Term.aconv z parameters))
                     (Term.free_vars right)
                then () else shape ()
              val instance = Term.subst (ListPair.map (fn (a, b) =>
                {redex = a, residue = b}) (arguments, parameters)) right
              val replaced = Term.subst applied instance
              val _ = if List.exists (fn member =>
                           Lib.can (HolKernel.find_term (fn t =>
                             Term.is_const t andalso Term.aconv t member))
                             replaced) members
                      then shape () else ()
              val head = HolKernel.list_mk_comb (v, xs)
            in
              boolSyntax.list_mk_forall (xs,
                if kind = Gfp then boolSyntax.mk_imp (head, replaced)
                else boolSyntax.mk_imp (replaced, head))
            end
          val closures = map closure read
          val goal = boolSyntax.mk_imp
            (boolSyntax.list_mk_conj closures, conclusion)
          open Tactical Tactic
          fun closure_for v =
            case List.find (fn ((_, other, _, _), _) => Term.aconv v other)
                   (ListPair.zip (read, closures)) of
                SOME (_, closure) => closure
              | NONE => shape ()
          fun metis goal =
            trace_tac ("metis", 0) (metisLib.METIS_TAC []) goal
          (* The disjunct of [B_i] that states the rule, its existentials
             instantiated by matching: its equations' patterns against the
             rule's arguments, then its other conjuncts against the rule's
             premises; what is left is reflexive or a premise. *)
          fun rule_disjunct (assumptions, goal) =
            let
              val disjuncts = boolSyntax.strip_disj goal
              val last = length disjuncts - 1
              fun select k =
                NTAC k DISJ2_TAC THEN (if k = last then ALL_TAC else DISJ1_TAC)
              fun witnesses disjunct =
                let
                  val (bound_vs, body) = boolSyntax.strip_exists disjunct
                  (* Renamed apart, so that a witness that is a variable of
                     the same name is still a binding. *)
                  val avoid = Term.free_varsl (goal :: assumptions)
                  val vs = List.rev (#2 (List.foldl (fn (v, (avoid, vs)) =>
                    let val v' = Term.variant avoid v
                    in (v' :: avoid, v' :: vs) end) (avoid, []) bound_vs))
                  val conjuncts = boolSyntax.strip_conj (Term.subst
                    (ListPair.map (fn (v, v') => {redex = v, residue = v'})
                      (bound_vs, vs)) body)
                  fun bound theta v =
                    List.exists (fn {redex, ...} => Term.aconv redex v) theta
                  fun open_in theta t = List.exists (fn v =>
                    not (bound theta v) andalso Term.free_in v t) vs
                  fun extend theta (pattern, object) =
                    let
                      val pattern = Term.subst theta pattern
                      val fixed = List.filter (fn v =>
                        not (Lib.op_mem Term.aconv v vs))
                        (Term.free_vars pattern)
                      val (more, types) = Term.match_terml []
                        (HOLset.fromList Term.compare fixed) pattern object
                    in
                      if null types then theta @ more else shape ()
                    end
                  fun by_equation (conjunct, theta) =
                    (case Lib.total boolSyntax.dest_eq conjunct of
                         SOME (left, right) =>
                           if not (open_in theta left) andalso
                              open_in theta right
                           then extend theta (right, left)
                           else if not (open_in theta right) andalso
                                   open_in theta left
                           then extend theta (left, right)
                           else theta
                       | NONE => theta)
                    handle HOL_ERR _ => theta
                  fun by_premise (conjunct, theta) =
                    if open_in theta conjunct then
                      case List.mapPartial (fn premise =>
                             Lib.total (extend theta) (conjunct, premise))
                             assumptions of
                          theta' :: _ => theta'
                        | [] => theta
                    else theta
                  val theta = List.foldl by_premise
                    (List.foldl by_equation [] conjuncts) conjuncts
                in
                  if List.all (bound theta) vs
                  then map (Term.subst theta) vs else shape ()
                end
              fun attempt (k, disjunct) =
                let val instances = witnesses disjunct
                in
                  select k THEN MAP_EVERY EXISTS_TAC instances THEN
                  REPEAT CONJ_TAC THEN
                  FIRST [REFL_TAC, FIRST_ASSUM ACCEPT_TAC]
                end
              fun first [] = NO_TAC
                | first (candidate :: rest) =
                    (case Lib.total attempt candidate of
                         SOME tactic => tactic ORELSE first rest
                       | NONE => first rest)
            in
              first (Lib.enumerate 0 disjuncts) (assumptions, goal)
            end
          val finish = FIRST [FIRST_ASSUM ACCEPT_TAC, rule_disjunct, metis]
          (* Each conjunct of the hypothesis is one rule ([P_i args] under
             its premises) or, coinductive, one [P_i xs ==> B'_i xs]: the
             matching closure leaves [B_i] at the rule's arguments, or
             gives [B_i xs]. *)
          val step =
            if kind = Gfp then
              REPEAT GEN_TAC THEN DISCH_TAC THEN
              (fn (assumptions, goal) =>
                 let
                   val hypothesis = hd assumptions
                   val closure = closure_for
                     (#1 (HolKernel.strip_comb hypothesis))
                 in
                   MP_TAC (Drule.MATCH_MP (Thm.ASSUME closure)
                             (Thm.ASSUME hypothesis)) (assumptions, goal)
                 end) THEN
              FIRST [Thm_cont.DISCH_THEN ACCEPT_TAC,
                     DISCH_TAC THEN metis]
            else
              REPEAT GEN_TAC THEN
              REPEAT (Thm_cont.DISCH_THEN (Thm_cont.REPEAT_TCL
                Thm_cont.CONJUNCTS_THEN ASSUME_TAC)) THEN
              (fn (assumptions, goal) =>
                 MATCH_MP_TAC (Thm.ASSUME (closure_for
                   (#1 (HolKernel.strip_comb goal)))) (assumptions, goal))
              THEN finish
          val tactic =
            Thm_cont.DISCH_THEN (Thm_cont.REPEAT_TCL Thm_cont.CONJUNCTS_THEN
              ASSUME_TAC) THEN
            MATCH_MP_TAC (Drule.SPECL outer induction) THEN
            REPEAT CONJ_TAC THEN step
        in
          Lib.can Tactical.TAC_PROOF (([], goal), tactic)
        end
        handle HOL_ERR _ => false
    in
      Util.apply_within_budget timeout (List.exists lemma) inductions
    end
    handle Timeout.TIMEOUT _ => false
         | HOL_ERR _ => false

  (* Whether [pred] is the least (greatest) fixpoint of the cases
     equations its group encodes: by the definition for a derived group,
     otherwise by [cases_extremal] from the stem's [_ind] ([_coind]) and
     the registered induction theorems. *)
  fun fixpoint_extremal context pred =
    case fixpoint_group_of_const context pred of
        SOME {derived = true, ...} => true
      | SOME {stem, ...} =>
          (case instantiated_fixpoint_group context pred of
               SOME {kind, members, cases, ...} =>
                 let
                   val thy = #Thy (original_const_key pred)
                   fun named suffix = [DB.fetch thy (stem ^ suffix)]
                     handle HOL_ERR _ => []
                   fun registered table = List.concat (map (fn member =>
                     Option.getOpt (KNametab.lookup table
                       (original_const_key member), [])) members)
                   val inductions =
                     if kind = Gfp then
                       named "_coind" @
                       registered (CoIndDefLib.coinduction_map ())
                     else
                       named "_ind" @
                       registered (IndDefLib.rule_induction_map ())
                 in
                   cases_extremal (#tac_timeout context) kind members cases
                     inductions
                 end
             | NONE => false)
      | NONE => false

  (* Records, for the bound and starred encodings, which rest on it. *)
  fun record_extremal context pred =
    case instantiated_fixpoint_group context pred of
        SOME {kind, members, ...} =>
          record_check context
            (if kind = Gfp then "its greatest fixpoint"
             else "its least fixpoint")
            members (fn () => fixpoint_extremal context pred)
      | NONE => ()

  fun substituted_fixpoint_axioms context generated =
    let
      val key = original_const_key generated
      val original = Term.mk_thy_const
        {Thy = #Thy key, Name = #Name key, Ty = Term.type_of generated}
      val upper =
        case generated_name generated of
            SOME name => Refute_ModelFinder_Names.is_ubfp_name name
          | NONE => raise err "substituted_fixpoint_axioms"
              "fixpoint bound has no generated name"
      val {members, cases, ...} =
        case instantiated_fixpoint_group context original of
            SOME group => group
          | NONE => raise err "substituted_fixpoint_axioms"
              "fixpoint bound has no theorem group"
      (* A bound is the predicate's only if it is the least (greatest)
         fixpoint. *)
      val _ = record_extremal context original
      fun bound member =
        let
          val member_key = original_const_key member
          val name = #Thy member_key ^ Refute_ModelFinder_Names.name_sep ^
            #Name member_key
        in
          if upper then Refute_ModelFinder_Names.mk_ubfp name
              (Term.type_of member)
          else Refute_ModelFinder_Names.mk_lbfp name
              (Term.type_of member)
        end
      val substitution = ListPair.map (fn (member, replacement) =>
        {redex = member, residue = replacement})
        (members, map bound members)
      val own_cases = List.filter (fn prop =>
        same_key (const_key (case_prop_head prop)) key) cases
    in
      map (Term.subst substitution) own_cases
    end

  fun equational_fun_axioms
        (context as {simp_table, psimp_table, ...} : mf_context) constant =
    if is_fixpoint_pred_const context constant then
      case_props_for_const context constant
    else
    (case def_props_for_const (!simp_table) constant of
        [] =>
          (case def_props_for_const psimp_table constant of
               [] =>
                 if is_fixpoint_bound_const constant then
                   substituted_fixpoint_axioms context constant
                 else
                 (case def_of_const context constant of
                      SOME definition =>
                        (case equationalize_term "definition"
                           (boolSyntax.mk_eq (constant, definition)) of
                             SOME equation => [equation]
                           | NONE => [])
                    | NONE => [])
             | psimps => psimps)
      | simps => simps)

  fun term_mentions_const constant term =
    List.exists (fn candidate =>
      (Term.is_const candidate orelse Term.is_var candidate) andalso
      same_key (original_const_key candidate)
        (original_const_key constant)
      handle HOL_ERR _ => false)
      (HolKernel.find_terms (fn candidate =>
         Term.is_const candidate orelse Term.is_var candidate) term)

  type intro_triple =
    {variables : term list, side : term list,
     main : term list, conclusion : term}

  fun intro_triple_for constant rule =
    let
      val (variables, body) = boolSyntax.strip_forall rule
      val (raw_premises, conclusion) = boolSyntax.strip_imp body
      val premises = List.concat (map boolSyntax.strip_conj raw_premises)
      val (main, side) = List.partition
        (term_mentions_const constant) premises
      fun directly_headed premise =
        let val (head, _) = HolKernel.strip_comb premise
        in same_fixpoint_const head constant end
      val (conclusion_head, _) = HolKernel.strip_comb conclusion
    in
      if same_fixpoint_const conclusion_head constant andalso
         List.all directly_headed main then
        SOME {variables = variables, side = side, main = main,
              conclusion = conclusion}
      else
        NONE
    end
    handle HOL_ERR _ => NONE

  fun tuple_term [] = oneSyntax.one_tm
    | tuple_term [term] = term
    | tuple_term terms = pairSyntax.list_mk_pair terms

  fun tuple_type [] = oneSyntax.one_ty
    | tuple_type [ty] = ty
    | tuple_type tys = pairSyntax.list_mk_prod tys

  fun wf_relation_variable rules domain_ty =
    Term.variant (Term.all_varsl rules)
      (Term.mk_var ("R",
        Type.-->(domain_ty, Type.-->(domain_ty, Type.bool))))

  fun wf_constraints constraint triples =
    List.concat (map (fn triple =>
      map (constraint triple) (#main triple)) triples)

  fun wf_proposition relation constraints =
    boolSyntax.mk_exists (relation,
      boolSyntax.mk_conj
        (relationSyntax.mk_wf relation,
         if null constraints then boolSyntax.T
         else boolSyntax.list_mk_conj constraints))

  fun wf_problem constant rules =
    let
      val triples = List.mapPartial (intro_triple_for constant) rules
      val malformed = length triples <> length rules
      val argument_tys =
        let val (domains, range) = boolSyntax.strip_fun
              (Term.type_of constant)
        in
          if range = Type.bool then domains
          else raise err "wf_problem" "predicate does not return bool"
        end
      val relation = wf_relation_variable rules (tuple_type argument_tys)
      fun constraint
            ({variables, side, main, conclusion} : intro_triple) recursive =
        let
          val (_, recursive_args) = HolKernel.strip_comb recursive
          val (_, conclusion_args) = HolKernel.strip_comb conclusion
          val decrease = Term.list_mk_comb
            (relation, [tuple_term recursive_args,
                        tuple_term conclusion_args])
        in
          boolSyntax.list_mk_forall
            (variables, boolSyntax.list_mk_imp (side, decrease))
        end
      val constraints = wf_constraints constraint triples
      val proposition = wf_proposition relation constraints
      fun argument_pairs
            ({main, conclusion, ...} : intro_triple) =
        let val (_, conclusion_args) = HolKernel.strip_comb conclusion
        in map (fn recursive =>
             let val (_, recursive_args) = HolKernel.strip_comb recursive
             in ListPair.zip (recursive_args, conclusion_args) end) main
        end
    in
      {malformed = malformed, proposition = proposition,
       argument_tys = argument_tys,
       pairs = List.concat (map argument_pairs triples),
       recursive = not (null constraints)}
    end

  fun member_index members candidate =
    let
      fun find _ [] = NONE
        | find index (member :: rest) =
            if same_fixpoint_const candidate member then SOME index
            else find (index + 1) rest
    in
      find 0 members
    end

  fun inject_sum tys index value =
    case (tys, index) of
        ([_], 0) => value
      | (ty :: rest, 0) =>
          sumSyntax.mk_inl (value, sumSyntax.list_mk_sum rest)
      | (ty :: rest, index) =>
          if index > 0 then
            sumSyntax.mk_inr (inject_sum rest (index - 1) value, ty)
          else raise err "inject_sum" "negative member index"
      | _ => raise err "inject_sum" "member index outside sum"

  fun joint_intro_triple_for members rule =
    let
      val (variables, body) = boolSyntax.strip_forall rule
      val (raw_premises, conclusion) = boolSyntax.strip_imp body
      val premises = List.concat (map boolSyntax.strip_conj raw_premises)
      fun mentions_member premise = List.exists (fn member =>
        term_mentions_const member premise) members
      val (main, side) = List.partition mentions_member premises
      fun direct_member premise =
        member_index members (#1 (HolKernel.strip_comb premise))
      val conclusion_member = direct_member conclusion
    in
      if Option.isSome conclusion_member andalso
         List.all (Option.isSome o direct_member) main then
        SOME {variables = variables, side = side, main = main,
              conclusion = conclusion}
      else NONE
    end
    handle HOL_ERR _ => NONE

  fun joint_wf_problem members rules =
    let
      val triples = List.mapPartial
        (joint_intro_triple_for members) rules
      val malformed = length triples <> length rules
      fun argument_tys member =
        let val (domains, range) = boolSyntax.strip_fun
              (Term.type_of member)
        in
          if range = Type.bool then domains
          else raise err "joint_wf_problem"
            "group member does not return bool"
        end
      val argument_tyss = map argument_tys members
      val tuple_tys = map tuple_type argument_tyss
      val relation =
        wf_relation_variable rules (sumSyntax.list_mk_sum tuple_tys)
      fun constraint
            ({variables, side, main, conclusion} : intro_triple) recursive =
        let
          val (recursive_head, recursive_args) =
            HolKernel.strip_comb recursive
          val (conclusion_head, conclusion_args) =
            HolKernel.strip_comb conclusion
          val recursive_index = valOf
            (member_index members recursive_head)
          val conclusion_index = valOf
            (member_index members conclusion_head)
          val decrease = Term.list_mk_comb
            (relation,
             [inject_sum tuple_tys recursive_index
                (tuple_term recursive_args),
              inject_sum tuple_tys conclusion_index
                (tuple_term conclusion_args)])
        in
          boolSyntax.list_mk_forall
            (variables, boolSyntax.list_mk_imp (side, decrease))
        end
      val constraints = wf_constraints constraint triples
      val proposition = wf_proposition relation constraints
    in
      {malformed = malformed, proposition = proposition,
       argument_tyss = argument_tyss,
       recursive = not (null constraints)}
    end

  fun permutations values =
    let
      fun insert value [] = [[value]]
        | insert value (head :: tail) =
            (value :: head :: tail) ::
            map (fn rest => head :: rest) (insert value tail)
    in
      List.foldl (fn (value, result) =>
        List.concat (map (insert value) result)) [[]] values
    end

  fun lex_relation 1 = numSyntax.less_tm
    | lex_relation count = pairSyntax.mk_lex
        (numSyntax.less_tm, lex_relation (count - 1))

  fun wf_candidates argument_tys pairs =
    let
      val domain_ty = tuple_type argument_tys
      val arguments = List.tabulate (length argument_tys, fn index =>
        Term.mk_var ("v" ^ Int.toString index,
          List.nth (argument_tys, index)))
      val tuple = tuple_term arguments
      fun size_function ty =
        TypeBasePure.type_size (Refute_TypeBase.theTypeBase ()) ty
      fun component_size (argument, ty) =
        Term.mk_comb (size_function ty, argument)
      fun abstraction body =
        if length arguments <= 1 then
          Term.mk_abs
            (if null arguments then
               Term.mk_var ("u", oneSyntax.one_ty)
             else hd arguments, body)
        else
          pairSyntax.mk_pabs (tuple, body)
      fun measure_of index =
        numSyntax.mk_cmeasure
          (abstraction (component_size
            (List.nth (arguments, index),
             List.nth (argument_tys, index))))
      val whole = Lib.total (fn ty =>
        numSyntax.mk_cmeasure (size_function ty)) domain_ty
      val components = List.mapPartial (fn index =>
        Lib.total measure_of index)
        (List.tabulate (length argument_tys, fn index => index))
      fun changed index = List.exists (fn row =>
        let val (left, right) = List.nth (row, index)
        in not (Term.aconv left right) end) pairs
      val changed_indices = List.filter changed
        (List.tabulate (length argument_tys, fn index => index))
      (* Cap factorial permutation growth as TotalDefn does, but retain
         forward and reverse measures over every changed component. *)
      val arrangements =
        if length changed_indices > 4 then
          permutations (List.take (changed_indices, 4)) @
          [changed_indices, rev changed_indices]
        else
          permutations changed_indices
      fun lex_candidate indices =
        if null indices then NONE
        else
          let
            val sizes = map (fn index => component_size
              (List.nth (arguments, index),
               List.nth (argument_tys, index))) indices
            val image = abstraction (tuple_term sizes)
          in
            SOME (relationSyntax.mk_inv_image
              (lex_relation (length indices), image))
          end
          handle HOL_ERR _ => NONE
      val lex = List.mapPartial lex_candidate arrangements
    in
      Util.distinct_terms ((case whole of SOME value => [value] | NONE => []) @
        components @ lex)
    end

  fun joint_wf_candidates argument_tyss =
    let
      val tuple_tys = map tuple_type argument_tyss
      val sum_ty = sumSyntax.list_mk_sum tuple_tys

      fun tuple_abstraction argument_tys body_for =
        let
          val arguments = List.tabulate (length argument_tys, fn index =>
            Term.mk_var ("v" ^ Int.toString index,
              List.nth (argument_tys, index)))
          val tuple = tuple_term arguments
          val body = body_for arguments
        in
          if length arguments <= 1 then
            Term.mk_abs
              (if null arguments then
                 Term.mk_var ("u", oneSyntax.one_ty)
               else hd arguments, body)
          else pairSyntax.mk_pabs (tuple, body)
        end

      fun sum_case_function [function] = function
        | sum_case_function (function :: rest) =
            let
              val right = sum_case_function rest
              val domain = sumSyntax.mk_sum
                (#1 (Type.dom_rng (Term.type_of function)),
                 #1 (Type.dom_rng (Term.type_of right)))
              val value = Term.mk_var ("s", domain)
            in
              Term.mk_abs (value,
                sumSyntax.mk_sum_case (function, right, value))
            end
        | sum_case_function [] = raise err "joint_wf_candidates"
            "empty fixpoint group"

      fun case_measure functions =
        SOME (numSyntax.mk_cmeasure (sum_case_function functions))
        handle HOL_ERR _ => NONE

      val whole_functions = List.mapPartial (fn ty =>
        Lib.total (TypeBasePure.type_size (Refute_TypeBase.theTypeBase ())) ty)
        tuple_tys
      val whole = if length whole_functions = length tuple_tys then
          case_measure whole_functions
        else NONE
      val common_arity = List.foldl Int.min
        (case argument_tyss of [] => 0 | first :: _ => length first)
        (map length argument_tyss)

      fun component_function argument_tys index =
        tuple_abstraction argument_tys (fn arguments =>
          Term.mk_comb
            (TypeBasePure.type_size (Refute_TypeBase.theTypeBase ())
               (List.nth (argument_tys, index)),
             List.nth (arguments, index)))

      fun component index =
        let
          val functions = map (fn argument_tys =>
            component_function argument_tys index) argument_tyss
        in
          case_measure functions
        end
        handle HOL_ERR _ => NONE

      val components = List.mapPartial component
        (List.tabulate (common_arity, fn index => index))
      val ordinary = wf_candidates [sum_ty] []
    in
      Util.distinct_terms
        ((case whole of SOME candidate => [candidate] | NONE => []) @
         components @ ordinary)
    end

  val max_cached_wfs = 50
  type cached_wf_state =
    {timeout : Time.time, entries : (term * bool) list}
  val cached_wf_props = Refute_Session.state "wf_props"
    ({timeout = Time.zeroTime, entries = []} : cached_wf_state)

  fun cached_wf_lookup timeout proposition =
    let val {timeout = old_timeout, entries} =
          Refute_Session.read cached_wf_props
    in
      if Time.compare (timeout, old_timeout) <> EQUAL then
        (Refute_Session.update cached_wf_props (fn _ =>
           {timeout = timeout, entries = []}); NONE)
      else
        AList.lookup (Lib.uncurry Term.aconv) entries proposition
    end

  fun cache_wf timeout proposition result =
    Refute_Session.update cached_wf_props (fn state =>
      let
        val entries =
          if Time.compare (timeout, #timeout state) <> EQUAL orelse
             length (#entries state) >= max_cached_wfs then []
          else #entries state
      in
        {timeout = timeout, entries = (proposition, result) :: entries}
      end)

  fun prove_wf_candidate timeout proposition candidate =
    let
      open Tactical Tactic
      val tactic = EXISTS_TAC candidate THEN CONJ_TAC THENL
        [TotalDefn.WF_TAC,
         TotalDefn.TC_SIMP_TAC (TotalDefn.termination_ss ()) []]
      fun prove () = ignore (TAC_PROOF (([], proposition), tactic))
    in
      Util.apply_within_budget timeout (fn () => (prove (); true)) ()
    end
    handle Timeout.TIMEOUT _ => false
         | HOL_ERR _ => false

  (* [candidates] is forced only on a cache miss. *)
  fun cached_wf_result timeout proposition candidates =
    case cached_wf_lookup timeout proposition of
        SOME result => result
      | NONE =>
          let
            val result = List.exists
              (prove_wf_candidate timeout proposition) (candidates ())
            val _ = cache_wf timeout proposition result
          in result end

  fun uncached_is_well_founded_group context members rules =
    let
      val {malformed, proposition, argument_tyss, recursive} =
        joint_wf_problem members rules
    in
      if malformed orelse null rules then false
      else if not recursive then true
      else cached_wf_result (#tac_timeout context) proposition
        (fn () => joint_wf_candidates argument_tyss)
    end
    handle HOL_ERR _ => false

  fun const_match (actual, pattern) =
    same_key (original_const_key actual) (original_const_key pattern) andalso
    Lib.can (Type.match_type (Term.type_of pattern)) (Term.type_of actual)
    handle HOL_ERR _ => false

  fun explicit_wf_override rows constant =
    Option.map #2 (List.find (fn (pattern, _) =>
      case pattern of
          SOME candidate => const_match (constant, candidate)
        | NONE => false) rows)

  fun default_wf_override rows = Option.map #2
    (List.find (fn (pattern, _) => not (Option.isSome pattern)) rows)

  fun wf_override rows constant =
    case explicit_wf_override rows constant of
        SOME value => SOME value
      | NONE => default_wf_override rows

  fun group_wf_override rows members =
    case get_first (explicit_wf_override rows) members of
        SOME value => SOME value
      | NONE => default_wf_override rows

  fun cases_members equations =
    map (fn equation => #1 (HolKernel.strip_comb
      (boolSyntax.lhs (#2 (boolSyntax.strip_forall equation)))))
      equations

  fun is_member members c =
    List.exists (fn m => Term.aconv c m orelse Term.same_const c m) members

  fun mentions_member members t =
    Lib.can (HolKernel.find_term (is_member members)) t

  (* Whether a member occurs in the arguments of a member's application
     in [rules].  The well-foundedness problem constrains only the
     outermost call, so such rules are not read as well-founded. *)
  fun nested_member_calls members rules =
    let
      fun call t =
        let val (head, args) = HolKernel.strip_comb t
        in not (null args) andalso is_member members head end
      fun nested t =
        List.exists (mentions_member members) (#2 (HolKernel.strip_comb t))
    in
      List.exists (List.exists nested o HolKernel.find_terms call) rules
    end

  (* The introduction rules the cases equations [!xs. p xs <=> B] (each
     [xs] distinct variables) state right to left: one per disjunct of B,
     its existentials (renamed apart) universally quantified, and each
     equation [x = t] or [t = x] on an argument [x] not free in [t]
     substituted into the conclusion, unless [t] mentions a member: that
     recursion stays a condition, where the checks on the rules see it. *)
  fun rules_of_cases equations =
    let
      val mentions_member = mentions_member (cases_members equations)
      fun rule (p, xs) disjunct =
        let
          fun strip avoid tm =
            if boolSyntax.is_exists tm then
              let
                val (y, body) = boolSyntax.dest_exists tm
                val y' = Term.variant avoid y
              in
                strip (y' :: avoid)
                  (Term.subst [{redex = y, residue = y'}] body)
              end
            else tm
          val body = strip (xs @ Term.free_vars disjunct) disjunct
          fun substitute (args, done, []) = (args, rev done)
            | substitute (args, done, conjunct :: rest) =
                let
                  fun head_equation (x, t) =
                    Lib.op_mem Term.aconv x args andalso
                    not (Lib.op_mem Term.aconv x (Term.free_vars t)) andalso
                    not (mentions_member t)
                  val oriented =
                    if not (boolSyntax.is_eq conjunct) then NONE
                    else
                      let val (l, r) = boolSyntax.dest_eq conjunct
                      in if head_equation (l, r) then SOME (l, r)
                         else if head_equation (r, l) then SOME (r, l)
                         else NONE
                      end
                in
                  case oriented of
                    SOME (x, t) =>
                      let val s = Term.subst [{redex = x, residue = t}]
                      in substitute (map s args, map s done, map s rest)
                      end
                  | NONE => substitute (args, conjunct :: done, rest)
                end
          val (args, conditions) =
            substitute (xs, [], boolSyntax.strip_conj body)
          val conclusion = HolKernel.list_mk_comb (p, args)
          val implication =
            if null conditions then conclusion
            else boolSyntax.mk_imp (boolSyntax.list_mk_conj conditions,
                                    conclusion)
        in
          boolSyntax.list_mk_forall (Term.free_vars implication, implication)
        end
      fun rules equation =
        let
          val (left, body) =
            boolSyntax.dest_eq (#2 (boolSyntax.strip_forall equation))
          val (p, xs) = HolKernel.strip_comb left
        in
          if List.all Term.is_var xs andalso
             length (Lib.op_mk_set Term.aconv xs) = length xs
          then map (rule (p, xs)) (boolSyntax.strip_disj body)
          else raise err "rules_of_cases"
            "arguments are not distinct variables"
        end
    in
      List.concat (map rules equations)
    end

  (* Whether the recursion in the cases equations [equations] of a group
     (one per member, in order) is well-founded, decided on the rules they
     state ([rules_of_cases]) by the problem and prover used for a
     predicate's own rules; equations that cannot be read so, or that
     recurse inside a call's arguments, are not.  The
     user's [wfs] override, an explicit assertion, comes first. *)
  fun is_well_founded_cases (context as {wfs, ...} : mf_context) equations =
    let
      val members = cases_members equations
    in
      case (case members of
                [constant] => wf_override wfs constant
              | _ => group_wf_override wfs members) of
          SOME (SOME result) => result
        | _ =>
            let val rules = rules_of_cases equations
            in
              if nested_member_calls members rules then false else
              case members of
                  [constant] =>
                    let
                      val {malformed, proposition, argument_tys, pairs,
                           recursive} = wf_problem constant rules
                    in
                      if malformed orelse null rules then false
                      else if not recursive then true
                      else cached_wf_result (#tac_timeout context)
                        proposition
                        (fn () => wf_candidates argument_tys pairs)
                    end
                | _ => uncached_is_well_founded_group context members rules
            end
    end
    handle HOL_ERR _ => false

  (* Whether the bodies of the cases equations [equations] ([!xs. p xs <=>
     B], one per member) are monotone in the members, proved by
     IndDefLib's own prover within [timeout]. *)
  fun cases_monotone timeout equations =
    let
      val split = map (fn equation =>
        let
          val (left, body) =
            boolSyntax.dest_eq (#2 (boolSyntax.strip_forall equation))
          val (p, xs) = HolKernel.strip_comb left
        in (p, xs, body) end) equations
      val members = map #1 split
      val ps = map (Term.genvar o Term.type_of) members
      val qs = map (Term.genvar o Term.type_of) members
      fun replace vs = Term.subst (ListPair.map (fn (p, v) =>
        {redex = p, residue = v}) (members, vs))
      fun below (p, q) =
        let
          val zs = map Term.genvar (#1 (boolSyntax.strip_fun
                                          (Term.type_of p)))
        in
          boolSyntax.list_mk_forall (zs, boolSyntax.mk_imp
            (HolKernel.list_mk_comb (p, zs), HolKernel.list_mk_comb (q, zs)))
        end
      val goal = boolSyntax.list_mk_forall (ps @ qs, boolSyntax.mk_imp
        (boolSyntax.list_mk_conj (ListPair.map below (ps, qs)),
         boolSyntax.list_mk_conj (map (fn (_, xs, body) =>
           boolSyntax.list_mk_forall (xs, boolSyntax.mk_imp
             (replace ps body, replace qs body))) split)))
      open Tactical Tactic
      val tactic =
        REPEAT GEN_TAC THEN
        Thm_cont.DISCH_THEN
          (Thm_cont.REPEAT_TCL Thm_cont.CONJUNCTS_THEN ASSUME_TAC)
        THEN REPEAT CONJ_TAC THEN
        InductiveDefinition.MONO_TAC (!IndDefLib.the_monoset)
    in
      Util.apply_within_budget timeout
        (Lib.can Tactical.TAC_PROOF) (([], goal), tactic)
    end
    handle Timeout.TIMEOUT _ => false
         | HOL_ERR _ => false

  fun is_well_founded_inductive_pred
        (context as {wfs, wf_cache, ...} : mf_context) constant =
    let
      val instance = instantiated_fixpoint_group context constant
      val members = case instance of
          SOME {members, ...} => members
        | NONE => [constant]
      val override = if length members > 1 then
          group_wf_override wfs members
        else wf_override wfs constant
      fun cached [] = NONE
        | cached (member :: rest) =
            (case Redblackmap.peek (#entries (!wf_cache), member) of
                 SOME (_, (_, result)) => SOME result
               | NONE => cached rest)
      fun remember kind result = wf_cache :=
        List.foldl (fn (member, {entries, next}) =>
          {entries = Redblackmap.insert
             (entries, member, (next, (kind = Gfp, result))),
           next = next + 1})
          (!wf_cache) members
    in
      case override of
          SOME (SOME result) => result
        | _ =>
            (* Isabelle's hard-wired Nats/fold_graph' entries have no HOL4
               analog; all HOL4 predicates go through the hygienic prover. *)
            (case cached members of
                 SOME result => result
               | NONE =>
                   let
                     val kind = fixpoint_kind_of_const context constant
                     val result = kind <> NoFp andalso
                       (* Decided on the cases equations the encoding
                          uses, not on the rules. *)
                       (case instance of
                            SOME {cases, ...} =>
                              is_well_founded_cases context cases
                          | NONE => false)
                     val _ = remember kind result
                   in result end)
    end

  (* Only a *registered* predicate can be refused here.  A derived
     fixpoint is unregistered by construction, so it takes the [NoFp]
     arm; a non-monotone one is diagnosed by [derived_fixpoint_group] at
     the [print_wf_cache] verbosity instead. *)
  fun fixpoint_refusal_reason context constant =
    case raw_fixpoint_kind constant of
        NoFp => NONE
      | raw_kind =>
          (case fixpoint_group_of_const context constant of
               SOME _ => NONE
             | NONE =>
                 SOME ((if raw_kind = Gfp then "coinductive"
                        else "inductive") ^ " predicate " ^
                   Parse.term_to_string constant ^
                   " has no usable registered _cases/_rules theorem"))

  fun first_fixpoint_refusal context term =
    let
      val constants = HolKernel.find_terms Term.is_const term
      fun check [] = NONE
        | check (constant :: rest) =
            if is_raw_inductive_pred context constant then
              (case fixpoint_refusal_reason context constant of
                   SOME reason => SOME reason
                 | NONE => check rest)
            else check rest
    in check constants end

  fun print_wf_cache ({wf_cache, ...} : mf_context) =
    if not (Refute_Core.Private.enabled 2) then ()
    else
      List.app (fn (constant, (gfp, proved)) =>
        Refute_Core.Private.say 2
          ("The " ^ (if gfp then "coinductive" else "inductive") ^
           " predicate \"" ^ Parse.term_to_string constant ^ "\" " ^
           (if proved then
              "was proved well-founded; Refute can compute it efficiently\n"
            else
              "could not be proved well-founded; Refute might need to " ^
              "unroll it\n")))
        (map (fn (constant, (_, value)) => (constant, value))
           (Listsort.sort (fn ((_, (left, _)), (_, (right, _))) =>
              Int.compare (left, right))
              (Redblackmap.listItems (#entries (!wf_cache)))))

  fun type_operator_of ty =
    let val {Thy, Tyop, ...} = Type.dest_thy_type ty
    in {Thy = Thy, Tyop = Tyop} end

  fun same_type_operator (left : type_operator) right =
    #Thy left = #Thy right andalso #Tyop left = #Tyop right

  (* Constant specifications (including define_new_type_bijections) are
     stored in HOL4's definition class, whereas quotient saves are ordinary
     theorems.  DB.thms covers both persisted classes. *)
  val scan_harvest_theorems = DB.thms

  fun add_string value values =
    if List.exists (fn old => old = value) values then values
    else value :: values

  fun add_type_operator operator operators =
    if List.exists (fn old => same_type_operator old operator) operators
    then operators
    else operator :: operators

  (* The collectors cons in O(1); reverse once at the construction boundary
     before imposing the canonical theory order. *)
  fun sort_strings values =
    Listsort.sort String.compare (rev values)

  fun type_operators_in_type ty operators =
    case Lib.total Type.dest_thy_type ty of
        NONE => operators
      | SOME {Thy, Tyop, Args} =>
          List.foldl (fn (arg, result) =>
            type_operators_in_type arg result)
            (add_type_operator {Thy = Thy, Tyop = Tyop} operators) Args

  fun type_operators_in_term term =
    let
      val atoms = map #2 (constants_in term) @ Term.all_vars term
    in
      rev (List.foldl (fn (atom, operators) =>
        type_operators_in_type (Term.type_of atom) operators) [] atoms)
    end

  fun constant_operator_pairs term =
    let
      fun add_pair pair pairs =
        if List.exists (fn (old, old_theory) =>
             same_type_operator old (#1 pair) andalso
             old_theory = #2 pair) pairs
        then pairs
        else pairs @ [pair]
      fun add ((_, constant), pairs) =
        let
          val {Thy, ...} = Term.dest_thy_const constant
          val operators = rev (type_operators_in_type
            (Term.type_of constant) [])
        in
          List.foldl (fn (operator, result) =>
            add_pair (operator, Thy) result) pairs operators
        end
    in
      List.foldl add [] (constants_in term)
    end

  fun update_harvest_index operator update table =
    let
      val key = operator_key operator
      val entry =
        Option.getOpt (KNametab.lookup table key,
          {operator = operator, theorem_theories = [],
           constant_theories = []})
    in
      KNametab.update (key, update entry) table
    end

  fun add_theorem_theory operator theory table =
    update_harvest_index operator (fn {operator, theorem_theories,
                                       constant_theories} =>
      {operator = operator,
       theorem_theories = add_string theory theorem_theories,
       constant_theories = constant_theories}) table

  fun add_constant_theory operator theory table =
    update_harvest_index operator (fn {operator, theorem_theories,
                                       constant_theories} =>
      {operator = operator, theorem_theories = theorem_theories,
       constant_theories = add_string theory constant_theories}) table

  fun add_harvest_binding_to_index
        ({theory, theorem_operators, constant_operators, ...} :
         harvest_binding) table =
    let
      val with_theorem = List.foldl (fn (operator, result) =>
        add_theorem_theory operator theory result) table theorem_operators
    in
      List.foldl (fn ((operator, constant_theory), result) =>
        add_constant_theory operator constant_theory result)
        with_theorem constant_operators
    end

  fun rebuild_harvest_session_index () =
    harvest_session_index () := KNametab.fold
      (fn (_, binding) => fn table =>
        add_harvest_binding_to_index binding table)
      (!(harvest_binding_index ())) KNametab.empty

  fun binding_operators
        ({theorem_operators, constant_operators, ...} : harvest_binding) =
    rev (List.foldl (fn (operator, result) =>
      add_type_operator operator result) []
      (theorem_operators @ map #1 constant_operators))

  fun note_harvest_operator_changes operators =
    if null operators then ()
    else
      let val generation = !(harvest_operator_generation ()) + 1
      in
        harvest_operator_generation () := generation;
        harvest_operator_generations () := List.foldl
          (fn (operator, table) =>
            KNametab.update (operator_key operator, generation) table)
          (!(harvest_operator_generations ())) operators
      end

  fun note_harvest_theory_binding theory name =
    let
      val names = Option.getOpt
        (Symtab.lookup (!(harvest_theory_bindings ())) theory, [])
    in
      harvest_theory_bindings () := Symtab.update
        (theory, name :: names) (!(harvest_theory_bindings ()))
    end

  fun forget_harvest_theory_binding theory name =
    case Symtab.lookup (!(harvest_theory_bindings ())) theory of
        NONE => ()
      | SOME names =>
          let val remaining = List.filter (fn old => old <> name) names
          in
            harvest_theory_bindings () :=
              if null remaining then
                Symtab.delete_safe theory (!(harvest_theory_bindings ()))
              else
                Symtab.update (theory, remaining)
                  (!(harvest_theory_bindings ()))
          end

  fun remove_harvest_binding theory name =
    let val key = {Thy = theory, Name = name}
    in
      case KNametab.lookup (!(harvest_binding_index ())) key of
          NONE => ()
        | SOME old =>
            (note_harvest_operator_changes (binding_operators old);
             harvest_binding_index () := KNametab.delete key
               (!(harvest_binding_index ()));
             forget_harvest_theory_binding theory name;
             harvest_session_index_stale () := true)
    end

  fun remove_harvest_theory theory =
    let
      fun remove (name, (table, removed)) =
        let val key = {Thy = theory, Name = name}
        in
          case KNametab.lookup table key of
              NONE => (table, removed)
            | SOME binding =>
                (KNametab.delete key table, binding :: removed)
        end
      val names = Option.getOpt
        (Symtab.lookup (!(harvest_theory_bindings ())) theory, [])
      val (kept, removed) =
        List.foldl remove (!(harvest_binding_index ()), []) names
      val operators = rev (List.foldl (fn (binding, result) =>
        List.foldl (fn (operator, operators) =>
          add_type_operator operator operators) result
          (binding_operators binding)) [] removed)
      val _ = note_harvest_operator_changes operators
    in
      harvest_binding_index () := kept;
      harvest_theory_bindings () :=
        Symtab.delete_safe theory (!(harvest_theory_bindings ()));
      if null removed then () else harvest_session_index_stale () := true
    end

  fun note_harvest_binding theory (name, theorem) =
    if Theory.is_temp_binding name then ()
    else
      let
        val conclusion = Thm.concl theorem
        val binding : harvest_binding =
          {theory = theory, name = name,
           theorem_operators = type_operators_in_term conclusion,
           constant_operators = constant_operator_pairs conclusion}
        val key = {Thy = theory, Name = name}
        val replacing =
          KNametab.defined (!(harvest_binding_index ())) key
        val _ = harvest_binding_index () :=
          KNametab.update (key, binding) (!(harvest_binding_index ()))
        val _ =
          if replacing then () else note_harvest_theory_binding theory name
        val _ = note_harvest_operator_changes
          (binding_operators binding)
      in
        if replacing then harvest_session_index_stale () := true
        else harvest_session_index () := add_harvest_binding_to_index binding
          (!(harvest_session_index ()))
      end

  fun index_harvest_theory theory =
    let
      val theorems = scan_harvest_theorems theory
      val _ = remove_harvest_theory theory
      val _ = List.app (note_harvest_binding theory) theorems
    in
      harvest_indexed_theories () := Symtab.update (theory, ())
        (!(harvest_indexed_theories ()))
    end
    handle HOL_ERR _ => ()

  fun note_harvest_db_change theory =
    let val generation = !(harvest_db_generation ()) + 1
    in
      harvest_db_generation () := generation;
      harvest_theory_generations () := Symtab.update (theory, generation)
        (!(harvest_theory_generations ()))
    end

  fun harvest_db_hook delta =
    with_registration (fn () =>
      let
        fun current () = Theory.current_theory ()
        fun changed theory = note_harvest_db_change theory
        fun invalidate theory =
          (changed theory;
           harvest_indexed_theories () :=
             Symtab.delete_safe theory (!(harvest_indexed_theories ()));
           harvest_pending_theories () :=
             theory :: !(harvest_pending_theories ()))
        fun add theory named_theorem =
          (changed theory; note_harvest_binding theory named_theorem)
      in
        replay_cache () := KNametab.empty;
        case delta of
            TheoryDelta.NewBinding (name, (theorem, _)) =>
              if Theory.is_temp_binding name then ()
              else add (current ()) (name, theorem)
          | TheoryDelta.UpdBinding (name, {thm, ...}) =>
              if Theory.is_temp_binding name then ()
              else
                (remove_harvest_binding (current ()) name;
                 add (current ()) (name, thm))
          | TheoryDelta.DelBinding name =>
              if Theory.is_temp_binding name then ()
              else
                (changed (current ());
                 remove_harvest_binding (current ()) name)
          | TheoryDelta.NewTheory {oldseg, newseg} =>
              (Option.app changed oldseg; changed newseg)
          | TheoryDelta.ExportTheory theory =>
              invalidate theory
          | TheoryDelta.TheoryLoaded theory =>
              invalidate theory
          | _ => ()
      end)

  val _ = Theory.register_hook ("Refute_ModelFinder_HOL.harvest_db",
                                harvest_db_hook)

  (* [bin/hol run] loads no prelude, so a script can reach [load "Refute"]
     before any theory segment exists and the kernel then has no current
     theory at all.  Ask for it the way [Theory.get_parents] does rather
     than through [current_theory], which raises in that state; the
     ancestry below goes through [Graph.fringe] and needs no segment. *)
  fun theory_is_available theory =
    (case Thm.getCT () of SOME current => theory = current | NONE => false)
    orelse Lib.mem theory (Theory.ancestry "-")

  fun primitive_constant key = Term.prim_mk_const
    {Thy = #Thy key, Name = #Name key}

  fun distinct_type_variables function tys =
    if not (List.all Type.is_vartype tys) then
      raise err function "type arguments must all be type variables"
    else if not (Refute_Util.all_distinct_types tys) then
      raise err function "type arguments must be distinct type variables"
    else ()

  fun distinct_types tys = distinct_type_variables "register_codatatype" tys

  fun interpreted_type_operator ({Thy, Tyop} : type_operator) =
    (Thy = "min" andalso (Tyop = "bool" orelse Tyop = "fun")) orelse
    (Thy = "pair" andalso Tyop = "prod") orelse
    (Thy = "num" andalso Tyop = "num") orelse
    (Thy = "integer" andalso Tyop = "int") orelse
    (Thy = "string" andalso Tyop = "char")

  (* Word-ness is carrier-shaped rather than operator-shaped, so the
     combined test takes a type: [:bool[32]] is interpreted while
     [:('a,'b) cart] is not. *)
  fun is_interpreted_type ty =
    is_word_type ty orelse
    (interpreted_type_operator (type_operator_of ty) handle HOL_ERR _ => false)

  fun fresh_type_var_name index =
    if index < 26 then
      "'" ^ String.str (Char.chr (Char.ord #"a" + index))
    else "'a" ^ Int.toString index

  (* A type operator applied to [arity] distinct fresh type variables. *)
  fun type_operator_instance (thy, tyop, arity) =
    Type.mk_thy_type
      {Thy = thy, Tyop = tyop,
       Args = List.tabulate (arity, Type.mk_vartype o fresh_type_var_name)}

  (* The operator applied to distinct fresh type variables. *)
  fun generic_instance ty =
    let val {Thy, Tyop, Args} = Type.dest_thy_type ty
    in type_operator_instance (Thy, Tyop, length Args) end

  (* Classification is operator-level: every Refute registry is keyed by type
     operator and [validate_registered_type] forbids non-variable type
     arguments, so the generic instance is the authoritative answer.
     [Refute_TypeBase.fetch] is a type-net lookup, so asking at a specialized
     instance can pick a different entry for one operator - [:'a word] finds
     the constructor-free word entry while [:('a,'b) cart] finds the cart
     entry - and callers would then disagree about [cart]. *)
  fun database_constructors ty =
    (case Refute_TypeBase.fetch (generic_instance ty) of
         SOME info => TypeBasePure.constructors_of info
       | NONE => [])
    handle HOL_ERR _ => []

  (* Case constants in HOL normally take the scrutinee first, but manually
     defined codata case constants may put it elsewhere.  A candidate
     position is accepted only if instantiating that domain to the registered
     codata type makes every remaining domain, in order, the branch type for
     the corresponding constructor. *)
  fun validate_codatatype_shape
        ({tyop, case_const, constructors} : codatatype_info) =
    let
      val function = "register_codatatype"
      val _ = if null constructors then
          raise err function "constructor list must not be empty"
        else ()
      val _ = if Term.is_const case_const andalso
                     List.all Term.is_const constructors then () else
        raise err function "case and constructor terms must be constants"
      fun distinct_constructor constructor =
        length (List.filter (Term.same_const constructor) constructors) = 1
      val _ = if List.all distinct_constructor constructors then () else
        raise err function "constructors must be distinct"
      val result_ty = #2 (boolSyntax.strip_fun
        (Term.type_of (hd constructors)))
      (* Every constructor's *declared* result type - not just [hd
         constructors]'s - must have [tyop] as its type operator.
         [Term.type_of constructor] is the instance the caller passed, not
         the constant's declared type: a genuinely polymorphic constant
         (["combin$I"], declared result type ['a]) can be instantiated at
         any type, including one whose operator matches [tyop] by
         coincidence, and would then unify with [result_ty] under
         [Type.match_type] and pass as a "constructor" of any codatatype.
         Look the constant up at its declared type instead. *)
      fun declared_operator constructor =
        type_operator_of (#2 (boolSyntax.strip_fun
          (Term.type_of (primitive_constant (const_key constructor)))))
      val _ = if List.all (fn constructor =>
                   same_type_operator tyop (declared_operator constructor)
                     handle HOL_ERR _ => false)
                 constructors
              then () else
        raise err function "constructor result has the wrong type operator"
      val {Args, ...} = Type.dest_thy_type result_ty
      (* [result_ty] carries [tyop] by the check above, and a width
         besides. *)
      val _ = if is_interpreted_type result_ty then
          raise err function
            "interpreted and function types cannot be codatatypes"
        else ()
      val _ = distinct_types Args
      (* When [tyop] is a type the datatype database already knows as a
         free datatype, its own constructors are authoritative: every
         registered constructor must be one of them, by [const_key].
         With a type's genuine constructors, [x = C ... x ...] is
         unprovable for an acyclic datatype, so a witness that
         type-checks does certify; a hand-rolled codatatype is unknown to
         the database, so this imposes nothing on it. *)
      val database_keys = map const_key (database_constructors result_ty)
      val _ = if null database_keys orelse
                 List.all (fn constructor =>
                     List.exists (same_key (const_key constructor))
                       database_keys handle HOL_ERR _ => false)
                   constructors
              then () else
        raise err function
          "constructor is not one of the type's known datatype \
          \constructors"
      fun normalize_constructor constructor =
        let
          val constructor_result = #2 (boolSyntax.strip_fun
            (Term.type_of constructor))
          val theta = Type.match_type constructor_result result_ty
          val normalized = Term.inst theta constructor
        in
          if #2 (boolSyntax.strip_fun (Term.type_of normalized)) = result_ty
          then normalized
          else raise err function "constructor result types do not agree"
        end
      val constructors = map normalize_constructor constructors
      (* Matching the scrutinee argument below pins down only the type
         variables occurring in it, leaving the rest of the case constant's
         variables - the case result above all - free to be captured by
         [result_ty]'s.  The stored [llist_CASE] has type
         [:'b llist -> 'a -> ('b -> 'b llist -> 'a) -> 'a], so matching its
         scrutinee against [:'a llist] collapses the case result into the
         element type, while a freshly parsed [llist_CASE] escapes unscathed;
         the two descriptions would then no longer be [aconv].  Rename the
         case constant apart from [result_ty] first, then rename whatever
         survives the match by order of first appearance, so that two
         descriptions of one codatatype differing only in the naming of their
         type variables still normalize to the same term.  [result_ty]'s own
         variables stay verbatim: the shape check compares the scrutinee
         domain against [result_ty] itself. *)
      val reserved = Type.type_vars result_ty
      val prefix =
        let
          val names = map Type.dest_vartype reserved
          fun widen prefix =
            if List.exists (String.isPrefix prefix) names then
              widen (prefix ^ "a")
            else prefix
        in
          widen "'a"
        end
      fun rename variables term =
        let
          fun entry (variable, (index, theta)) =
            (index + 1,
             {redex = variable,
              residue = Type.mk_vartype (prefix ^ Int.toString index)} ::
             theta)
        in
          Term.inst (#2 (List.foldl entry (0, []) variables)) term
        end
      fun appearances (ty, seen) =
        if Type.is_vartype ty then
          if Lib.mem ty seen then seen else seen @ [ty]
        else
          List.foldl appearances seen (#Args (Type.dest_thy_type ty))
      fun surviving term =
        List.filter (fn variable => not (Lib.mem variable reserved))
          (appearances (Term.type_of term, []))
      val case_const =
        rename (Type.type_vars (Term.type_of case_const)) case_const
      val (raw_domains, _) = boolSyntax.strip_fun (Term.type_of case_const)
      val _ = if length raw_domains = length constructors + 1 then () else
        raise err function
          "case constant must have one argument per branch and a scrutinee"
      fun candidate index =
        let
          val raw_domain = List.nth (raw_domains, index)
          val _ = if same_type_operator (type_operator_of raw_domain) tyop
                  then () else raise Match
          val theta = Type.match_type raw_domain result_ty
          val instance = Term.inst theta case_const
          val normalized = rename (surviving instance) instance
          val (domains, case_result) = boolSyntax.strip_fun
            (Term.type_of normalized)
          val branch_tys = Util.remove_nth index domains
          fun valid_branch (constructor, branch_ty) =
            branch_ty = boolSyntax.list_mk_fun
              (#1 (boolSyntax.strip_fun (Term.type_of constructor)),
               case_result)
        in
          if List.nth (domains, index) = result_ty andalso
             ListPair.allEq valid_branch (constructors, branch_tys) then
            SOME normalized
          else
            NONE
        end handle HOL_ERR _ => NONE | Match => NONE
      val candidates = List.mapPartial (fn index =>
        Option.map (fn normalized => (index, normalized)) (candidate index))
        (List.tabulate (length raw_domains, fn index => index))
      val (scrutinee_index, case_const) =
        case candidates of
            [candidate] => candidate
          | [] => raise err function
              "case constant has no valid codatatype scrutinee argument"
          | _ => raise err function
              "case constant has more than one valid scrutinee argument"
    in
      ({tyop = tyop, case_const = case_const, constructors = constructors},
       scrutinee_index)
    end

  (* A theory of the right name need not be the theory this row
     describes -- the constants can be missing or reshaped.  Answering
     NONE leaves that one type unrecognized; letting the HOL_ERR out
     would reach Refute_Core's backend handler and turn the whole
     model-finder run into Unknown. *)
  fun builtin_codatatype_info
        ({Thy, Tyop, case_name, constructor_names} :
         {Thy : string, Tyop : string, case_name : string,
          constructor_names : string list}) =
    if not (theory_is_available Thy) then NONE
    else
      SOME (#1 (validate_codatatype_shape
        {tyop = {Thy = Thy, Tyop = Tyop},
         case_const = primitive_constant {Thy = Thy, Name = case_name},
         constructors = map (fn Name =>
           primitive_constant {Thy = Thy, Name = Name}) constructor_names}))
      handle HOL_ERR _ => NONE

  val builtin_codatatypes =
    [{Thy = "llist", Tyop = "llist", case_name = "llist_CASE",
      constructor_names = ["LNIL", "LCONS"]},
     {Thy = "ltree", Tyop = "ltree", case_name = "ltree_CASE",
      constructor_names = ["Branch"]},
     {Thy = "itree", Tyop = "itree", case_name = "itree_CASE",
      constructor_names = ["Ret", "Div", "Vis"]},
     {Thy = "itreeTau", Tyop = "itree", case_name = "itree_CASE",
      constructor_names = ["Ret", "Tau", "Vis"]},
     {Thy = "lbtree", Tyop = "lbtree", case_name = "lbtree_case",
      constructor_names = ["Lf", "Nd"]},
     {Thy = "path", Tyop = "path", case_name = "path_case",
      constructor_names = ["stopped_at", "pcons"]}]

  val builtin_codatatype_cache =
    Refute_Session.state "builtin_codatatypes" ([] : codatatype_info list)

  (* [theory_is_available] walks the whole ancestry, so it runs last:
     only on a builtin operator the cache doesn't hold yet, inside
     [builtin_codatatype_info].  An entry is cached only while its theory
     is available. *)
  fun builtin_codatatype_for (operator : type_operator) =
    case List.find (fn {Thy, Tyop, ...} =>
           same_type_operator {Thy = Thy, Tyop = Tyop} operator)
           builtin_codatatypes of
        NONE => NONE
      | SOME descriptor =>
          case List.find (fn {tyop, ...} => same_type_operator tyop operator)
                 (Refute_Session.read builtin_codatatype_cache) of
              SOME info => SOME info
            | NONE =>
                (case builtin_codatatype_info descriptor of
                     NONE => NONE
                   | SOME info =>
                       (Refute_Session.update builtin_codatatype_cache
                          (fn cache => info :: cache);
                        SOME info))

  val fmap_operator = {Thy = "finite_map", Tyop = "fmap"}

  fun builtin_class operator =
    case builtin_codatatype_for operator of
        SOME info => SOME (Codatatype info)
      | NONE => if same_type_operator operator fmap_operator then SOME Fmap
                else NONE

  fun claim_class function replaceable current =
    case current of
        NONE => ()
      | SOME class => if replaceable class then () else raise err function
          "type operator already has an incompatible classification"

  (* A class replaces only its own kind, except that Frac replaces a
     quotient or typedef, which looking at a goal may have harvested. *)
  fun replaces_codatatype (Codatatype _) = true
    | replaces_codatatype _ = false
  fun replaces_quotient (Quotient _) = true
    | replaces_quotient _ = false
  fun replaces_typedef (Typedef _) = true
    | replaces_typedef _ = false
  fun replaces_frac (Frac _) = true
    | replaces_frac class = replaces_quotient class orelse
        replaces_typedef class

  fun compatible newer =
    case newer of
        Codatatype _ => replaces_codatatype
      | Quotient _ => replaces_quotient
      | Typedef _ => replaces_typedef
      | Frac _ => replaces_frac
      | _ => K false

  fun raw_free_datatype ty = not (null (database_constructors ty))

  (* A witness must exhibit a cyclic value: after [strip_forall], the
     conclusion must be hypothesis-free and of shape [?x. body], [body]
     an equation with one side [aconv] to [x] (either orientation) and
     the other a constructor application [C a1 ... an].  [C]'s key must
     match one of [constructors]; [validate_codatatype_shape] already
     forces every registered constructor's *declared* result type to be
     [tyop]-headed, so the match makes [C] literally that constant.  [x]
     must be [aconv] to some argument reached by walking the constructor
     spine of the application - an argument of [C], or (recursively) of
     a nested constructor application, not merely free somewhere in it -
     so every such position is a strict subterm at the far end of an
     unbroken chain of constructor applications, and [x = C ... x ...]
     there is unsatisfiable in any initial algebra.  [C] need not be
     fully applied, so [x]'s own type need not be [tyop]-headed (e.g. an
     argument of function type).  Mutual-cycle witnesses
     ([?x y. x = C ... y ... /\ y = C ... x ...]) and HOL4's per-type
     bisimulation theorems ([llist_bisimulation] and friends) are not of
     this shape; a caller holding one passes [witness = NONE] instead.
     This rules out generic shape defeats (free occurrences,
     non-constructor heads, a witness about another type); together with
     [validate_codatatype_shape]'s database cross-check, which rules out
     impostor constructors for a type the database knows, the witness
     certifies genuinely for such a type.  Otherwise the constructor list
     remains the caller's assertion. *)
  fun validate_codatatype_witness
        ({constructors, ...} : codatatype_info) theorem =
    let
      val function = "register_codatatype"
      val _ = if null (Thm.hyp theorem) then () else
        raise err function "witness theorem has hypotheses"
      val (_, body) = boolSyntax.strip_forall (Thm.concl theorem)
      val (x, matrix) = boolSyntax.dest_exists body
        handle HOL_ERR _ => raise err function
          "witness must be ?x. <equation>"
      val (left, right) = boolSyntax.dest_eq matrix
        handle HOL_ERR _ => raise err function
          "witness body must be an equation"
      val application =
        if Term.aconv left x then right
        else if Term.aconv right x then left
        else raise err function
          "witness equation must equate the bound variable with a \
          \constructor application"
      val (head, _) = HolKernel.strip_comb application
      val _ = if Term.is_const head then () else
        raise err function
          "witness equation's other side must be a constructor \
          \application"
      (* [constructor_headed] re-checks [Term.is_const head], but with a
         message distinct from the plain non-constant case above. *)
      fun constructor_headed term =
        let val (head, _) = HolKernel.strip_comb term
        in
          Term.is_const head andalso
          List.exists (fn constructor =>
            same_key (const_key head) (const_key constructor)) constructors
        end handle HOL_ERR _ => false
      val _ = if constructor_headed application then () else
        raise err function
          "witness head is not one of the registration's constructors"
      fun spine_arguments term =
        let val (_, arguments) = HolKernel.strip_comb term
        in
          List.concat (map (fn argument =>
              argument ::
              (if constructor_headed argument then spine_arguments argument
               else []))
            arguments)
        end
      val _ = if Util.aconv_member x (spine_arguments application)
              then () else
        raise err function
          "no argument on the witness's constructor spine is the bound \
          \variable itself"
    in
      ()
    end

  fun prepare_codatatype current
        ({tyop, case_const, constructors, witness} :
         codatatype_registration) =
    let
      val (normalized as {tyop, constructors, ...}, _) =
        validate_codatatype_shape
          {tyop = tyop, case_const = case_const, constructors = constructors}
      val result_ty = #2 (boolSyntax.strip_fun
        (Term.type_of (hd constructors)))
      (* Beyond [validate_codatatype_shape]'s database cross-check,
         constructor/case types alone cannot distinguish inductive data
         from codata; that residual trust is exactly what Isabelle's own
         [register_codatatype] also takes.  A supplied witness narrows it
         further, per [validate_codatatype_witness]. *)
      val _ = case witness of
          NONE => ()
        | SOME theorem => validate_codatatype_witness normalized theorem
    in
      claim_class "register_codatatype" replaces_codatatype current;
      Codatatype normalized
    end

  fun same_named key term =
    same_key (const_key term) key handle HOL_ERR _ => false

  fun beta_apply (function, argument) =
    let val application = Term.mk_comb (function, argument)
    in
      if Term.is_abs function then Term.beta_conv application
      else application
    end

  (* Naming both accepted shapes keeps the diagnostic actionable: neither
     destructor alone can tell which one the caller was aiming at. *)
  val unsupported_shape =
    "equivalence theorem must be QUOTIENT R abs rep, or a total \
    \equivalence !x y. R x y <=> (R x = R y)"

  fun dest_total_equivalence theorem =
    let
      val _ = if null (Thm.hyp theorem) then () else
        raise err "register_quotient" "equivalence theorem has hypotheses"
      val (variables, body) = boolSyntax.strip_forall (Thm.concl theorem)
      val _ = if length variables = 2 then () else
        raise err "register_quotient" unsupported_shape
      val x = List.nth (variables, 0)
      val y = List.nth (variables, 1)
      val (left, right) = boolSyntax.dest_eq body
      val (relation, arguments) = HolKernel.strip_comb left
      val (right_x, right_y) = boolSyntax.dest_eq right
      val (relation_x, x_arguments) = HolKernel.strip_comb right_x
      val (relation_y, y_arguments) = HolKernel.strip_comb right_y
      val _ =
        if length arguments = 2 andalso length x_arguments = 1 andalso
           length y_arguments = 1 andalso
           Term.aconv relation relation_x andalso
           Term.aconv relation relation_y andalso
           Term.aconv (List.nth (arguments, 0)) x andalso
           Term.aconv (List.nth (arguments, 1)) y andalso
           Term.aconv (hd x_arguments) x andalso
           Term.aconv (hd y_arguments) y then ()
        else raise err "register_quotient" unsupported_shape
    in
      relation
    end

  fun dest_bare_quotient theorem =
    let
      val _ = if null (Thm.hyp theorem) then () else
        raise err "register_quotient" "quotient theorem has hypotheses"
      val (head, arguments) = HolKernel.strip_comb (Thm.concl theorem)
      val _ =
        if same_named {Thy = "quotient", Name = "QUOTIENT"} head andalso
           length arguments = 3 then ()
        else raise err "register_quotient" unsupported_shape
    in
      (List.nth (arguments, 0), List.nth (arguments, 1),
       List.nth (arguments, 2))
    end

  (* The head constant classifies the theorem: a QUOTIENT conclusion cannot
     be a universally quantified equation and vice versa, so dispatching on
     it keeps each shape's diagnostics its own.  Falling back to the total
     branch after a failed QUOTIENT parse would instead misreport a
     malformed QUOTIENT theorem as a malformed equivalence. *)
  fun is_bare_quotient theorem =
    let val (head, _) = HolKernel.strip_comb (Thm.concl theorem)
    in same_named {Thy = "quotient", Name = "QUOTIENT"} head end

  fun quotient_theorem_info theorem supplied_abs supplied_rep =
    if is_bare_quotient theorem then
      let
        val (raw_relation, theorem_abs, theorem_rep) =
          dest_bare_quotient theorem
        val theta = Type.match_type (Term.type_of theorem_abs)
          (Term.type_of supplied_abs)
        val relation = Term.inst theta raw_relation
        val theorem_abs = Term.inst theta theorem_abs
        val theorem_rep = Term.inst theta theorem_rep
        val _ =
          if Term.same_const supplied_abs theorem_abs andalso
             Term.type_of supplied_abs = Term.type_of theorem_abs andalso
             Term.same_const supplied_rep theorem_rep andalso
             Term.type_of supplied_rep = Term.type_of theorem_rep then ()
          else raise err "register_quotient"
            "QUOTIENT theorem does not mention the registered abs and rep"
      in
        (relation, true)
      end
    else
      (* A total equivalence theorem mentions only the representation
         relation; it cannot identify arbitrary supplied Abs/Rep constants,
         so there is nothing to cross-check here.  Its totality also makes
         the partial encoding's domain axiom redundant. *)
      (dest_total_equivalence theorem, false)

  fun validate_registered_type function ty =
    let
      val {Args, ...} = Type.dest_thy_type ty
      val _ = distinct_type_variables function Args
      val _ = if is_interpreted_type ty then
          raise err function "interpreted types cannot be registered"
        else ()
    in
      ()
    end

  fun prepare_quotient current
        ({qty, rty, abs, rep, equiv_thm} : quotient_registration) =
    let
      val _ = validate_registered_type "register_quotient" qty
      val _ = if Term.is_const abs andalso Term.is_const rep then () else
        raise err "register_quotient" "abs and rep must be constants"
      val _ = if Term.type_of abs = Type.-->(rty, qty) andalso
                     Term.type_of rep = Type.-->(qty, rty) then () else
        raise err "register_quotient" "abs and rep have incompatible types"
      val _ =
        if List.all (fn variable => List.exists (fn parameter =>
             Type.compare (variable, parameter) = EQUAL)
             (Type.type_vars qty)) (Type.type_vars rty) then ()
        else raise err "register_quotient"
          "representation type has unbound type variables"
      val _ = claim_class "register_quotient" replaces_quotient current
      val _ = if raw_free_datatype qty then
          raise err "register_quotient"
            "type operator already has an incompatible classification"
        else ()
      val (raw_relation, inferred_partial) =
        quotient_theorem_info equiv_thm abs rep
      val relation_ty = Type.-->(rty, Type.-->(rty, Type.bool))
      val relation = Term.inst
        (Type.match_type (Term.type_of raw_relation) relation_ty)
        raw_relation
      val _ = if Term.type_of relation = relation_ty then () else
        raise err "register_quotient"
          "equivalence relation has an incompatible type"
      val _ = if null (Term.free_vars_lr relation) then () else
        raise err "register_quotient"
          "equivalence relation has free term variables"
      (* The theorem shape selects the encoding: a bare QUOTIENT theorem
         takes the sound partial encoding; a total extensionality theorem
         disables the then-redundant domain axiom. *)
      val normalized : quotient_info =
        {qty = qty, rty = rty, abs = abs, rep = rep,
         equiv_thm = equiv_thm, partial = inferred_partial}
    in
      Quotient normalized
    end

  fun raw_typedef_data_generic ty =
    let
      val {Thy, Tyop, ...} = Type.dest_thy_type ty
      val theorem = DB.fetch Thy (Tyop ^ "_TY_DEF")
      val (witnesses, body) = boolSyntax.strip_exists (Thm.concl theorem)
      val _ = if length witnesses = 1 then () else
        raise err "raw_typedef_data" "malformed type definition theorem"
      val (head, arguments) = HolKernel.strip_comb body
      val _ =
        if same_named {Thy = "bool", Name = "TYPE_DEFINITION"} head
           andalso length arguments = 2 then ()
        else raise err "raw_typedef_data" "malformed type definition theorem"
      val witness = hd witnesses
      val (abs_pattern, rep_pattern) = Type.dom_rng (Term.type_of witness)
      val _ = Type.match_type abs_pattern ty
    in
      SOME {ty = abs_pattern, rty = rep_pattern, pred = hd arguments}
    end
    handle HOL_ERR _ => NONE

  fun raw_typedef_data ty =
    Option.map (fn {ty = pattern, rty, pred} =>
        let val theta = Type.match_type pattern ty in
          {rty = Type.type_subst theta rty, pred = Term.inst theta pred}
        end)
      (raw_typedef_data_generic ty)
    handle HOL_ERR _ => NONE

  (* Shape of [!a. abs (rep a) = a]. *)
  fun match_abs_rep_body body =
    let
      val (left, right) = boolSyntax.dest_eq body
      val (abs, abs_arguments) = HolKernel.strip_comb left
      val _ = if length abs_arguments = 1 then () else raise Match
      val (rep, rep_arguments) =
        HolKernel.strip_comb (hd abs_arguments)
      val _ = if length rep_arguments = 1 then () else raise Match
    in
      SOME {abs = abs, rep = rep, arg = hd rep_arguments, result = right}
    end
    handle HOL_ERR _ => NONE | Match => NONE

  (* Shape of [!r. P r = (rep (abs r) = r)]. *)
  fun match_rep_abs_body body =
    let
      val (pred, right) = boolSyntax.dest_eq body
      val (equal_left, equal_right) = boolSyntax.dest_eq right
      val (rep, rep_arguments) = HolKernel.strip_comb equal_left
      val _ = if length rep_arguments = 1 then () else raise Match
      val (abs, abs_arguments) =
        HolKernel.strip_comb (hd rep_arguments)
      val _ = if length abs_arguments = 1 then () else raise Match
    in
      SOME {abs = abs, rep = rep, pred = pred,
            arg = hd abs_arguments, result = equal_right}
    end
    handle HOL_ERR _ => NONE | Match => NONE

  datatype absrep_law =
      AbsRepLaw of {abs : term, rep : term}
    | RepAbsLaw of {abs : term, rep : term}
    | NotABijectionLaw

  (* Classifies one hypothesis-free theorem as one of the two bijection
     halves [define_new_type_bijections] conjoins, reusing the same shape
     analysis [parse_absrep_conjunction] runs on each conjunct. *)
  fun classify_absrep_law theorem =
    if not (null (Thm.hyp theorem)) then NotABijectionLaw
    else
      let val (_, body) = boolSyntax.strip_forall (Thm.concl theorem) in
        case match_abs_rep_body body of
            SOME {abs, rep, ...} => AbsRepLaw {abs = abs, rep = rep}
          | NONE =>
              (case match_rep_abs_body body of
                   SOME {abs, rep, ...} => RepAbsLaw {abs = abs, rep = rep}
                 | NONE => NotABijectionLaw)
      end
      handle HOL_ERR _ => NotABijectionLaw

  (* Normalizes the caller's [thms] to the single conjunction
     [parse_absrep_conjunction] expects: today's whole theorem unchanged,
     or the two halves - in either order - joined with [Thm.CONJ]. *)
  fun pair_absrep_thms thms =
    case thms of
        [theorem] => theorem
      | [first, second] =>
          let
            fun same_pair (a1, r1) (a2, r2) =
              Term.compare (a1, a2) = EQUAL andalso
              Term.compare (r1, r2) = EQUAL
            fun mismatch () = raise err "register_typedef"
              ("the two bijection halves are at different type instances " ^
               "or name different abs/rep constants")
          in
            case (classify_absrep_law first, classify_absrep_law second) of
                (AbsRepLaw {abs = a1, rep = r1},
                 RepAbsLaw {abs = a2, rep = r2}) =>
                  if same_pair (a1, r1) (a2, r2) then Thm.CONJ first second
                  else mismatch ()
              | (RepAbsLaw {abs = a1, rep = r1},
                 AbsRepLaw {abs = a2, rep = r2}) =>
                  if same_pair (a1, r1) (a2, r2) then Thm.CONJ second first
                  else mismatch ()
              | (AbsRepLaw _, AbsRepLaw _) | (RepAbsLaw _, RepAbsLaw _) =>
                  raise err "register_typedef"
                    "both bijection theorems are the same half"
              | _ => raise err "register_typedef"
                  "at least one theorem is not a bijection half"
          end
      | _ => raise err "register_typedef"
          "expected a bijections theorem or its two halves"

  fun parse_absrep_conjunction theorem supplied_abs supplied_rep =
    let
      val _ = if null (Thm.hyp theorem) then () else
        raise err "register_typedef" "bijections theorem has hypotheses"
      val raw_conclusion = Thm.concl theorem
      val (raw_first, _) = boolSyntax.dest_conj raw_conclusion
      val (_, raw_first_body) = boolSyntax.strip_forall raw_first
      val raw_abs =
        case match_abs_rep_body raw_first_body of
            SOME {abs, ...} => abs
          | NONE => raise err "register_typedef"
              "bijections theorem has a bad shape"
      val theta = Type.match_type (Term.type_of raw_abs)
        (Term.type_of supplied_abs)
      val conclusion = Term.inst theta raw_conclusion
      val (first, second) = boolSyntax.dest_conj conclusion
      val (first_variables, first_body) = boolSyntax.strip_forall first
      val (second_variables, second_body) = boolSyntax.strip_forall second
      val _ = if length first_variables = 1 andalso
                     length second_variables = 1 then () else
        raise err "register_typedef" "bijections theorem has a bad shape"
      val abstract = hd first_variables
      val representation = hd second_variables
      val first_match =
        case match_abs_rep_body first_body of
            SOME data => data
          | NONE => raise err "register_typedef"
              "bijections theorem has a bad shape"
      val second_match =
        case match_rep_abs_body second_body of
            SOME data => data
          | NONE => raise err "register_typedef"
              "bijections theorem has a bad shape"
      val _ =
        if Term.same_const supplied_abs (#abs first_match) andalso
           Term.same_const supplied_abs (#abs second_match) andalso
           Term.same_const supplied_rep (#rep first_match) andalso
           Term.same_const supplied_rep (#rep second_match) andalso
           Term.aconv (#arg first_match) abstract andalso
           Term.aconv (#result first_match) abstract andalso
           Term.aconv (#arg second_match) representation andalso
           Term.aconv (#result second_match) representation
        then ()
        else raise err "register_typedef" "bijections theorem has a bad shape"
      val pred = Term.mk_abs (representation, #pred second_match)
      val probe = Term.variant (Term.all_vars pred)
        (Term.mk_var ("r", Term.type_of representation))
      val univ = Term.aconv
        (Refute_Util.beta_normalize (beta_apply (pred, probe))) boolSyntax.T
    in
      (pred, univ)
    end

  fun parse_absrep thms supplied_abs supplied_rep =
    parse_absrep_conjunction (pair_absrep_thms thms) supplied_abs
      supplied_rep

  fun prepare_typedef current
        {ty : hol_type, abs : term, rep : term, absrep_thms : thm list} =
    let
      val _ = validate_registered_type "register_typedef" ty
      val _ = if Term.is_const abs andalso Term.is_const rep then () else
        raise err "register_typedef" "abs and rep must be constants"
      val (rty, _) = Type.dom_rng (Term.type_of abs)
      val _ = if Term.type_of abs = Type.-->(rty, ty) andalso
                     Term.type_of rep = Type.-->(ty, rty) then () else
        raise err "register_typedef" "abs and rep have incompatible types"
      val _ =
        if List.all (fn variable => List.exists (fn parameter =>
             Type.compare (variable, parameter) = EQUAL)
             (Type.type_vars ty)) (Type.type_vars rty) then ()
        else raise err "register_typedef"
          "representation type has unbound type variables"
      val _ = claim_class "register_typedef" replaces_typedef current
      val _ = if raw_free_datatype ty then
          raise err "register_typedef"
            "type operator already has an incompatible classification"
        else ()
      val (pred, univ) =
        parse_absrep absrep_thms abs rep
      val {rty = raw_rty, pred = raw_pred} =
        case raw_typedef_data ty of
            SOME data => data
          | NONE => raise err "register_typedef"
              "the registered type has no <tyop>_TY_DEF theorem"
      val probe = Term.variant (Term.all_vars pred @ Term.all_vars raw_pred)
        (Term.mk_var ("r", rty))
      val _ =
        if raw_rty = rty andalso
           Term.aconv
             (Refute_Util.beta_normalize (beta_apply (pred, probe)))
             (Refute_Util.beta_normalize (beta_apply (raw_pred, probe))) then ()
        else raise err "register_typedef"
          "bijections predicate does not match the type definition"
      val normalized : typedef_info =
        {ty = ty, rty = rty, abs = abs, rep = rep, pred = pred,
         univ = univ}
    in
      Typedef normalized
    end

  fun descriptor_function descriptor =
    case descriptor of
        Refute_RegistrationData.Codata _ => "register_codatatype"
      | Refute_RegistrationData.Typedef _ => "register_typedef"
      | Refute_RegistrationData.Quotient _ => "register_quotient"

  fun prepare_descriptor current descriptor =
    if not (Refute_RegistrationData.fresh descriptor) then
      raise err (descriptor_function descriptor)
        "registration refers to retired symbols"
    else case descriptor of
        Refute_RegistrationData.Codata d => prepare_codatatype current d
      | Refute_RegistrationData.Typedef d => prepare_typedef current d
      | Refute_RegistrationData.Quotient d => prepare_quotient current d

  fun install_validated origin current descriptor =
    install_input origin descriptor (prepare_descriptor current descriptor)

  fun operator_name ({Thy, Tyop} : type_operator) = Thy ^ "$" ^ Tyop

  fun replay_error thy operator error =
    Refute_RegistrationData.Invalid (Feedback.mk_hol_error
      "Refute_ModelFinder_HOL" "replay" locn.Loc_None
      ("exporting theory " ^ thy ^ ", " ^ operator_name operator ^
       ": " ^ Feedback.message_of error))

  fun prepare_history operator history =
    let
      fun validate ((thy, descriptor), previous) =
        SOME (prepare_descriptor previous descriptor)
        handle HOL_ERR error => raise replay_error thy operator error
    in
      valOf (List.foldl validate (builtin_class operator) history)
    end

  (* TypeBase can be changed without retiring kernel symbols.  A cached
     class must still satisfy the guards that consult that context view. *)
  fun prepared_is_current (Codatatype info) =
        ((ignore (validate_codatatype_shape info); true)
         handle HOL_ERR _ => false)
    | prepared_is_current (Quotient {qty, ...}) = not (raw_free_datatype qty)
    | prepared_is_current (Typedef {ty, ...}) = not (raw_free_datatype ty)
    | prepared_is_current _ = false

  fun same_history (old, new) =
    pointer_eq (old, new) orelse
    ThyDataSexp.compare (Refute_RegistrationData.identity old,
                         Refute_RegistrationData.identity new) = EQUAL

  fun cached_class operator history =
    case KNametab.lookup (!(replay_cache ())) (operator_key operator) of
        SOME (old, class) =>
          if same_history (old, history) andalso prepared_is_current class
          then SOME class else NONE
      | NONE => NONE

  (* A hit is read-only; only a miss takes the harvest transaction. *)
  fun persistent_class operator history =
    case cached_class operator history of
        SOME class => class
      | NONE => with_harvest (fn () =>
          let val class = prepare_history operator history
          in
            replay_cache () := KNametab.update
              (operator_key operator, (history, class)) (!(replay_cache ()));
            class
          end)

  fun entry_description ({class, input, ...} : registry_entry) =
    {class = class, input = input}

  fun session_description operator =
    case registered_entry operator of
        SOME entry => SOME (entry_description entry)
      | NONE => Option.map (fn class => {class = class, input = NONE})
          (builtin_class operator)

  (* No preparation function calls this resolver: compatibility is passed
     explicitly, preventing recursive lookup while replay validates. *)
  fun resolve_class prepare operator history =
    if null history then session_description operator
    else
      let
        val runtime = registered_entry operator
        val persisted = prepare operator history
        val explicit = is_explicit operator
        val _ = case runtime of
            NONE => ()
          | SOME {class, ...} =>
              (claim_class "replay"
                (if explicit then compatible class
                 else fn old => compatible old class) (SOME persisted)
               handle HOL_ERR error =>
                 raise replay_error (#1 (List.last history)) operator error)
      in
        if explicit then Option.map entry_description runtime
        else SOME {class = persisted, input = SOME (#2 (List.last history))}
      end

  fun resolve_operator operator =
    resolve_class persistent_class operator
      (Refute_RegistrationData.history (Refute_Session.context ()) operator)

  fun class_of_operator operator = Option.map #class (resolve_operator operator)

  (* The theorems of the registration behind a type a problem encodes are
     facts it uses ([use_fact]). *)
  fun use_registration ty =
    case Option.mapPartial resolve_operator (Lib.total type_operator_of ty) of
        SOME {input = SOME descriptor, ...} =>
          (case descriptor of
               Refute_RegistrationData.Codata
                 {case_const, constructors, witness, ...} =>
                 (List.app use_fact (case_const :: constructors);
                  Option.app use_theorem witness)
             | Refute_RegistrationData.Typedef {absrep_thms, ...} =>
                 List.app use_theorem absrep_thms
             | Refute_RegistrationData.Quotient {equiv_thm, ...} =>
                 use_theorem equiv_thm)
      | _ => ()

  fun class_of_type ty =
    case Lib.total type_operator_of ty of
        NONE => NONE
      | SOME operator => class_of_operator operator

  (* The constructors of a codatatype a problem has, when its active
     description is the finder's own, which no registration replaced: the
     trust base of guarded corecursion (Refute_ModelFinder_Assign). *)
  fun builtin_codatatype_constructors ty =
    case Option.mapPartial resolve_operator (Lib.total type_operator_of ty) of
        SOME {class = Codatatype {constructors, ...}, input = NONE} =>
          SOME constructors
      | _ => NONE

  fun codatatype_for operator =
    case class_of_operator operator of
        SOME (Codatatype info) => SOME info
      | _ => NONE

  fun current_codatatype_registry () =
    let
      val registered = List.mapPartial
        (fn (key, {class = Codatatype _, ...} : registry_entry) =>
              SOME {Thy = #Thy key, Tyop = #Name key}
          | _ => NONE) (KNametab.dest (!(registry_entries ())))
      val builtin = map (fn {Thy, Tyop, ...} => {Thy = Thy, Tyop = Tyop})
        builtin_codatatypes
      val ctxt = Refute_Session.context ()
      fun codata operator =
        case List.last (Refute_RegistrationData.history ctxt operator) of
            (_, Refute_RegistrationData.Codata _) => true
          | _ => false
      val persisted = List.filter codata
        (Refute_RegistrationData.operators ctxt)
    in
      List.mapPartial codatatype_for
        (Lib.mk_set (registered @ persisted @ builtin))
    end

  (* Authoritative registration validates without publishing a worker's
     prepared replay cache. *)
  fun registration_class ctxt operator =
    Option.map #class (resolve_class prepare_history operator
      (Refute_RegistrationData.history ctxt operator))

  (* Check both the call's captured metadata and the live metadata, which
     may have changed since the call started. *)
  fun claim_operator function replaceable operator =
    (claim_class function replaceable
       (registration_class (Refute_Session.context ()) operator);
     case Refute_Session.current () of
         NONE => ()
       | SOME _ => claim_class function replaceable
           (registration_class (Context.snapshot ()) operator))

  fun register_descriptor_staged origin descriptor =
    let
      val operator = Refute_RegistrationData.operator descriptor
      val current = registration_class (Refute_Session.context ()) operator
      val _ = case Refute_Session.current () of
          NONE => ()
        | SOME _ =>
            let
              val class = prepare_descriptor current descriptor
              val live = registration_class (Context.snapshot ()) operator
            in claim_class (descriptor_function descriptor)
              (compatible class) live end
    in install_validated origin current descriptor end

  fun register_codatatype registration =
    with_registration (fn () => register_descriptor_staged Explicit
      (Refute_RegistrationData.Codata registration))
  fun register_quotient registration =
    with_registration (fn () => register_descriptor_staged Explicit
      (Refute_RegistrationData.Quotient registration))
  fun register_typedef registration =
    with_registration (fn () => register_descriptor_staged Explicit
      (Refute_RegistrationData.Typedef registration))

  fun validate_ersatz function ({original, replacement} : ersatz) =
    let
      val _ = Term.prim_mk_const
        {Thy = #Thy original, Name = #Name original}
      val _ = Term.prim_mk_const
        {Thy = #Thy replacement, Name = #Name replacement}
    in
      ()
    end handle HOL_ERR _ => raise err function
      "ersatz constants must name existing theory constants"

  fun register_frac_type_staged
        (registration as {tyop, ersatz} : frac_info) =
    let
      val function = "register_frac_type"
      val ty = Type.mk_thy_type
        {Thy = #Thy tyop, Tyop = #Tyop tyop, Args = []}
      val _ = claim_operator function replaces_frac tyop
      val _ = if is_interpreted_type ty orelse raw_free_datatype ty then
          raise err function
            "type operator already has an incompatible classification"
        else ()
      val _ = List.app (validate_ersatz function) ersatz
      fun unique [] = true
        | unique (entry :: rest) =
            not (List.exists (fn other =>
              same_key (#original entry) (#original other)) rest) andalso
            unique rest
      val _ = if unique ersatz then () else
        raise err function "ersatz originals must be distinct"
    in
      set_class tyop (Frac registration)
    end

  fun register_frac_type registration =
    with_registration (fn () => register_frac_type_staged registration)

  fun harvest_index_entry operator =
    let
      val _ =
        if !(harvest_session_index_stale ()) then
          (rebuild_harvest_session_index ();
           harvest_session_index_stale () := false)
        else ()
      val {operator, theorem_theories, constant_theories} =
        Option.getOpt (KNametab.lookup (!(harvest_session_index ()))
          (operator_key operator),
          {operator = operator, theorem_theories = [],
           constant_theories = []})
    in
      {operator = operator,
       theorem_theories = sort_strings theorem_theories,
       constant_theories = sort_strings constant_theories}
    end

  fun seed_harvest_theory theory =
    if Option.isSome (Symtab.lookup (!(harvest_indexed_theories ())) theory)
    then ()
    else index_harvest_theory theory

  fun seed_pending_harvest_theories () =
    let
      val pending = rev (!(harvest_pending_theories ()))
      val _ = harvest_pending_theories () := []
    in
      List.app seed_harvest_theory pending
    end

  fun indexed_harvest_theories ty =
    let
      val operator = type_operator_of ty
      val home = #Thy operator
      val _ = seed_pending_harvest_theories ()
      val _ = seed_harvest_theory home
      val {constant_theories = direct_constants, ...} =
        harvest_index_entry operator
      (* Seed only the type's home and directly observed constant owners.
         Do not close this set under either theory or constant ancestry. *)
      val _ = List.app seed_harvest_theory direct_constants
      val {theorem_theories, constant_theories, ...} =
        harvest_index_entry operator
    in
      rev (List.foldl (fn (theory, result) =>
        add_string theory result) []
        (home :: constant_theories @ theorem_theories))
    end

  fun harvest_theory_generation theory =
    Option.getOpt (Symtab.lookup (!(harvest_theory_generations ())) theory, 0)

  fun harvest_fingerprint operator theories : harvest_fingerprint =
    (Option.getOpt (KNametab.lookup (!(harvest_operator_generations ()))
       (operator_key operator), 0),
     map (fn theory => (theory, harvest_theory_generation theory)) theories)

  fun cached_harvest_miss operator fingerprint misses =
    KNametab.lookup misses (operator_key operator) = SOME fingerprint

  fun remember_harvest_miss misses operator fingerprint =
    misses := KNametab.update (operator_key operator, fingerprint) (!misses)

  fun quotient_candidate operator current theorem =
    let
      val (_, abs, rep) = dest_bare_quotient theorem
      val (rty, qty) = Type.dom_rng (Term.type_of abs)
      val _ = if same_type_operator (type_operator_of qty) operator then ()
        else raise Match
      val descriptor = Refute_RegistrationData.Quotient
        {qty = qty, rty = rty, abs = abs, rep = rep, equiv_thm = theorem}
      val _ = install_validated Harvested current descriptor
    in
      true
    end
    handle HOL_ERR _ => false | Match => false

  fun typedef_candidate operator current theorem =
    let
      val (first, _) = boolSyntax.dest_conj (Thm.concl theorem)
      val (_, equation) = boolSyntax.strip_forall first
      val (left, _) = boolSyntax.dest_eq equation
      val (abs, abs_arguments) = HolKernel.strip_comb left
      val _ = if length abs_arguments = 1 then () else raise Match
      val (rep, rep_arguments) = HolKernel.strip_comb (hd abs_arguments)
      val _ = if length rep_arguments = 1 then () else raise Match
      val (_, ty) = Type.dom_rng (Term.type_of abs)
      val _ = if same_type_operator (type_operator_of ty) operator then ()
        else raise Match
      val descriptor = Refute_RegistrationData.Typedef
        {ty = ty, abs = abs, rep = rep, absrep_thms = [theorem]}
      val _ = install_validated Harvested current descriptor
    in
      true
    end
    handle HOL_ERR _ => false | Match => false

  (* Groups a theory's theorems by classified [(abs, rep)] pair, keeping up
     to [absrep_pairs_bound] theorems per half per key, and returns every
     AbsRepLaw x RepAbsLaw combination for a key.  A key almost never holds
     more than one theorem of each half, so this stays linear in the
     theorem count in practice: one classification and one bounded-list
     table operation per theorem, and the final combination step is at
     most [absrep_pairs_bound * absrep_pairs_bound] pairs per key.  Keeping
     more than the first theorem per half matters when a theory holds both
     the genuine bijection half and a rewritten variant whose predicate is
     equivalent but not alpha-equal - dropping the genuine one would lose
     an otherwise valid pairing. *)
  val absrep_pairs_bound = 4
  fun absrep_pairs theorems =
    let
      val key_compare = Portable.pair_compare (Term.compare, Term.compare)
      fun empty_slots () : thm list * thm list = ([], [])
      fun bounded_cons theorem slot =
        if length slot >= absrep_pairs_bound then slot
        else slot @ [theorem]
      fun as_abs_rep (theorem, (abs_reps, rep_abses)) =
        (bounded_cons theorem abs_reps, rep_abses)
      fun as_rep_abs (theorem, (abs_reps, rep_abses)) =
        (abs_reps, bounded_cons theorem rep_abses)
      fun note key half theorem table =
        let
          val slots =
            Option.getOpt (Redblackmap.peek (table, key), empty_slots ())
        in
          Redblackmap.insert (table, key, half (theorem, slots))
        end
      fun step ((_, theorem), table) =
        case classify_absrep_law theorem of
            NotABijectionLaw => table
          | AbsRepLaw {abs, rep} => note (abs, rep) as_abs_rep theorem table
          | RepAbsLaw {abs, rep} => note (abs, rep) as_rep_abs theorem table
      val table = List.foldl step
        (Redblackmap.mkDict key_compare) theorems
      fun combine (abs_reps, rep_abses) =
        Lib.allpairs' Lib.pair abs_reps rep_abses
    in
      List.concat (map (combine o #2) (Redblackmap.listItems table))
    end

  fun is_fun_type ty = Option.isSome (Lib.total Type.dom_rng ty)

  fun is_pair_type ty =
    case Lib.total Type.dest_thy_type ty of
        SOME {Thy = "pair", Tyop = "prod", ...} => true
      | _ => false

  fun is_higher_order_type ty = type_has is_fun_type ty

  (* The leaves of a nested product type, left to right. *)
  fun factor_types ty =
    if is_pair_type ty then
      let val (left, right) = pairSyntax.dest_prod ty
      in factor_types left @ factor_types right end
    else
      [ty]

  (* A numeral beyond ML's [int] is
     unrepresentable at any carrier, so it is no error here. *)
  fun int_of_numeral value = SOME (Arbint.toInt value) handle Overflow => NONE

  fun is_funbox_type ty =
    Refute_ModelFinder_Names.is_refute_type
      Refute_ModelFinder_Names.funbox_tyop ty

  fun is_pairbox_type ty =
    Refute_ModelFinder_Names.is_refute_type
      Refute_ModelFinder_Names.pairbox_tyop ty

  fun is_lfp_iterator_type ty =
    Type.is_vartype ty andalso
    String.isPrefix
      ("'" ^ Refute_ModelFinder_Names.lfp_iterator_prefix)
      (Type.dest_vartype ty)

  fun is_gfp_iterator_type ty =
    Type.is_vartype ty andalso
    String.isPrefix
      ("'" ^ Refute_ModelFinder_Names.gfp_iterator_prefix)
      (Type.dest_vartype ty)

  fun is_fp_iterator_type ty =
    is_lfp_iterator_type ty orelse is_gfp_iterator_type ty

  fun is_bisim_iterator_type ty = ty = bisim_iterator_type

  fun is_iterator_type ty =
    is_bisim_iterator_type ty orelse is_fp_iterator_type ty

  fun iterator_info_for_type
        ({iterator_table, ...} : mf_context) ty =
    AList.lookup (op =) (!iterator_table) ty

  fun refresh_iterator_arg_types
        ({iterator_table, ...} : mf_context) terms =
    let
      val generated = List.concat (map
        (HolKernel.find_terms (fn term =>
          case Lib.total Term.dest_var term of
              SOME (name, _) => Refute_ModelFinder_Names.is_unrolled_name name
            | NONE => false)) terms)

      fun transformed_arg_tys iterator_ty pred fallback =
        let
          fun matches term =
            let val arguments = #1 (boolSyntax.strip_fun
                  (Term.type_of term))
            in
              not (null arguments) andalso hd arguments = iterator_ty andalso
              same_key (original_const_key term)
                (original_const_key pred)
            end
            handle HOL_ERR _ => false
        in
          case List.find matches generated of
              SOME term => tl (#1 (boolSyntax.strip_fun (Term.type_of term)))
            | NONE => fallback
        end

      fun refresh (iterator_ty,
            {pred, preds, arg_tys, arg_tyss, gfp, token} : iterator_info) =
        let
          val arg_tyss = ListPair.map
            (fn (member, tys) =>
              transformed_arg_tys iterator_ty member tys)
            (preds, arg_tyss)
        in
          (iterator_ty,
           {pred = pred, preds = preds,
            arg_tys = if null arg_tyss then arg_tys else hd arg_tyss,
            arg_tyss = arg_tyss,
            gfp = gfp, token = token} : iterator_info)
        end
    in
      iterator_table := map refresh (!iterator_table)
    end

  fun iterator_type_for_const
        (context as {iterator_table, ...} : mf_context) gfp pred =
    let
      val (stem, preds) =
        case instantiated_fixpoint_group context pred of
            SOME {stem, members, ...} => (stem, members)
          | NONE =>
              let val key = original_const_key pred
              in (#Name key, [pred]) end
      fun same_group
            (_, {preds = others, gfp = other_gfp, ...} : iterator_info) =
        gfp = other_gfp andalso length preds = length others andalso
        ListPair.allEq (fn (left, right) => Term.aconv left right)
          (preds, others)
    in
      case List.find same_group (!iterator_table) of
          SOME (ty, _) => ty
        | NONE =>
            let
              val key = original_const_key (hd preds)
              val original = #Thy key ^ Refute_ModelFinder_Names.name_sep ^
                stem
              val prefix = if gfp then
                  Refute_ModelFinder_Names.gfp_iterator_prefix
                else Refute_ModelFinder_Names.lfp_iterator_prefix
              val base = "'" ^ prefix ^ original
              fun argument_tys member =
                let val (domains, result_ty) = boolSyntax.strip_fun
                      (Term.type_of member)
                in
                  if result_ty = Type.bool then domains
                  else raise err "iterator_type_for_const"
                    "fixpoint constant is not a predicate"
                end
              val arg_tyss = map argument_tys preds
              val occupied = map (Type.dest_vartype o #1)
                  (!iterator_table) @
                map Type.dest_vartype
                  (List.concat (map Type.type_vars
                    (List.concat arg_tyss)))
              fun fresh serial =
                let
                  val name = if serial = 0 then base
                    else base ^ Refute_ModelFinder_Names.name_sep ^
                      Int.toString serial
                in
                  if List.exists (fn old => old = name) occupied then
                    fresh (serial + 1)
                  else name
                end
              val name = fresh 0
              val ty = Lib.with_flag (Feedback.emit_WARNING, false)
                Type.mk_vartype name
              val token = String.extract (name, 1, NONE)
              val info : iterator_info =
                {pred = hd preds, preds = preds,
                 arg_tys = hd arg_tyss, arg_tyss = arg_tyss,
                 gfp = gfp, token = token}
              val _ = iterator_table := (ty, info) :: !iterator_table
            in ty end
    end

  fun iterator_zero_for_type context ty =
    case iterator_info_for_type context ty of
        SOME {token, ...} =>
          Refute_ModelFinder_Names.mk_iterator_zero token ty
      | NONE => raise err "iterator_zero_for_type"
          "unregistered iterator type"

  fun iterator_suc_for_type context ty =
    case iterator_info_for_type context ty of
        SOME {token, ...} =>
          Refute_ModelFinder_Names.mk_iterator_suc token ty
      | NONE => raise err "iterator_suc_for_type"
          "unregistered iterator type"

  datatype iterator_marker = IteratorZero | IteratorSuc

  fun iterator_marker_of_term context term =
    if Term.aconv term bisim_zero_const then SOME IteratorZero
    else if Term.aconv term bisim_suc_const then SOME IteratorSuc
    else case Lib.total Term.dest_var term of
        SOME (name, ty) =>
          if Refute_ModelFinder_Names.is_iterator_zero_name name andalso
             Option.isSome (iterator_info_for_type context ty) andalso
             Term.aconv term (iterator_zero_for_type context ty) then
            SOME IteratorZero
          else if Refute_ModelFinder_Names.is_iterator_suc_name name then
            (case Lib.total Type.dom_rng ty of
                 SOME (domain, range) =>
                   if domain = range andalso
                      Option.isSome (iterator_info_for_type context domain)
                      andalso
                      Term.aconv term (iterator_suc_for_type context domain)
                   then SOME IteratorSuc else NONE
               | NONE => NONE)
          else NONE
      | NONE => NONE

  fun fixpoint_case_equation_from_prop pred case_prop =
    let
      val (variables, body) = boolSyntax.strip_forall case_prop
      val (premises, conclusion) = boolSyntax.strip_imp body
      val (left, right) = boolSyntax.dest_eq conclusion
      val (head, arguments) = HolKernel.strip_comb left
      val _ = if same_fixpoint_const head pred then () else
        raise err "fixpoint_case_equation_from_prop"
          "fixpoint equation has the wrong head"
    in
      (case_prop, variables, premises, arguments, right)
    end

  fun fixpoint_case_equation context pred =
    let
      val case_prop =
        case case_props_for_const context pred of
            [prop] => prop
          | _ => raise err "fixpoint_case_equation"
              "expected one fixpoint equation"
      val (variables, body) = boolSyntax.strip_forall case_prop
      val (premises, conclusion) = boolSyntax.strip_imp body
      val (left, right) = boolSyntax.dest_eq conclusion
      val (head, arguments) = HolKernel.strip_comb left
      val _ = if same_fixpoint_const head pred then () else
        raise err "fixpoint_case_equation"
          "fixpoint equation has the wrong head"
    in
      (case_prop, variables, premises, arguments, right)
    end

  fun disjuncts_of term =
    if boolSyntax.is_disj term then
      let val (left, right) = boolSyntax.dest_disj term
      in disjuncts_of left @ disjuncts_of right end
    else [term]

  fun mk_disjunction [] = boolSyntax.F
    | mk_disjunction terms = boolSyntax.list_mk_disj terms

  (* Count recursive calls as applications, rather than also counting every
     partial application on their spines.  A partial or bare occurrence is
     deliberately counted twice, and hence rejected by the linearity gate. *)
  fun recursive_call_count pred arity term =
    if Term.is_abs term then
      recursive_call_count pred arity (#2 (Term.dest_abs term))
    else if Term.is_comb term then
      let val (head, arguments) = HolKernel.strip_comb term
      in
        if same_fixpoint_const head pred then
          (if length arguments = arity then 1 else 2) +
          List.foldl (fn (argument, total) =>
            recursive_call_count pred arity argument + total) 0 arguments
        else
          List.foldl (fn (part, total) =>
            recursive_call_count pred arity part + total) 0
            (head :: arguments)
      end
    else if (Term.is_const term orelse Term.is_var term) andalso
            same_fixpoint_const term pred then 2
    else 0

  fun strip_existentials term = #2 (boolSyntax.strip_exists term)

  fun is_direct_recursive_conjunct pred arity conjunct =
    let val (head, arguments) = HolKernel.strip_comb conjunct
    in same_fixpoint_const head pred andalso length arguments = arity end

  fun is_linear_inductive_pred context pred =
    let
      val (_, _, premises, arguments, right) =
        fixpoint_case_equation context pred
      val arity = length arguments
      fun linear disjunct =
        let
          val body = strip_existentials disjunct
          val count = recursive_call_count pred arity body
        in
          count = 0 orelse
          (count = 1 andalso List.exists
            (is_direct_recursive_conjunct pred arity)
            (boolSyntax.strip_conj body))
        end
    in
      null premises andalso arity > 0 andalso
      List.all linear (disjuncts_of right)
    end
    handle HOL_ERR _ => false

  fun is_good_starred_linear_pred_type ty =
    let val (argument_tys, result_ty) = boolSyntax.strip_fun ty
    in
      result_ty = Type.bool andalso not (null argument_tys) andalso
      List.all (fn argument_ty =>
        not (is_fun_type argument_ty) andalso
        not (is_pair_type argument_ty)) argument_tys
    end

  fun recursive_conjunct pred arity disjunct =
    let
      val (_, body) = boolSyntax.strip_exists disjunct
    in
      case List.find (is_direct_recursive_conjunct pred arity)
             (boolSyntax.strip_conj body) of
          SOME occurrence => occurrence
        | NONE => raise err "recursive_conjunct"
            "linear disjunct has no direct recursive conjunct"
    end

  fun starred_linear_pred_const context pred =
    let
      (* The starred form is the least fixpoint of the equation, which is
         the predicate only if it is. *)
      val _ = record_extremal context pred
      val (_, variables, premises, arguments, right) =
        fixpoint_case_equation context pred
      val _ = if null premises then () else
        raise err "starred_linear_pred_const"
          "conditional fixpoint equation"
      val argument_tys = map Term.type_of arguments
      val tuple_ty = tuple_type argument_tys
      val relation_ty = Type.-->(tuple_ty,
        Type.-->(tuple_ty, Type.bool))
      val key = original_const_key pred
      val original = #Thy key ^ Refute_ModelFinder_Names.name_sep ^ #Name key
      val base = Refute_ModelFinder_Names.mk_base original
        (Type.-->(tuple_ty, Type.bool))
      val step = Refute_ModelFinder_Names.mk_step original relation_ty
      val arity = length arguments
      val disjuncts = disjuncts_of right
      val (base_disjuncts, step_disjuncts) = List.partition
        (fn disjunct => recursive_call_count pred arity disjunct = 0)
        disjuncts
      val base_body = mk_disjunction base_disjuncts
      val source = Term.variant
        (variables @ Term.all_vars right)
        (Term.mk_var ("y", tuple_ty))
      fun repair disjunct =
        let
          val occurrence = recursive_conjunct pred arity disjunct
          val (_, recursive_arguments) = HolKernel.strip_comb occurrence
          val replacement = boolSyntax.mk_eq
            (source, tuple_term recursive_arguments)
        in
          Term.subst [{redex = occurrence, residue = replacement}] disjunct
        end
      val step_body = mk_disjunction (map repair step_disjuncts)
      val destination = tuple_term arguments
      val base_equation = boolSyntax.list_mk_forall
        (variables, boolSyntax.mk_eq
          (Term.mk_comb (base, destination), base_body))
      val step_equation = boolSyntax.list_mk_forall
        (source :: variables, boolSyntax.mk_eq
          (Term.list_mk_comb (step, [source, destination]), step_body))
      val _ = if is_raw_equational_fun context base then ()
        else add_simps (#simp_table context) base [base_equation]
      val _ = if is_raw_equational_fun context step then ()
        else add_simps (#simp_table context) step [step_equation]
      val rtc = Term.mk_thy_const
        {Thy = "relation", Name = "RTC",
         Ty = Type.-->(relation_ty, relation_ty)}
      val reached = Term.list_mk_comb
        (rtc, [step, source, destination])
      (* HOL4 relations are curried predicates and have no separate
         relation-image operator.  This existential is the predicatified
         form of RTC step `` {y | base y}. *)
      val body = boolSyntax.mk_exists
        (source, boolSyntax.mk_conj (Term.mk_comb (base, source), reached))
    in
      Term.list_mk_abs (arguments, body)
    end

  fun should_star_linear_pred
        (context as {star_linear_preds, ...} : mf_context) gfp pred =
    not gfp andalso star_linear_preds andalso
    not (is_mutually_inductive_pred context pred) andalso
    is_linear_inductive_pred context pred andalso
    is_good_starred_linear_pred_type (Term.type_of pred)

  fun unrolled_inductive_pred_const context gfp pred =
    if should_star_linear_pred context gfp pred then
      starred_linear_pred_const context pred
    else
      let
        val {members, cases, ...} =
          case instantiated_fixpoint_group context pred of
              SOME group => group
            | NONE => raise err "unrolled_inductive_pred_const"
                "fixpoint predicate has no theorem group"
        (* The unrolling approximates the predicate only if its cases
           bodies are monotone. *)
        val _ = record_check context "monotone" members
          (fn () => cases_monotone (#tac_timeout context) cases)
        val iterator_ty = iterator_type_for_const context gfp pred
        fun mk_unrolled member =
          let
            val key = original_const_key member
            val original = #Thy key ^ Refute_ModelFinder_Names.name_sep ^
              #Name key
          in
            Refute_ModelFinder_Names.mk_unrolled original
              iterator_ty (Term.type_of member)
          end
        val unrolleds = map mk_unrolled members
        fun queried (member, unrolled) =
          if same_fixpoint_const pred member then SOME unrolled else NONE
        val unrolled =
          case List.mapPartial queried (ListPair.zip (members, unrolleds)) of
              [result] => result
            | _ => raise err "unrolled_inductive_pred_const"
                "queried predicate is not a unique group member"
        val zero = iterator_zero_for_type context iterator_ty

        fun equation_for (member, (member_unrolled, case_prop)) =
          let
            val (_, variables, premises, arguments, right) =
              fixpoint_case_equation_from_prop member case_prop
            val iterator = Term.variant
              (variables @ Term.free_vars_lr case_prop)
              (Term.mk_var (Refute_ModelFinder_Names.iter_var_prefix,
                iterator_ty))
            val next = Term.mk_comb
              (iterator_suc_for_type context iterator_ty, iterator)
            val substitution = ListPair.map
              (fn (original, replacement) =>
                {redex = original,
                 residue = Term.mk_comb (replacement, next)})
              (members, unrolleds)
            val right = Term.subst substitution right
            val left = Term.list_mk_comb
              (member_unrolled, iterator :: arguments)
          in
            boolSyntax.list_mk_forall
              (iterator :: variables,
               boolSyntax.list_mk_imp
                 (premises, boolSyntax.mk_eq (left, right)))
          end
        val equations = ListPair.map equation_for
          (members, ListPair.zip (unrolleds, cases))
        fun install (member_unrolled, equation) =
          if is_raw_equational_fun context member_unrolled then ()
          else add_simps (#simp_table context) member_unrolled [equation]
        val _ = ListPair.app install (unrolleds, equations)
      in
        Term.mk_comb (unrolled, zero)
      end

  fun fixpoint_bound_const context upper pred =
    let
      val key = original_const_key pred
      val original = #Thy key ^ Refute_ModelFinder_Names.name_sep ^ #Name key
    in
      if upper then
        Refute_ModelFinder_Names.mk_ubfp original (Term.type_of pred)
      else
        Refute_ModelFinder_Names.mk_lbfp original (Term.type_of pred)
    end

  fun boxed_type_args ty = #Args (Type.dest_thy_type ty)

  fun mk_funbox_type (domain, range) = Type.mk_thy_type
    {Thy = Refute_ModelFinder_Names.refute_theory,
     Tyop = Refute_ModelFinder_Names.funbox_tyop, Args = [domain, range]}

  fun mk_pairbox_type (left, right) = Type.mk_thy_type
    {Thy = Refute_ModelFinder_Names.refute_theory,
     Tyop = Refute_ModelFinder_Names.pairbox_tyop, Args = [left, right]}

  (* [ty] with every function and pair box replaced by the type it boxes. *)
  fun unbox_type ty =
    if Type.is_vartype ty then ty
    else
      let val {Thy, Tyop, Args} = Type.dest_thy_type ty
      in
        if is_funbox_type ty then
          Type.--> (unbox_type (List.nth (Args, 0)),
                    unbox_type (List.nth (Args, 1)))
        else if is_pairbox_type ty then
          pairSyntax.mk_prod
            (unbox_type (List.nth (Args, 0)), unbox_type (List.nth (Args, 1)))
        else
          Type.mk_thy_type {Thy = Thy, Tyop = Tyop, Args = map unbox_type Args}
      end

  fun unarize_unbox_etc_type ty =
    if ty = unsigned_bitword_type then num_type
    else if ty = signed_bitword_type then int_type
    else if Type.is_vartype ty then ty
    else
      let val {Thy, Tyop, Args} = Type.dest_thy_type ty
      in
        if Thy = Refute_ModelFinder_Names.refute_theory andalso
           Tyop = Refute_ModelFinder_Names.funbox_tyop then
          Type.-->(unarize_unbox_etc_type (List.nth (Args, 0)),
            unarize_unbox_etc_type (List.nth (Args, 1)))
        else if Thy = Refute_ModelFinder_Names.refute_theory andalso
                Tyop = Refute_ModelFinder_Names.pairbox_tyop then
          pairSyntax.mk_prod
            (unarize_unbox_etc_type (List.nth (Args, 0)),
             unarize_unbox_etc_type (List.nth (Args, 1)))
        else
          Type.mk_thy_type {Thy = Thy, Tyop = Tyop,
            Args = map unarize_unbox_etc_type Args}
      end

  fun uniterize_unarize_unbox_etc_type ty =
    if is_iterator_type ty then num_type
    else if Type.is_vartype ty then ty
    else
      let val {Thy, Tyop, Args} = Type.dest_thy_type ty
      in
        if Thy = Refute_ModelFinder_Names.refute_theory andalso
           Tyop = Refute_ModelFinder_Names.funbox_tyop then
          Type.-->(uniterize_unarize_unbox_etc_type (List.nth (Args, 0)),
            uniterize_unarize_unbox_etc_type (List.nth (Args, 1)))
        else if Thy = Refute_ModelFinder_Names.refute_theory andalso
                Tyop = Refute_ModelFinder_Names.pairbox_tyop then
          pairSyntax.mk_prod
            (uniterize_unarize_unbox_etc_type (List.nth (Args, 0)),
             uniterize_unarize_unbox_etc_type (List.nth (Args, 1)))
        else
          unarize_unbox_etc_type
            (Type.mk_thy_type {Thy = Thy, Tyop = Tyop,
              Args = map uniterize_unarize_unbox_etc_type Args})
      end

  fun type_matches_unboxed (pattern, actual) =
    Lib.can (Type.match_type (unarize_unbox_etc_type pattern))
      (unarize_unbox_etc_type actual)

  datatype box_position =
      InConstr | InSel | InConstrArg | InExpr | InPair | InFunLHS |
      InFunRHS1 | InFunRHS2

  fun in_fun_lhs_for InConstr = InConstrArg
    | in_fun_lhs_for _ = InFunLHS

  fun in_fun_rhs_for InConstr = InConstr
    | in_fun_rhs_for InSel = InConstrArg
    | in_fun_rhs_for InConstrArg = InConstrArg
    | in_fun_rhs_for InFunRHS1 = InFunRHS2
    | in_fun_rhs_for _ = InFunRHS1

  fun is_boolean_type ty = ty = Type.bool

  fun is_integer_type ty =
    case Lib.total Type.dest_thy_type ty of
        SOME {Thy = "num", Tyop = "num", ...} => true
      | SOME {Thy = "integer", Tyop = "int", ...} => true
      | _ => false

  (* The types with no constructors whose axioms make them infinite. *)
  fun is_infinite_base_type ty = is_integer_type ty orelse ty = Type.ind

  (* Preprocessing boxes nothing when every [boxes] entry is [SOME false],
     so a constructor's argument is then not boxed either. *)
  fun boxes_anything ({boxes, ...} : mf_context) =
    List.exists (fn (_, value) => value <> SOME false) boxes

  fun is_boxing_worth_it context position ty =
    if is_fun_type ty then
      (* A function type is boxed whatever its
         result, so sets and relations are boxes too: a set argument is one
         atom instead of a column per element, which keeps relations under
         Kodkod's tuple limit.  Decided here once, from the shape of the
         type. *)
      position = InPair orelse position = InFunLHS orelse
      position = InConstrArg andalso boxes_anything context
    else if is_pair_type ty then
      let val (left, right) = pairSyntax.dest_prod ty
      in
        position = InPair orelse position = InFunRHS1 orelse
        position = InFunRHS2 orelse
        ((position = InExpr orelse position = InFunLHS) andalso
         List.exists (is_boxing_worth_it context InPair)
           [box_type context InPair left, box_type context InPair right])
      end
    else
      false
  and should_box_type (context as {boxes, ...} : mf_context) position ty =
    (case Refute_ModelFinder_Util.triple_lookup
            (fn (actual, pattern) => type_matches_unboxed (pattern, actual))
            boxes ty of
         SOME (SOME box_me) => box_me
       | _ => is_boxing_worth_it context position ty)
  and box_type context position ty =
    if is_fun_type ty then
      let
        val (domain, range) = Type.dom_rng ty
        fun is_primitive data_ty =
          is_funbox_type data_ty orelse is_pairbox_type data_ty orelse
          is_bitword_type data_ty
      in
        if position = InConstr andalso
           is_primitive (#2 (boolSyntax.strip_fun ty)) orelse
           position = InSel andalso is_primitive domain then
          ty
        else if position <> InConstr andalso position <> InSel andalso
           should_box_type context position ty then
          mk_funbox_type
            (box_type context InFunLHS domain,
             box_type context InFunRHS1 range)
        else
          Type.-->(box_type context (in_fun_lhs_for position) domain,
            box_type context (in_fun_rhs_for position) range)
      end
    else if is_pair_type ty then
      let val (left, right) = pairSyntax.dest_prod ty
      in
        if position <> InConstr andalso position <> InSel andalso
           position <> InConstrArg andalso
           should_box_type context position ty then
          mk_pairbox_type
            (box_type context InConstrArg left,
             box_type context InConstrArg right)
        else
          let val nested =
            if position = InConstr orelse position = InSel orelse
               position = InConstrArg then InConstrArg
            else InPair
          in
            pairSyntax.mk_prod
              (box_type context nested left, box_type context nested right)
          end
      end
    else
      ty

  val is_raw_free_datatype = raw_free_datatype

  fun is_codatatype ty =
    case class_of_type ty of
        SOME (Codatatype _) => true
      | _ => false

  fun quotient_for_type ty =
    let
      val info =
        case class_of_type ty of
            SOME (Quotient info) => SOME info
          | _ => NONE
    in
      case info of
          NONE => NONE
        | SOME {qty, rty, abs, rep, equiv_thm, partial} =>
            let val theta = Type.match_type qty ty
            in
              SOME
                {qty = ty, rty = Type.type_subst theta rty,
                 abs = Term.inst theta abs, rep = Term.inst theta rep,
                 equiv_thm = equiv_thm, partial = partial}
            end
    end handle HOL_ERR _ => NONE

  fun is_quot_type ty = Option.isSome (quotient_for_type ty)

  fun synthetic_frac_typedef ty =
    let
      val abs = retype_frac_constant
        (Term.prim_mk_const {Thy = "frac", Name = "abs_frac"})
        (Type.-->(frac_pair_type, ty))
      val rep = retype_frac_constant
        (Term.prim_mk_const {Thy = "frac", Name = "rep_frac"})
        (Type.-->(ty, frac_pair_type))
      val pred = Term.prim_mk_const {Thy = "refute", Name = "Frac"}
    in
      (* As in Nitpick's synthetic frac typedef, constructor/selector
         axioms provide the bijection. *)
      {ty = ty, rty = frac_pair_type, abs = abs, rep = rep,
       pred = pred, univ = false}
    end

  (* Retypes one of the fmap route's own constants (abs_fmap'/FLOOKUP)
     to a specific key/range instance.  Unlike frac's
     abs_frac/rep_frac (retype_frac_constant), both are genuinely
     polymorphic HOL constants whose generic type matches any such
     instance by construction, so [Term.inst] alone always succeeds and
     retype_constant's reserved-variable fallback -- needed there because
     a registered carrier may have no such constant -- would be dead code
     here. *)
  fun retype_fmap_constant thy name ty =
    Term.mk_thy_const {Thy = thy, Name = name, Ty = ty}

  (* fmap gets its own synthetic typedef, unconditionally, like its QC
     generator family (Refute.sml).  [rty] is 'a -> 'b option rather than
     fmap's recursive [is_fmap] representation (see refuteScript.sml's
     abs_fmap' comment); because [typedef_for_type] answers here
     first, harvesting never registers the slower is_fmap/fmap_ABS/fmap_REP
     typedef.

     Built once at the generic instance [:'a |-> 'b]; every fmap type is a
     type instantiation of it, so a call only has to instantiate. *)
  val generic_fmap_typedef : typedef_info =
    let
      val ty = Type.mk_thy_type
        {Thy = "finite_map", Tyop = "fmap",
         Args = [Type.alpha, Type.beta]}
      val option_ty = Type.mk_thy_type
        {Thy = "option", Tyop = "option", Args = [Type.beta]}
      val rty = Type.-->(Type.alpha, option_ty)
      val abs = retype_fmap_constant "refute" "abs_fmap'"
        (Type.-->(rty, ty))
      val rep = retype_fmap_constant "finite_map" "FLOOKUP"
        (Type.-->(ty, rty))
      (* Where each key atom is one key, every function on the represented
         keys is the restriction of a finite map, the one that is NONE at
         every other key.  So the atoms need no membership condition, and
         none reads FINITE over a key type the scope represents in part;
         a scope where a key atom stands for many keys has no sound
         problem (Refute_ModelFinder_Kodkod). *)
      val pred = Term.mk_abs (Term.mk_var ("f", rty), boolSyntax.T)
    in
      {ty = ty, rty = rty, abs = abs, rep = rep, pred = pred,
       univ = false}
    end

  (* [ty] need not be ground: [is_typedef]/[is_data_type] (below) call this
     purely to classify a type operator, and do so on a schematic instance
     (verified: [:'a |-> 'b] reaches this point with both type variables
     still free), which the generic match accepts unchanged. *)
  fun instantiate_typedef
        ({ty = registered, rty, abs, rep, pred, univ}
         : typedef_info) ty : typedef_info =
    let val theta = Type.match_type registered ty in
      {ty = ty, rty = Type.type_subst theta rty,
       abs = Term.inst theta abs, rep = Term.inst theta rep,
       pred = Term.inst theta pred,
       univ = univ}
    end

  fun synthetic_fmap_typedef ty =
    instantiate_typedef generic_fmap_typedef ty

  (* Frac and fmap answer with a synthetic typedef that has no
     TYPE_DEFINITION theorem behind it. *)
  fun typedef_for_type ty =
    (case class_of_type ty of
         SOME (Typedef registered) => SOME (instantiate_typedef registered ty)
       | SOME (Frac _) => SOME (synthetic_frac_typedef ty)
       | SOME Fmap => SOME (synthetic_fmap_typedef ty)
       | _ => NONE)
    handle HOL_ERR _ => NONE

  fun is_typedef ty = Option.isSome (typedef_for_type ty)

  (* A restricted typedef is not cardinality-monotonic: increasing its
     representation scope need not increase the abstract carrier. *)
  fun is_univ_typedef ty =
    case typedef_for_type ty of
        SOME {univ, ...} => univ
      | NONE => false

  (* Binarizing a typedef over [num] or [int] costs a carrier atom for the
     bound.  Unbinarized, a bound at or above [card num] is vacuous and the
     peephole drops the membership axiom; binarized, the bound is a numeral
     that [atom_from_int_expr] must find an atom for, so the axiom's [some]
     fails unless [card num] exceeds it.  The scope search grows the carriers
     together, so the scopes where the abstract type is large enough are
     exactly the ones where the numeral is missing, and every one of them is
     unsatisfiable.  Forced binarization reaches a model by naming a larger
     [card num] by hand. *)
  fun is_num_typedef_type ty =
    not (is_interpreted_type ty) andalso
    (case typedef_for_type ty of
         SOME {rty, ...} => rty = num_type orelse rty = int_type
       | NONE => false)

  (* Scanning types rather than morphisms is the robust half: a goal can
     mention the abstract type with neither Abs nor Rep present, and a
     morphism's own type mentions it anyway.

     One [term_mentions] walk decides all three binarization vetoes:
     asking them separately traverses the term three times over, and the
     leaf predicates are ordered cheapest first so the costly typedef
     lookup runs only where the other two have already declined.

     One cache per decision: [type_has] runs the leaf test on every
     subterm's type and on every type nested inside it, so the same handful
     of types is re-tested across the whole axiom set. *)
  fun binarization_veto_test () =
    let
      val cache = ref (Redblackmap.mkDict Type.compare)
      fun leaf ty =
        case Redblackmap.peek (!cache, ty) of
            SOME answer => answer
          | NONE =>
              let
                val answer =
                  is_exact_carrier_type ty orelse is_num_typedef_type ty
              in
                cache := Redblackmap.insert (!cache, ty, answer);
                answer
              end
    in
      term_mentions leaf
    end

  fun quotient_relation_for_type ty =
    case quotient_for_type ty of
        SOME {qty, rty, abs, rep, equiv_thm, ...} =>
          let
            val (relation, _) = quotient_theorem_info equiv_thm abs rep
            val relation_ty = Type.-->(rty, Type.-->(rty, Type.bool))
          in
            if Term.type_of relation = relation_ty then relation
            else
              let val theta = Type.match_type (Term.type_of relation)
                    relation_ty
              in Term.inst theta relation end
          end
      | NONE => raise err "quotient_relation_for_type"
          "unregistered quotient type"

  fun is_data_type ty =
    not (is_interpreted_type ty) andalso
    (Option.isSome (class_of_type ty) orelse is_raw_free_datatype ty)

  fun harvest_quotient_staged ty =
    let
      val operator = type_operator_of ty
      val theories = indexed_harvest_theories ty
      val fingerprint = harvest_fingerprint operator theories
      fun scan current [] = false
        | scan current (theory :: rest) =
            List.exists (quotient_candidate operator current o #2)
              (scan_harvest_theorems theory)
            orelse scan current rest
      fun fast current =
        case Lib.total (DB.fetch (#Thy operator))
               (#Tyop operator ^ "_QUOTIENT") of
            SOME theorem => quotient_candidate operator current theorem
          | NONE => false
    in
      case class_of_operator operator of
          SOME (Quotient _) => true
        | SOME _ => false
        (* The guard scans only for unclassified operators. *)
        | current as NONE =>
            if is_interpreted_type ty orelse is_raw_free_datatype ty orelse
               cached_harvest_miss operator fingerprint
                 (!(quotient_harvest_misses ())) then false
            else if fast current orelse scan current theories then true
            else
              (remember_harvest_miss (quotient_harvest_misses ()) operator
                 fingerprint;
               false)
    end handle HOL_ERR _ => false

  fun harvest_quotient ty =
    with_harvest (fn () => harvest_quotient_staged ty)

  fun harvest_typedef_staged ty =
    let
      val operator = type_operator_of ty
      val theories = indexed_harvest_theories ty
      val fingerprint = harvest_fingerprint operator theories
      fun scan current [] = false
        | scan current (theory :: rest) =
            let val theorems = scan_harvest_theorems theory in
              List.exists (typedef_candidate operator current o #2) theorems
              orelse
              List.exists (fn (first, second) =>
                typedef_candidate operator current (Thm.CONJ first second))
                (absrep_pairs theorems)
              orelse scan current rest
            end
    in
      (* Only a genuine typedef counts: Frac and fmap have no
         TYPE_DEFINITION theorem. *)
      case class_of_operator operator of
          SOME (Typedef _) => true
        | SOME _ => false
        (* The guard scans only for unclassified operators. *)
        | current as NONE =>
            if is_interpreted_type ty orelse is_raw_free_datatype ty orelse
               not (Option.isSome (raw_typedef_data_generic ty)) orelse
               cached_harvest_miss operator fingerprint
                 (!(typedef_harvest_misses ())) then false
            else if scan current theories then true
            else
              (remember_harvest_miss (typedef_harvest_misses ()) operator
                 fingerprint;
               false)
    end handle HOL_ERR _ => false

  fun harvest_typedef ty =
    with_harvest (fn () => harvest_typedef_staged ty)

  (* Opt-in whole-ancestry sweep.  [oldest_first_theories] is already the
     module's canonical deterministic theory order; within a theory,
     [Theory.types] enumerates by type-operator name (it folds a
     [KernelSig.listThy] table ordered by [String.compare]), so neither
     the sweep nor its result depends on any hash order.  Reuses the same
     [harvest_typedef_staged]/[harvest_quotient_staged] the lazy path
     calls, so every incompatibility guard, clash guard and miss cache
     behaves identically; this is not a second harvest implementation. *)
  fun harvest_registrations_staged () =
    let
      val theories = oldest_first_theories ()
      fun operators_of theory =
        map (fn (tyop, arity) => (theory, tyop, arity))
          (Theory.types theory)
      val operators = List.concat (map operators_of theories)
      fun attempt ((thy, tyop, arity), (typedefs, quotients)) =
        (let
           val ty = type_operator_instance (thy, tyop, arity)
           val had_typedef = is_typedef ty
           val had_quotient = is_quot_type ty
           val got_quotient = harvest_quotient_staged ty
           val got_typedef = harvest_typedef_staged ty
         in
           ((if got_typedef andalso not had_typedef then ty :: typedefs
             else typedefs),
            (if got_quotient andalso not had_quotient then ty :: quotients
             else quotients))
         end
         handle HOL_ERR _ => (typedefs, quotients))
      val (typedefs, quotients) =
        List.foldl attempt ([], []) operators
    in
      {typedefs = rev typedefs, quotients = rev quotients,
       theories_scanned = theories}
    end

  fun harvest_registrations () =
    with_harvest harvest_registrations_staged

  fun export_environment () =
    if Context.is_pinned () then raise err "export_registrations"
      "export requires an unpinned theory-authoring context"
    else if Option.isSome (Refute_Session.current ()) then
      raise err "export_registrations" "cannot export inside a Refute call"
    else case Context.current_thy (Context.snapshot ()) of
        NONE => raise err "export_registrations" "no current theory"
      | SOME thy => thy

  (* Scratch preparation never commits harvests, misses or replay caches.
     Commit changes only the selected operators in the live registry. *)
  fun export_batch collect =
    let
      val thy = export_environment ()
      val ctxt = Refute_Session.context ()
      val scratch = thaw (Refute_Session.read registrations)
      val descriptors = run_transaction scratch (fn () =>
        let
          val ds = collect ()
          val _ = List.app (register_descriptor_staged Explicit) ds
        in ds end)
      val commit_data = Refute_RegistrationData.prepare ctxt thy descriptors
      val keys = map (operator_key o Refute_RegistrationData.operator)
        descriptors
      fun reconcile value =
        let
          val cells = thaw value
          fun remove key =
            (#entries cells := KNametab.delete_safe key (!(#entries cells));
             #replay cells := KNametab.delete_safe key (!(#replay cells)))
          val _ = List.app remove keys
          val prepared = freeze cells
          val _ = commit_data ()
        in prepared end
    in
      Thread_Attributes.uninterruptible (fn _ => fn () =>
        Refute_Session.publish registrations reconcile) ()
    end

  fun export_codatatype d =
    export_batch (fn () => [Refute_RegistrationData.Codata d])
  fun export_typedef d =
    export_batch (fn () => [Refute_RegistrationData.Typedef d])
  fun export_quotient d =
    export_batch (fn () => [Refute_RegistrationData.Quotient d])

  fun export_registrations [] = ()
    | export_registrations tys = export_batch (fn () =>
        let
          fun unique (ty, selected) =
            let
              val _ = validate_registered_type "export_registrations" ty
              val operator = type_operator_of ty
            in
              if List.exists (fn old =>
                   same_type_operator (type_operator_of old) operator) selected
              then selected else selected @ [ty]
            end
          val selected = List.foldl unique [] tys
          fun description ty =
            let val operator = type_operator_of ty in
              case resolve_operator operator of
                  SOME {class = Frac _, ...} => raise err "export_registrations"
                    "Frac registrations cannot be exported"
                | SOME {class = Fmap, ...} => raise err "export_registrations"
                    "fmap registrations cannot be exported"
                | SOME {input = SOME d, ...} => d
                | _ =>
                    let
                      val _ = harvest_quotient_staged ty orelse
                        harvest_typedef_staged ty
                    in
                      case resolve_operator operator of
                          SOME {input = SOME d, ...} => d
                        | _ => raise err "export_registrations"
                            (operator_name operator ^
                             ": no exportable description; use an explicit " ^
                             "export_codatatype, export_typedef or " ^
                             "export_quotient description")
                    end
            end
        in map description selected end)

  fun quot_constructor rty qty =
    Term.mk_thy_const
      {Thy = "refute", Name = "Quot", Ty = Type.-->(rty, qty)}

  fun registered_constructors ty =
    let val operator = type_operator_of ty
    in
      case codatatype_for operator of
          SOME {constructors, ...} =>
            map (fn constructor =>
              Term.inst
                (Type.match_type
                  (#2 (boolSyntax.strip_fun (Term.type_of constructor))) ty)
                constructor) constructors
        | NONE =>
            (case quotient_for_type ty of
                 SOME {rty, ...} => [quot_constructor rty ty]
               | NONE =>
                   (case typedef_for_type ty of
                        SOME {abs, ...} => [abs]
                      | NONE => []))
    end handle HOL_ERR _ => []

  fun is_classified_type ty =
    is_interpreted_type ty orelse Option.isSome (class_of_type ty) orelse
    is_raw_free_datatype ty

  fun unregistered_typedef_type constant =
    let
      val (domain, range) = Type.dom_rng (Term.type_of constant)
      fun candidate abstract representation =
        if is_classified_type abstract then NONE
        else
          case raw_typedef_data abstract of
              SOME {rty, ...} =>
                if rty = representation then SOME abstract else NONE
            | NONE => NONE
    in
      case candidate range domain of
          SOME ty => SOME ty
        | NONE => candidate domain range
    end handle HOL_ERR _ => NONE

  (* A typedef need not occur through Abs or Rep: it can occur solely in a
     variable, binder, or equality.  Search every type in the term tree (and
     all type arguments) before scopes are constructed. *)
  fun first_unregistered_typedef terms =
    let
      fun type_parts ty =
        #2 (Type.dest_type ty) handle HOL_ERR _ => []
      fun types_beneath ty = ty :: List.concat (map types_beneath
        (type_parts ty))
      fun candidate ty =
        if is_classified_type ty then NONE
        else Option.map (fn _ => ty) (raw_typedef_data ty)
      (* First-occurrence order, so the type reported is unchanged. *)
      fun distinct tys = rev (#2 (List.foldl (fn (ty, (seen, kept)) =>
          if HOLset.member (seen, ty) then (seen, kept)
          else (HOLset.add (seen, ty), ty :: kept))
        (HOLset.empty Type.compare, []) tys))
      val subterms = List.concat
        (map (HolKernel.find_terms (K true)) terms)
      val types = distinct (List.concat (map types_beneath
        (distinct (map Term.type_of subterms))))
      val constants = List.concat
        (map (HolKernel.find_terms Term.is_const) terms)
    in
      (* Retain the morphism-specialized check as a fallback for unusual
         polymorphic constant instantiations. *)
      case get_first candidate types of
          SOME ty => SOME ty
        | NONE => get_first unregistered_typedef_type constants
    end

  (* Advising [register_typedef] is only honest where registration can
     actually succeed: it validates the type it is given, so a specialized
     instance must be named generically, and an operator that validation
     refuses outright cannot be registered at all. *)
  fun unregistered_typedef_reason terms =
    Option.map (fn ty =>
      let
        fun obstacle candidate =
          (validate_registered_type "register_typedef" candidate; NONE)
          handle HOL_ERR error => SOME (Feedback.message_of error)
        val advice =
          case obstacle ty of
              NONE => "register with Refute.register_typedef"
            | SOME _ =>
                let val generic = generic_instance ty
                in
                  case obstacle generic of
                      NONE => "register " ^ Parse.type_to_string generic ^
                        " with Refute.register_typedef"
                    | SOME message => "cannot be registered: " ^ message
                end
      in
        "unregistered typedef " ^ #Tyop (Type.dest_thy_type ty) ^ ": " ^ advice
      end)
      (first_unregistered_typedef terms)

  (* Every unregistered typedef among the types of [terms], and beneath
     them, is harvested, or the reason the first one cannot be; [true]
     when one was harvested.  A quotient package type also has a kernel
     typedef theorem: the quotient harvest is tried first. *)
  fun harvest_typedefs terms =
    case first_unregistered_typedef terms of
        NONE => (NONE, false)
      | SOME ty =>
          if harvest_quotient ty orelse harvest_typedef ty then
            (#1 (harvest_typedefs terms), true)
          else (unregistered_typedef_reason terms, false)

  (* Operator-level classification makes every [cart] a free datatype, but
     [mk_cart] takes a function into [:'a finite_image], whose defining
     predicate mentions [FINITE UNIV] and [ARB] (fcpScript.sml) and has no
     faithful interpretation here.  Word types are the interpreted case
     above; everything else under [cart] refuses by name. *)
  fun uncached_data_type_constrs ty =
    if is_interpreted_type ty then []
    else if Option.isSome (cart_type_parts ty) then
      raise Refute_ModelFinder_Util.NOT_SUPPORTED
        (if Lib.can wordsSyntax.dest_word_type ty then
           (* The width is a type variable: no carrier can be built for it.
              A polymorphic word goal is refuted through the monomorphic
              instances instead. *)
           "word type " ^ Parse.type_to_string ty ^ " has no concrete width"
         else
           "cart type " ^ Parse.type_to_string ty ^
           " is not encoded; only word types are")
    else
      let
        val constructors =
          case registered_constructors ty of
              constructors as _ :: _ => (use_registration ty; constructors)
            | [] =>
                (case Refute_TypeBase.fetch ty of
                     SOME info =>
                       let val constructors = TypeBasePure.constructors_of info
                       in
                         (* the datatype's description is a fact used,
                            and its constructors unless it is the
                            finder's own *)
                         if null constructors then ()
                         else
                           (case Option.map theorem_term
                                   (Lib.total TypeBasePure.nchotomy_of info) of
                                SOME nchotomy =>
                                  (use_fact nchotomy;
                                   if own nchotomy then ()
                                   else List.app use_fact constructors)
                              | NONE => List.app use_fact constructors);
                         map (TypeBasePure.cinst ty) constructors
                       end
                   | NONE => [])
      in
        (* a field's type passes the checks a type of the goal passes *)
        Option.app (fn reason =>
            raise Refute_ModelFinder_Util.NOT_SUPPORTED reason)
          (#1 (harvest_typedefs constructors));
        constructors
      end

  fun data_type_constrs
        ({constr_cache, ...} : mf_context) ty =
    case Redblackmap.peek (!constr_cache, ty) of
        SOME constructors => constructors
      | NONE =>
          let val constructors = uncached_data_type_constrs ty
          in
            constr_cache := Redblackmap.insert (!constr_cache, ty,
              constructors);
            constructors
          end

  fun binarized_and_boxed_data_type_constrs context binarize ty =
    let
      fun transform constructor =
        let
          val boxed = box_type context InConstr (Term.type_of constructor)
          val transformed =
            if binarize then binarize_nat_and_int_in_type boxed else boxed
        in
          retype_constant "middle" constructor transformed
        end
    in
      map transform (data_type_constrs context ty)
    end

  fun registered_constructor term =
    let
      val result_ty = #2 (boolSyntax.strip_fun (Term.type_of term))
    in
      List.exists (fn constructor =>
        Term.same_const constructor term andalso
        unarize_unbox_etc_type (Term.type_of constructor) =
          unarize_unbox_etc_type (Term.type_of term))
        (registered_constructors result_ty)
    end handle HOL_ERR _ => false

  fun raw_constructor_name constructor =
    case Lib.total Term.dest_thy_const constructor of
        SOME {Thy, Name, ...} => Thy ^ "$" ^ Name
      | NONE =>
          let val (name, _) = Term.dest_var constructor
          in Refute_ModelFinder_Names.original_name name end

  fun reserved_constructor term =
    case Lib.total Term.dest_var term of
        SOME (name, _) =>
          if not (Refute_ModelFinder_Names.is_reserved_name name) orelse
             Refute_ModelFinder_Names.is_sel name then false
          else
            let
              val original = Refute_ModelFinder_Names.original_name name
              val result_ty = #2 (boolSyntax.strip_fun (Term.type_of term))
              val raw =
                if is_codatatype result_ty then []
                else
                  (case Refute_TypeBase.fetch result_ty of
                       SOME info => map (TypeBasePure.cinst result_ty)
                         (TypeBasePure.constructors_of info)
                     | NONE => [])
              val registered = registered_constructors result_ty
            in
              List.exists (fn constructor =>
                raw_constructor_name constructor = original)
                (raw @ registered)
            end
        | NONE => false
    handle HOL_ERR _ => false

  fun is_nonfree_constr term =
    if Term.is_const term then
      let
        val result_ty = #2 (boolSyntax.strip_fun (Term.type_of term))
      in
        registered_constructor term orelse
        (not (is_codatatype result_ty) andalso
         Refute_TypeBase.is_constructor term)
      end handle HOL_ERR _ => false
    else
      reserved_constructor term

  (* Isabelle reads a pattern leaf as a de Bruijn Bound or a schematic Var,
     and shares that one test between preprocessing and monotonicity.  HOL4
     names its binders, so each layer supplies its own leaf test here, and
     the two deliberately differ: preprocessing admits only the schematic
     families (value, bound-standin and congruence vars), monotonicity
     admits every reserved name, a strict superset.  Monotonicity therefore
     calls strictly more axioms definitional -- a bare Skolem constant such
     as "refute$sk0@1$x" is a pattern leaf there and not in preprocessing.
     This split has no upstream counterpart; it is unresolved and left as it
     stands, not decided. *)
  fun is_constructor_pattern_gen is_leaf bound term =
    if is_leaf bound term then
      true
    else
      let
        val (head, arguments) = HolKernel.strip_comb term
      in
        is_nonfree_constr head andalso
        List.all (is_constructor_pattern_gen is_leaf bound) arguments
      end
      handle HOL_ERR _ => false

  fun is_constructor_pattern_formula_gen is_leaf term =
    let
      fun lhs variables candidate =
        if boolSyntax.is_forall candidate then
          let val (variable, body) = boolSyntax.dest_forall candidate
          in lhs (variable :: variables) body end
        else if boolSyntax.is_imp_only candidate then
          lhs variables (#2 (boolSyntax.dest_imp candidate))
        else
          SOME (variables, #1 (boolSyntax.dest_eq candidate))
          handle HOL_ERR _ => NONE
    in
      case lhs [] term of
          SOME (variables, left) =>
            List.all (is_constructor_pattern_gen is_leaf variables)
              (#2 (HolKernel.strip_comb left))
        | NONE => false
    end

  (* A TypeBase pseudo-datatype may expose constructors other than the
     registered coconstructors.  They must not survive as unconstrained
     constants merely because the codatatype classification overrides the
     raw free-datatype classification. *)
  fun is_stale_constr term =
    if Term.is_const term then
      let
        val result_ty = #2 (boolSyntax.strip_fun (Term.type_of term))
      in
        is_codatatype result_ty andalso
        Refute_TypeBase.is_constructor term andalso
        not (registered_constructor term)
      end handle HOL_ERR _ => false
    else
      false

  fun has_free_constructors ty =
    not (is_quot_type ty) andalso
    (case typedef_for_type ty of
         SOME {univ, ...} => univ
       | NONE => true)

  fun is_free_constr term =
    is_nonfree_constr term andalso
    has_free_constructors (#2 (boolSyntax.strip_fun (Term.type_of term)))
    handle HOL_ERR _ => false

  fun is_constr term =
    is_nonfree_constr term andalso
    not (is_interpreted_type (#2 (boolSyntax.strip_fun
      (Term.type_of term))))

  (* A constructor of an inductive datatype: none
     of a codatatype, quotient, typedef or function box, whose selectors
     need not descend. *)
  fun is_datatype_type ty =
    not (Option.isSome (class_of_type ty)) andalso
    Option.isSome (Refute_TypeBase.fetch ty)
    handle HOL_ERR _ => false

  fun is_datatype_constructor term =
    is_constr term andalso
    is_datatype_type (#2 (boolSyntax.strip_fun (Term.type_of term)))
    handle HOL_ERR _ => false

  fun same_registered_constant expected actual =
    Term.type_of expected = Term.type_of actual andalso
    (Term.aconv expected actual orelse Term.same_const expected actual)
    handle HOL_ERR _ => false

  (* [side] picks the abstract type out of the morphism's (domain, range);
     [morphism] projects the registered constant it must match. *)
  fun registered_morphism lookup morphism side constant =
    let val abstract = side (Type.dom_rng (Term.type_of constant))
    in
      case lookup abstract of
          SOME info =>
            if same_registered_constant (morphism info) constant
            then SOME info else NONE
        | NONE => NONE
    end handle HOL_ERR _ => NONE

  fun quotient_for_abs constant =
    registered_morphism quotient_for_type #abs #2 constant

  fun quotient_for_rep constant =
    registered_morphism quotient_for_type #rep #1 constant

  fun typedef_for_rep constant =
    registered_morphism typedef_for_type #rep #1 constant

  fun quotient_class_for morphism side shape constant =
    let
      val qty = side (Type.dom_rng (Term.type_of constant))
      val key = const_key constant
    in
      case quotient_for_type qty of
          SOME (found as {rty, ...}) =>
            let val morphism_key = const_key (morphism found)
            in
              if #Thy key = #Thy morphism_key andalso
                 #Name key = #Name morphism_key ^ "_CLASS" andalso
                 Term.type_of constant = shape qty rty
              then SOME found else NONE
            end
        | NONE => NONE
    end handle HOL_ERR _ => NONE

  fun quotient_class_abs_for constant =
    quotient_class_for #abs #2
      (fn qty => fn rty => Type.-->(Type.-->(rty, Type.bool), qty)) constant

  fun quotient_class_rep_for constant =
    quotient_class_for #rep #1
      (fn qty => fn rty => Type.-->(qty, Type.-->(rty, Type.bool))) constant

  fun is_rep_fun term = Option.isSome (typedef_for_rep term)

  fun mate_of_rep_fun term =
    case typedef_for_rep term of
        SOME {abs, ...} => abs
      | NONE => raise err "mate_of_rep_fun" "unregistered Rep function"

  (* The accessors and updaters of every record
     type, by key, the position of the field in its record; indexed once
     per context.  The first type in the type base that has the field
     wins, as in the search it replaces. *)
  fun record_field_indexes ({registry_scans, ...} : lookup_counts) =
    let
      val _ = tick registry_scans
      fun add_type (info, (accessors, updaters)) =
        let
          fun add_field ((index, (_, data)), (accessors, updaters)) =
            let
              fun add which table =
                let val key = original_const_key (which data)
                in
                  if KNametab.defined table key then table
                  else KNametab.update (key, index) table
                end
            in
              (add #accessor accessors, add #fupd updaters)
            end
        in
          List.foldl add_field (accessors, updaters)
            (Lib.enumerate 0 (TypeBasePure.fields_of info))
        end handle HOL_ERR _ => (accessors, updaters)
      val (accessors, updaters) =
        List.foldl add_type (KNametab.empty, KNametab.empty)
          (Refute_TypeBase.elts ())
      fun lookup table term =
        KNametab.lookup table (original_const_key term)
        handle HOL_ERR _ => NONE
    in
      (lookup accessors, lookup updaters)
    end handle HOL_ERR _ => (K NONE, K NONE)

  fun dest_record_get ({lookups, ...} : mf_context) term =
    #record_get (!lookups) term
  fun dest_record_update ({lookups, ...} : mf_context) term =
    #record_update (!lookups) term
  fun is_record_get context term =
    Option.isSome (dest_record_get context term)
  fun is_record_update context term =
    Option.isSome (dest_record_update context term)

  fun is_named_const expected term =
    same_key (original_const_key term) expected handle HOL_ERR _ => false

  fun is_descr term =
    let
      val specialized =
        case Lib.total Term.dest_var term of
            SOME (name, _) => Refute_ModelFinder_Names.is_special_name name
          | NONE => false
    in
      not specialized andalso
      (is_named_const {Thy = "min", Name = "@"} term orelse
       is_named_const {Thy = "refute", Name = "safe_The"} term)
    end

  fun relaxed_int_of_term term =
    case Lib.total intSyntax.dest_negated term of
        SOME positive => Arbint.~ (relaxed_int_of_term positive)
      | NONE => Arbint.fromNat (Literal.relaxed_dest_numeral
          (intSyntax.dest_injected term))

  fun numeral_value term =
    if Term.type_of term = int_type then
      SOME (relaxed_int_of_term term)
      handle HOL_ERR _ => NONE
    else if Term.type_of term = num_type then
      SOME (Arbint.fromNat (Literal.relaxed_dest_numeral term))
      handle HOL_ERR _ => NONE
    else
      NONE

  fun is_numeral term = Option.isSome (numeral_value term)

  val builtin_ersatz =
    map (fn (thy, original, replacement, _ : argument) =>
      {original = {Thy = thy, Name = original},
       replacement = {Thy = "refute", Name = replacement}})
     [("pred_set", "CARD", "card'", Spec refuteTheory.CARD_card'),
      ("relation", "WF", "wf'", Guarded [refuteTheory.wf'_guard]),
      (* pred_set$SUM_SET (= SUM_IMAGE I) gets no row of its own: it is an
         ordinary defined constant, so the encoder constrains it by its
         harvested equation, whose body reaches this row instead. *)
      ("pred_set", "SUM_IMAGE", "sum'", Equal refuteTheory.SUM_IMAGE_sum'),
      (* wf_wfrec is a public constant of this theory, so a user goal may
         name it directly, not just occur inside wf_wfrec'_def's own body
         (refuteScript.sml).  Either way this row rewrites the occurrence
         to wf_wfrec', whose guarded equation constrains it no more
         strongly than HOL constrains WFREC. *)
      ("refute", "wf_wfrec", "wf_wfrec'",
       Structural refuteTheory.wf_wfrec'_def),
      (* A goal that syntactically mentions relation$WFREC now routes to
         wfrec' instead of unfolding the_fun/[$@].  A function stays on
         its own clean equations, untouched by this row (see
         mf_wf_ersatz_does_not_weaken_definitions), only while DefnBase
         carries a live userdef presentation for it; a [notuserdef]
         definition, or one built by hand outside TotalDefn, registers
         none, and raw_standard_props (above) then falls through to its
         raw WFREC-containing equation, which this row does reach. *)
      ("relation", "WFREC", "wfrec'",
       Guarded [refuteTheory.wfrec'_def, relationTheory.WFREC_THM]),
      (* FUPDATE/FEMPTY/FAPPLY/FDOM are [nocompute] and built directly
         from fmap_ABS/fmap_REP, which have no unfolding equation (see
         refuteScript.sml's Part 6 comment); these rows redirect them to
         the ersatz bodies built on FLOOKUP, registered as fmap's
         synthetic rep (synthetic_fmap_typedef above) rather than reached
         by a row of its own.  FCARD, FRANGE and SUBMAP reach these four,
         or the CARD row, by ordinary unfolding (checked, not just
         asserted -- see refuteScript.sml's Part 6 comment); further
         finite_map constants are expected to do the same but have not
         all been checked. *)
      ("finite_map", "FUPDATE", "fupdate'",
       Equal refuteTheory.FUPDATE_fupdate'),
      ("finite_map", "FEMPTY", "fempty'", Equal refuteTheory.FEMPTY_fempty'),
      ("finite_map", "FAPPLY", "fapply'",
       Guarded [refuteTheory.fapply'_guard]),
      ("finite_map", "FDOM", "fdom'", Equal refuteTheory.FDOM_fdom'),
      (* Specifications the sound problem cannot send: each replacement
         meets its specification and is unknown at a zero divisor. *)
      ("integer", "int_mod", "int_mod'", Spec refuteTheory.int_mod'_spec),
      ("integer", "int_quot", "int_quot'",
       Spec refuteTheory.int_quot'_spec),
      ("integer", "int_rem", "int_rem'", Spec refuteTheory.int_rem'_spec)]

  fun register_ersatz replacement =
    with_registration (fn () =>
      let
        fun same_original ({original, ...} : ersatz) =
          same_key original (#original replacement)
      in
        ersatz_registry () := replacement ::
          List.filter (not o same_original) (!(ersatz_registry ()))
      end)

  fun append_new_ersatz (entry, table) =
    if List.exists (fn ({original, ...} : ersatz) =>
         same_key original (#original entry)) table then table
    else table @ [entry]

  fun current_ersatz_table () =
    let
      val ordinary = List.foldl append_new_ersatz
        (!(ersatz_registry ())) builtin_ersatz
      fun frac_ersatz (_, entry : registry_entry) =
        case #class entry of Frac {ersatz, ...} => ersatz | _ => []
      val frac = List.concat
        (map frac_ersatz (KNametab.dest (!(registry_entries ()))))
    in
      (* Upstream prepends active frac mappings to the ordinary table.  Keep
         collisions rather than deduplicating them: replacement_for selects
         the first entry, so frac has deterministic highest precedence while
         the shadowed session registration remains available after restore. *)
      frac @ ordinary
    end

  fun case_names () =
    let
      val registered = current_codatatype_registry ()
      fun entry info =
        let
          val ty = TypeBasePure.ty_of info
          val constructors = TypeBasePure.constructors_of info
          val case_const = TypeBasePure.case_const_of info
        in
          (* A pair's case compiles like a datatype's, so a closure
             argument makes no specialized copy of it. *)
          if null constructors orelse is_codatatype ty orelse
             not (is_data_type ty orelse is_pair_type ty) then NONE
          else SOME (const_key case_const, (length constructors, 0))
        end handle HOL_ERR _ => NONE
      val raw = List.mapPartial entry (Refute_TypeBase.elts ())
      (* Revalidation, not a formality: a registration that passed at
         [register_codatatype] can fail here once its constructors are
         deleted or the type gains a datatype entry.  Drop that one type
         rather than aborting the whole model-finder run. *)
      fun registered_entry (info as {tyop, case_const, constructors}) =
        let val (_, scrutinee_index) = validate_codatatype_shape info
        in
          SOME (const_key case_const,
                (length constructors, scrutinee_index))
        end
        handle HOL_ERR _ =>
          (Refute_Core.Private.warn "Refute_ModelFinder_HOL" "case_names"
             ("ignoring codatatype " ^ #Thy tyop ^ "$" ^ #Tyop tyop ^
              ": registration no longer validates");
           NONE)
    in
      raw @ List.mapPartial registered_entry registered
    end

  fun constructor_name constructor =
    case Lib.total Term.dest_thy_const constructor of
        SOME {Thy, Name, ...} => Thy ^ "$" ^ Name
      | NONE =>
          let val (name, _) = Term.dest_var constructor
          in Refute_ModelFinder_Names.original_name name end

  fun constructor_arg_types constructor =
    #1 (boolSyntax.strip_fun (Term.type_of constructor))

  fun constructor_result_type constructor =
    #2 (boolSyntax.strip_fun (Term.type_of constructor))

  fun is_pair_constructor constructor =
    is_named_const {Thy = "pair", Name = ","} constructor

  fun constructors_for context ty =
    if is_pair_type ty then
      map (TypeBasePure.cinst ty) (Refute_TypeBase.constructors_of ty)
    else
      data_type_constrs context ty

  fun binarized_and_boxed_nth_sel_for_constr context binarize
        constructor index =
    let
      val transformed = retype_constant "middle" constructor
        ((if binarize then binarize_nat_and_int_in_type else fn ty => ty)
          (box_type context InConstr (Term.type_of constructor)))
      val data_ty = constructor_result_type transformed
      val constructor_id = constructor_name transformed
    in
      if index = ~1 then
        Refute_ModelFinder_Names.mk_discriminator constructor_id
          (Type.-->(data_ty, Type.bool))
      else
        Refute_ModelFinder_Names.mk_selector index constructor_id
          (Type.-->(data_ty,
             List.nth (constructor_arg_types transformed, index)))
    end

  fun binarized_and_boxed_constr_for_sel context binarize selector =
    let
      val (name, ty) = Term.dest_var selector
      val (domain, _) = Type.dom_rng ty
      val original = Refute_ModelFinder_Names.original_name name
      val constructors =
        binarized_and_boxed_data_type_constrs context binarize domain
    in
      case List.find (fn constructor =>
             constructor_name constructor = original) constructors of
          SOME constructor => constructor
        | NONE => raise err "binarized_and_boxed_constr_for_sel"
            ("no constructor for selector " ^ name)
    end

  fun is_suc_constructor constructor =
    is_named_const {Thy = "num", Name = "SUC"} constructor

  fun discriminator_term context constructor =
    let
      val data_ty = constructor_result_type constructor
      val constructors = constructors_for context data_ty
    in
      if is_suc_constructor constructor then
        let
          val value = Term.mk_var ("n", data_ty)
          val zero =
            if data_ty = unsigned_bitword_type then
              Refute_ModelFinder_Names.mk_numeral 0 data_ty
            else
              numSyntax.zero_tm
          val test = boolSyntax.mk_neg
            (boolSyntax.mk_eq (zero, value))
        in
          Term.mk_abs (value, test)
        end
      else if length constructors < 2 then
        let val value = Term.mk_var ("x", data_ty)
        in Term.mk_abs (value, boolSyntax.T) end
      else
        Refute_ModelFinder_Names.mk_discriminator
          (constructor_name constructor) (fun_type (data_ty, Type.bool))
    end

  (* These smart application forms are observable in preprocessor goldens
     and match Nitpick's s_betapply -- the reflexive-equation, if T / if F
     and Let-push cases -- before ordinary beta reduction.  Nitpick's
     remaining case, s_let sharing of a duplicated argument under an
     abstraction, is not reproduced here; that threshold is applied only in
     Refute_ModelFinder_Preproc, as upstream does at its other s_let call
     site. *)
  fun s_betapply (function, argument) =
    let
      val application = Term.mk_comb (function, argument)
    in
      if boolSyntax.is_eq application then
        let val (left, right) = boolSyntax.dest_eq application
        in
          if Term.aconv left right then boolSyntax.T else application
        end
      else if boolSyntax.is_cond application then
        let val (condition, left, right) =
          boolSyntax.dest_cond application
        in
          if Term.aconv condition boolSyntax.T then left
          else if Term.aconv condition boolSyntax.F then right
          else application
        end
      else if boolSyntax.is_let function then
        let
          val (abstraction, value) = boolSyntax.dest_let function
        in
          case Lib.total Term.dest_abs abstraction of
              SOME (variable, body) =>
                let
                  val fresh =
                    if Term.free_in variable argument then
                      Term.variant
                        (Term.all_vars body @ Term.all_vars argument)
                        variable
                    else
                      variable
                  val renamed =
                    if Term.aconv fresh variable then body
                    else Term.subst [{redex = variable, residue = fresh}]
                      body
                in
                  boolSyntax.mk_let
                    (Term.mk_abs (fresh,
                       s_betapply (renamed, argument)), value)
                end
            | NONE => application
        end
      else if Term.is_abs function then
        Term.beta_conv application
      else
        application
    end

  fun s_betapplys (function, arguments) =
    List.foldl (fn (argument, result) =>
      s_betapply (result, argument)) function arguments

  fun same_constructor_term left right =
    is_nonfree_constr left andalso is_nonfree_constr right andalso
    constructor_name left = constructor_name right andalso
    constructor_result_type left = constructor_result_type right

  fun discriminate_value context constructor value =
    let val (head, _) = HolKernel.strip_comb value
    in
      if same_constructor_term constructor head then
        boolSyntax.T
      else if is_nonfree_constr head then
        boolSyntax.F
      else
        s_betapply (discriminator_term context constructor, value)
    end

  fun num_factors_in_type ty =
    if is_pair_type ty then
      let val (left, right) = pairSyntax.dest_prod ty
      in num_factors_in_type left + num_factors_in_type right end
    else
      1

  fun selector_term_for_constructor constructor argument_index =
    let
      val argument_tys = constructor_arg_types constructor
      val data_ty = constructor_result_type constructor
      val constructor_id = constructor_name constructor
      val first_index = List.foldl (fn (ty, total) =>
        total + num_factors_in_type ty) 0
        (List.take (argument_tys, argument_index))
      fun selector index result_ty =
        Refute_ModelFinder_Names.mk_selector index constructor_id
          (fun_type (data_ty, result_ty))
      fun build index ty value =
        if is_pair_type ty then
          let
            val (left_ty, right_ty) = pairSyntax.dest_prod ty
            val left = build index left_ty value
            val right = build (index + num_factors_in_type left_ty)
              right_ty value
          in
            pairSyntax.mk_pair (left, right)
          end
        else
          Term.mk_comb (selector index ty, value)
      val value = Term.mk_var ("x", data_ty)
    in
      if is_suc_constructor constructor then
        let
          val one =
            if data_ty = unsigned_bitword_type then
              Refute_ModelFinder_Names.mk_numeral 1 data_ty
            else
              numSyntax.mk_numeral Arbnum.one
          val subtraction =
            if data_ty = unsigned_bitword_type then
              retype_constant "bin"
                (Term.prim_mk_const {Thy = "arithmetic", Name = "-"})
                (binary_type data_ty data_ty)
            else
              Term.prim_mk_const {Thy = "arithmetic", Name = "-"}
        in
          Term.mk_abs (value,
            Term.list_mk_comb (subtraction, [value, one]))
        end
      else if is_pair_constructor constructor then
        let
          val selected =
            if argument_index = 0 then pairSyntax.mk_fst value
            else if argument_index = 1 then pairSyntax.mk_snd value
            else raise err "selector_term_for_constructor"
              "pair selector index out of range"
        in
          Term.mk_abs (value, selected)
        end
      else
        Term.mk_abs (value,
          build first_index (List.nth (argument_tys, argument_index)) value)
    end

  fun unknown_value ty =
    Term.mk_thy_const {Thy = "refute", Name = "unknown", Ty = ty}

  fun mk_marker name formula = Term.mk_comb (Term.mk_thy_const
    {Thy = "refute", Name = name,
     Ty = Type.-->(Type.bool, Type.bool)}, formula)

  fun select_nth_constr_arg context constructor value index result_ty =
    let
      val (head, arguments) = HolKernel.strip_comb value
    in
      if same_constructor_term constructor head andalso
         index < length arguments then
        List.nth (arguments, index)
      else if is_nonfree_constr head then
        unknown_value result_ty
      else
        s_betapply
          (selector_term_for_constructor constructor index, value)
    end

  fun generated_selector_argument constructor term =
    let
      fun direct term =
        let
          val (head, arguments) = HolKernel.strip_comb term
        in
          if length arguments <> 1 then NONE
          else if is_pair_constructor constructor andalso
                  Term.is_const head andalso
                  (is_named_const {Thy = "pair", Name = "FST"} head orelse
                   is_named_const {Thy = "pair", Name = "SND"} head) then
            SOME (hd arguments)
          else
            case Lib.total Term.dest_var head of
                SOME (name, _) =>
                  if Refute_ModelFinder_Names.is_sel name andalso
                     Refute_ModelFinder_Names.original_name name =
                       constructor_name constructor then
                    SOME (hd arguments)
                  else
                    NONE
              | NONE => NONE
        end
      fun search term =
        case direct term of
            result as SOME _ => result
          | NONE =>
              if pairSyntax.is_pair term then
                let val (left, right) = pairSyntax.dest_pair term
                in
                  case search left of
                      result as SOME _ => result
                    | NONE => search right
                end
              else
                NONE
    in
      search term
    end

  (* The boxing pass and its coercions work on
     shared terms.  A term the pass builds shares its subterms (a coercion
     of a pair copies its operand once per component), so a walk that treats
     it as a tree is exponential in the depth of the sharing; upstream's
     terms are ML values and are walked as trees too.  While
     [with_sharing_memo] runs, [eta_contract] and [coerce_term] answer a
     term they have seen from a table keyed by [Term.compare] (which
     short-cuts a physically shared node), so each distinct node is entered
     once.  The counters say how often each memo was asked and how often it
     had to compute. *)
  type sharing_counts = {lookups : int ref, entered : int ref}
  fun new_sharing_counts () : sharing_counts =
    {lookups = ref 0, entered = ref 0}
  val box_counts = new_sharing_counts ()
  val coerce_counts = new_sharing_counts ()
  val eta_counts = new_sharing_counts ()

  (* The box invariant: after preprocessing no
     bound variable has a function type that is not boxed, alone or inside
     a pair.  The pass over
     the preprocessed terms counts the binders it looks at ([checked], each
     distinct abstraction of a term once) and those that break the rule
     ([unboxed]); with [strict_binder_check] set, as the selftests do, a
     violation raises. *)
  val binder_checked = ref 0
  val binder_unboxed = ref 0
  val strict_binder_check = ref false

  fun reset_sharing_counts () =
    (List.app (fn ({lookups, entered} : sharing_counts) =>
                 (lookups := 0; entered := 0))
       [box_counts, coerce_counts, eta_counts];
     binder_checked := 0; binder_unboxed := 0)

  fun sharing_summary () =
    let
      fun show name ({lookups, entered} : sharing_counts) =
        name ^ " " ^ Int.toString (!lookups) ^ " entries, " ^
        Int.toString (!entered) ^ " distinct subterms"
    in
      "boxing pass: " ^ show "boxing" box_counts ^ "; " ^
      show "coercions" coerce_counts ^ "; " ^ show "eta_contract" eta_counts ^
      "; binder check: " ^ Int.toString (!binder_checked) ^
      " binders checked, " ^ Int.toString (!binder_unboxed) ^ " unboxed"
    end

  fun tally ({lookups, ...} : sharing_counts) = lookups := !lookups + 1
  fun enter ({entered, ...} : sharing_counts) = entered := !entered + 1

  (* The binders of [term] that break the box
     invariant, one per distinct abstraction; every binder looked at is
     counted in [binder_checked]. *)
  fun unboxed_binders term =
    let
      val seen = ref (Redblackset.empty Term.compare)
      val found = ref []
      fun walk candidate =
        if Term.is_comb candidate orelse Term.is_abs candidate then
          if Redblackset.member (!seen, candidate) then ()
          else
            (seen := Redblackset.add (!seen, candidate);
             if Term.is_abs candidate then
               let val (variable, body) = Term.dest_abs candidate
               in
                 binder_checked := !binder_checked + 1;
                 if List.exists is_fun_type
                      (factor_types (Term.type_of variable)) then
                   found := variable :: !found
                 else ();
                 walk body
               end
             else
               let val (function, argument) = Term.dest_comb candidate
               in walk function; walk argument end)
        else ()
    in
      walk term; rev (!found)
    end

  fun check_boxed_binders terms =
    let
      val unboxed = List.concat (map unboxed_binders terms)
    in
      binder_unboxed := !binder_unboxed + length unboxed;
      if !strict_binder_check andalso not (null unboxed) then
        raise err "check_boxed_binders"
          ("bound variable of unboxed function type after preprocessing: " ^
           String.concatWith ", " (map (fn variable =>
             #1 (Term.dest_var variable) ^ " : " ^
             Parse.type_to_string (Term.type_of variable))
             (List.take (unboxed, Int.min (3, length unboxed)))))
      else ()
    end

  type coerce_key = term * hol_type * hol_type
  fun compare_coerce_key ((t1, a1, b1) : coerce_key, (t2, a2, b2)) =
    case Term.compare (t1, t2) of
        EQUAL =>
          (case Type.compare (a1, a2) of
               EQUAL => Type.compare (b1, b2)
             | order => order)
      | order => order

  type sharing_memo =
    {eta : (term, term) Redblackmap.dict ref,
     coerce : (coerce_key, term) Redblackmap.dict ref}

  (* A term of more than [limit] nodes as a tree,
     found without walking more than [limit] of them. *)
  val sharing_threshold = 500
  fun exceeds_tree_size limit term =
    let
      val count = ref 0
      exception Exceeded
      fun walk term =
        (count := !count + 1;
         if !count > limit then raise Exceeded
         else if Term.is_comb term then
           let val (function, argument) = Term.dest_comb term
           in walk function; walk argument end
         else if Term.is_abs term then walk (#2 (Term.dest_abs term))
         else ())
    in (walk term; false) handle Exceeded => true end

  (* The parts of [LET (\v. body) value]. *)
  fun let_parts term =
    if boolSyntax.is_let term then
      let val (abstraction, value) = boolSyntax.dest_let term
      in
        case Lib.total Term.dest_abs abstraction of
            SOME (variable, body) => SOME (variable, body, value)
          | NONE => NONE
      end
    else NONE

  (* The variable of a shared coercion. *)
  val let_counter = ref 0
  fun fresh_let_variable ty =
    (let_counter := !let_counter + 1;
     Term.mk_var ("shared_" ^ Int.toString (!let_counter), ty))

  (* The memo of the pass running on this thread: overlapping calls on
     other threads each have their own, and one call's context never
     answers another's. *)
  val active_memo : sharing_memo Thread_Data.var = Thread_Data.var ()

  fun with_sharing_memo work =
    Thread_Data.setmp active_memo
      (SOME {eta = ref (Redblackmap.mkDict Term.compare),
             coerce = ref (Redblackmap.mkDict compare_coerce_key)})
      work ()

  (* Eta-contraction, as upstream's; the memo only skips repeated nodes. *)
  fun eta_contract term =
    let
      fun contract term =
        case Thread_Data.get active_memo of
            NONE => step term
          | SOME {eta, ...} =>
              let val _ = tally eta_counts
              in
                case Redblackmap.peek (!eta, term) of
                    SOME result => result
                  | NONE =>
                      let val _ = enter eta_counts
                          val result = step term
                      in
                        eta := Redblackmap.insert (!eta, term, result);
                        result
                      end
              end
      and step term =
        let
        in
          if Term.is_abs term then
            let
              val (variable, body) = Term.dest_abs term
              val contracted_body = contract body
            in
              if Term.is_comb contracted_body andalso
                 Term.aconv (#2 (Term.dest_comb contracted_body)) variable
                 andalso
                 not (Term.free_in variable
                   (#1 (Term.dest_comb contracted_body))) then
                contract (#1 (Term.dest_comb contracted_body))
              else
                Term.mk_abs (variable, contracted_body)
            end
          else if Term.is_comb term then
            let val (function, argument) = Term.dest_comb term
            in Term.mk_comb (contract function, contract argument) end
          else
            term
        end
    in contract term end

  fun construct_value context constructor raw_arguments =
    let val arguments = map eta_contract raw_arguments
    in
      case arguments of
          [] => constructor
        | first :: _ =>
            (case generated_selector_argument constructor first of
                 SOME value =>
                   if Term.type_of value <>
                      constructor_result_type constructor then
                     Term.list_mk_comb (constructor, arguments)
                   else
                     let
                       val argument_tys = constructor_arg_types constructor
                       val expected = List.tabulate (length argument_tys,
                         fn index => select_nth_constr_arg context constructor
                           value index (List.nth (argument_tys, index)))
                     in
                       if ListPair.allEq (fn (left, right) =>
                            Term.aconv left right) (arguments, expected) then
                         value
                       else
                         Term.list_mk_comb (constructor, arguments)
                     end
               | NONE => Term.list_mk_comb (constructor, arguments))
    end

  fun constr_expand context ty value =
    let val (head, _) = HolKernel.strip_comb value
    in
      if is_nonfree_constr head then value
      else
        let
          val constructor = hd (constructors_for context ty)
          val argument_tys = constructor_arg_types constructor
          val arguments = List.tabulate (length argument_tys,
            fn index => select_nth_constr_arg context constructor value index
              (List.nth (argument_tys, index)))
        in
          Term.list_mk_comb (constructor, arguments)
        end
    end

  fun boxed_constructor context ty =
    case data_type_constrs context ty of
        constructor :: _ => constructor
      | [] => raise err "boxed_constructor" "boxed type has no constructor"

  fun coerce_term context new_ty old_ty term =
    if new_ty = old_ty then term
    else
      case Thread_Data.get active_memo of
          NONE => coerce_step context new_ty old_ty term
        | SOME {coerce, ...} =>
            let
              val _ = tally coerce_counts
              val key = (term, new_ty, old_ty)
            in
              case Redblackmap.peek (!coerce, key) of
                  SOME result => result
                | NONE =>
                    let
                      val _ = enter coerce_counts
                      val result = coerce_step context new_ty old_ty term
                    in
                      coerce := Redblackmap.insert (!coerce, key, result);
                      result
                    end
            end

  (* Coercing a pair-typed value copies it into
     every selector, and nested copies of a function result make a term that
     is small as a DAG but exponential as a tree, which kernel operations
     walk as one.  A large value is bound once instead, as Nitpick's [s_let]
     does for a pulled-out constructor, and the coercion goes through
     [LET], [COND] and the binding. *)
  and shares_coercion context new_ty old_ty term =
    Option.isSome (let_parts term) orelse
    (boolSyntax.is_cond term andalso exceeds_tree_size sharing_threshold term)
    orelse
    (is_pairbox_type old_ty andalso
     not (is_nonfree_constr (#1 (HolKernel.strip_comb term))) andalso
     exceeds_tree_size sharing_threshold term)

  and shared_coercion context new_ty old_ty term =
    case let_parts term of
        SOME (variable, body, value) =>
          let
            val body' = coerce_term context new_ty old_ty body
          in
            if Term.aconv body' variable then value
            else boolSyntax.mk_let (Term.mk_abs (variable, body'), value)
          end
      | NONE =>
          if boolSyntax.is_cond term then
            let val (condition, left, right) = boolSyntax.dest_cond term
            in
              boolSyntax.mk_cond (condition,
                coerce_term context new_ty old_ty left,
                coerce_term context new_ty old_ty right)
            end
          else
            let
              val variable = fresh_let_variable old_ty
              val body = coerce_step context new_ty old_ty variable
            in
              boolSyntax.mk_let (Term.mk_abs (variable, body), term)
            end

  and coerce_step context new_ty old_ty term =
    if is_funbox_type new_ty then
      let
        val arguments = boxed_type_args new_ty
        val domain = List.nth (arguments, 0)
        val range = List.nth (arguments, 1)
        val function_ty = Type.-->(domain, range)
        val function = coerce_term context function_ty old_ty term
      in
        construct_value context (boxed_constructor context new_ty) [function]
      end
    else if is_funbox_type old_ty then
      let
        val arguments = boxed_type_args old_ty
        val domain = List.nth (arguments, 0)
        val range = List.nth (arguments, 1)
        val expanded = constr_expand context old_ty term
        val function = hd (#2 (HolKernel.strip_comb expanded))
      in
        coerce_term context new_ty (Type.-->(domain, range)) function
      end
    else if is_fun_type new_ty andalso is_fun_type old_ty then
      let
        val (new_domain, new_range) = Type.dom_rng new_ty
        val (old_domain, old_range) = Type.dom_rng old_ty
        (* a generated binder, named as one *)
        val variable = Term.variant (Term.all_vars term)
          (Refute_ModelFinder_Names.mk_generated_binder "x" new_domain)
        val old_argument = coerce_term context old_domain new_domain variable
        (* The application is reduced when [term] is an abstraction, so that
           coercing its result to a pair does not copy the unreduced redex
           into each component; the passes after boxing reduce it anyway. *)
        val body = s_betapply (term, old_argument)
      in
        Term.mk_abs (variable,
          coerce_term context new_range old_range body)
      end
    else if (is_pair_type new_ty orelse is_pairbox_type new_ty) andalso
            (is_pair_type old_ty orelse is_pairbox_type old_ty) andalso
            shares_coercion context new_ty old_ty term then
      shared_coercion context new_ty old_ty term
    else if (is_pair_type new_ty orelse is_pairbox_type new_ty) andalso
            (is_pair_type old_ty orelse is_pairbox_type old_ty) then
      let
        val new_args =
          if is_pair_type new_ty then
            let val (left, right) = pairSyntax.dest_prod new_ty
            in [left, right] end
          else boxed_type_args new_ty
        val old_args =
          if is_pair_type old_ty then
            let val (left, right) = pairSyntax.dest_prod old_ty
            in [left, right] end
          else boxed_type_args old_ty
        val expanded = constr_expand context old_ty term
        val arguments = #2 (HolKernel.strip_comb expanded)
        val coerced = ListPair.mapEq
          (fn ((new_arg, old_arg), argument) =>
            coerce_term context new_arg old_arg argument)
          (ListPair.zip (new_args, old_args), arguments)
      in
        if is_pair_type new_ty then pairSyntax.mk_pair
          (List.nth (coerced, 0), List.nth (coerced, 1))
        else construct_value context (boxed_constructor context new_ty)
          coerced
      end
    else
      raise err "coerce_term"
        ("incompatible types " ^ Parse.type_to_string old_ty ^ " and " ^
         Parse.type_to_string new_ty)

  fun unbox_application (head, arguments) =
    if not (Term.is_const head) then NONE
    else if is_named_const {Thy = "refute", Name = "FunBox"} head andalso
            length arguments = 1 then
      SOME (hd arguments)
    else if is_named_const {Thy = "refute", Name = "PairBox"} head andalso
            length arguments = 2 then
      SOME (pairSyntax.mk_pair
        (List.nth (arguments, 0), List.nth (arguments, 1)))
    else NONE

  fun unarize_unbox_etc_term term =
    let
      fun recurse environment candidate =
        let val (head, arguments) = HolKernel.strip_comb candidate
        in
          case unbox_application (head, arguments) of
              SOME value => recurse environment value
            | NONE =>
          if Term.is_abs candidate then
            let
              val (variable, body) = Term.dest_abs candidate
              val (name, ty) = Term.dest_var variable
              val variable' = Term.mk_var
                (name, unarize_unbox_etc_type ty)
            in
              Term.mk_abs (variable', recurse
                ((variable, variable') :: environment) body)
            end
          else if Term.is_comb candidate then
            let val (function, argument) = Term.dest_comb candidate
            in Term.mk_comb
              (recurse environment function, recurse environment argument)
            end
          else if Term.is_const candidate then
            retype_constant "unbox" candidate
              (unarize_unbox_etc_type (Term.type_of candidate))
          else if Term.is_var candidate then
            (case List.find (Term.aconv candidate o #1) environment of
                 SOME (_, replacement) => replacement
               | NONE =>
                   let val (name, ty) = Term.dest_var candidate
                   in Term.mk_var
                     (name, unarize_unbox_etc_type ty) end)
          else candidate
        end
    in recurse [] term end

  fun smart_conj (left, right) =
    if Term.aconv left boolSyntax.T then right
    else if Term.aconv right boolSyntax.T then left
    else if Term.aconv left boolSyntax.F orelse
            Term.aconv right boolSyntax.F then boolSyntax.F
    else boolSyntax.mk_conj (left, right)

  fun smart_imp (left, right) =
    if Term.aconv left boolSyntax.F orelse
       Term.aconv right boolSyntax.T then boolSyntax.T
    else if Term.aconv left boolSyntax.T then right
    else boolSyntax.mk_imp (left, right)

  fun case_body context constructor function value =
    let
      val argument_tys = constructor_arg_types constructor
      val arguments = List.tabulate (length argument_tys,
        fn index => select_nth_constr_arg context constructor value index
          (List.nth (argument_tys, index)))
    in
      s_betapplys (function, arguments)
    end

  fun optimized_case_value context data_ty result_ty functions value =
    let
      val constructors = constructors_for context data_ty
      val cases = ListPair.map (fn (function, constructor) =>
        (case_body context constructor function value,
         discriminate_value context constructor value))
        (functions, constructors)
      fun nonboolean [(body, _)] = body
        | nonboolean ((body, guard) :: rest) =
            if Term.aconv guard boolSyntax.T then body
            else if Term.aconv guard boolSyntax.F then nonboolean rest
            else boolSyntax.mk_cond (guard, body, nonboolean rest)
        | nonboolean [] = raise err "optimized_case_value" "no cases"
    in
      if result_ty = Type.bool then
        List.foldl (fn ((body, guard), result) =>
          smart_conj (smart_imp (guard, body), result)) boolSyntax.T cases
      else
        nonboolean cases
    end

  fun optimized_case_def context _ data_ty result_ty functions =
    let
      val avoids = List.concat (map Term.all_vars functions)
      val value = Term.variant avoids (Term.mk_var ("x", data_ty))
      val body = optimized_case_value context data_ty result_ty
        functions value
    in
      Term.mk_abs (value, body)
    end

  val quot_normal_for_type = Refute_ModelFinder_Names.mk_quot_normal

  fun optimized_quot_type_axioms context qty =
    let
      val {rty, partial, ...} =
        case quotient_for_type qty of
            SOME info => info
          | NONE => raise err "optimized_quot_type_axioms"
              "unregistered quotient type"
      val relation = quotient_relation_for_type qty
      val constructor = quot_constructor rty qty
      val normal = quot_normal_for_type qty rty
      (* Atom variables: README, "Encodings". *)
      val a = Refute_ModelFinder_Names.mk_atom_var 0 qty
      val x = Refute_ModelFinder_Names.mk_atom_var 1 rty
      val y = Refute_ModelFinder_Names.mk_atom_var 2 rty
      val n = Refute_ModelFinder_Names.mk_atom_var 3 rty
      val m = Refute_ModelFinder_Names.mk_atom_var 4 rty
      val sel_a = select_nth_constr_arg context constructor a 0 rty
      val normal_x = Term.mk_comb (normal, x)
      val normal_y = Term.mk_comb (normal, y)
      val is_unknown = Term.mk_thy_const
        {Thy = "refute", Name = "is_unknown",
         Ty = Type.-->(rty, Type.bool)}
      fun unknown value = Term.mk_comb (is_unknown, value)
      fun relates left right = Term.list_mk_comb (relation, [left, right])
      (* normal forms are compared as atom variables, so the equations
         stay exact where [rty] is not concrete *)
      val fixed = boolSyntax.list_mk_forall ([a, x],
        boolSyntax.mk_imp (boolSyntax.mk_eq (x, sel_a),
          boolSyntax.mk_conj (boolSyntax.mk_neg (unknown normal_x),
            boolSyntax.mk_forall (n, boolSyntax.mk_imp
              (boolSyntax.mk_eq (n, normal_x), boolSyntax.mk_eq (n, x))))))
      val respects = boolSyntax.list_mk_forall ([x, y, n, m],
        boolSyntax.list_mk_imp
          ([boolSyntax.mk_neg (unknown normal_x),
            boolSyntax.mk_neg (unknown normal_y),
            boolSyntax.mk_eq (n, normal_x), boolSyntax.mk_eq (m, normal_y),
            relates x y],
           boolSyntax.mk_eq (n, m)))
      val representative = boolSyntax.list_mk_forall ([x, n],
        boolSyntax.list_mk_imp
          ([boolSyntax.mk_neg (unknown normal_x),
            boolSyntax.mk_eq (n, normal_x),
            boolSyntax.mk_neg (boolSyntax.mk_eq (n, x))],
           relates x n))
      val domain = boolSyntax.mk_forall (a, relates sel_a sel_a)
    in
      [fixed, respects, representative] @ (if partial then [domain] else [])
    end

  fun optimized_typedef_axioms ty =
    case typedef_for_type ty of
        NONE => []
      | SOME {univ = true, ...} => []
      | SOME {rty, rep, pred, ...} =>
          let
            (* An atom variable. *)
            val abstract = Refute_ModelFinder_Names.mk_atom_var 0 ty
            val represented = Term.mk_comb (rep, abstract)
          in
            [boolSyntax.mk_forall (abstract,
               Refute_Util.beta_normalize (beta_apply (pred, represented)))]
          end

  fun codatatype_bisim_axioms context ty =
    let
      val constructors = data_type_constrs context ty
      (* Atom variables. *)
      val n = Refute_ModelFinder_Names.mk_atom_var 0 bisim_iterator_type
      val x = Refute_ModelFinder_Names.mk_atom_var 1 ty
      val y = Refute_ModelFinder_Names.mk_atom_var 2 ty
      val m = Term.mk_var ("m", bisim_iterator_type)
      val predecessor = Term.mk_comb
        (Term.mk_thy_const
           {Thy = "refute", Name = "safe_The",
            Ty = Type.-->(Type.-->(bisim_iterator_type, Type.bool),
              bisim_iterator_type)},
         Term.mk_abs (m, boolSyntax.mk_eq
           (Term.mk_comb (bisim_suc_const, m), n)))
      (* [=] on a field from which [ty] is reachable (through type
         arguments, constructor fields and typedef representations) keeps
         two atoms with the same unfolding apart: declined. *)
      fun next field_ty =
        #Args (Type.dest_thy_type field_ty) @
        List.concat (map constructor_arg_types
          (data_type_constrs context field_ty)) @
        (case typedef_for_type field_ty of
             SOME {rty, ...} => [rty]
           | NONE => [])
      fun reaches _ [] = false
        | reaches visited (candidate :: rest) =
            candidate = ty orelse
            (if Type.is_vartype candidate orelse Lib.mem candidate visited
             then reaches visited rest
             else reaches (candidate :: visited) (next candidate @ rest))

      fun comparison constructor index argument_ty =
        let
          val left = select_nth_constr_arg context constructor x index
            argument_ty
          val right = select_nth_constr_arg context constructor y index
            argument_ty
          (* a function into a codatatype is compared pointwise: by [=],
             two self loops through distinct atoms are never forced to be
             one value *)
          val (domains, range) = boolSyntax.strip_fun argument_ty
          val points = map (fn (index, domain) =>
            Term.mk_var ("p" ^ Int.toString index, domain))
            (Lib.enumerate 0 domains)
        in
          if is_codatatype range then
            boolSyntax.list_mk_forall (points,
              Term.list_mk_comb (bisim_const range,
                [predecessor, Term.list_mk_comb (left, points),
                 Term.list_mk_comb (right, points)]))
          else if reaches [] [argument_ty] then
            raise Refute_ModelFinder_Util.NOT_SUPPORTED
              ("codatatype " ^ Parse.type_to_string ty ^
               " has a field of type " ^ Parse.type_to_string argument_ty ^
               " that reaches it other than as a codatatype")
          else boolSyntax.mk_eq (left, right)
        end

      fun branch constructor =
        let
          val argument_tys = constructor_arg_types constructor
          val same_constructor = discriminate_value context constructor y
          val comparisons = map (fn (index, argument_ty) =>
            comparison constructor index argument_ty)
            (Lib.enumerate 0 argument_tys)
          val body = List.foldr smart_conj boolSyntax.T
            (same_constructor :: comparisons)
          fun abstract (argument_ty, (serial, result)) =
            (serial + 1,
             Term.mk_abs
               (Term.mk_var ("a" ^ Int.toString serial, argument_ty),
                result))
        in
          #2 (List.foldr abstract (0, body) argument_tys)
        end

      val case_function = optimized_case_def context [] ty Type.bool
        (map branch constructors)
      val one_step = boolSyntax.mk_imp
        (boolSyntax.mk_disj
           (boolSyntax.mk_eq (n, bisim_zero_const),
            s_betapply (case_function, x)),
         Term.list_mk_comb (bisim_const ty, [n, x, y]))
      val maximum = boolSyntax.mk_imp
        (Term.list_mk_comb
           (bisim_const ty, [bisim_iterator_max_const, x, y]),
         boolSyntax.mk_eq (x, y))
    in
      [boolSyntax.list_mk_forall ([n, x, y], one_step),
       boolSyntax.list_mk_forall ([x, y], maximum)]
    end

  fun optimized_record_get context accessor record =
    case dest_record_get context accessor of
        SOME index =>
          let
            val record_ty = Term.type_of record
            val constructor = hd (data_type_constrs context record_ty)
            val result_ty = #2 (Type.dom_rng (Term.type_of accessor))
          in
            select_nth_constr_arg context constructor record index result_ty
          end
      | NONE => raise err "optimized_record_get" "not a record accessor"

  fun optimized_record_update context updater update record =
    case dest_record_update context updater of
        SOME updated_index =>
          let
            val input_ty = Term.type_of record
            val output_ty = result_type_after 2 (Term.type_of updater)
            val input_constructor = hd
              (data_type_constrs context input_ty)
            val output_constructor = hd
              (data_type_constrs context output_ty)
            val input_argument_tys =
              constructor_arg_types input_constructor
            fun argument index =
              let
                val old = select_nth_constr_arg context input_constructor
                  record index (List.nth (input_argument_tys, index))
              in
                if index = updated_index then s_betapply (update, old)
                else old
              end
            val arguments =
              List.tabulate (length input_argument_tys, argument)
          in
            construct_value context output_constructor arguments
          end
      | NONE => raise err "optimized_record_update" "not a record updater"

  fun assignment_lookup assigns ty = AList.lookup (op =) assigns ty

  fun is_itself_type ty =
    case Lib.total Type.dest_thy_type ty of
        SOME {Thy = "bool", Tyop = "itself", ...} => true
      | _ => false

  fun cart_type_card ty =
    Option.mapPartial (fn (element, index_ty) =>
        Option.map (fn dimension => (element, dimension))
          (numeric_type_card index_ty))
      (cart_type_parts ty)

  (* The cardinality assignments of a scope as a
     map, built once per assignment list. *)
  val card_assignments = Refute_ModelFinder_Util.identity_memo
    (fn (assigns : (hol_type * int) list) =>
      List.foldr (fn ((ty, card), table) =>
        Redblackmap.insert (table, ty, card))
        (Redblackmap.mkDict Type.compare) assigns)

  fun card_assignment assigns ty =
    Redblackmap.peek (card_assignments assigns, ty)

  fun card_of_type assigns ty =
    if is_boolean_type ty then 2
    else if is_itself_type ty then 1
    (* [:char] is on a value-list carrier like a
       word: its assigned card, which is below 256 unless it is exact. *)
    else if is_char_type ty then
      Option.getOpt (card_assignment assigns ty, char_card)
    else
      case Lib.total Type.dom_rng ty of
          SOME (domain, range) =>
            Refute_ModelFinder_Util.reasonable_power
              (card_of_type assigns range) (card_of_type assigns domain)
        | NONE =>
            if is_pair_type ty then
              let
                val (left, right) = pairSyntax.dest_prod ty
                val left_card = card_of_type assigns left
                val right_card = card_of_type assigns right
              in
                left_card * right_card
                handle Overflow =>
                  raise Refute_ModelFinder_Util.TOO_LARGE
                    ("Refute_ModelFinder_HOL.card_of_type",
                     "product cardinality does not fit in int")
              end
            else
              (case numeric_type_card ty of
                   SOME card => card
                 | NONE =>
                     (case word_dimension ty of
                          SOME width =>
                            (* A word type is on a
                               value-list carrier: its assigned card, which
                               is below 2^width unless the carrier is exact. *)
                            (case card_assignment assigns ty of
                                 SOME card => card
                               | NONE =>
                                   Refute_ModelFinder_Util.reasonable_power
                                     2 width)
                        | NONE =>
                            (case cart_type_card ty of
                                 SOME (element, dimension) =>
                                   Refute_ModelFinder_Util.reasonable_power
                                     (card_of_type assigns element) dimension
                               | NONE =>
                                   (case card_assignment assigns ty of
                                        SOME card => card
                                      | NONE => raise err "card_of_type"
                                          "type has no exact cardinality"))))

  (* A word type's atoms stand for a list of
     concrete values.  The carrier is exact when it holds every word
     (card = 2^width, atom [j] being [n2w j]) and a fragment below that.  A
     width above 30 never has an exact card in an int-sized universe. *)
  fun is_word_fragment assigns ty =
    case carrier_width ty of
        NONE => false
      | SOME width =>
          width > 30 orelse
          card_of_type assigns ty <
            Refute_ModelFinder_Util.reasonable_power 2 width

  (* The word and char literals of the terms, by type: the centres of a
     carrier's value list, sorted. *)
  fun word_literal_values terms =
    let
      fun literal term =
        case Lib.total wordsSyntax.dest_mod_word_literal term of
            SOME (value, _) =>
              (case (word_dimension (Term.type_of term),
                     IntInf.fromString (Arbnum.toString value)) of
                   (SOME _, SOME int) => SOME (Term.type_of term, int)
                 | _ => NONE)
          | NONE =>
              Option.map (fn code => (Term.type_of term, IntInf.fromInt code))
                (char_literal_code term)
      fun walk term found =
        case literal term of
            SOME entry => entry :: found
          | NONE =>
              (case Lib.total Term.dest_comb term of
                   SOME (rator, rand) => walk rand (walk rator found)
                 | NONE =>
                     (case Lib.total Term.dest_abs term of
                          SOME (_, body) => walk body found
                        | NONE => found))
      val entries = List.foldl (fn (term, found) => walk term found) [] terms
      fun add ((ty, value), table) =
        case List.partition (fn (other, _) => Type.compare (other, ty) = EQUAL)
                table of
            ([(_, values)], rest) =>
              if List.exists (fn v => v = value) values then table
              else (ty, value :: values) :: rest
          | _ => (ty, [value]) :: table
    in
      map (fn (ty, values) =>
             (ty, Listsort.sort IntInf.compare values))
        (List.foldl add [] entries)
    end

  (* The goal's own literals of a type come
     first, then those only the definitions and other facts hold, so that a
     card too small for all of them still holds the goal's. *)
  fun set_word_literals ({word_literals, ...} : mf_context) goal_terms
        other_terms =
    let
      val goal = word_literal_values goal_terms
      val other = word_literal_values other_terms
      fun of_type table ty =
        case List.find (fn (t, _) => Type.compare (t, ty) = EQUAL) table of
            SOME (_, values) => values
          | NONE => []
      val types = map #1 goal @
        List.filter (fn ty => null (of_type goal ty)) (map #1 other)
      fun ordered ty =
        let val first = of_type goal ty
        in
          first @ List.filter
            (fn value => not (List.exists (fn v => v = value) first))
            (of_type other ty)
        end
    in
      word_literals := map (fn ty => (ty, ordered ty)) types
    end

  fun word_literals_of ({word_literals, ...} : mf_context) ty =
    case List.find (fn (other, _) => Type.compare (other, ty) = EQUAL)
           (!word_literals) of
        SOME (_, values) => values
      | NONE => []

  fun note_unknown_op ({unknown_ops, ...} : mf_context) name =
    if List.exists (fn other => other = name) (!unknown_ops) then ()
    else unknown_ops := name :: !unknown_ops

  fun bounded_power maximum base exponent =
    let
      fun multiply left right =
        if left = 0 orelse right = 0 then 0
        else if left >= maximum orelse right >= maximum orelse
                left > maximum div right then maximum
        else Int.min (maximum, left * right)
      fun power 0 = 1
        | power 1 = Int.min (maximum, base)
        | power n =
            let val half = power (n div 2)
            in multiply (multiply half half) (power (n mod 2)) end
    in
      if exponent < 0 then raise err "bounded_power" "negative exponent"
      else Int.min (maximum, power exponent)
    end

  fun bounded_card_of_type maximum default assigns ty =
    let
      fun recurse ty =
        case Lib.total Type.dom_rng ty of
            SOME (domain, range) =>
              let
                val domain_card = recurse domain
                val range_card = recurse range
              in
                if domain_card >= maximum orelse
                   range_card >= maximum then
                  maximum
                else
                  bounded_power maximum range_card domain_card
              end
          | NONE =>
              if is_pair_type ty then
                let
                  val (left, right) = pairSyntax.dest_prod ty
                  val left_card = recurse left
                  val right_card = recurse right
                in
                  if left_card = 0 orelse right_card = 0 then 0
                  else if left_card >= maximum orelse
                          right_card >= maximum orelse
                          left_card > maximum div right_card then maximum
                  else left_card * right_card
                end
              else
                (Int.min (maximum, card_of_type assigns ty)
                 handle error as HOL_ERR _ =>
                          if default = ~1 then raise error
                          else Int.min (maximum, default)
                      | Refute_ModelFinder_Util.TOO_LARGE _ => maximum)
    in
      recurse ty
    end

  fun bounded_exact_card_of_type context finitizable requested default
        assigns ty =
    let
      (* A count capped at 1 would read as a type of one value, so the
         count is capped at 2 or more and the result at [requested]. *)
      val maximum = Int.max (requested, 2)
      (* Recursive paths share subqueries, but
         their cycle cutoffs depend on the complete ancestor list. All
         other query inputs stay fixed in this local memo. *)
      val memo = ref (Redblackmap.mkDict
        (Portable.pair_compare
          (Portable.list_compare Type.compare, Type.compare)))
      fun fallback ty = Option.getOpt (assignment_lookup assigns ty, default)
      (* A numeral type too large for an int has more values than any
         bound. *)
      fun index_card ty =
        numeric_type_card ty
        handle Refute_ModelFinder_Util.TOO_LARGE _ => SOME maximum
      fun multiply left right =
        if left = 0 orelse right = 0 then 0
        else if left >= maximum orelse right >= maximum orelse
                left > maximum div right then maximum
        else Int.min (maximum, left * right)
      fun recurse avoid ty =
        case Redblackmap.peek (!memo, (avoid, ty)) of
            SOME card => card
          | NONE =>
              let
                val card = compute avoid ty
                val _ = memo := Redblackmap.insert (!memo, (avoid, ty), card)
              in card end
      and compute avoid ty =
        if List.exists (fn other => other = ty) avoid then 0
        else if List.exists (fn other => other = ty) finitizable then
          fallback ty
        else if is_boolean_type ty then 2
        else if is_itself_type ty then 1
        else if is_char_type ty then Int.min (maximum, char_card)
        else
          case Lib.total Type.dom_rng ty of
              SOME (domain, range) =>
                let
                  val domain_card = recurse avoid domain
                  val range_card = recurse avoid range
                in
                  if range_card = 1 then 1
                  else if domain_card = 0 orelse range_card = 0 then 0
                  else bounded_power maximum range_card domain_card
                end
            | NONE =>
                if is_pair_type ty then
                  let val (left, right) = pairSyntax.dest_prod ty
                  in multiply (recurse avoid left) (recurse avoid right) end
                else
                  (case index_card ty of
                       SOME card => card
                     | NONE =>
                         (case Option.mapPartial index_card
                                 (Lib.total wordsSyntax.dest_word_type ty) of
                              SOME width => bounded_power maximum 2 width
                            | NONE =>
                                (case Option.mapPartial
                                        (fn (element, index) =>
                                           Option.map (Lib.pair element)
                                             (index_card index))
                                        (cart_type_parts ty) of
                                     SOME (element, dimension) =>
                                       bounded_power maximum
                                         (recurse avoid element) dimension
                                   | NONE =>
                                (* A [cart] whose dimension is symbolic has no
                                   computable size.  This is a cardinality
                                   query, not an encoding request, so it takes
                                   the assigned size rather than raising the
                                   encoder's refusal.  An infinite element
                                   type makes it infinite: dimindex is at
                                   least 1. *)
                                case cart_type_parts ty of
                                  SOME (element, _) =>
                                    if recurse avoid element = 0 then 0
                                    else fallback ty
                                | NONE =>
                                let
                                  val constructors =
                                    data_type_constrs context ty
                                in
                                  if null constructors then
                                    if is_infinite_base_type ty then 0
                                    else fallback ty
                                  else
                                    let
                                      fun constructor_card constructor =
                                        List.foldl
                                          (fn (argument_ty, total) =>
                                            multiply total
                                              (recurse (ty :: avoid)
                                                argument_ty))
                                          1
                                          (constructor_arg_types constructor)
                                      val cards =
                                        map constructor_card constructors
                                    in
                                      if List.exists (fn card => card = 0)
                                           cards then
                                        0
                                      else
                                        List.foldl
                                          (fn (card, total) =>
                                            if total >= maximum - card then
                                              maximum
                                            else total + card)
                                          0 cards
                                    end
                                end)))
    in
      Int.min (requested, recurse [] ty)
    end

  val typical_atomic_card = 4

  fun typical_card_of_type ty =
    bounded_card_of_type 16777217 typical_atomic_card [] ty

  fun is_finite_type context ty =
    bounded_exact_card_of_type context [] 1 2 [] ty > 0

  (* Infinite in every model:
     - num, int and ind, by their axioms;
     - a function into an infinite type, which holds every constant
       function, or from an infinite type into one with two values,
       which holds a function true at exactly one argument for each;
     - an inductive datatype, pairs and records among them, with an
       argument of an infinite type, which its injective constructor
       embeds;
     - an inductive datatype with a recursive constructor, each
       application of which builds a larger value, the recursion through
       a function's range too, where constant functions keep the
       constructor injective.
     A typedef, quotient or codatatype can be finite whatever it is
     built from.  Two values in every model: bool; an infinite type; a
     word, of at least one bit; an inductive datatype with two
     constructors, which are distinct; a pair with a part that has two.
     A typedef can have one value whatever it is built from. *)
  fun is_certainly_infinite_type context ty =
    let
      fun arguments ty =
        case Lib.total Type.dom_rng ty of
            SOME (_, range) => [range]
          | NONE =>
        if is_pair_type ty then #2 (Type.dest_type ty)
        else if is_datatype_type ty andalso
                not (Option.isSome (cart_type_parts ty))
        then List.concat
          (map constructor_arg_types (data_type_constrs context ty))
        else []
      fun reaches target avoid ty =
        ty = target orelse
        not (Lib.mem ty avoid) andalso
        List.exists (reaches target (ty :: avoid)) (arguments ty)
      fun infinite avoid ty =
        is_infinite_base_type ty orelse
        (case Lib.total Type.dom_rng ty of
             SOME (domain, range) =>
               infinite avoid range orelse
               infinite avoid domain andalso two_values avoid range
           | NONE =>
               not (Lib.mem ty avoid) andalso
               List.exists (fn argument =>
                 reaches ty [] argument orelse
                 infinite (ty :: avoid) argument) (arguments ty))
      and two_values avoid ty =
        ty = Type.bool orelse infinite avoid ty orelse
        wordsSyntax.is_word_type ty orelse
        (if is_pair_type ty then List.exists (two_values avoid) (arguments ty)
         else
           is_datatype_type ty andalso
           not (Option.isSome (cart_type_parts ty)) andalso
           length (data_type_constrs context ty) >= 2)
    in
      infinite [] ty
    end

  fun eta_expand term missing =
    let
      fun domains 0 _ result = rev result
        | domains count ty result =
            let val (domain, range) = Type.dom_rng ty
            in domains (count - 1) range (domain :: result) end
      val argument_tys = domains missing (Term.type_of term) []
      fun fresh (ty, (index, avoids, arguments)) =
        let
          val candidate = Term.mk_var
            ("x" ^ Int.toString index, ty)
          val argument = Term.variant avoids candidate
        in
          (index + 1, argument :: avoids, argument :: arguments)
        end
      val (_, _, reversed_arguments) = List.foldl fresh
        (0, Term.all_vars term, []) argument_tys
      val arguments = rev reversed_arguments
    in
      Term.list_mk_abs (arguments, Term.list_mk_comb (term, arguments))
    end

  (* The ersatz table by original constant, the
     first row of a constant winning, and by original and replacement
     together. *)
  fun ersatz_lookups ({registry_scans, ...} : lookup_counts) table =
    let
      val _ = tick registry_scans
      val replacements =
        List.foldl (fn ({original, replacement} : ersatz, index) =>
          if KNametab.defined index original then index
          else KNametab.update (original, replacement) index)
          KNametab.empty table
      val pairs =
        List.foldl (fn ({original, replacement} : ersatz, index) =>
          KNametab.cons_list (original, replacement) index)
          KNametab.empty table
      fun replacement constant =
        case KNametab.lookup replacements (const_key constant) of
            SOME {Thy, Name} =>
              SOME (retype_constant "ersatz"
                (Term.prim_mk_const {Thy = Thy, Name = Name})
                (Term.type_of constant))
          | NONE => NONE
      fun ersatz_call original candidate =
        Term.is_const candidate andalso
        let
          val candidate_key = const_key candidate
        in
          List.exists (fn replacement =>
            same_key replacement candidate_key andalso
            Term.type_of original = Term.type_of candidate)
            (KNametab.lookup_list pairs (const_key original))
        end handle HOL_ERR _ => false
    in
      (replacement, ersatz_call)
    end

  fun gspec_expansion function =
    let
      val (domain_ty, pair_ty) = Type.dom_rng (Term.type_of function)
      val (element_ty, truth_ty) = pairSyntax.dest_prod pair_ty
      val _ = if truth_ty = Type.bool then ()
              else raise err "gspec_expansion" "non-boolean guard"
      val avoids = Term.all_vars function
      val element = Term.variant avoids (Term.mk_var ("v", element_ty))
      val source = Term.variant (element :: avoids)
        (Term.mk_var ("x", domain_ty))
      val equation = boolSyntax.mk_eq
        (pairSyntax.mk_pair (element, boolSyntax.T),
         Term.mk_comb (function, source))
    in
      Term.mk_abs (element, boolSyntax.mk_exists (source, equation))
    end handle HOL_ERR _ =>
      raise Refute_ModelFinder_Util.NOT_SUPPORTED
        "set comprehension GSPEC has unsupported type"

  val unfold_max_depth = 255
  val def_inline_threshold_for_booleans = 60
  val def_inline_threshold_for_non_booleans = 20

  (* Provably-empty escape for the [min$@] guard: [~(?x. P x)] is decided
     by [DECIDE], a fixed terminating procedure, not a wall-clock search;
     failure -- including a predicate outside its decidable fragment --
     keeps the guard, so incompleteness here is safe by construction.

     Cost tracks case-splitting, not size: a case-splitting arithmetic
     generator (subtraction, PRE, DIV, MOD, MIN, MAX, EXP, a numeral-typed
     COND, a non-numeral [*]) makes [DECIDE] combinatorial, e.g.
     [j = (a1-b1)+...+(a10-b10)] (size 82, 12.5s), while a larger,
     generator-free predicate stays cheap, e.g. a 13-clause linear
     conjunction of order comparisons (size 206, 0.17s).  So
     [choice_predicate_cheap_fragment] rejects every such generator and
     every quantifier before size is even considered.

     Three gates run before [DECIDE] ever does: the fragment check; a
     size ceiling on top of it; and a per-context cap on the number of
     distinct predicates [DECIDE] is called on, bounding one Refute call's
     total escape cost by a constant independent of problem size.
     Declining any gate keeps the guard.  Memoised per predicate
     ([Term.aconv]): a harvested axiom's predicate can recur across many
     specialized occurrences in one call. *)
  val choice_predicate_case_splitting_consts =
    [{Thy = "arithmetic", Name = "-"}, {Thy = "integer", Name = "int_sub"},
     {Thy = "prim_rec", Name = "PRE"},
     {Thy = "arithmetic", Name = "DIV"}, {Thy = "integer", Name = "int_div"},
     {Thy = "arithmetic", Name = "MOD"}, {Thy = "integer", Name = "int_mod"},
     {Thy = "arithmetic", Name = "MIN"}, {Thy = "arithmetic", Name = "MAX"},
     {Thy = "arithmetic", Name = "EXP"}, {Thy = "bool", Name = "COND"}]

  fun choice_predicate_bad_subterm term =
    boolSyntax.is_forall term orelse boolSyntax.is_exists term orelse
    boolSyntax.is_exists1 term orelse
    let val (head, args) = boolSyntax.strip_comb term in
      Term.is_const head andalso
      (List.exists (same_key (original_const_key head))
         choice_predicate_case_splitting_consts orelse
       ((same_key (original_const_key head) {Thy = "arithmetic", Name = "*"}
         orelse same_key (original_const_key head)
           {Thy = "integer", Name = "int_mul"}) andalso
        (case args of
             [left, right] => not (is_numeral left andalso is_numeral right)
           | _ => true)))
    end

  fun choice_predicate_cheap_fragment predicate =
    not (Lib.can (HolKernel.find_term choice_predicate_bad_subterm) predicate)

  (* [?x. P x] for a choice predicate.  [s_betapply], not a bare
     [Term.mk_comb]: an un-beta-reduced redex leaves [DECIDE]'s fragment,
     silently disabling the escape. *)
  fun choice_predicate_nonempty predicate =
    let
      val (domain_ty, _) = Type.dom_rng (Term.type_of predicate)
      val witness = Term.variant (Term.all_vars predicate)
        (Term.mk_var ("x", domain_ty))
    in
      boolSyntax.mk_exists (witness, s_betapply (predicate, witness))
    end

  val choice_predicate_decide_budget = 120
  val choice_predicate_decide_attempt_cap = 32

  fun choice_predicate_provably_empty
        ({choice_empty_cache, choice_predicate_attempts, ...} : mf_context)
        predicate =
    case Redblackmap.peek (!choice_empty_cache, predicate) of
        SOME cached => cached
      | NONE =>
          let
            val eligible =
              choice_predicate_cheap_fragment predicate andalso
              Term.term_size predicate <= choice_predicate_decide_budget
              andalso
              !choice_predicate_attempts < choice_predicate_decide_attempt_cap
            val result =
              eligible andalso
              (choice_predicate_attempts := !choice_predicate_attempts + 1;
               (* Built here, so an ineligible or already-cached
                  predicate never pays for it. *)
               Lib.can bossLib.DECIDE
                 (boolSyntax.mk_neg (choice_predicate_nonempty predicate)))
          in
            choice_empty_cache :=
              Redblackmap.insert (!choice_empty_cache, predicate, result);
            result
          end

  (* [dimindex(:N)] and [dimword(:N)] at a numeral
     type [:N] are the numerals [N] and [2 ** N], read by the kernel
     conversion before any definition is unfolded.  Unfolded, [dimword] would
     become the cardinality of the universe of [:N], which is a carrier of [N]
     atoms. *)
  fun numeral_type_size candidate =
    case Lib.total boolSyntax.dest_strip_comb candidate of
        SOME (name, [_]) =>
          if name = "fcp$dimindex" orelse name = "words$dimword" then
            Option.map (boolSyntax.rhs o Thm.concl)
              (Lib.total wordsLib.SIZES_CONV candidate)
          else NONE
      | _ => NONE

  fun unfold_defs_in_term
        (context as {total_consts, whack_weakening, lookups, ...}
           : mf_context) term =
    let
      val {case_info, whacked, replacement, ...} = !lookups
      fun retyped_frac_constant candidate =
        Term.is_var candidate andalso
        Option.isSome (frac_target_for_constant candidate)
      fun process_args depth arguments = map (do_term depth) arguments
      and do_term depth candidate =
        if is_numeral candidate then candidate
        else if Option.isSome (numeral_type_size candidate) then
          valOf (numeral_type_size candidate)
        else if Term.is_abs candidate then
          let val (variable, body) = Term.dest_abs candidate
          in Term.mk_abs (variable, do_term depth body) end
        else if Term.is_comb candidate then
          let val (head, arguments) = HolKernel.strip_comb candidate
          in
            if Term.is_const head orelse retyped_frac_constant head then
              do_const depth head arguments
            else
              s_betapplys (do_term depth head,
                process_args depth arguments)
          end
        else if Term.is_const candidate orelse
                retyped_frac_constant candidate then
          do_const depth candidate []
        else if whacked candidate then
          (whack_weakening := true;
           unknown_value (Term.type_of candidate))
        else candidate
      and do_const depth constant arguments =
        let
          val key = const_key constant
          fun ordinary () =
            case unencoded_word_op constant of
                SOME name =>
                  (* An unknown value of the
                     application's type, with the constant named. *)
                  (note_unknown_op context name;
                   unknown_value
                     (Term.type_of (Term.list_mk_comb (constant, arguments))))
              | NONE =>
            if same_key key {Thy = "relation", Name = "RTC"} orelse
               same_key key {Thy = "relation", Name = "RC"} then
              (* RTC is itself a Hol_reln predicate and RC has ordinary
                 equational simplifications; both would normally be
                 preserved.  Their pinned refute_unfold entries
                 intentionally take precedence so the star trick and direct
                 RTC terms reach native TC/Closure. *)
              (case def_of_const_ext context constant of
                   SOME (_, definition) =>
                     if depth >= unfold_max_depth then
                       raise Refute_ModelFinder_Util.TOO_LARGE
                         ("Refute_ModelFinder_HOL.unfold_defs_in_term",
                          "too many nested relation closure definitions")
                     else
                       do_term (depth + 1)
                         (s_betapplys (definition, arguments))
                 | NONE => Term.list_mk_comb
                     (constant, process_args depth arguments))
            else if is_never_unfold_const constant then
              Term.list_mk_comb (constant, process_args depth arguments)
            else
              case case_info constant of
                  SOME (constructor_count, scrutinee_index) =>
                    let val needed = constructor_count + 1
                    in
                      if length arguments < needed then
                        do_term depth (eta_expand
                          (Term.list_mk_comb (constant, arguments))
                          (needed - length arguments))
                      else
                        let
                          val case_arguments = List.take (arguments, needed)
                          val scrutinee = do_term depth
                            (List.nth (case_arguments, scrutinee_index))
                          val functions =
                            Util.remove_nth scrutinee_index case_arguments
                          val rest = List.drop (arguments, needed)
                          val data_ty = Term.type_of scrutinee
                          val full = Term.list_mk_comb
                            (constant, case_arguments)
                          val result_ty = Term.type_of full
                          val value = optimized_case_value context data_ty
                            result_ty functions scrutinee
                        in
                          do_term depth
                            (s_betapplys (value, process_args depth rest))
                        end
                    end
                | NONE =>
                    (case quotient_for_abs constant of
                         SOME {qty, rty, ...} =>
                           let
                             val representation = Term.mk_var ("r", rty)
                             val body = Term.mk_comb
                               (quot_constructor rty qty,
                                Term.mk_comb
                                  (quot_normal_for_type qty rty,
                                   representation))
                           in
                             do_term depth (s_betapplys
                               (Term.mk_abs (representation, body),
                                arguments))
                           end
                       | NONE =>
                         (case quotient_for_rep constant of
                              SOME {qty, rty, ...} =>
                                do_term depth (s_betapplys
                                  (selector_term_for_constructor
                                     (quot_constructor rty qty) 0,
                                   arguments))
                            | NONE =>
                         (case quotient_class_abs_for constant of
                              SOME {qty, rty, ...} =>
                                let
                                  val set = Term.mk_var
                                    ("S", Type.-->(rty, Type.bool))
                                  val choice = Term.mk_thy_const
                                    {Thy = "min", Name = "@",
                                     Ty = Type.-->
                                       (Type.-->(rty, Type.bool), rty)}
                                  val body = Term.mk_comb
                                    (quot_constructor rty qty,
                                     Term.mk_comb
                                       (quot_normal_for_type qty rty,
                                        Term.mk_comb (choice, set)))
                                in
                                  do_term depth (s_betapplys
                                    (Term.mk_abs (set, body), arguments))
                                end
                            | NONE =>
                         (case quotient_class_rep_for constant of
                              SOME {qty, rty, ...} =>
                                let
                                  val abstract = Term.mk_var ("a", qty)
                                  val representation = Term.mk_var ("r", rty)
                                  val selected = Term.mk_comb
                                    (selector_term_for_constructor
                                       (quot_constructor rty qty) 0,
                                     abstract)
                                  val body = Term.list_mk_comb
                                    (quotient_relation_for_type qty,
                                     [selected, representation])
                                in
                                  do_term depth (s_betapplys
                                    (Term.mk_abs (abstract,
                                       Term.mk_abs (representation, body)),
                                     arguments))
                                end
                            | NONE =>
                         (case typedef_for_rep constant of
                              SOME {abs, rty, ...} =>
                                do_term depth (s_betapplys
                                  (selector_term_for_constructor abs 0,
                                   arguments))
                            | NONE =>
                    if is_constr constant then
                      Term.list_mk_comb
                        (constant, process_args depth arguments)
                    else if is_stale_constr constant then
                      raise Refute_ModelFinder_Util.NOT_SUPPORTED
                        ("(non-co)constructors of codatatypes (\"" ^
                         raw_constructor_name constant ^ "\")")
                    else if is_record_get context constant then
                      if null arguments then
                        do_term depth (eta_expand constant 1)
                      else
                        s_betapplys
                          (optimized_record_get context constant
                             (do_term depth (hd arguments)),
                           process_args depth (tl arguments))
                    else if is_record_update context constant then
                      if length arguments < 2 then
                        do_term depth
                          (eta_expand (Term.list_mk_comb
                             (constant, arguments)) (2 - length arguments))
                      else
                        s_betapplys
                          (optimized_record_update context constant
                             (do_term depth (hd arguments))
                             (do_term depth (List.nth (arguments, 1))),
                           process_args depth (List.drop (arguments, 2)))
                    else if is_equational_fun context constant orelse
                            is_choice_spec_fun context constant then
                      Term.list_mk_comb
                        (constant, process_args depth arguments)
                    else
                      case def_info_of_const context constant of
                          SOME (force, definition, size) =>
                            if depth >= unfold_max_depth then
                              raise Refute_ModelFinder_Util.TOO_LARGE
                                ("Refute_ModelFinder_HOL.unfold_defs_in_term",
                                 "too many nested definitions")
                            else
                              let
                                val threshold =
                                  if is_boolean_type
                                       (constructor_result_type constant)
                                     andalso total_consts <> SOME true then
                                    def_inline_threshold_for_booleans
                                  else
                                    def_inline_threshold_for_non_booleans
                              in
                                if not force andalso size > threshold then
                                  Term.list_mk_comb (constant,
                                    process_args depth arguments)
                                else
                                  do_term (depth + 1)
                                    (s_betapplys (definition, arguments))
                              end
                        | NONE => Term.list_mk_comb
                            (constant, process_args depth arguments))))))
        in
          if whacked constant then
            (whack_weakening := true;
             unknown_value (Term.type_of
               (Term.list_mk_comb (constant, arguments))))
          else if same_key key {Thy = "bool", Name = "LET"} orelse
                  same_key key
                    {Thy = "bool", Name = "literal_case"} then
            (case arguments of
                 function :: argument :: rest =>
                   s_betapplys
                     (do_term depth
                        (s_betapply (do_term depth function,
                           do_term depth argument)),
                      process_args depth rest)
               | _ => ordinary ())
          else if same_key key {Thy = "pred_set", Name = "GSPEC"} then
            (case arguments of
                 function :: rest =>
                   s_betapplys (do_term depth
                     (gspec_expansion (do_term depth function)),
                     process_args depth rest)
               | [] => do_term depth (eta_expand constant 1))
          else if same_key key {Thy = "min", Name = "@"} then
            (* Every occurrence of [$@ P], in the goal and in every axiom
               (add_axiom feeds each through this pass), reads as
               [if definite (P c) \/ sound_definite (~?x. P x) then c
               else unknown] for [c = $@ P], unless [~?x. P x] is a HOL
               theorem, where HOL leaves [$@ P] unspecified.  The markers
               (refuteScript.sml) hold where their argument is definitely
               true in the model; the guard is true in every extension that
               gives [$@] its real meaning (README, "Hilbert
               choice").  Emptiness is read soundly in both problems: no
               witness among the atoms is not an empty predicate.  The [c]
               inside the guard is not walked again. *)
            (case arguments of
                 predicate :: rest =>
                   let
                     val predicate' = do_term depth predicate
                     val choice = Term.mk_comb (constant, predicate')
                     val applied =
                       s_betapplys (choice, process_args depth rest)
                     val guard = boolSyntax.mk_disj
                       (mk_marker "definite"
                          (s_betapply (predicate', choice)),
                        mk_marker "sound_definite" (boolSyntax.mk_neg
                          (choice_predicate_nonempty predicate')))
                   in
                     if choice_predicate_provably_empty context predicate
                     then applied
                     else boolSyntax.mk_cond (guard, applied,
                       unknown_value (Term.type_of applied))
                   end
               | [] => do_term depth (eta_expand constant 1))
          else
            (* An ersatz entry names a surrogate the model finder can
               encode, substituted for a constant it cannot.  Each row's
               stored argument says why the surrogate's definite values
               are the original's (builtin_ersatz, README "Replacement
               rows"). *)
            case replacement constant of
                SOME replacement =>
                  if depth >= unfold_max_depth then
                    raise Refute_ModelFinder_Util.TOO_LARGE
                      ("Refute_ModelFinder_HOL.unfold_defs_in_term",
                       "too many nested replacements")
                  else
                    do_const (depth + 1) replacement arguments
              | NONE => ordinary ()
        end
    in
      do_term 0 term
    end

  (* the tables and axiom list of a call, kept *)
  type context_fields =
    {tables : tables,
     nondefs : term list, nondef_table : const_table}

  val context_fields_key : context_fields Refute_Core.call_key =
    Refute_Core.call_key ()

  (* kept across calls, see [make_tables] *)
  val context_fields_cache : context_fields theory_cache =
    Refute_Session.state "context_fields_cache" NONE

  (* The tables depend on the theory alone, not on registrations, so one
     build serves every context of a call, harvest restarts included. *)
  fun empty_context_fields () =
    Refute_Core.call_memo context_fields_key (fn () =>
      cached_over_theory context_fields_cache (fn () =>
        let
          val tables = make_tables ()
          val nondefs = nondefs_over_theory ()
        in
          {tables = tables, nondefs = nondefs,
           nondef_table = const_nondef_table nondefs}
        end))

  (* The registries the unfolding asks about per
     constant occurrence, each enumerated once, here, into a table, and the
     definition of a constant instance looked up once and kept. *)
  fun indexed_lookups
        (counts as {definitions, registry_scans, ...} : lookup_counts)
        def_tables case_names whacks ersatz_table : lookups =
    let
      val case_index =
        (tick registry_scans;
         List.foldl (fn ((key, info), index) =>
           if KNametab.defined index key then index
           else KNametab.update (key, info) index)
           KNametab.empty case_names)
      (* A constant is whacked by a constant of the same name and a type
         that matches; any other term by an alpha-equivalent one. *)
      val (constant_whacks, other_whacks) =
        (tick registry_scans; List.partition Term.is_const whacks)
      val whack_index =
        List.foldl (fn (pattern, index) =>
          let val {Thy, Name, ...} = Term.dest_thy_const pattern
          in KNametab.cons_list ({Thy = Thy, Name = Name}, pattern) index end)
          KNametab.empty constant_whacks
      fun whacked candidate =
        case Lib.total Term.dest_thy_const candidate of
            SOME {Thy, Name, ...} =>
              List.exists (fn pattern =>
                type_matches_unboxed
                  (Term.type_of pattern, Term.type_of candidate))
                (KNametab.lookup_list whack_index {Thy = Thy, Name = Name})
          | NONE =>
              List.exists (fn pattern => Term.aconv pattern candidate)
                other_whacks
      val (replacement, ersatz_call) =
        ersatz_lookups counts ersatz_table
      val (record_get, record_update) = record_field_indexes counts
      val definition_memo = ref (Redblackmap.mkDict Term.compare)
      fun definition constant =
        case Redblackmap.peek (!definition_memo, constant) of
            SOME answer => answer
          | NONE =>
              let
                val _ = tick definitions
                val answer =
                  Option.map (fn (force, definition) =>
                    (force, definition, Term.term_size definition))
                    (raw_def_of_const_ext def_tables constant)
              in
                definition_memo :=
                  Redblackmap.insert (!definition_memo, constant, answer);
                answer
              end
    in
      {case_info = fn constant => KNametab.lookup case_index (const_key
        constant),
       whacked = whacked, replacement = replacement,
       ersatz_call = ersatz_call, record_get = record_get,
       record_update = record_update, definition = definition}
    end

  (* A user clause set replaces a constant's definition if every clause of
     its theorems is an equation, conditional or not, with a definable
     constant at its head, patterns an assignment can test, and no variable
     outside its left side: the clauses become the constant's assignment,
     unknown where none applies (Refute_ModelFinder_Assign).  A theorem with
     a clause that is not leaves out every clause of its theorem and of each
     constant that theorem keys or mentions.  Registrations decide it, so it
     is made per call rather than with the theory's tables. *)
  fun is_definable_head registered_cases head =
    Term.is_const head andalso
    not (is_built_in_const head orelse is_never_unfold_const head orelse
         is_nonfree_constr head orelse is_descr head orelse
         is_named_const {Thy = "pred_set", Name = "GSPEC"} head orelse
         Option.isSome (unencoded_word_op head) orelse
         List.exists (fn (key, _) => same_key key (const_key head))
           registered_cases)

  fun destructible_constructor term =
    let
      val (head, arguments) = HolKernel.strip_comb term
      val constructor =
        is_constr head orelse is_pair_constructor head orelse
        is_suc_constructor head
    in
      if constructor andalso
         length arguments = length (constructor_arg_types head) then
        SOME (head, arguments)
      else
        NONE
    end handle HOL_ERR _ => NONE

  fun is_clause_pattern pattern =
    Term.is_var pattern orelse null (Term.free_vars pattern) orelse
    (case destructible_constructor pattern of
         SOME (_, arguments) => List.all is_clause_pattern arguments
       | NONE => false)

  fun is_user_clause registered_cases prop =
    let
      val (premises, conclusion) =
        boolSyntax.strip_imp_only (#2 (boolSyntax.strip_forall prop))
    in
      case Lib.total boolSyntax.dest_eq conclusion of
          SOME (left, right) =>
            let val (head, arguments) = HolKernel.strip_comb left
            in
              is_definable_head registered_cases head andalso
              List.all is_clause_pattern arguments andalso
              List.all (fn variable => Term.free_in variable left)
                (Term.free_varsl (right :: premises))
            end
        | NONE => false
    end

  val reported_clauses : (string * term) list ref = ref []

  fun report_unused label reason prop =
    if not (Refute_Core.Private.enabled 1 andalso !Feedback.emit_MESG)
       orelse
       List.exists (fn (l, p) => l = label andalso Term.aconv p prop)
         (!reported_clauses)
    then ()
    else
      (Refute_Core.Private.say 1
         (label ^ " clause" ^
          (let val head = term_under_def prop
           in if Term.is_const head then " of " ^ Parse.term_to_string head
              else ""
           end) ^ " is not used: " ^
          reason ^ ": " ^ Parse.term_to_string prop ^ "\n");
       reported_clauses := (label, prop) :: !reported_clauses)

  fun clause_key prop = #1 (pair_for_prop prop)


  (* A rejected theorem takes with it every definable constant it mentions,
     whatever the shape of the clause that speaks of it. *)
  fun rejected_keys registered_cases usable theorems =
    List.concat (map (fn (kept, dropped) =>
      if null dropped andalso List.all usable kept then []
      else
        map clause_key kept @
        map const_key (List.concat (map (HolKernel.find_terms
          (is_definable_head registered_cases)) (kept @ dropped)))) theorems)

  fun usable_user_clauses label usable rejected_keys theorems =
    let
      fun rejected prop =
        List.exists (same_key (clause_key prop)) rejected_keys
      val props = List.concat (map #1 theorems)
    in
      List.app (fn prop =>
        if not (rejected prop) then ()
        else report_unused label
          (if usable prop then
             "another clause of its theorem or of its constant is not an \
             \equation for a definable constant, or a rejected theorem \
             \mentions its constant"
           else "not an equation for a definable constant over the \
                \variables of its left side, so no clause of its theorem is \
                \used") prop) props;
      List.app (report_unused label
        "no constant to key it on, so no clause of its theorem is used")
        (List.concat (map #2 theorems));
      List.filter (not o rejected) props
    end

  val user_tables_key : (const_table * const_table) Refute_Core.call_key =
    Refute_Core.call_key ()

  fun user_tables registered_cases user_simp_table refute_simp_props
                  refute_psimp_props =
    Refute_Core.call_memo user_tables_key (fn () =>
      let
        val usable = is_user_clause registered_cases
        (* A constant's clauses go together whichever attribute holds them:
           a [refute_simp] clause left beside a rejected [refute_psimp] one
           would replace the definition on its own. *)
        val rejected =
          rejected_keys registered_cases usable refute_simp_props @
          rejected_keys registered_cases usable refute_psimp_props
        val simps =
          usable_user_clauses "refute_simp" usable rejected refute_simp_props
        val psimps =
          usable_user_clauses "refute_psimp" usable rejected
            refute_psimp_props
        (* A refute_simp restatement replaces, rather than supplements, the
           DefnBase equations for its head constant: Isabelle's
           [nitpick_simp del].  Retaining an old SUC-pattern clause would
           make may_use_binary_ints reject the whole definition despite
           the Suc-free restatement. *)
        val simp_table = KNametab.fold (fn (key, clauses) =>
          KNametab.update (key, clauses)) (def_table_for simps)
          user_simp_table
      in
        (simp_table, def_table_for psimps)
      end)

  fun make_context (mf : Refute_Core.mf_config) evals =
    let
      val {tables = {def_tables, user_simp_table, refute_simp_props,
                     refute_psimp_props, choice_spec_table},
           nondefs, nondef_table} = empty_context_fields ()
      val registered_cases = case_names ()
      (* [pair_CASE] compiles like a datatype case but stays an admissible
         head of user theorems. *)
      val pair_case = const_key pairSyntax.pair_case_tm
      val (simp_table, psimp_table) =
        user_tables
          (List.filter (fn (key, _) => not (same_key key pair_case))
             registered_cases)
          user_simp_table refute_simp_props refute_psimp_props
      val max_bisim_depth = List.foldl Int.max (~1) (#bisim_depth mf)
      val ersatz_table = current_ersatz_table ()
      val counts = {definitions = ref 0, registry_scans = ref 0,
                    equational_checks = ref 0}
    in
      (* Mirrors Nitpick's params -> hol_context copy: config fields keep
         the option names (box, wf, ...), context fields hol_context's. *)
      {max_bisim_depth = max_bisim_depth,
       boxes = #box mf,
       wfs = #wf mf,
       user_axioms = #user_axioms mf,
       debug = #debug mf,
       whacks = #whack mf,
       binary_ints = #binary_ints mf,
       destroy_constrs = #destroy_constrs mf,
       specialize = #specialize mf,
       star_linear_preds = #star_linear_preds mf,
       total_consts = #total_consts mf,
       needs = #need mf,
       tac_timeout = Time.fromReal (#tac_timeout mf),
       evals = evals,
       case_names = registered_cases,
       def_tables = def_tables,
       nondef_table = nondef_table,
       nondefs = nondefs,
       simp_table = ref simp_table,
       psimp_table = psimp_table,
       choice_spec_table = choice_spec_table,
       intro_table = ref KNametab.empty,
       case_table = ref KNametab.empty,
       fixpoint_cache = ref KNametab.empty,
       iterator_table = ref [],
       ersatz_table = ersatz_table,
       whack_weakening = ref false,
       fixpoint_checks = ref [],
       underdetermined = ref [],
       unsent_constants = ref [],
       choice_empty_cache = ref (Redblackmap.mkDict Term.compare),
       choice_predicate_attempts = ref 0,
       prefix_origins = ref [],
       skolems = ref [],
       special_funs = ref {entries = [], count = 0,
                           index = Redblackmap.mkDict Term.compare},
       wf_cache = ref {entries = Redblackmap.mkDict Term.compare, next = 0},
       constr_cache = ref (Redblackmap.mkDict Type.compare),
       word_literals = ref [],
       unknown_ops = ref [],
       equational_memo = ref (Redblackmap.mkDict Term.compare),
       counts = counts,
       lookups = ref (indexed_lookups counts def_tables registered_cases
                        (#whack mf) ersatz_table)}
    end

  fun registration_api f x =
    f x handle Refute_RegistrationData.Invalid error => raise HOL_ERR error

  val register_codatatype = registration_api register_codatatype
  val register_quotient = registration_api register_quotient
  val register_typedef = registration_api register_typedef
  val register_frac_type = registration_api register_frac_type
  val export_codatatype = registration_api export_codatatype
  val export_typedef = registration_api export_typedef
  val export_quotient = registration_api export_quotient
  val export_registrations = registration_api export_registrations
  val harvest_registrations = registration_api harvest_registrations
end
