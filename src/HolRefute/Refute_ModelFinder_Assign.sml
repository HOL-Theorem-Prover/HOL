structure Refute_ModelFinder_Assign :> Refute_ModelFinder_Assign =
struct
  open HolKernel boolLib

  structure MFH = Refute_ModelFinder_HOL
  structure MFN = Refute_ModelFinder_Names

  datatype pattern = Wild | Con of term * pattern list

  (* [row]: the left side's patterns, for a clause with no premise, no
     repeated variable and no literal; [proper]: per parameter, what the
     variables strictly inside its pattern were bound to, through
     constructors of inductive datatypes only. *)
  type clause =
    {head : term, condition : term, right : term, source : term,
     row : pattern list option, proper : term list list}

  exception Unusable

  fun inductive_step constructor =
    MFH.is_pair_constructor constructor orelse
    MFH.is_suc_constructor constructor orelse
    MFH.is_datatype_constructor constructor

  datatype mode = Exact | Compat | Within

  val modes = [(Exact, "assign"), (Compat, "assign_compat"),
               (Within, "assign_within")]

  fun mk_assign mode term =
    let val ty = type_of term
    in
      mk_comb (mk_thy_const {Thy = "refute", Name = assoc mode modes,
                             Ty = ty --> ty}, term)
    end

  fun dest_assign term =
    case total dest_comb term of
        SOME (function, argument) =>
          Option.map (fn (mode, _) => (mode, argument))
            (List.find (fn (_, Name) =>
               MFH.is_named_const {Thy = "refute", Name = Name} function)
               modes)
      | NONE => NONE

  fun mem term terms = List.exists (aconv term) terms

  (* An abstraction's body, its bound variable renamed apart from every
     other variable. *)
  fun opened abstraction =
    let val (variable, body) = dest_abs abstraction
    in subst [variable |-> genvar (type_of variable)] body end

  fun conjoin terms =
    case List.filter (not o aconv T) terms of
        [] => T
      | useful => list_mk_conj useful

  fun split_clause clause =
    let
      val (variables, body) = strip_forall clause
      val (premises, conclusion) = strip_imp_only body
      val (left, right) = dest_eq conclusion
      val (head, arguments) = strip_comb left
    in
      (variables, premises, head, arguments, right)
    end

  fun clause_arity clause = length (#4 (split_clause clause))

  fun parameters head arity =
    Lib.mapi (fn index => fn ty => MFN.mk_param_var index ty)
      (List.take (#1 (strip_fun (type_of head)), arity))

  fun clause_of context schematic arity clause =
    let
      val (variables, premises, head, arguments, right) = split_clause clause
      val missing = List.drop (#1 (strip_fun (type_of head)), length arguments)
      val extra = List.take (missing, arity - length arguments)
      val extras = List.foldl (fn (ty, made) =>
        made @ [variant (made @ all_vars clause) (mk_var ("x", ty))]) [] extra
      (* Preprocessing leaves a clause's schematic variables free. *)
      val clause_vars =
        variables @ extras @ List.filter schematic (free_vars clause)
      val params = parameters head arity
      fun match descends (pattern, value) (bound, tests, proper, pure) =
        if mem pattern clause_vars then
          case List.find (aconv pattern o #1) bound of
              SOME (_, previous) =>
                ((bound, tests @ [mk_eq (value, previous)], proper, false),
                 Wild)
            | NONE =>
                (((pattern, value) :: bound, tests,
                  if descends = SOME true then value :: proper else proper,
                  pure), Wild)
        else
          case MFH.destructible_constructor pattern of
              SOME (constructor, subpatterns) =>
                let
                  val test = MFH.discriminate_value context constructor value
                  fun step ((index, subpattern), (state, made)) =
                    let
                      val selected = MFH.select_nth_constr_arg context
                        constructor value index (type_of subpattern)
                      val (state', made') =
                        match (SOME (getOpt (descends, true) andalso
                                     inductive_step constructor))
                          (subpattern, selected) state
                    in
                      (state', made @ [made'])
                    end
                  val (state', subrows) =
                    List.foldl step
                      ((bound, tests @ [test], proper, pure), [])
                      (Lib.enumerate 0 subpatterns)
                in
                  (state', Con (constructor, subrows))
                end
            | NONE =>
                if List.exists (fn variable => free_in variable pattern)
                     clause_vars then raise Unusable
                else ((bound, tests @ [mk_eq (value, pattern)], proper, false),
                      Wild)
      fun column ((pattern, value), ((bound, tests, _, pure), row,
                                      proper_sets)) =
        let
          val ((bound', tests', proper', pure'), made) =
            match NONE (pattern, value) (bound, tests, [], pure)
        in
          ((bound', tests', [], pure'), row @ [made], proper_sets @ [proper'])
        end
      val ((bound, tests, _, pure), row, proper) =
        List.foldl column (([], [], [], null premises), [], [])
          (ListPair.zip (arguments @ extras, params))
      val substitution =
        map (fn (variable, value) => variable |-> value) bound
      val condition =
        conjoin (tests @ map (subst substitution) premises)
      val right' =
        subst substitution (MFH.s_betapplys (right, extras))
    in
      if List.exists (fn variable =>
           free_in variable condition orelse free_in variable right')
           clause_vars
      then NONE
      else
        SOME {head = head, condition = condition, right = right',
              source = clause, row = if pure then SOME row else NONE,
              proper = proper}
    end
    handle Unusable => NONE
         | HOL_ERR _ => NONE

  (* [num] is interpreted, so the context lists no constructors for it. *)
  fun constructors context ty =
    if ty = numSyntax.num then [numSyntax.zero_tm, numSyntax.suc_tm]
    else MFH.constructors_for context ty

  (* Whether the rows match every tuple of values of [tys]: a column with a
     constructor is split by the constructors of its type, which must be
     known. *)
  fun covers context tys rows =
    case tys of
        [] => not (null rows)
      | ty :: rest =>
          if null rows then false
          else if List.all (fn row => case hd row of Wild => true
                                                   | Con _ => false) rows
          then covers context rest (map tl rows)
          else
            let
              val constructors =
                constructors context ty handle HOL_ERR _ => []
              fun case_of constructor =
                let
                  val argument_tys = MFH.constructor_arg_types constructor
                  fun specialize row =
                    case hd row of
                        Wild => SOME (map (fn _ => Wild) argument_tys @ tl row)
                      | Con (other, subrows) =>
                          if same_const other constructor
                          then SOME (subrows @ tl row) else NONE
                in
                  covers context (argument_tys @ rest)
                    (List.mapPartial specialize rows)
                end
            in
              not (null constructors) andalso List.all case_of constructors
            end

  fun assignment context head arity (clauses : clause list) =
    let
      val params = parameters head arity
      val left = list_mk_comb (head, params)
      (* When the rows match every tuple, the last row's clause takes what
         reaches it, and the clauses after it are never reached. *)
      fun from_last_row ((clause : clause) :: earlier) =
            if Option.isSome (#row clause) then (rev earlier, #right clause)
            else from_last_row earlier
        | from_last_row [] = raise Unusable
      val (chain, final) =
        if covers context (map type_of params) (List.mapPartial #row clauses)
        then from_last_row (rev clauses)
        else (clauses, MFH.unknown_value (type_of left))
      val body = List.foldr (fn ({condition, right, ...}, rest) =>
        if aconv condition T then right else mk_cond (condition, right, rest))
        final chain
    in
      list_mk_forall (params, mk_eq (left, mk_assign Exact body))
    end

  (* The graph *)

  datatype key = Predicate of string | Item of term

  fun key_compare (Predicate a, Predicate b) = String.compare (a, b)
    | key_compare (Predicate _, Item _) = LESS
    | key_compare (Item _, Predicate _) = GREATER
    | key_compare (Item a, Item b) = Term.compare (a, b)

  fun is_helper term =
    case total dest_var term of
        SOME (name, _) =>
          MFN.is_unrolled_name name orelse MFN.is_base_name name orelse
          MFN.is_step_name name orelse MFN.is_ubfp_name name orelse
          MFN.is_lbfp_name name
      | NONE => false

  fun key_of context term =
    if is_helper term orelse
       (is_const term andalso MFH.is_raw_inductive_pred context term)
    then
      let val {Thy, Name} = MFH.original_const_key term
      in Predicate (Thy ^ "$" ^ Name) end
    else Item term

  fun is_fixpoint_head context term =
    case key_of context term of Predicate _ => true | Item _ => false

  type node =
    {key : key, clauses : clause list, properties : term list,
     fixed : term list}

  (* For the structural branch: a component member's assignment, and a call
     between members with what it passes in each column of its callee. *)
  type member =
    {params : term list, columns : int list,
     fixed_param : int -> term option, clauses : clause list,
     fixed : term list}
  type passed = {column : int, proper : int list, chained : int list}
  type call = {caller : int, callee : int, passed : passed list}

  fun components successors count =
    let
      val indices = List.tabulate (count, I)
      val graph = List.foldl (fn (index, graph) =>
        Int_Graph.new_node (index, ()) graph) Int_Graph.empty indices
    in
      Int_Graph.strong_conn (List.foldl (fn (index, graph) =>
        List.foldl (fn (successor, graph) =>
          Int_Graph.add_edge (index, successor) graph) graph
          (successors index)) graph indices)
    end

  (* The edges of one simple cycle among nodes [0, count). *)
  fun cycle_of edges count =
    let
      fun successors node =
        List.mapPartial (fn (from, to) =>
          if from = node then SOME to else NONE) edges
      fun walk component path node =
        if Lib.mem node path then
          let
            val cycle = rev (List.take (path,
              Lib.index (fn other => other = node) path + 1))
          in
            ListPair.zip (cycle, tl cycle @ [node])
          end
        else
          walk component (node :: path)
            (valOf (List.find (fn next => Lib.mem next component)
                      (successors node)))
    in
      case List.find (op =) edges of
          SOME edge => SOME [edge]
        | NONE =>
            case List.find (fn component => length component > 1)
                   (components successors count) of
                SOME (component as first :: _) =>
                  SOME (walk component [] first)
              | _ => NONE
    end

  (* An induction theorem proved by the kernel, with no hypothesis and no
     oracle but the disk marker, is evidence; a cheated one is not. *)
  fun proved theorem =
    null (Thm.hyp theorem) andalso
    (Tag.isEmpty (Thm.tag theorem) orelse Tag.isDisk (Thm.tag theorem))

  fun arity_of predicate = length (#1 (strip_fun (type_of predicate)))

  (* Constructors whose values are distinct and injective alike in HOL and
     in the model. *)
  fun is_free_constructor function =
    is_const function andalso
    (aconv function T orelse aconv function F orelse
     same_const function numSyntax.zero_tm orelse inductive_step function)

  fun free_application term =
    let val (function, arguments) = strip_comb term
    in
      if is_free_constructor function then SOME (function, arguments)
      else NONE
    end

  fun is_free_pattern term =
    is_var term orelse numSyntax.is_numeral term orelse
    can stringSyntax.fromHOLchar term orelse
    (case free_application term of
         SOME (_, arguments) => List.all is_free_pattern arguments
       | NONE => false)

  fun proved_unequal left right =
    null (free_vars left) andalso null (free_vars right) andalso
    (let val theorem = computeLib.EVAL_CONV (mk_eq (left, right))
     in aconv (rhs (concl theorem)) F andalso proved theorem end
     handle HOL_ERR _ => false)

  fun is_refuted guard =
    is_neg guard andalso
    let val equation = dest_neg guard
    in is_eq equation andalso aconv (lhs equation) (rhs equation) end

  (* Two argument lists compared position by position, each side read
     under the bindings so far: NONE on a clash at any position, which
     further bindings cannot undo; else the bindings, unless a pair
     neither binds, matches nor clashes or a binding fails the occurs
     check, which raises [Unusable]. *)
  fun unify bindable pairs =
    let
      fun bindable_var term = is_var term andalso mem term bindable
      fun bind (sigma, unknown) variable term =
        if free_in variable term then (sigma, true)
        else
          (map (fn {redex, residue} =>
             redex |-> subst [variable |-> term] residue) sigma @
           [variable |-> term], unknown)
      fun compare (sigma, unknown) [] = (SOME sigma, unknown)
        | compare (sigma, unknown) ((left, right) :: rest) =
            let
              val left = subst sigma left
              val right = subst sigma right
            in
              if aconv left right then compare (sigma, unknown) rest
              else if bindable_var left then
                compare (bind (sigma, unknown) left right) rest
              else if bindable_var right then
                compare (bind (sigma, unknown) right left) rest
              else
                case (free_application left, free_application right) of
                    (SOME (c1, a1), SOME (c2, a2)) =>
                      if aconv c1 c2 then
                        compare (sigma, unknown)
                          (ListPair.zip (a1, a2) @ rest)
                      else (NONE, unknown)
                  | _ =>
                      if proved_unequal left right then (NONE, unknown)
                      else compare (sigma, true) rest
            end
    in
      case compare ([], false) pairs of
          (NONE, _) => NONE
        | (sigma, false) => sigma
        | (_, true) => raise Unusable
    end

  local
    fun pair_case_conv term =
      let val {pairtm, ...} = pairSyntax.dest_pair_case term
      in
        (REWR_CONV (if pairSyntax.is_pair pairtm then pairTheory.pair_case_thm
                    else pairTheory.pair_CASE_def) THENC
         TRY_CONV (RATOR_CONV BETA_CONV THENC TRY_CONV BETA_CONV)) term
      end
  in
    (* [term] with its pair cases in the clauses' compiled form, by a
       kernel theorem. *)
    fun in_clause_form term =
      if not (can (find_term pairSyntax.is_pair_case) term) then term
      else
        let
          val theorem = QCONV (REDEPTH_CONV pair_case_conv) term
          val replacement = rhs (concl theorem)
        in
          if proved theorem andalso
             List.all (fn variable => free_in variable term)
               (free_vars replacement)
          then replacement else raise Unusable
        end
  end

  (* The equations [e = C s] that [guards] hold through the tool's testers
     at [e]: the tester of C or the negated tester of every other
     constructor of C's datatype; for [SUC] the negated tester of [0]. *)
  fun read_equations context guards e =
    let
      fun holds guard = mem guard guards
      fun equation constructor =
        mk_eq (e, list_mk_comb (constructor,
          Lib.mapi (fn index => fn ty =>
            MFH.select_nth_constr_arg context constructor e index ty)
            (MFH.constructor_arg_types constructor)))
    in
      if type_of e = numSyntax.num then
        if holds (mk_neg (mk_eq (numSyntax.zero_tm, e))) orelse
           holds (mk_neg (mk_eq (e, numSyntax.zero_tm)))
        then [equation numSyntax.suc_tm] else []
      else
        let
          val constructors = MFH.constructors_for context (type_of e)
          fun tested constructor =
            MFH.discriminate_value context constructor e
          fun read constructor =
            (MFH.is_pair_constructor constructor orelse
             MFH.is_datatype_constructor constructor) andalso
            (holds (tested constructor) orelse
             List.all (fn other => same_const other constructor orelse
                         holds (mk_neg (tested other))) constructors)
        in
          map equation (List.filter read constructors)
        end
    end
    handle HOL_ERR _ => []

  (* [theta] extended over [bindable] so that [left] and [right] become
     the same term, with no residue [excluded]. *)
  fun unified excluded bindable theta (left, right) =
    let
      val left = subst theta left
      val right = subst theta right
      val env = Unify.simp_unify_terms
        (List.filter (fn variable => not (mem variable bindable))
           (free_varsl [left, right])) left right
    in
      if List.all (fn {redex, residue} =>
           mem redex bindable andalso not (excluded residue)) env andalso
         aconv (subst env left) (subst env right)
      then
        SOME (map (fn {redex, residue} => redex |-> subst env residue) theta @
              env)
      else NONE
    end
    handle HOL_ERR _ => NONE

  fun follows context theorem keys (members : (term * clause list) list) =
    let
      val ordered = map (fn key =>
        case List.filter (fn (member, _) =>
               let val {Thy, Name, ...} = dest_thy_const member
               in {Thy = Thy, Name = Name} = key end) members of
            [member] => member
          | _ => raise Unusable) keys
      val _ = if length (mk_set keys) = length keys then ()
              else raise Unusable
      val predicates = #1 (strip_forall (concl theorem))
      val _ = if length predicates = length ordered then ()
              else raise Unusable
      fun target (member, _) predicate =
        let val count = length (#1 (strip_fun (type_of predicate)))
        in
          list_mk_fun
            (List.take (#1 (strip_fun (type_of member)), count), bool)
        end
      val theta = Type.match_type
        (list_mk_fun (map type_of predicates, bool))
        (list_mk_fun (ListPair.map (fn (member, predicate) =>
           target member predicate) (ordered, predicates), bool))
      val predicate_tyvars =
        List.concat (map (type_vars o type_of) predicates)
      val _ =
        if List.all (fn tv => List.exists (fn other => other = tv)
             predicate_tyvars) (type_vars_in_term (concl theorem))
        then () else raise Unusable
      val instantiated = inst theta (concl theorem)
      val (predicates, matrix) = strip_forall instantiated
      val member_terms = map #1 ordered
      val used = ref (predicates @ all_vars matrix @
        List.concat (map (fn (_, clauses) =>
          List.concat (map (all_vars o #source) clauses)) ordered))
      fun apart term =
        if is_comb term then mk_comb (apart (rator term), apart (rand term))
        else if is_abs term then
          let
            val (bound, body) = dest_abs term
            val fresh = variant (!used) bound
          in
            used := fresh :: !used;
            mk_abs (fresh, apart (subst [bound |-> fresh] body))
          end
        else term
      val (antecedent, conclusion) = dest_imp (apart matrix)
      fun pair_variables term =
        if is_var term then [term]
        else
          let val (first, second) = pairSyntax.dest_pair term
          in pair_variables first @ pair_variables second end
      fun concluded conjunct =
        let
          val (variables, body) = strip_forall conjunct
          val (head, arguments) = strip_comb body
          val occurring = List.concat (map pair_variables arguments)
        in
          if mem head predicates andalso
             length arguments = arity_of head andalso
             length occurring = length variables andalso
             List.all (fn variable => mem variable occurring) variables
          then head else raise Unusable
        end
      val heads = map concluded (strip_conj conclusion)
      val _ = if length heads = length predicates andalso
                 List.all (fn predicate => mem predicate heads) predicates
              then () else raise Unusable
      fun is_member term = mem term member_terms
      fun mentions_member term = can (find_term is_member) term
      fun mentions_predicate term =
        List.exists (fn predicate => free_in predicate term) predicates
      fun predicate_application term =
        let val (head, arguments) = strip_comb term
        in
          if mem head predicates andalso
             not (List.exists mentions_predicate arguments)
          then (head, arguments) else raise Unusable
        end
      fun parse_hypothesis hypothesis =
        let
          val (bound, inner) = strip_forall hypothesis
          val (guards, conclusion) = strip_imp_only inner
          val guards = List.concat (map strip_conj guards)
          val _ = if List.exists mentions_predicate guards then raise Unusable
                  else ()
        in
          (bound, guards, predicate_application conclusion)
        end
      fun parse_step step =
        let
          val (variables, inner) = strip_forall step
          val (hypotheses, conclusion) =
            if is_imp_only inner then
              let val (left, right) = dest_imp inner
              in (map parse_hypothesis (strip_conj left), right) end
            else ([], inner)
          val (head, patterns) = predicate_application conclusion
        in
          if List.all is_free_pattern patterns
          then (variables, hypotheses, (head, patterns)) else raise Unusable
        end
      val steps = map parse_step (strip_conj antecedent)
      fun predicate_of member =
        #2 (valOf (List.find (aconv member o #1)
          (ListPair.zip (member_terms, predicates))))
      fun clause_follows member ({source, ...} : clause) =
        let
          val (_, premises, _, arguments, right) = split_clause source
          val predicate = predicate_of member
          val clause_variables = free_varsl (right :: premises @ arguments)
          fun walk guards term =
            if is_cond term then
              let val (test, yes, no) = dest_cond term
              in
                walk guards test @ walk (strip_conj test @ guards) yes @
                walk (mk_neg test :: guards) no
              end
            else if is_imp_only term then
              let val (antecedent, consequent) = dest_imp term
              in
                walk guards antecedent @
                walk (strip_conj antecedent @ guards) consequent
              end
            else
              let val (function, call_arguments) = strip_comb term
              in
                if is_member function then
                  if length call_arguments =
                     arity_of (predicate_of function)
                  then
                    (function, call_arguments, guards) ::
                    List.concat (map (walk guards) call_arguments)
                  else raise Unusable
                else
                  (if is_abs function then walk guards (opened function)
                   else []) @
                  List.concat (map (walk guards) call_arguments)
              end
          fun tie (variables, hypotheses, (head, patterns)) =
            not (aconv head predicate) orelse
            length patterns = length arguments andalso
            case unify (variables @ clause_variables)
                   (ListPair.zip (patterns, arguments)) of
                NONE => true
              | SOME sigma =>
                  let
                    val premises = map (subst sigma) premises
                    val conditions = List.concat (map strip_conj premises)
                    fun hypothesis_covers (callee, call_arguments, allowed)
                          (bound, hyp_guards, (hyp_head, hyp_arguments)) =
                      aconv hyp_head (predicate_of callee) andalso
                      let
                        val originals = map (subst sigma) hyp_arguments
                        val pattern =
                          list_mk_comb (hyp_head, map in_clause_form originals)
                        val (call_subst, call_types) = match_terml []
                          (HOLset.addList (empty_varset,
                             List.filter (fn variable =>
                               not (mem variable bound)) (free_vars pattern)))
                          pattern (list_mk_comb (hyp_head, call_arguments))
                        val guards =
                          map (subst call_subst o subst sigma) hyp_guards
                        val unfixed = List.filter (fn variable =>
                          not (List.exists (aconv variable o #redex)
                                 call_subst)) bound
                        val solve = unified mentions_member unfixed
                        fun ground term =
                          not (List.exists (fn variable =>
                                 free_in variable term) unfixed)
                        (* A guard, in the clauses' form once instantiated,
                           holds as [t = t], as one of [allowed] or as an
                           equation they hold by a tester. *)
                        fun options theta guard =
                          let val guard = in_clause_form (subst theta guard)
                          in
                            (if is_eq guard then
                               (lhs guard, rhs guard) ::
                               (if ground (lhs guard) andalso
                                   not (mentions_member (lhs guard))
                                then map (fn equation => (guard, equation))
                                       (read_equations context allowed
                                          (lhs guard))
                                else [])
                             else []) @
                            map (fn guard' => (guard, guard')) allowed
                          end
                        (* One instance of the unfixed variables for every
                           guard: ground guards first, then each order. *)
                        fun discharged theta [] = true
                          | discharged theta guards =
                              case List.partition (ground o subst theta)
                                     guards of
                                  (first :: rest, others) =>
                                    Option.isSome (Lib.get_first
                                      (fn pair => solve theta pair)
                                      (options theta first)) andalso
                                    discharged theta (rest @ others)
                                | ([], others) =>
                                    List.exists (fn index =>
                                      let
                                        val rest =
                                          List.take (others, index) @
                                          List.drop (others, index + 1)
                                      in
                                        List.exists (fn pair =>
                                          case solve theta pair of
                                              SOME theta' =>
                                                discharged theta' rest
                                            | NONE => false)
                                          (options theta
                                             (List.nth (others, index)))
                                      end) (List.tabulate (length others, I))
                      in
                        null call_types andalso
                        not (List.exists mentions_member
                               (call_arguments @
                                map (subst call_subst) originals @ guards))
                        andalso discharged [] guards
                      end handle HOL_ERR _ => false
                    fun tested guard =
                      let
                        val guard = if is_neg guard then dest_neg guard
                                    else guard
                      in
                        if is_eq guard then [lhs guard, rhs guard]
                        else if is_comb guard then [rand guard] else []
                      end
                    (* A call's guards, with the equations they hold by a
                       tester at each member-free term they test. *)
                    fun covered (callee, call_arguments, guards) =
                      let
                        val allowed = conditions @ guards
                        val read =
                          List.concat (map (read_equations context allowed)
                            (List.filter (not o mentions_member)
                               (List.concat (map tested allowed))))
                      in
                        List.exists is_refuted allowed orelse
                        List.exists
                          (hypothesis_covers
                             (callee, call_arguments, allowed @ read))
                          hypotheses
                      end
                  in
                    List.all covered
                      (List.concat (map (walk []) premises) @
                       walk [] (subst sigma right))
                  end
        in
          not (List.exists mentions_member arguments) andalso
          List.all tie steps
        end
    in
      List.all (fn (member, clauses) =>
        not (null clauses) andalso List.all (clause_follows member) clauses)
        ordered
    end

  datatype induction = Evidence | Schematic | NoEvidence

  (* Branch 3: one registered induction theorem whose steps the clauses
     follow call by call. *)
  fun induction context members =
    case DefnBase.lookup_indn (#1 (hd members)) of
        NONE => NoEvidence
      | SOME (theorem, keys) =>
          if not (null (free_vars (concl theorem))) then Schematic
          else if not (proved theorem) orelse
                  length keys <> length members then NoEvidence
          else
            (if follows context theorem keys members then Evidence
             else NoEvidence)
            handle HOL_ERR _ => NoEvidence
            | Unusable => NoEvidence
            | Subscript => NoEvidence

  val max_column_choices = 256

  fun recursion_evidence context {assigned, specifications, copies} =
    let
      val table = ref (Redblackmap.mkDict key_compare)
      val nodes = ref ([] : node list)
      fun node_for term =
        let val key = key_of context term
        in
          case Redblackmap.peek (!table, key) of
              SOME index => index
            | NONE =>
                let val index = length (!nodes)
                in
                  table := Redblackmap.insert (!table, key, index);
                  nodes := !nodes @ [{key = key, clauses = [],
                                      properties = [], fixed = []}];
                  index
                end
        end
      fun update index f =
        nodes := Lib.mapi (fn i => fn node =>
          if i = index then f node else node) (!nodes)
      val _ = List.app (fn (head, clauses) =>
        update (node_for head) (fn {key, clauses = old, properties, fixed} =>
          {key = key, clauses = old @ clauses, properties = properties,
           fixed = fixed})) assigned
      val _ = List.app (fn (constant, props) =>
        update (node_for constant) (fn {key, clauses, properties, fixed} =>
          {key = key, clauses = clauses, properties = properties @ props,
           fixed = fixed})) specifications
      val _ = List.app (fn {copy, fixed = terms, ...} =>
        update (node_for copy) (fn {key, clauses, properties, fixed} =>
          {key = key, clauses = clauses, properties = properties,
           fixed = fixed @ terms})) copies
      val nodes = Vector.fromList (!nodes)
      fun occurrences term =
        List.mapPartial (fn candidate =>
          Redblackmap.peek (!table, key_of context candidate))
          (find_terms (fn candidate => is_const candidate orelse
                                       is_var candidate) term)
      fun successors index =
        let
          val {clauses, properties, fixed, ...} = Vector.sub (nodes, index)
          fun from_property prop =
            let
              val others = List.filter (fn other => other <> index)
                (occurrences prop)
              val conclusion =
                #2 (strip_imp (#2 (strip_forall prop)))
              val self =
                case total dest_eq conclusion of
                    SOME (_, right) => mem_index (occurrences right)
                  | NONE => false
            in
              if self then index :: others else others
            end
          and mem_index found = List.exists (fn other => other = index) found
        in
          List.concat (map (fn {condition, right, ...} : clause =>
            occurrences condition @ occurrences right) clauses) @
          List.concat (map from_property properties) @
          List.concat (map occurrences fixed)
        end
      val successor_table = Vector.tabulate (Vector.length nodes, successors)
      fun member_of members term =
        case Redblackmap.peek (!table, key_of context term) of
            SOME index =>
              if List.exists (fn member => member = index) members
              then SOME index else NONE
          | NONE => NONE
      (* Each member call under [term], with its arguments. *)
      fun member_calls members term =
        let
          val (function, arguments) = strip_comb term
          val inner = List.concat (map (member_calls members) arguments)
        in
          if is_abs function then member_calls members (opened function) @ inner
          else if is_const function orelse is_var function then
            case member_of members function of
                SOME callee => (callee, arguments) :: inner
              | NONE => inner
          else inner
        end
      (* Branch 2: a nonempty chosen set of datatype columns per member.
         Each member call is applied through its callee's chosen columns
         and passes in each a chain of selectors of one of the caller's
         chosen parameters: strict when every chain is proper, flat
         otherwise, the flat calls acyclic. *)
      fun descends members =
        let
          fun assignment index : member =
            case Vector.sub (nodes, index) of
                {key = Item _, clauses = clauses as {head, proper, ...} :: _,
                 properties = [], fixed, ...} =>
                  let
                    val arity = length proper
                    val tys = #1 (strip_fun (type_of head))
                    fun fixed_param column =
                      case map (fn {source, ...} : clause =>
                               let val arguments = #4 (split_clause source)
                               in
                                 if column < length arguments
                                 then List.nth (arguments, column)
                                 else raise Unusable
                               end) clauses of
                          first :: rest =>
                            if is_var first andalso List.all (aconv first) rest
                            then SOME first else NONE
                        | [] => NONE
                      handle Unusable => NONE
                  in
                    {params = parameters head arity,
                     columns = List.filter (fn column =>
                       MFH.is_datatype_type (List.nth (tys, column)))
                       (List.tabulate (arity, I)),
                     fixed_param = fixed_param, clauses = clauses,
                     fixed = fixed}
                  end
              | _ => raise Unusable
          val assigned = map assignment members
          fun columns_of member = #columns (List.nth (assigned, member))
          (* A member call, by caller and callee position, with what it
             passes in each callee column it reaches: the caller's columns
             it passes a chain of selectors of, and of those the columns it
             passes a proper chain of. *)
          fun call caller (chain_of, proper_of) (callee, arguments) : call =
            let val callee = Lib.index (fn member => member = callee) members
            in
              {caller = caller, callee = callee,
               passed = List.mapPartial (fn column =>
                 if column < length arguments then
                   let
                     val argument = List.nth (arguments, column)
                     val proper =
                       List.filter (proper_of argument) (columns_of caller)
                   in
                     SOME {column = column, proper = proper,
                           chained = proper @ List.filter (chain_of argument)
                                       (columns_of caller)}
                   end
                 else NONE) (columns_of callee)}
            end
          fun calls_of (caller, {params, fixed_param, clauses, fixed, ...}
                                : member) =
            List.concat (map (fn {condition, right, proper, ...} : clause =>
              map (call caller
                     (fn argument => fn p =>
                        aconv argument (List.nth (params, p)),
                      fn argument => fn p =>
                        mem argument (List.nth (proper, p))))
                (member_calls members condition @ member_calls members right))
              clauses) @
            (* A fixed term has no clause patterns: its calls are flat. *)
            map (call caller
                   (fn argument => fn p =>
                      case fixed_param p of
                          SOME param => aconv argument param
                        | NONE => false,
                    fn _ => fn _ => false))
              (List.concat (map (member_calls members) fixed))
          val calls = List.concat (map calls_of (Lib.enumerate 0 assigned))
          fun reaches choice ({caller, passed, ...} : call) column
                (select : passed -> int list) =
            case List.find (fn ({column = c, ...} : passed) => c = column)
                   passed of
                SOME entry => List.exists (fn p => Lib.mem p (select entry))
                                (Vector.sub (choice, caller))
              | NONE => false
          fun proper_columns choice (call as {callee, ...} : call) =
            List.filter (fn column => reaches choice call column #proper)
              (Vector.sub (choice, callee))
          fun is_flat choice (call as {callee, ...} : call) =
            length (proper_columns choice call) <>
            length (Vector.sub (choice, callee))
          (* The greatest choice below [choice] whose every call passes a
             chain in each of its callee's columns. *)
          fun classify choice =
            let
              val kept = Vector.mapi (fn (member, columns) =>
                List.filter (fn column =>
                  List.all (fn call as {callee, ...} : call =>
                    callee <> member orelse
                    reaches choice call column #chained) calls) columns)
                choice
              fun size columns =
                Vector.foldl (fn (these, total) => total + length these) 0
                  columns
            in
              if size kept = size choice then choice else classify kept
            end
          fun flat_cycle choice =
            cycle_of
              (map (fn {caller, callee, ...} : call => (caller, callee))
                 (List.filter (is_flat choice) calls))
              (length members)
          (* A choice without a flat cycle must make every flat call of
             some edge of the cycle strict, which keeps only the columns
             where each passes a proper chain. *)
          val runs = ref 0
          fun search choice =
            (runs := !runs + 1;
             !runs <= max_column_choices andalso
             let val choice = classify choice
             in
               not (Vector.exists null choice) andalso
               case flat_cycle choice of
                   NONE => true
                 | SOME cycle =>
                     List.exists (fn (from, to) =>
                       let
                         val kept = List.foldl (fn (call, kept) =>
                           List.filter (fn column =>
                             Lib.mem column (proper_columns choice call)) kept)
                           (Vector.sub (choice, to))
                           (List.filter (fn call as {caller, callee, ...}
                                                : call =>
                              caller = from andalso callee = to andalso
                              is_flat choice call) calls)
                       in
                         not (null kept) andalso
                         search (Vector.update (choice, to, kept))
                       end) cycle
             end)
        in
          search (Vector.fromList (map #columns assigned))
        end
        handle Unusable => false
      (* Branch 4: each member's value at its parameters has a codatatype
         type T with the finder's own description. Members occur only in
         right sides, as calls with all their parameters and member-free
         arguments. Each branch of a right side, through [if]s with
         member-free conditions, is member-free, a call, or a constructor
         of T whose fields are, through constructors of T, member-free or
         calls. The calls that are a whole branch are acyclic. *)
      fun corecursive members =
        let
          fun arity index =
            case Vector.sub (nodes, index) of
                {key = Item _, clauses = {proper, ...} :: _,
                 properties = [], ...} => length proper
              | _ => raise Unusable
          fun free term = null (member_calls members term)
          fun call term =
            let val (function, arguments) = strip_comb term
            in
              case member_of members function of
                  SOME callee =>
                    if length arguments = arity callee andalso
                       List.all free arguments
                    then SOME callee else NONE
                | NONE => NONE
            end
          fun constructed constructors ty term =
            let val (function, arguments) = strip_comb term
            in
              type_of term = ty andalso
              List.exists (same_const function) constructors andalso
              List.all (fn field =>
                  free field orelse Option.isSome (call field) orelse
                  constructed constructors ty field) arguments
            end
          (* The callees of the calls that are a whole branch. *)
          fun branch constructors ty term =
            if free term then []
            else
              case call term of
                  SOME callee => [callee]
                | NONE =>
                    case total dest_cond term of
                        SOME (condition, left, right) =>
                          if free condition
                          then branch constructors ty left @
                               branch constructors ty right
                          else raise Unusable
                      | NONE =>
                          if constructed constructors ty term then []
                          else raise Unusable
          fun position member = Lib.index (fn other => other = member) members
          fun edges index =
            let
              val {clauses, ...} = Vector.sub (nodes, index)
              val {head, ...} = hd clauses
              val ty =
                type_of (list_mk_comb (head, parameters head (arity index)))
              val constructors =
                case MFH.builtin_codatatype_constructors ty of
                    SOME constructors => constructors
                  | NONE => raise Unusable
            in
              List.concat (map (fn {condition, right, source, ...} : clause =>
                if free condition andalso
                   List.all free (#4 (split_clause source))
                then
                  map (fn callee => (position index, position callee))
                    (branch constructors ty right)
                else raise Unusable) clauses)
            end
        in
          not (Option.isSome
            (cycle_of (List.concat (map edges members)) (length members)))
        end
        handle Unusable => false
             | HOL_ERR _ => false
      fun fixpoint member_nodes =
        List.all (fn {key = Predicate _, ...} => true | _ => false)
          member_nodes
      fun assigned_heads ({key, clauses, ...} : node) =
        if null clauses then []
        else op_mk_set aconv (map #head clauses)
      fun decide members =
        let
          val member_nodes = map (fn i => Vector.sub (nodes, i)) members
          val heads = List.concat (map assigned_heads member_nodes)
          val self_edge =
            case members of
                [only] => List.exists (fn other => other = only)
                            (Vector.sub (successor_table, only))
              | _ => true
          (* Clauses are read with every copy's call made a call of its
             original, until none is left, as a copy's fixed arguments can
             call another: a single copy through its original's theorem at
             the copy's fixed arguments, and a copy of [COND] as the [if] it
             is. *)
          fun read term =
            let
              val term' = List.foldl (fn ({unspecialize, ...}, term) =>
                unspecialize term) term copies
            in
              if aconv term term' then term else read term'
            end
          fun through_originals head clauses =
            map (fn {condition, right, source, row, proper, ...} : clause =>
              {head = head, condition = condition, right = right,
               source = read source, row = row, proper = proper}) clauses
          fun original_member term clauses =
            case List.find (fn {copy, ...} => aconv copy term) copies of
                SOME {original, ...} =>
                  SOME [(original, through_originals original clauses)]
              | NONE => NONE
          fun induction_members () =
            case member_nodes of
                [{key = Item term, clauses = clauses as _ :: _,
                  properties = [], fixed = _ :: _}] =>
                  original_member term clauses
              | _ =>
                  let
                    val group = List.mapPartial (fn
                        {key = Item term, clauses = clauses as _ :: _,
                         properties = [], fixed = []} =>
                          if is_const term
                          then SOME (term, through_originals term clauses)
                          else NONE
                      | _ => NONE) member_nodes
                  in
                    if length group = length member_nodes then SOME group
                    else NONE
                  end
        in
          if null heads then NONE
          else if fixpoint member_nodes then SOME (heads, true)
          else if not self_edge then SOME (heads, true)
          else if descends members then SOME (heads, true)
          else
            SOME (heads,
                  (case induction_members () handle HOL_ERR _ => NONE of
                       SOME group => induction context group = Evidence
                     | NONE => false) orelse
                  corecursive members)
        end
      val decided =
        List.mapPartial decide
          (components (fn i => Vector.sub (successor_table, i))
             (Vector.length nodes))
    in
      List.concat (map #1 (List.filter (not o #2) decided))
    end
    handle HOL_ERR _ => map #1 assigned
end
