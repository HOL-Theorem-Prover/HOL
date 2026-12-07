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
    Lib.mapi (fn index => fn ty => MFN.mk_atom_var index ty)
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

  fun follows theorem keys (members : (term * clause list) list) =
    let
      val ordered = map (fn key =>
        case List.filter (fn (member, _) =>
               let val {Thy, Name, ...} = dest_thy_const member
               in {Thy = Thy, Name = Name} = key end) members of
            [member] => member
          | _ => raise Unusable) keys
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
      val (antecedent, conclusion) = dest_imp matrix
      fun concludes predicate =
        List.exists (fn conjunct =>
          let val (variables, body) = strip_forall conjunct
          in
            aconv (list_mk_comb (predicate, variables)) body
          end) (strip_conj conclusion)
      val _ = if List.all concludes predicates then () else raise Unusable
      val member_terms = map #1 ordered
      fun is_member term = List.exists (aconv term) member_terms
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
        in
          (variables, hypotheses, predicate_application conclusion)
        end
      val steps = map parse_step (strip_conj antecedent)
      fun predicate_of member =
        #2 (valOf (List.find (aconv member o #1)
          (ListPair.zip (member_terms, predicates))))
      fun clause_follows member ({source, ...} : clause) =
        let
          val (_, premises, _, arguments, right) = split_clause source
          val allowed_premises = List.concat (map strip_conj premises)
          val predicate = predicate_of member
          val avoid = all_vars source
          fun walk guards term =
            if is_cond term then
              let val (test, yes, no) = dest_cond term
              in
                walk guards test @ walk (strip_conj test @ guards) yes @
                walk (mk_neg test :: guards) no
              end
            else
              let val (function, call_arguments) = strip_comb term
              in
                if is_member function then
                  if length call_arguments =
                     length (#1 (strip_fun (type_of (predicate_of function))))
                  then
                    (function, call_arguments, guards) ::
                    List.concat (map (walk guards) call_arguments)
                  else raise Unusable
                else
                  (if is_abs function then walk guards (opened function)
                   else []) @
                  List.concat (map (walk guards) call_arguments)
              end
          val calls =
            List.concat (map (walk []) premises) @ walk [] right
          fun under_step (variables, hypotheses, (head, patterns)) =
            if not (aconv head predicate) orelse
               length patterns <> length arguments then false
            else
              let
                val (lhs_subst, lhs_types) = match_term
                  (list_mk_comb (head, patterns))
                  (list_mk_comb (head, arguments))
                val bound_only =
                  null lhs_types andalso
                  List.all (fn {redex, ...} => mem redex variables) lhs_subst
                fun call_follows (callee, call_arguments, guards) =
                  let
                    val allowed = allowed_premises @ guards
                    val callee_predicate = predicate_of callee
                    fun hypothesis_follows
                          (bound, hyp_guards, (hyp_head, hyp_arguments)) =
                      aconv hyp_head callee_predicate andalso
                      let
                        val fresh = List.foldl (fn (variable, made) =>
                          made @ [variant (made @ avoid) variable]) [] bound
                        val renaming = ListPair.map (op |->) (bound, fresh)
                        fun at_left term =
                          subst lhs_subst (subst renaming term)
                        val pattern =
                          list_mk_comb (hyp_head, map at_left hyp_arguments)
                        val fixed = List.filter (fn variable =>
                          not (mem variable fresh)) (free_vars pattern)
                        val (call_subst, call_types) = match_terml []
                          (HOLset.addList (empty_varset, fixed)) pattern
                          (list_mk_comb (hyp_head, call_arguments))
                        val instantiated_guards =
                          map (subst call_subst o at_left) hyp_guards
                      in
                        null call_types andalso
                        not (List.exists mentions_member
                               (call_arguments @ instantiated_guards)) andalso
                        List.all (fn guard => mem guard allowed)
                          instantiated_guards
                      end handle HOL_ERR _ => false
                  in
                    List.exists hypothesis_follows hypotheses
                  end
              in
                bound_only andalso List.all call_follows calls
              end
              handle HOL_ERR _ => false
        in
          not (List.exists mentions_member arguments) andalso
          List.exists under_step steps
        end
    in
      List.all (fn (member, clauses) =>
        not (null clauses) andalso List.all (clause_follows member) clauses)
        ordered
    end

  datatype induction = Evidence | Schematic | NoEvidence

  (* An induction theorem proved by the kernel, with no hypothesis and no
     oracle but the disk marker, is evidence; a cheated one is not. *)
  fun proved theorem =
    null (Thm.hyp theorem) andalso
    (Tag.isEmpty (Thm.tag theorem) orelse Tag.isDisk (Thm.tag theorem))

  (* Branch 3: one registered induction theorem whose steps the clauses
     follow call by call. *)
  fun induction members =
    case DefnBase.lookup_indn (#1 (hd members)) of
        NONE => NoEvidence
      | SOME (theorem, keys) =>
          if not (null (free_vars (concl theorem))) then Schematic
          else if not (proved theorem) orelse
                  length keys <> length members then NoEvidence
          else
            (if follows theorem keys members then Evidence else NoEvidence)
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
      (* Branch 2: a chosen datatype column per member, each member call
         applied through its callee's column and passing there the
         caller's column (flat) or a proper part of it (strict), the flat
         calls acyclic. *)
      fun descends members =
        let
          fun assignment index =
            case Vector.sub (nodes, index) of
                {key = Item _, clauses = clauses as {head, proper, ...} :: _,
                 properties = [], fixed, ...} =>
                  let
                    val arity = length proper
                    val tys = #1 (strip_fun (type_of head))
                    val params = parameters head arity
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
                    SOME {index = index, params = params,
                          columns = List.filter (fn column =>
                            MFH.is_datatype_type (List.nth (tys, column)))
                            (List.tabulate (arity, I)),
                          fixed_param = fixed_param,
                          clause_calls = map (fn clause as {condition, right,
                                                            ...} : clause =>
                            (clause, member_calls members condition @
                                     member_calls members right)) clauses,
                          fixed_calls = List.concat
                            (map (member_calls members) fixed)}
                  end
              | _ => NONE
          val assigned = List.mapPartial assignment members
          fun column_of choice index =
            #2 (valOf (List.find (fn (member, _) => member = index) choice))
          fun flat_edges choice =
            List.concat (map (fn {index, params, fixed_param, clause_calls,
                                  fixed_calls, ...} =>
              let
                val own = column_of choice index
                fun passed (callee, arguments) =
                  let val column = column_of choice callee
                  in
                    if column < length arguments
                    then List.nth (arguments, column) else raise Unusable
                  end
                fun from_clause ({proper, ...} : clause, calls) =
                  List.mapPartial (fn call =>
                    let val argument = passed call
                    in
                      if aconv argument (List.nth (params, own))
                      then SOME (index, #1 call)
                      else if mem argument (List.nth (proper, own)) then NONE
                      else raise Unusable
                    end) calls
                fun from_fixed call =
                  case fixed_param own of
                      SOME param =>
                        if aconv (passed call) param then (index, #1 call)
                        else raise Unusable
                    | NONE => raise Unusable
              in
                List.concat (map from_clause clause_calls) @
                map from_fixed fixed_calls
              end) assigned)
          fun acyclic edges =
            List.all (fn [only] =>
                         not (List.exists (fn edge => edge = (only, only))
                                edges)
                       | _ => false)
              (components (fn index =>
                 List.mapPartial (fn (from, to) =>
                   if from = index then SOME to else NONE) edges)
                 (Vector.length nodes))
          fun choices [] = [[]]
            | choices ({index, columns, ...} :: rest) =
                List.concat (map (fn tail =>
                  map (fn column => (index, column) :: tail) columns)
                  (choices rest))
          val count = List.foldl (fn ({columns, ...}, product) =>
            if product > max_column_choices then product
            else product * length columns) 1 assigned
        in
          length assigned = length members andalso
          List.all (not o null o #columns) assigned andalso
          count <= max_column_choices andalso
          List.exists (fn choice =>
            acyclic (flat_edges choice) handle Unusable => false)
            (choices assigned)
        end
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
             original: a single copy through its original's theorem at the
             copy's fixed arguments, and a copy of [COND] as the [if] it
             is. *)
          fun through_originals head clauses =
            map (fn {condition, right, source, row, proper, ...} : clause =>
              {head = head, condition = condition, right = right,
               source = List.foldl (fn ({unspecialize, ...}, term) =>
                 unspecialize term) source copies,
               row = row, proper = proper}) clauses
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
            case induction_members () handle HOL_ERR _ => NONE of
                NONE => SOME (heads, false)
              | SOME group =>
                  (case induction group of
                       Evidence => SOME (heads, true)
                     | Schematic => SOME (heads, false)
                     | NoEvidence => SOME (heads, false))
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
