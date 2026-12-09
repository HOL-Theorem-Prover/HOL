structure Refute_ModelFinder_Preproc :> Refute_ModelFinder_Preproc = struct
  open Portable Feedback
  infix |>

  type term = Term.term
  type hol_type = Type.hol_type
  type context = Refute_ModelFinder_HOL.mf_context

  structure MFH = Refute_ModelFinder_HOL
  structure MFA = Refute_ModelFinder_Assign
  structure MFN = Refute_ModelFinder_Names
  structure Util = Refute_ModelFinder_Util

  val value_var_prefix = MFN.reserved_prefix ^ "v"
  val max_skolem_depth = 3
  val axioms_max_depth = 255
  val special_max_depth = 20
  val quantifier_cluster_threshold = 7
  val binary_int_threshold = 3

  fun err function message =
    Feedback.mk_HOL_ERR "Refute_ModelFinder_Preproc" function message

  fun variable_name variable = #1 (Term.dest_var variable)

  fun add_aconv term terms =
    if Util.aconv_member term terms then terms else terms @ [term]

  fun is_value_var term =
    case Lib.total Term.dest_var term of
        SOME (name, _) => String.isPrefix value_var_prefix name
      | NONE => false

  fun is_bound_standin term =
    case Lib.total Term.dest_var term of
        SOME (name, _) => MFN.is_bound_var_name name
      | NONE => false

  fun is_congruence_var term =
    case Lib.total Term.dest_var term of
        SOME (name, _) => MFN.is_cong_var_name name
      | NONE => false

  fun is_special_var term =
    case Lib.total Term.dest_var term of
        SOME (name, _) => MFN.is_special_name name
      | NONE => false

  fun ranges_over_atoms term =
    case Lib.total Term.dest_var term of
        SOME (name, _) => MFN.ranges_over_atoms name
      | NONE => false

  fun is_schematic_var term =
    is_value_var term orelse is_bound_standin term orelse
    is_congruence_var term orelse ranges_over_atoms term

  fun is_generated_const term =
    case Lib.total Term.dest_var term of
        SOME (name, _) =>
          MFN.is_reserved_name name andalso not (is_schematic_var term)
      | NONE => false

  fun is_bound_or_value_var bound term =
    is_schematic_var term orelse Util.aconv_member term bound

  fun substitute variable replacement term =
    Term.subst [{redex = variable, residue = replacement}] term

  (* Rebuilds [candidate] with [recurse] applied to its immediate
     subterms; variables and constants are returned as they are. *)
  fun map_subterms recurse candidate =
    if Term.is_abs candidate then
      let val (variable, body) = Term.dest_abs candidate
      in Term.mk_abs (variable, recurse body) end
    else if Term.is_comb candidate then
      let val (function, argument) = Term.dest_comb candidate
      in Term.mk_comb (recurse function, recurse argument) end
    else
      candidate

  fun close_form_with quantify term =
    let
      (* Isabelle's close_form closes schematic Vars, never user Frees.
         HOL4 gives each generated schematic family a reserved free name. *)
      fun closable variable = is_schematic_var variable
      fun add_frees candidate seen =
        List.foldl (fn (variable, result) =>
          if closable variable then add_aconv variable result else result)
          seen (Term.free_vars_lr candidate)
      fun close_new old current body =
        quantify (List.drop (current, length old), body)
      fun recurse seen candidate =
        if boolSyntax.is_imp_only candidate then
          let
            val (premise, conclusion) = boolSyntax.dest_imp candidate
            val extended = add_frees premise seen
            val body = boolSyntax.mk_imp
              (premise, recurse extended conclusion)
          in
            close_new seen extended body
          end
        else
          let val extended = add_frees candidate seen
          in close_new seen extended candidate end
    in
      recurse [] term
    end

  fun close_form term = close_form_with boolSyntax.list_mk_forall term

  (* The quantifier [close_form] puts on a schematic variable of function
     type is over the box type of the variable, and the body reads the
     variable through the coercion from the box to the function type, as it
     reads a binder of the goal.  A coercion that is an abstraction with
     unboxed binders, in its arguments or in a pair it returns, leaves
     redexes and pair projections where it is substituted, so [simplify]
     then runs until nothing changes, or those binders reach the encoder. *)
  fun close_form_boxed context simplify term =
    let
      fun simplify_fixpoint term =
        let val term' = simplify term
        in if Term.aconv term' term then term else simplify_fixpoint term' end
      val needs_simplify = ref false
      fun quantify (variables, body) =
        List.foldr (fn (variable, body) =>
          let val ty = Term.type_of variable
          in
            if MFH.is_fun_type ty then
              let
                val box_ty = MFH.box_type context MFH.InFunLHS ty
                val (name, _) = Term.dest_var variable
                val variable' = Term.variant (Term.free_vars body)
                  (Term.mk_var (name, box_ty))
                val coercion = MFH.coerce_term context ty box_ty variable'
                val replacement =
                  if Term.is_abs coercion then
                    (needs_simplify := true; simplify_fixpoint coercion)
                  else coercion
              in
                boolSyntax.mk_forall (variable',
                  substitute variable replacement body)
              end
            else boolSyntax.mk_forall (variable, body)
          end) body variables
      val closed = close_form_with quantify term
    in
      if !needs_simplify then simplify_fixpoint closed else closed
    end

  fun generated_or_constant_name term =
    case Lib.total Term.dest_thy_const term of
        SOME {Thy, Name, ...} => SOME (Thy ^ "$" ^ Name)
      | NONE =>
          (case Lib.total Term.dest_var term of
               SOME (name, _) =>
                 if MFN.is_reserved_name name then
                   SOME (MFN.original_name name)
                 else NONE
             | NONE => NONE)

  val binary_int_blockers =
    ["frac$abs_frac", "frac$rep_frac", "gcd$gcd", "gcd$lcm",
     "refute$nat_gcd", "refute$nat_lcm", "refute$Frac",
     "refute$norm_frac"]

  fun may_use_binary_ints term =
    not (Lib.can (HolKernel.find_term (fn candidate =>
      case generated_or_constant_name candidate of
          SOME name =>
            List.exists (fn blocker => blocker = name) binary_int_blockers
        | NONE => false)) term)

  fun should_use_binary_ints term =
    let
      val threshold = Arbint.fromInt binary_int_threshold
      fun large_numeral candidate =
        case MFH.numeral_value candidate of
            SOME value =>
              Arbint.< (threshold, value) orelse
              Arbint.< (value, Arbint.~ threshold)
          | NONE => false
      fun integer_operation candidate =
        case Lib.total Term.dest_thy_const candidate of
            SOME {Thy, Name, ...} =>
              List.exists (fn key => key = Thy ^ "$" ^ Name)
                ["arithmetic$*", "arithmetic$DIV",
                 "integer$int_mul", "integer$int_div"] andalso
              MFH.is_integer_type
                (#2 (boolSyntax.strip_fun (Term.type_of candidate)))
          | NONE => false
      fun recurse candidate =
        large_numeral candidate orelse integer_operation candidate orelse
        if Term.is_comb candidate then
          let val (function, argument) = Term.dest_comb candidate
          in recurse function orelse recurse argument end
        else if Term.is_abs candidate then recurse (Term.body candidate)
        else false
    in
      recurse term
    end

  fun binarize_nat_and_int_in_term original =
    let
      val original_vars = Term.all_vars original
      val lookup = AList.lookup (Lib.uncurry Term.aconv)
      fun recurse environment candidate =
        case MFH.numeral_value candidate of
            SOME value =>
              let val ty = MFH.binarize_nat_and_int_in_type
                (Term.type_of candidate)
              in
                (* A numeral beyond ML's [int] is
                   a variable that only names its value, left for the
                   encoder to find unrepresentable. *)
                case MFH.int_of_numeral value of
                    SOME small => MFN.mk_numeral small ty
                  | NONE => MFN.mk_oversized (Arbint.toString value) ty
              end
          | NONE =>
              if Term.is_abs candidate then
                let
                  val (variable, body) = Term.dest_abs candidate
                  val (name, ty) = Term.dest_var variable
                  (* Retyping a binder can otherwise capture a free variable
                     with the same name at its new representation type. *)
                  val replacement = Term.variant
                    (original_vars @ map #2 environment)
                    (Term.mk_var
                      (name, MFH.binarize_nat_and_int_in_type ty))
                in
                  Term.mk_abs (replacement,
                    recurse ((variable, replacement) :: environment) body)
                end
              else if Term.is_comb candidate then
                let val (function, argument) = Term.dest_comb candidate
                in Term.mk_comb
                  (recurse environment function,
                   recurse environment argument)
                end
              else if Term.is_var candidate then
                (case lookup environment candidate of
                     SOME replacement => replacement
                   | NONE =>
                       let val (name, ty) = Term.dest_var candidate
                       in Term.mk_var (name,
                            MFH.binarize_nat_and_int_in_type ty)
                       end)
              else if Term.is_const candidate then
                MFH.retype_constant "bin" candidate
                  (MFH.binarize_nat_and_int_in_type
                    (Term.type_of candidate))
              else candidate
    in
      recurse [] original
    end

  fun skolemize_term_with_origins prefix_origins
        (context as {skolems, ...} : context) skolem_depth polarity term =
    let
      fun binder_origin name ty =
        let
          val matches = List.mapPartial (fn (index, (other, other_ty)) =>
            if name = other andalso Type.compare (ty, other_ty) = EQUAL then
              SOME index
            else NONE) (Lib.enumerate 0 prefix_origins)
        in
          case matches of [index] => SOME index | _ => NONE
        end
      fun positive_existential polarity existential =
        case (polarity, existential) of
            (Util.Pos, true) => true
          | (Util.Neg, false) => true
          | _ => false
      (* Keep source binder names for model display, but distinct opened
         variables for de Bruijn-style dependency identity. *)
      fun dependency_variable (variable, _, _) = variable
      fun dependency_info (variable, _, SOME origin) =
            SOME ({origin = origin, source_type = Term.type_of variable}
              : MFH.skolem_dependency)
        | dependency_info _ = NONE
      fun skolem_type dependencies result =
        boolSyntax.list_mk_fun
          (map (Term.type_of o dependency_variable) dependencies, result)
      fun recurse dependencies skolemizable polarity candidate =
        if boolSyntax.is_forall candidate orelse
           boolSyntax.is_exists candidate then
          let
            val existential = boolSyntax.is_exists candidate
            val (raw_variable, raw_body) =
              if existential then boolSyntax.dest_exists candidate
              else boolSyntax.dest_forall candidate
            val original = variable_name raw_variable
            val origin = binder_origin original (Term.type_of raw_variable)
            val occurs = Term.free_in raw_variable raw_body
            val dependency_variables = map dependency_variable dependencies
            val variable =
              if Util.aconv_member raw_variable dependency_variables then
                Term.variant (dependency_variables @ Term.all_vars raw_body)
                  raw_variable
              else
                raw_variable
            val body =
              if Term.aconv variable raw_variable then raw_body
              else substitute raw_variable variable raw_body
            fun keep () =
              let
                val transformed = recurse
                  (dependencies @ [(variable, original, origin)])
                  (skolemizable andalso
                   not (MFH.is_higher_order_type (Term.type_of variable)))
                  polarity body
              in
                if existential then
                  boolSyntax.mk_exists (variable, transformed)
                else
                  boolSyntax.mk_forall (variable, transformed)
              end
          in
            if not occurs then
              recurse dependencies skolemizable polarity raw_body
            else if positive_existential polarity existential andalso
                    skolemizable andalso
                    length dependencies <= skolem_depth then
              let
                val serial = length (!skolems) + 1
                val arity = length dependencies
                val dependency_options = map dependency_info dependencies
                val dependencies_resolved =
                  List.all Option.isSome dependency_options
                val origin = if dependencies_resolved then origin else NONE
                val dependency_metadata =
                  if dependencies_resolved then map valOf dependency_options
                  else []
                val skolem = MFN.mk_skolem arity serial original
                  (skolem_type dependencies (Term.type_of variable))
                val application = Term.list_mk_comb
                  (skolem, map dependency_variable dependencies)
                val generated_name = variable_name skolem
                val info : MFH.skolem_info =
                  {origin = origin,
                   generated_name = generated_name,
                   source_name = original,
                   source_type = Term.type_of variable,
                   dependencies = dependency_metadata,
                   arity = arity,
                   stage = "source skolemization"}
                val _ = skolems :=
                  info :: !skolems
                val transformed = recurse dependencies skolemizable
                  polarity body
              in
                if null dependencies then
                  substitute variable application transformed
                else
                  boolSyntax.mk_let
                    (Term.mk_abs (variable, transformed), application)
              end
            else
              keep ()
          end
        else if boolSyntax.is_neg candidate then
          boolSyntax.mk_neg (recurse dependencies skolemizable
            (Util.flip_polarity polarity)
            (boolSyntax.dest_neg candidate))
        else if boolSyntax.is_imp_only candidate then
          let val (left, right) = boolSyntax.dest_imp candidate
          in
            boolSyntax.mk_imp
              (recurse dependencies skolemizable
                 (Util.flip_polarity polarity) left,
               recurse dependencies skolemizable polarity right)
          end
        else if boolSyntax.is_conj candidate then
          let
            val (left, right) = boolSyntax.dest_conj candidate
            val left' = recurse dependencies skolemizable polarity left
            val right' = recurse dependencies skolemizable polarity right
          in
            if Term.aconv left' boolSyntax.T then right'
            else if Term.aconv right' boolSyntax.T then left'
            else if Term.aconv left' boolSyntax.F orelse
                    Term.aconv right' boolSyntax.F then boolSyntax.F
            else boolSyntax.mk_conj (left', right')
          end
        else if boolSyntax.is_disj candidate then
          let
            val (left, right) = boolSyntax.dest_disj candidate
            val left' = recurse dependencies skolemizable polarity left
            val right' = recurse dependencies skolemizable polarity right
          in
            if Term.aconv left' boolSyntax.F then right'
            else if Term.aconv right' boolSyntax.F then left'
            else if Term.aconv left' boolSyntax.T orelse
                    Term.aconv right' boolSyntax.T then boolSyntax.T
            else boolSyntax.mk_disj (left', right')
          end
        else if boolSyntax.is_let candidate then
          let val (function, argument) = boolSyntax.dest_let candidate
          in
            boolSyntax.mk_let
              (recurse dependencies skolemizable polarity function,
               argument)
          end
        else if Term.is_comb candidate then
          let val (function, argument) = Term.dest_comb candidate
          in
            MFH.s_betapply
              (recurse dependencies false polarity function,
               recurse dependencies false Util.Neut argument)
          end
        else if Term.is_abs candidate then
          let val (variable, body) = Term.dest_abs candidate
          in
            Term.mk_abs (variable,
              recurse dependencies skolemizable polarity body)
          end
        else if (Term.is_const candidate orelse is_generated_const candidate)
                andalso MFH.is_raw_inductive_pred context candidate andalso
                not (MFH.is_raw_equational_fun context candidate) andalso
                not (MFH.is_well_founded_inductive_pred context candidate)
                then
          let
            val _ = case MFH.fixpoint_refusal_reason context candidate of
                SOME reason => raise Util.NOT_SUPPORTED reason
              | NONE => ()
            val gfp = MFH.fixpoint_kind_of_const context candidate = MFH.Gfp
            fun positive () =
              recurse dependencies skolemizable polarity
                (MFH.unfold_defs_in_term context
                  (MFH.unrolled_inductive_pred_const context gfp candidate))
            fun negative () =
              MFH.fixpoint_bound_const context (not gfp) candidate
            val effective = if gfp then Util.flip_polarity polarity
              else polarity
          in
            case effective of
                Util.Pos => positive ()
              | Util.Neg => negative ()
              | Util.Neut =>
                  let
                    val (argument_tys, result_ty) = boolSyntax.strip_fun
                      (Term.type_of candidate)
                    val _ = if result_ty = Type.bool then () else
                      raise err "skolemize_term_and_more"
                        ("fixpoint constant is not a predicate: " ^
                         Parse.term_to_string candidate)
                    fun add_argument (ty, (index, avoids, arguments)) =
                      let
                        val argument = Term.variant avoids
                          (Term.mk_var ("x" ^ Int.toString index, ty))
                      in
                        (index + 1, argument :: avoids,
                         arguments @ [argument])
                      end
                    val (_, _, arguments) = List.foldl add_argument
                      (1, Term.all_vars candidate @
                          map dependency_variable dependencies, [])
                      argument_tys
                    val left = Term.list_mk_comb (positive (), arguments)
                    val right = Term.list_mk_comb (negative (), arguments)
                    val body = if gfp then boolSyntax.mk_disj (left, right)
                      else boolSyntax.mk_conj (left, right)
                  in
                    Term.list_mk_abs (arguments, body)
                  end
          end
        else
          candidate
    in
      recurse [] true polarity term
    end

  fun skolemize_term_and_more
        (context as {prefix_origins, ...} : context) skolem_depth term =
    skolemize_term_with_origins (!prefix_origins) context skolem_depth
      Util.Pos term

  fun destroy_set_Collect term =
    if boolSyntax.is_IN term then
      let
        val (element, set) = boolSyntax.dest_IN term
        val transformed_element = destroy_set_Collect element
        val transformed_set = destroy_set_Collect set
      in
        if Term.is_abs transformed_set then
          destroy_set_Collect
            (Term.mk_comb (transformed_set, transformed_element))
        else
          boolSyntax.mk_IN (transformed_element, transformed_set)
      end
    else if Term.is_comb term then
      let val (function, argument) = Term.dest_comb term
      in
        Term.mk_comb
          (destroy_set_Collect function, destroy_set_Collect argument)
      end
    else if Term.is_abs term then
      let val (variable, body) = Term.dest_abs term
      in Term.mk_abs (variable, destroy_set_Collect body) end
    else
      term

  fun heavy_variables active term =
    List.filter (fn variable =>
      is_value_var variable orelse Util.aconv_member variable active)
      (Term.free_vars_lr term)

  fun has_heavy_vars active term =
    case heavy_variables active term of
        [] => false
      | [variable] =>
          let val ty = Term.type_of variable
          in MFH.is_fun_type ty orelse pred_setSyntax.is_set_type ty orelse
             MFH.is_pair_type ty
          end
      | _ => true

  fun fully_applied_constructor term =
    let
      val (head, arguments) = HolKernel.strip_comb term
    in
      if MFH.is_constr head andalso
         length arguments = length (MFH.constructor_arg_types head) then
        SOME (head, arguments)
      else
        NONE
    end

  (* With specialization disabled, keep representation boxes intact.  Pulling
     a concrete FunBox/PairBox into a low-cardinality existential can omit
     the very wrapped value required by its selector equation. *)
  fun is_function_set_or_pair preserve_boxes ty =
    MFH.is_fun_type ty orelse pred_setSyntax.is_set_type ty orelse
    MFH.is_pair_type ty orelse
    preserve_boxes andalso
      (MFH.is_funbox_type ty orelse MFH.is_pairbox_type ty)

  fun fresh_value_var avoids serial ty =
    Term.variant avoids
      (MFN.mk_reserved_var
        (value_var_prefix ^ Int.toString serial) ty)

  fun pulled_lookup term pulled =
    AList.lookup (Lib.uncurry Term.aconv) pulled term

  fun pull_candidate preserve_boxes avoids active forbidden candidate
        pulled =
    case fully_applied_constructor candidate of
        NONE => (candidate, pulled)
      | SOME _ =>
          if is_function_set_or_pair preserve_boxes (Term.type_of candidate)
             orelse not (has_heavy_vars active candidate) orelse
             List.exists (fn variable => Term.free_in variable candidate)
               forbidden then
            (candidate, pulled)
          else
            (case pulled_lookup candidate pulled of
                 SOME variable => (variable, pulled)
               | NONE =>
                   let
                     val variable = fresh_value_var
                       (avoids @ map #2 pulled) (length pulled + 1)
                       (Term.type_of candidate)
                   in
                     (variable, (candidate, variable) :: pulled)
                   end)

  fun equations_for_pulled pulled =
    map (fn (term, variable) => boolSyntax.mk_eq (variable, term))
      pulled

  fun pull_out_universal_constrs context term =
    let
      val avoids = Term.all_vars term
      fun recurse forbidden candidate pulled =
        if boolSyntax.is_eq candidate then
          let
            val (left, right) = boolSyntax.dest_eq candidate
            val (right', pulled') = recurse forbidden right pulled
            val (left', pulled'') = recurse forbidden left pulled'
          in
            (boolSyntax.mk_eq (left', right'), pulled'')
          end
        else if boolSyntax.is_imp_only candidate then
          let
            val (left, right) = boolSyntax.dest_imp candidate
            val (right', pulled') = recurse forbidden right pulled
            val (left', pulled'') = recurse forbidden left pulled'
          in
            (boolSyntax.mk_imp (left', right'), pulled'')
          end
        else if boolSyntax.is_forall candidate orelse
                boolSyntax.is_exists candidate then
          let
            val is_exists = boolSyntax.is_exists candidate
            val (variable, body) =
              if is_exists then boolSyntax.dest_exists candidate
              else boolSyntax.dest_forall candidate
            val (body', pulled') =
              recurse (variable :: forbidden) body pulled
            val result =
              if is_exists then boolSyntax.mk_exists (variable, body')
              else boolSyntax.mk_forall (variable, body')
          in
            (result, pulled')
          end
        else if Term.is_abs candidate then
          let
            val (variable, body) = Term.dest_abs candidate
            val (body', pulled') =
              recurse (variable :: forbidden) body pulled
          in
            (Term.mk_abs (variable, body'), pulled')
          end
        else if Term.is_comb candidate then
          let
            val (head, arguments) = HolKernel.strip_comb candidate
            fun do_arguments [] current = ([], current)
              | do_arguments (argument :: rest) current =
                  let
                    (* Application descent in Nitpick visits the rightmost
                       argument first.  Preserve that order because it fixes
                       value-variable serials and premise order. *)
                    val (rest', current') = do_arguments rest current
                    val (argument', current'') =
                      recurse forbidden argument current'
                  in
                    (argument' :: rest', current'')
                  end
            val (arguments', pulled') =
              do_arguments arguments pulled
            val (head', pulled'') =
              recurse forbidden head pulled'
            val rebuilt = Term.list_mk_comb (head', arguments')
          in
            pull_candidate (not (#specialize context)) avoids [] forbidden
              rebuilt pulled''
          end
        else
          pull_candidate (not (#specialize context)) avoids [] forbidden
            candidate pulled
      val (conclusion, pulled) = recurse [] term []
    in
      boolSyntax.list_mk_imp
        (equations_for_pulled pulled, conclusion)
    end

  fun smart_conj terms =
    let
      val useful = List.filter (not o Term.aconv boolSyntax.T) terms
    in
      if List.exists (Term.aconv boolSyntax.F) useful then boolSyntax.F
      else if null useful then boolSyntax.T
      else boolSyntax.list_mk_conj useful
    end

  fun pull_out_existential_constrs context term =
    let
      val avoids = Term.all_vars term
      fun recurse outer existentials candidate =
        if boolSyntax.is_exists candidate then
          let
            val (variable, body) = boolSyntax.dest_exists candidate
            val active = existentials @ [variable]
            val (body', pulled) = collect outer active body []
            val equations = equations_for_pulled pulled
            val fresh = map #2 pulled
            val matrix = List.foldl (fn (equation, result) =>
              smart_conj [equation, result]) body' equations
          in
            boolSyntax.mk_exists (variable,
              boolSyntax.list_mk_exists (rev fresh, matrix))
          end
        else if boolSyntax.is_forall candidate then
          let val (variable, body) = boolSyntax.dest_forall candidate
          in boolSyntax.mk_forall (variable,
               recurse (existentials @ variable :: outer) [] body)
          end
        else if Term.is_abs candidate then
          let val (variable, body) = Term.dest_abs candidate
          in Term.mk_abs (variable,
               recurse (existentials @ variable :: outer) [] body) end
        else if Term.is_comb candidate then
          let val (function, argument) = Term.dest_comb candidate
          in Term.mk_comb (recurse outer existentials function,
               recurse outer existentials argument) end
        else
          candidate
      and collect outer existentials candidate pulled =
        if boolSyntax.is_exists candidate then
          (recurse outer existentials candidate, pulled)
        else if Term.is_abs candidate then
          let val (variable, body) = Term.dest_abs candidate
          in
            (Term.mk_abs (variable,
               recurse (existentials @ variable :: outer) [] body),
             pulled)
          end
        else if Term.is_comb candidate then
          let
            val (head, arguments) = HolKernel.strip_comb candidate
            fun do_arguments [] current = ([], current)
              | do_arguments (argument :: rest) current =
                  let
                    val (rest', current') = do_arguments rest current
                    val (argument', current'') =
                      collect outer existentials argument current'
                  in
                    (argument' :: rest', current'')
                  end
            val (arguments', pulled') =
              do_arguments arguments pulled
            val (head', pulled'') =
              collect outer existentials head pulled'
            val rebuilt = Term.list_mk_comb (head', arguments')
          in
            pull_candidate (not (#specialize context)) avoids existentials
              outer rebuilt pulled''
          end
        else
          pull_candidate (not (#specialize context)) avoids existentials
            outer candidate pulled
    in
      recurse [] [] term
    end

  (* Shared with the monotonicity calculus, which passes a wider leaf
     test; see Refute_ModelFinder_HOL.is_constructor_pattern_gen. *)
  val is_constructor_pattern =
    MFH.is_constructor_pattern_gen is_bound_or_value_var

  fun destroy_pulled_out_constrs context strong term =
    let
      val let_inline_threshold = 20
      fun eligible_for_duplication bound candidate =
        let
          val variables = List.filter (fn variable =>
            is_value_var variable orelse Util.aconv_member variable bound)
            (Term.free_vars_lr candidate)
        in
          case variables of
              [] => true
            | _ =>
                let
                  val variable_cost = List.foldl (fn (variable, cost) =>
                    Int.max (MFH.typical_card_of_type
                      (Term.type_of variable), cost)) 0 variables
                  val result_cost =
                    MFH.typical_card_of_type (Term.type_of candidate)
                in
                  variable_cost <= result_cost
                end
        end
      fun share_value bound occurrences candidate build =
        let
          val duplication = IntInf.fromInt (occurrences - 1) *
            IntInf.fromInt (Term.term_size candidate - 1)
        in
          if duplication <= IntInf.fromInt let_inline_threshold orelse
             eligible_for_duplication bound candidate then
            build candidate
          else
            let
              val variable = Term.variant (Term.all_vars term)
                (Term.mk_var ("l", Term.type_of candidate))
            in
              boolSyntax.mk_let
                (Term.mk_abs (variable, build variable), candidate)
            end
        end
      (* [abs r] with [r] outside a restricted carrier, or a quotient
         class, is not taken apart: [r = rep v] would be definite. *)
      fun free_destructible term =
        case MFH.destructible_constructor term of
            SOME (constructor, arguments) =>
              if MFH.has_free_constructors
                   (MFH.constructor_result_type constructor)
              then SOME (constructor, arguments)
              else NONE
          | NONE => NONE
      fun recurse bound candidate =
        if boolSyntax.is_imp_only candidate then
          let val (left, right) = boolSyntax.dest_imp candidate
          in
            boolSyntax.mk_imp (recurse bound left, recurse bound right)
          end
        else if boolSyntax.is_eq candidate then
          let val (left, right) = boolSyntax.dest_eq candidate
          in
            (* An assignment keeps its sides: a congruence's left side can
               be an unboxed tuple. *)
            if isSome (MFA.dest_assign right) then
              boolSyntax.mk_eq (recurse bound left, recurse bound right)
            else destroy_equation bound true left right
          end
        else if Term.is_abs candidate then
          let val (variable, body) = Term.dest_abs candidate
          in
            Term.mk_abs (variable, recurse (variable :: bound) body)
          end
        else if Term.is_comb candidate then
          let val (function, argument) = Term.dest_comb candidate
          in
            Term.mk_comb (recurse bound function, recurse bound argument)
          end
        else
          candidate
      and destroy_equation bound first left right =
        if not (strong orelse
             (is_constructor_pattern bound left andalso
              is_constructor_pattern bound right)) then
          if first then
            destroy_equation bound false right left
          else
            boolSyntax.mk_eq
              (recurse bound right,
               recurse bound left)
        (* No equation is rewritten to [T] for its variable's sake: under a
           negation it means no such thing.  One that is a premise is
           dropped by [destroy_universal_equalities]. *)
        else
          case free_destructible right of
              SOME (constructor, arguments) =>
                let
                  val argument_tys =
                    MFH.constructor_arg_types constructor
                  val indexed =
                    Lib.enumerate 0 (ListPair.zip (arguments, argument_tys))
                  fun constraints value =
                    let
                      val discriminator =
                        MFH.discriminate_value context constructor value
                      fun selector_equation (index, (argument, ty)) =
                        recurse bound (boolSyntax.mk_eq
                          (argument,
                           MFH.select_nth_constr_arg context constructor
                             value index ty))
                    in
                      smart_conj
                        (discriminator :: map selector_equation indexed)
                    end
                in
                  (* The discriminator's copy of the value is taken apart
                     too, as the selector equations' are: an equation left
                     in it, such as the [$@] guard's [?x. x = SOME n], would
                     become T in [destroy_existential_equalities] even at a
                     scope with no atom for [SOME n]. *)
                  share_value bound (length arguments + 1)
                    (recurse bound left) constraints
                end
            | NONE =>
                if first then
                  destroy_equation bound false right left
                else
                  boolSyntax.mk_eq
                    (recurse bound right,
                     recurse bound left)
    in
      recurse [] term
    end

  fun curry_assms term =
    if boolSyntax.is_imp_only term then
      let
        val (premise, conclusion) = boolSyntax.dest_imp term
        val conclusion' = curry_assms conclusion
      in
        if boolSyntax.is_conj premise then
          boolSyntax.list_mk_imp
            (map curry_assms (boolSyntax.strip_conj premise), conclusion')
        else
          boolSyntax.mk_imp (curry_assms premise, conclusion')
      end
    else
      term

  fun destroy_universal_equalities term =
    let
      fun recurse premises candidate =
        if boolSyntax.is_imp_only candidate then
          let
            val (premise, conclusion) = boolSyntax.dest_imp candidate
            fun eliminate variable replacement =
              if is_value_var variable andalso
                 not (List.exists (Term.free_in variable) premises) andalso
                 not (Term.free_in variable replacement) then
                SOME (recurse premises
                  (substitute variable replacement conclusion))
              else
                NONE
            val assignment =
              if boolSyntax.is_eq premise then
                let val (left, right) = boolSyntax.dest_eq premise
                in
                  case eliminate left right of
                      result as SOME _ => result
                    | NONE => eliminate right left
                end
              else
                NONE
          in
            case assignment of
                SOME result => result
              | NONE => recurse (premises @ [premise]) conclusion
          end
        else
          boolSyntax.list_mk_imp (premises, candidate)
    in
      recurse [] term
    end

  fun destroy_existential_equalities term =
    let
      fun find_assignment variable seen [] = NONE
        | find_assignment variable seen (conjunct :: rest) =
            if boolSyntax.is_eq conjunct then
              let
                val (left, right) = boolSyntax.dest_eq conjunct
                fun assignment candidate replacement =
                  if Term.aconv candidate variable andalso
                     not (Term.free_in variable replacement) then
                    SOME (replacement, rest @ seen)
                  else
                    NONE
              in
                case assignment left right of
                    result as SOME _ => result
                  | NONE =>
                      (case assignment right left of
                           result as SOME _ => result
                         | NONE => find_assignment variable
                             (conjunct :: seen) rest)
              end
            else
              find_assignment variable (conjunct :: seen) rest
      fun process_cluster variables matrix =
        let
          fun kill [] conjuncts = smart_conj conjuncts
            | kill (variable :: rest) conjuncts =
                (case find_assignment variable [] conjuncts of
                     SOME (_, []) => boolSyntax.T
                   | SOME (replacement, remaining) =>
                       kill rest (map
                         (substitute variable replacement) remaining)
                   | NONE => boolSyntax.mk_exists
                       (variable, kill rest conjuncts))
        in
          (* Nitpick's conjuncts_of traverses the right branch first. *)
          kill variables (rev (boolSyntax.strip_conj (recurse matrix)))
        end
      and recurse candidate =
        if boolSyntax.is_exists candidate then
          let val (variables, matrix) = boolSyntax.strip_exists candidate
          in process_cluster variables matrix end
        else
          map_subterms recurse candidate
    in
      recurse term
    end

  fun simplify_constrs_and_sels context term =
    let
      fun selector_index head =
        case Lib.total Term.dest_var head of
            SOME (name, _) =>
              if MFN.is_sel name andalso MFN.sel_no_from_name name >= 0 then
                SOME (MFN.original_name name,
                      MFN.sel_no_from_name name)
              else
                NONE
          | NONE =>
              if Term.is_const head andalso
                 MFH.is_named_const {Thy = "pair", Name = "FST"} head then
                SOME ("pair$,", 0)
              else if Term.is_const head andalso
                      MFH.is_named_const
                        {Thy = "pair", Name = "SND"} head then
                SOME ("pair$,", 1)
              else
                NONE
      fun selector_projection head argument rest =
        case selector_index head of
            SOME (constructor_name, index) =>
              (let
                 val (constructor, arguments) =
                   HolKernel.strip_comb argument
                 val argument_tys =
                   MFH.constructor_arg_types constructor
               in
                 if MFH.is_free_constr constructor andalso
                    constructor_name =
                      MFH.constructor_name constructor andalso
                    (* FST and SND number the pair's own components;
                       generated selectors number flattened ones *)
                    (MFH.is_pair_constructor constructor orelse
                     not (List.exists MFH.is_pair_type argument_tys)) andalso
                    index < length arguments then
                   SOME (MFH.s_betapplys
                     (List.nth (arguments, index), rest))
                 else
                   NONE
               end
               handle HOL_ERR _ => NONE)
          | NONE => NONE
      (* This pass recognizes selector reconstruction only.  The general
         construct_value helper also eta-contracts unrelated arguments. *)
      fun reconstruct constructor arguments =
        case arguments of
            [] => NONE
          | first :: _ =>
              (case MFH.generated_selector_argument constructor first of
                   SOME value =>
                     if Term.type_of value <>
                        MFH.constructor_result_type constructor then
                       NONE
                     else
                       let
                         val argument_tys =
                           MFH.constructor_arg_types constructor
                         val expected = List.tabulate
                           (length argument_tys, fn index =>
                             MFH.select_nth_constr_arg context constructor
                               value index
                               (List.nth (argument_tys, index)))
                       in
                         if ListPair.allEq (fn (left, right) =>
                              Term.aconv left right)
                              (arguments, expected) then
                           SOME value
                         else
                           NONE
                       end
                 | NONE => NONE)
      (* Memoized, and an unchanged subterm keeps its pointer, so a term
         that shares subterms stays shared and a pass that changes nothing
         returns its argument. *)
      val memo = ref (Redblackmap.mkDict Term.compare)
      fun recurse candidate =
        if Term.is_comb candidate orelse Term.is_abs candidate then
          (case Redblackmap.peek (!memo, candidate) of
               SOME NONE => candidate
             | SOME (SOME result) => result
             | NONE =>
                 let
                   val result = step candidate
                   val changed =
                     if Portable.pointer_eq (result, candidate) then NONE
                     else SOME result
                 in
                   memo := Redblackmap.insert (!memo, candidate, changed);
                   result
                 end)
        else candidate
      and step candidate =
        if Term.is_abs candidate then
          let
            val (variable, body) = Term.dest_abs candidate
            val body' = recurse body
          in
            if Portable.pointer_eq (body', body) then candidate
            else Term.mk_abs (variable, body')
          end
        else
          let
            val (head, arguments) = HolKernel.strip_comb candidate
            val head' = recurse head
            val arguments' = map recurse arguments
            val applied = MFH.s_betapplys (head', arguments')
            val rebuilt =
              if Portable.pointer_eq (head', head) andalso
                 ListPair.allEq Portable.pointer_eq (arguments', arguments)
                 andalso Term.aconv applied candidate
              then candidate
              else applied
          in
            if MFH.is_nonfree_constr head' andalso
               length arguments' =
                 length (MFH.constructor_arg_types head') then
              Option.getOpt
                (reconstruct head' arguments', rebuilt)
            else
              case arguments' of
                  first :: rest =>
                    Option.getOpt
                      (selector_projection head' first rest, rebuilt)
                | [] => rebuilt
          end
    in
      recurse term
    end

  val after_boxing = simplify_constrs_and_sels

  fun distribute_quantifiers term =
    if boolSyntax.is_forall term then
      let
        val (variable, body) = boolSyntax.dest_forall term
      in
        if boolSyntax.is_conj body then
          let val (left, right) = boolSyntax.dest_conj body
          in
            boolSyntax.mk_conj
              (distribute_quantifiers
                 (boolSyntax.mk_forall (variable, left)),
               distribute_quantifiers
                 (boolSyntax.mk_forall (variable, right)))
          end
        else if boolSyntax.is_neg body then
          boolSyntax.mk_neg (distribute_quantifiers
            (boolSyntax.mk_exists
              (variable, boolSyntax.dest_neg body)))
        else if not (Term.free_in variable body) then
          distribute_quantifiers body
        else
          boolSyntax.mk_forall
            (variable, distribute_quantifiers body)
      end
    else if boolSyntax.is_exists term then
      let
        val (variable, raw_body) = boolSyntax.dest_exists term
        val body = distribute_quantifiers raw_body
      in
        if boolSyntax.is_disj body then
          let val (left, right) = boolSyntax.dest_disj body
          in
            boolSyntax.mk_disj
              (distribute_quantifiers
                 (boolSyntax.mk_exists (variable, left)),
               distribute_quantifiers
                 (boolSyntax.mk_exists (variable, right)))
          end
        else if boolSyntax.is_imp_only body then
          let val (left, right) = boolSyntax.dest_imp body
          in
            boolSyntax.mk_imp
              (distribute_quantifiers
                 (boolSyntax.mk_forall (variable, left)),
               distribute_quantifiers
                 (boolSyntax.mk_exists (variable, right)))
          end
        else if boolSyntax.is_neg body then
          boolSyntax.mk_neg (distribute_quantifiers
            (boolSyntax.mk_forall
              (variable, boolSyntax.dest_neg body)))
        else if not (Term.free_in variable body) then
          distribute_quantifiers body
        else
          boolSyntax.mk_exists (variable, body)
      end
    else if Term.is_abs term then
      let val (variable, body) = Term.dest_abs term
      in Term.mk_abs (variable, distribute_quantifiers body) end
    else if Term.is_comb term then
      let val (function, argument) = Term.dest_comb term
      in Term.mk_comb
           (distribute_quantifiers function,
            distribute_quantifiers argument)
      end
    else
      term

  fun connective_parts conjunction term =
    if conjunction andalso boolSyntax.is_conj term then
      let val (left, right) = boolSyntax.dest_conj term
      in
        connective_parts conjunction right @
        connective_parts conjunction left
      end
    else if not conjunction andalso boolSyntax.is_disj term then
      let val (left, right) = boolSyntax.dest_disj term
      in
        connective_parts conjunction right @
        connective_parts conjunction left
      end
    else
      [term]

  fun same_connective term =
    if boolSyntax.is_conj term then SOME true
    else if boolSyntax.is_disj term then SOME false
    else NONE

  fun make_connection true terms = boolSyntax.list_mk_conj terms
    | make_connection false terms = boolSyntax.list_mk_disj terms

  fun push_quantifiers_inward term =
    let
      fun gather_rev universal variables candidate =
        if (universal andalso boolSyntax.is_forall candidate) orelse
           (not universal andalso boolSyntax.is_exists candidate) then
          let
            val (raw_variable, raw_body) =
              if universal then boolSyntax.dest_forall candidate
              else boolSyntax.dest_exists candidate
          in
            if not (Term.is_comb raw_body) then
              (variables, candidate)
            else
              let
                val duplicate = Util.aconv_member raw_variable variables
                val variable =
                  if duplicate then
                    Term.variant (variables @ Term.free_vars_lr raw_body)
                      raw_variable
                  else
                    raw_variable
                val body =
                  if duplicate then substitute raw_variable variable raw_body
                  else raw_body
              in
                gather_rev universal (variable :: variables) body
              end
          end
        else
          (variables, candidate)
      (* Accumulating innermost-first costs no append per binder; the
         cluster is read outermost-first, so reverse once at the end. *)
      fun gather universal candidate =
        let val (variables, matrix) = gather_rev universal [] candidate
        in (rev variables, matrix) end
      fun merge_groups variable_cost variable groups =
        let
          val (yes, no) = List.partition
            (fn (_, used, _) => Util.aconv_member variable used) groups
        in
          if null yes then no
          else
            let
              val used = List.foldl
                (fn ((_, vars, _), result) =>
                  List.foldl (fn (item, accumulated) =>
                    if Util.aconv_member item accumulated then accumulated
                    else accumulated @ [item]) result vars)
                [] yes
              val size = List.foldl
                (fn ((_, _, cost), total) => total + cost)
                (0 : IntInf.int) yes *
                IntInf.fromInt (variable_cost variable)
            in
              (boolSyntax.T, used, size) :: no
            end
        end
      fun groups_cost groups =
        List.foldl (fn ((_, _, cost), total) => total + cost)
          (0 : IntInf.int) groups
      fun merge_in_order variable_cost order groups =
        List.foldl (fn (variable, current) =>
          merge_groups variable_cost variable current) groups order
      fun best_order variable_cost variables groups =
        let
          fun cost order = groups_cost
            (merge_in_order variable_cost order groups)
          fun choose (order, NONE) = SOME (cost order, order)
            | choose (order, SOME (best as (best_cost, _))) =
                let val candidate_cost = cost order
                in
                  if candidate_cost < best_cost then
                    SOME (candidate_cost, order)
                  else
                    SOME best
                end
        in
          #2 (valOf (List.foldl choose NONE
            (Util.all_permutations variables)))
        end
      fun greedy_order _ [] _ = []
        | greedy_order variable_cost variables groups =
            let
              fun remove chosen = List.filter
                (fn variable => not (Term.aconv chosen variable))
                  variables
              fun choose (variable, NONE) =
                    SOME (groups_cost
                      (merge_groups variable_cost variable groups), variable)
                | choose (variable,
                    SOME (best as (best_cost, _))) =
                    let
                      val candidate_cost = groups_cost
                        (merge_groups variable_cost variable groups)
                    in
                      if candidate_cost < best_cost then
                        SOME (candidate_cost, variable)
                      else
                        SOME best
                    end
              val chosen = #2 (valOf
                (List.foldl choose NONE variables))
            in
              chosen :: greedy_order variable_cost (remove chosen)
                (merge_groups variable_cost chosen groups)
            end
      fun build universal connective order groups =
        let
          fun step (variable, current) =
            let
              val (yes, no) = List.partition
                (fn (_, used) => Util.aconv_member variable used) current
            in
              if null yes then no
              else
                let
                  val connected = make_connection connective
                    (map #1 yes)
                  val quantified =
                    if universal then
                      boolSyntax.mk_forall (variable, connected)
                    else
                      boolSyntax.mk_exists (variable, connected)
                  val used = List.foldl
                    (fn ((_, vars), result) =>
                      List.foldl (fn (item, accumulated) =>
                        if Util.aconv_member item accumulated then accumulated
                        else accumulated @ [item]) result vars)
                    [] yes
                in
                  (quantified, used) :: no
                end
            end
        in
          make_connection connective
            (map #1 (List.foldl step groups order))
        end
      fun recurse candidate =
        if boolSyntax.is_forall candidate orelse
           boolSyntax.is_exists candidate then
          let
            val universal = boolSyntax.is_forall candidate
            val (variables, matrix) = gather universal candidate
            (* Match Nitpick: the current cluster treats its matrix as
               opaque.  Structural recursion resumes outside the cluster. *)
            val connective = Option.getOpt
              (same_connective matrix, true)
            val components = connective_parts connective matrix
            fun used component =
              List.filter (fn variable => Term.free_in variable component)
                variables
            val groups = map (fn component =>
              (component, used component,
               IntInf.fromInt (Term.term_size component))) components
            (* Precomputed: the permutation search asks n! * n times.
               Nitpick keeps this table innermost-first but indexes it by
               the outermost-first bound number, charging each binder its
               mirror's cardinality; that mis-orders a cluster whose types
               differ in size, so index it directly instead. *)
            val variable_cards =
              map (MFH.typical_card_of_type o Term.type_of) variables
            fun variable_cost variable =
              List.nth (variable_cards,
                Lib.index (fn other => Term.aconv variable other) variables)
            val order =
              if length variables <= quantifier_cluster_threshold then
                best_order variable_cost variables groups
              else
                greedy_order variable_cost variables groups
          in
            build universal connective order
              (map (fn (component, vars, _) => (component, vars)) groups)
          end
        else
          map_subterms recurse candidate
    in
      recurse term
    end

  (** Function specialization **)

  fun function_name term =
    case Lib.total Term.dest_thy_const term of
        SOME {Thy, Name, ...} => Thy ^ MFN.name_sep ^ Name
      | NONE => #1 (Term.dest_var term)

  fun same_function left right =
    Term.aconv left right orelse
    (Term.is_const left andalso Term.is_const right andalso
     Term.same_const left right andalso Term.type_of left = Term.type_of right)

  fun params_in_equation term =
    let
      val (_, body) = boolSyntax.strip_forall term
      val (_, conclusion) = boolSyntax.strip_imp body
      val (left, _) = boolSyntax.dest_eq conclusion
    in
      #2 (HolKernel.strip_comb left)
    end handle HOL_ERR _ => []

  fun schematic_vars_in terms =
    let
      fun add (variable, result) =
        if is_schematic_var variable andalso
           not (Util.aconv_member variable result) then
          variable :: result
        else
          result
      val variables = List.concat (map Term.free_vars_lr terms)
    in
      Listsort.sort Term.compare (List.foldl add [] variables)
    end

  (* A copy's parameters: every schematic variable of its fixed arguments,
     whatever its kind (a binder's stand-in, a specialized clause's value
     variable).  The copy takes them as its leading arguments, so its value
     depends on each.  A free variable of the goal is no parameter: it has
     one value per problem. *)
  val copy_parameters = schematic_vars_in

  fun schematize_foralls avoids axiom =
    let
      val (variables, body) = boolSyntax.strip_forall axiom
      fun make (variable, (serial, used, substitutions)) =
        let
          val fresh = fresh_value_var used serial (Term.type_of variable)
        in
          (serial + 1, fresh :: used,
           {redex = variable, residue = fresh} :: substitutions)
        end
      val (_, _, substitutions) = List.foldl make
        (1, List.concat (map Term.all_vars avoids) @ Term.all_vars axiom,
         []) variables
    in
      Term.subst (rev substitutions) body
    end

  fun specialize_fun_axiom original special fixed_indices fixed_args
        extra_args axiom =
    let
      val raw_body = schematize_foralls (fixed_args @ extra_args) axiom
      val fixed_params = Util.filter_indices fixed_indices
        (params_in_equation raw_body)
      val body = Term.subst
        (ListPair.map (fn (parameter, argument) =>
          {redex = parameter, residue = argument})
          (fixed_params, fixed_args)) raw_body
      fun is_own_call function arguments =
        same_function function original andalso
        List.all (fn index => index < length arguments) fixed_indices andalso
        ListPair.allEq (fn (left, right) => Term.aconv left right)
          (Util.filter_indices fixed_indices arguments, fixed_args)
      fun recurse candidate =
        let val (function, arguments) = HolKernel.strip_comb candidate
        in
          if is_own_call function arguments then
            Term.list_mk_comb
              (special, extra_args @
                map recurse (Util.filter_out_indices fixed_indices arguments))
          else if Term.is_abs function then
            let val (variable, abs_body) = Term.dest_abs function
            in
              Term.list_mk_comb
                (Term.mk_abs (variable, recurse abs_body),
                 map recurse arguments)
            end
          else
            Term.list_mk_comb (function, map recurse arguments)
        end
    in
      recurse body
    end

  fun is_ersatz_call ({lookups, ...} : context) original candidate =
    #ersatz_call (!lookups) original candidate

  (* The inverse of [specialize_fun_axiom]: each
     call of the copy becomes a call of its original at the fixed arguments;
     a call too short to place them raises.  A binder that a free variable
     of the fixed arguments would fall under is renamed first. *)
  fun unspecialize ((original, fixed_indices, fixed_args), special) =
    let
      val bounds = copy_parameters fixed_args
      val fixed_free = List.filter (fn variable =>
        not (Util.aconv_member variable bounds)) (Term.free_varsl fixed_args)
      val arity = length (#1 (boolSyntax.strip_fun (Term.type_of original)))
      fun merge index fixed live =
        if index = arity orelse (null fixed andalso null live) then live
        else if Lib.mem index fixed_indices then
          hd fixed :: merge (index + 1) (tl fixed) live
        else
          case live of
              argument :: rest => argument :: merge (index + 1) fixed rest
            | [] => raise err "unspecialize" "a partial call of a copy"
      fun recurse arguments candidate =
        if Term.is_comb candidate then
          let val (function, argument) = Term.dest_comb candidate
          in recurse (recurse [] argument :: arguments) function end
        else if Term.is_abs candidate then
          let
            val (variable, body) = Term.dest_abs candidate
            val (variable, body) =
              if Util.aconv_member variable fixed_free then
                let val fresh = Term.variant
                  (fixed_free @ Term.all_vars body) variable
                in (fresh, substitute variable fresh body) end
              else
                (variable, body)
          in
            Term.list_mk_comb
              (Term.mk_abs (variable, recurse [] body), arguments)
          end
        else if Term.aconv candidate special then
          let
            val count = length bounds
            val _ = if length arguments < count then
                      raise err "unspecialize" "a partial call of a copy"
                    else ()
            val (extra, live) =
              (List.take (arguments, count), List.drop (arguments, count))
            val fixed = map (Term.subst (ListPair.map (op |->)
              (bounds, extra))) fixed_args
          in
            Term.list_mk_comb (original, merge 0 fixed live)
          end
        else
          Term.list_mk_comb (candidate, arguments)
    in
      recurse []
    end

  fun static_args_in_term context original term =
    let
      val (formal_variables, matrix) = boolSyntax.strip_forall term
      fun is_formal variable = Util.aconv_member variable formal_variables
      (* [Term.dest_abs] frees a binder under its own name, so one shadowing
         a formal is aconv to it where Isabelle would see a Bound.  Keep the
         binders in scope with each call and never call an argument they
         reach static: dropping it would fix the binder's value to the one
         the call site passes. *)
      fun calls bound candidate arguments result =
        if Term.is_abs candidate then
          let val (variable, body) = Term.dest_abs candidate
          in calls (variable :: bound) body [] result end
        else if Term.is_comb candidate then
          let val (function, argument) = Term.dest_comb candidate
              val after_argument = calls bound argument [] result
          in calls bound function (argument :: arguments) after_argument end
        else if same_function candidate original orelse
                is_ersatz_call context original candidate then
          (bound, arguments) :: result
        else
          result
      val call_sites = calls [] matrix [] []
      fun applied index =
        List.all (fn (_, arguments) => index < length arguments) call_sites
      fun terms_at index =
        if applied index then
          map (fn (_, arguments) => List.nth (arguments, index)) call_sites
        else
          []
      fun locally_bound_at index =
        applied index andalso
        List.exists (fn (bound, arguments) =>
          List.exists (fn variable =>
            Term.free_in variable (List.nth (arguments, index))) bound)
          call_sites
      val maximum = List.foldl Int.max 0
        (map (fn (_, arguments) => length arguments) call_sites)
      val sets = List.tabulate (maximum, fn index =>
        Util.distinct_terms (terms_at index))
      fun first_equal singleton =
        Lib.index (fn terms =>
          length terms = 1 andalso Term.aconv (hd terms) singleton) sets
      fun classify (index, [singleton]) =
            if locally_bound_at index then NONE
            else if Term.is_var singleton andalso is_formal singleton then
              if first_equal singleton = index then SOME (index, NONE)
              else NONE
            else if Term.is_const singleton orelse
                    (Term.is_var singleton andalso
                     not (is_schematic_var singleton)) then
              SOME (index, SOME singleton)
            else
              NONE
        | classify _ = NONE
    in
      if null call_sites then []
      else List.mapPartial classify
        (Lib.enumerate 0 sets)
    end

  fun same_static ((left_index, left_term),
                   (right_index, right_term)) =
    left_index = right_index andalso
    case (left_term, right_term) of
        (NONE, NONE) => true
      | (SOME left, SOME right) => Term.aconv left right
      | _ => false

  fun static_args_in_terms context original axioms =
    case map (static_args_in_term context original) axioms of
        [] => []
      | first :: rest => List.foldl (fn (current, result) =>
          List.filter (fn parameter =>
            List.exists (fn other => same_static (parameter, other)) current)
            result) first rest

  fun is_special_eligible_arg bound argument =
    let
      val schematic = schematic_vars_in [argument]
      val enclosing = List.filter (fn variable =>
        Term.free_in variable argument) bound
      val bad = schematic @ List.filter (fn variable =>
        not (Util.aconv_member variable schematic)) enclosing
      val product = List.foldl (fn (variable, result) =>
        result * IntInf.fromInt
          (MFH.typical_card_of_type (Term.type_of variable)))
        (1 : IntInf.int) bad
    in
      null bad orelse
      product < IntInf.fromInt
        (MFH.typical_card_of_type (Term.type_of argument))
    end

  fun overlapping_indices static eligible actual_args =
    List.mapPartial (fn (index, fixed) =>
      if not (List.exists (fn eligible_index =>
           eligible_index = index) eligible) then
        NONE
      else
        case fixed of
            NONE => SOME index
          | SOME literal =>
              if index < length actual_args andalso
                 Term.aconv literal (List.nth (actual_args, index)) then
                SOME index
              else
                NONE) static

  fun special_fun_aconv
        ((original1, indices1, arguments1),
         (original2, indices2, arguments2)) =
    same_function original1 original2 andalso indices1 = indices2 andalso
    length arguments1 = length arguments2 andalso
    ListPair.allEq (fn (left, right) => Term.aconv left right)
      (arguments1, arguments2)

  (* The special functions of a function, by the
     function, newest first. *)
  fun special_cache_lookup ({index, ...} : MFH.special_funs)
        (key as (original, indices, arguments)) =
    case Redblackmap.peek (index, original) of
        NONE => NONE
      | SOME stored =>
          Option.map #2 (List.find (fn (stored_key, _) =>
            special_fun_aconv ((original, #1 stored_key, #2 stored_key), key))
            stored)

  fun add_special_fun ({entries, count, index} : MFH.special_funs)
        (key as (original, indices, arguments), special) =
    {entries = (key, special) :: entries,
     count = count + 1,
     index = Redblackmap.insert (index, original,
       ((indices, arguments), special) ::
       (case Redblackmap.peek (index, original) of
            SOME stored => stored
          | NONE => []))}

  fun specialize_consts_in_term
        (context as {specialize, special_funs, simp_table, ...} : context)
        definitional depth term =
    if not specialize orelse depth > special_max_depth then term
    else
      let
        val blacklist =
          if definitional then [MFH.term_under_def term] else []
        fun blacklisted original =
          List.exists (same_function original) blacklist
        (* [$@] has no clause: each copy is a free constant per fixed
           predicate, and the congruence axioms make two copies one choice
           function. *)
        fun is_choice original =
          MFH.is_named_const {Thy = "min", Name = "@"} original
        fun eligible_candidate original arguments =
          Term.is_const original andalso not (null arguments) andalso
          not (blacklisted original) andalso
          not (MFN.is_special_name (function_name original)) andalso
          not (MFH.is_built_in_const original) andalso
          not (MFH.is_constr original) andalso
          not (MFH.is_choice_spec_fun context original) andalso
          (MFH.is_equational_fun context original orelse
           Option.isSome (MFH.def_of_const context original) orelse
           is_choice original)
        fun replace_bound selected standins candidate =
          List.foldl (fn ((variable, standin), result) =>
            substitute variable standin result) candidate
            (ListPair.zip (selected, standins))
        fun specialize_occurrence bound original arguments =
          let
            val _ =
              if MFH.is_raw_inductive_pred context original then
                case MFH.fixpoint_refusal_reason context original of
                    SOME reason =>
                      raise Refute_ModelFinder_Util.NOT_SUPPORTED reason
                  | NONE => ()
              else ()
          in
          if not (eligible_candidate original arguments) then
            Term.list_mk_comb (original, arguments)
          else
            let
              val eligible = List.mapPartial (fn (index, argument) =>
                if is_special_eligible_arg bound argument then SOME index
                else NONE)
                (Lib.enumerate 0 arguments)
              val old_axioms = map destroy_existential_equalities
                (MFH.equational_fun_axioms context original)
              val static =
                if is_choice original then [(0, NONE)]
                else static_args_in_terms context original old_axioms
              val fixed_indices =
                overlapping_indices static eligible arguments
            in
              if null eligible orelse null fixed_indices then
                Term.list_mk_comb (original, arguments)
              else
                let
                  val fixed_args =
                    Util.filter_indices fixed_indices arguments
                  val selected_bounds = List.filter (fn variable =>
                    List.exists (Term.free_in variable) fixed_args) bound
                  fun make_standin
                        (variable, (index, used, result)) =
                    let
                      fun collides candidate = List.exists (fn other =>
                        variable_name candidate = variable_name other) used
                      fun choose serial =
                        let val candidate = MFN.mk_bound_var serial
                          (Term.type_of variable)
                        in
                          if collides candidate then choose (serial + 1)
                          else (serial, candidate)
                        end
                      val (serial, fresh) = choose (index + 1)
                    in
                      (serial, fresh :: used, result @ [fresh])
                    end
                  val (_, _, standins) = List.foldl make_standin
                    (0, List.concat (map Term.all_vars fixed_args), [])
                    selected_bounds
                  val fixed_args_in_axiom = map
                    (replace_bound selected_bounds standins) fixed_args
                  val axiom_bounds = copy_parameters fixed_args_in_axiom
                  fun actual_bound schematic =
                    case List.find (fn (standin, _) =>
                           Term.aconv schematic standin)
                           (ListPair.zip (standins, selected_bounds)) of
                        SOME (_, actual) => actual
                      | NONE => schematic
                  val actual_bounds = map actual_bound axiom_bounds
                  val live_args =
                    Util.filter_out_indices fixed_indices arguments
                  val extra_args = actual_bounds @ live_args
                  val extra_types = map Term.type_of axiom_bounds
                  val (binder_types, body_type) =
                    boolSyntax.strip_fun (Term.type_of original)
                  val special_type = boolSyntax.list_mk_fun
                    (extra_types @
                     Util.filter_out_indices fixed_indices binder_types,
                     body_type)
                  val key =
                    (original, fixed_indices, fixed_args_in_axiom)
                in
                  case special_cache_lookup (!special_funs) key of
                      SOME special =>
                        Term.list_mk_comb (special, extra_args)
                    | NONE =>
                        let
                          val special = MFN.mk_special
                            (#count (!special_funs) + 1)
                            (function_name original) special_type
                          val axiom_extra_args = axiom_bounds
                          val new_axioms = map
                            (specialize_fun_axiom original special
                              fixed_indices fixed_args_in_axiom
                              axiom_extra_args) old_axioms
                          val _ = special_funs :=
                            add_special_fun (!special_funs) (key, special)
                          val _ = MFH.add_simps simp_table special new_axioms
                        in
                          Term.list_mk_comb (special, extra_args)
                        end
                end
            end
          end
        fun recurse bound candidate =
          if Term.is_abs candidate then
            let
              val (variable, raw_body) = Term.dest_abs candidate
              (* Bound-variable identity is represented by a HOL term below.
                 Alpha-rename a shadowing binder before adding it to that
                 environment, so selected_bounds cannot conflate its outer
                 namesake with this local binding. *)
              val (variable, body) =
                if List.exists (Term.aconv variable) bound then
                  let val fresh = Term.variant
                    (bound @ Term.all_vars raw_body) variable
                  in (fresh, substitute variable fresh raw_body) end
                else
                  (variable, raw_body)
            in
              Term.mk_abs (variable, recurse (bound @ [variable]) body)
            end
          else if Term.is_comb candidate then
            let
              val (head, arguments) = HolKernel.strip_comb candidate
              val arguments' = map (recurse bound) arguments
            in
              if Term.is_const head then
                specialize_occurrence bound head arguments'
              else
                Term.list_mk_comb (recurse bound head, arguments')
            end
          else
            candidate
      in
        recurse [] term
      end

  type special_triple = int list * term list * term

  fun fixed_lookup index (indices, terms, _) =
    let
      fun find [] [] = NONE
        | find (current :: rest_indices) (term :: rest_terms) =
            if current = index then SOME term
            else find rest_indices rest_terms
        | find _ _ = NONE
    in
      find indices terms
    end

  (* The second copy's parameters, renamed apart from every variable of
     the two copies, keeping their order. *)
  fun captured_apart first_terms second_terms =
    let
      val used = List.concat (map Term.all_vars (first_terms @ second_terms))
      fun collides candidate =
        List.exists (fn other =>
          variable_name candidate = variable_name other) used
      fun rename (variable, (serial, renaming)) =
        let
          fun choose serial =
            let val candidate = MFN.mk_bound_var serial
              (Term.type_of variable)
            in
              if collides candidate then choose (serial + 1)
              else (serial, candidate)
            end
          val (serial, fresh) = choose serial
        in
          (serial + 1, renaming @ [{redex = variable, residue = fresh}])
        end
      val (_, renaming) =
        List.foldl rename (0, []) (copy_parameters second_terms)
    in
      Term.subst renaming
    end

  fun special_congruence_axiom original_type
        ((first_indices, first_terms, first_special) : special_triple)
        ((second_indices, raw_second_terms, second_special)
           : special_triple) =
    let
      val apart = captured_apart first_terms raw_second_terms
      val first = (first_indices, first_terms, first_special)
      val second_terms = map apart raw_second_terms
      val second = (second_indices, second_terms, second_special)
      val first_bounds = copy_parameters first_terms
      val second_bounds = map apart (copy_parameters raw_second_terms)
      val (argument_types, _) = boolSyntax.strip_fun original_type
      val maximum = List.foldl Int.max (~1)
        (#1 first @ #1 second)
      fun variable index = MFN.mk_cong_var index
        (List.nth (argument_types, index))
      (* A term fixed on one side reaches the other through a congruence
         variable: a definition's left side holds vacuously on an argument
         with no value, so the term itself there would leave the two
         specializations unrelated. *)
      fun fixed index term = boolSyntax.mk_eq (variable index, term)
      fun step (index, (premises, first_args, second_args)) =
        case (fixed_lookup index first, fixed_lookup index second) of
            (SOME left, SOME right) =>
              if Term.aconv left right then
                (premises, first_args, second_args)
              else
                (add_aconv (boolSyntax.mk_eq (left, right)) premises,
                 first_args, second_args)
          | (SOME left, NONE) =>
              (add_aconv (fixed index left) premises, first_args,
               second_args @ [variable index])
          | (NONE, SOME right) =>
              (add_aconv (fixed index right) premises,
               first_args @ [variable index], second_args)
          | (NONE, NONE) =>
              (premises, first_args @ [variable index],
               second_args @ [variable index])
      val (premises, first_args, second_args) = List.foldl step
        ([], [], []) (Util.index_seq 0 (maximum + 1))
      val conclusion = boolSyntax.mk_eq
        (Term.list_mk_comb
           (first_special, first_bounds @ first_args),
         Term.list_mk_comb
           (second_special, second_bounds @ second_args))
    in
      boolSyntax.list_mk_imp (premises, conclusion)
    end

  fun special_congruence_axioms
        (context as {special_funs, ...} : context) seen is_assigned =
    let
      (* The groups by function, each triple
         consed on, the group of the last triple first: kept by function in
         a map with the position of its last triple, and listed by that
         position, latest first. *)
      fun add_group ((position, ((original, indices, terms), special)),
                     groups) =
        let
          val triples =
            case Redblackmap.peek (groups, original) of
                SOME (_, triples) => triples
              | NONE => []
        in
          Redblackmap.insert (groups, original,
            (position, (indices, terms, special) :: triples))
        end
      val raw_groups =
        map (fn (original, (_, triples)) => (original, triples))
          (Listsort.sort (fn ((_, (left, _)), (_, (right, _))) =>
             Int.compare (right, left))
             (Redblackmap.listItems
                (List.foldl add_group (Redblackmap.mkDict Term.compare)
                   (Lib.enumerate 0 (#entries (!special_funs))))))
      val groups = map (fn (original, triples) =>
        (original,
         if HOLset.member (seen, original) then ([], [], original) :: triples
         else triples)) raw_groups
      (* Every two copies of a function are related, the original among
         them when it is seen: a copy related only through a third one
         loses its value where that third one has none.  A copy with
         parameters is related to itself too, at two values of them, since
         its rows at different values may be equal arguments. *)
      fun captures (_, terms, _) = not (null (copy_parameters terms))
      fun pairs original [] = []
        | pairs original ((triple as (_, _, special)) :: rest) =
            List.mapPartial (fn other as (_, _, other_special) =>
              if is_assigned special andalso is_assigned other_special then
                NONE
              else
                SOME (special_congruence_axiom (Term.type_of original)
                  triple other))
              (if captures triple then triple :: rest else rest) @
            pairs original rest
    in
      List.concat (map (fn (original, triples) =>
        pairs original triples) groups)
    end

  fun is_trivial_equation term =
    case Lib.total boolSyntax.dest_eq term of
        SOME (left, right) => Term.aconv left right
      | NONE => false

  fun axioms_for_term
        (context as {user_axioms, evals, nondefs, nondef_table, ...}
          : context) negated =
    let
      val mono_nondefs = List.filter (not o MFH.is_poly_term) nondefs
      val poly_nondefs = List.filter MFH.is_poly_term nondefs
      (* Term.compare is alpha-invariant (src/0/Term.sml: the Abs case
         compares binder types and de Bruijn bodies only), so these HOLsets
         decide exactly what the old linear Term.aconv scans decided.  The
         lists stay for output order; the sets carry the membership tests. *)
      val no_terms = HOLset.empty Term.compare
      datatype kind = Definition | Nondefinition
      (* A definition's clause that is trivial once unfolded calls its
         constant with the arguments of its left side: recursion with no
         evidence that it is well-founded, unless the constant is a
         fixpoint's.  Its head is read before unfolding replaces it. *)
      fun note_trivial clause =
        let val head = MFH.term_under_def clause
        in
          if MFA.is_fixpoint_head context head then ()
          else #underdetermined context :=
                 head :: !(#underdetermined context)
        end
      (* FIXME: why ~1?  This exactly mirrors Nitpick's axiom-side
         skolemization depth. *)
      (* A definition's clause is skolemized at neutral polarity: its
         condition becomes part of an assignment trusted both ways. *)
      fun trivial_clause term =
        is_trivial_equation (#2 (boolSyntax.strip_forall term))
      fun add_axiom definitional depth axiom accumulator =
        if definitional andalso trivial_clause axiom then
          (note_trivial axiom; accumulator)
        else
          let
            val unfolded = MFH.unfold_defs_in_term context axiom
            val (kind, polarity) =
              if definitional then (Definition, Util.Neut)
              else (Nondefinition, Util.Pos)
          in
            if definitional andalso trivial_clause unfolded then
              (note_trivial axiom; accumulator)
            else
              add_base kind depth
                (skolemize_term_with_origins [] context ~1 polarity unfolded)
                accumulator
          end
      and add_base kind depth base
            (accumulator as (seen, definitions, def_set, nondefinitions,
                             nondef_set)) =
        let
          val target =
            case kind of
                Definition => def_set
              | Nondefinition => nondef_set
        in
          if is_trivial_equation base orelse HOLset.member (target, base) then
            accumulator
          else
            let
              val normalized = specialize_consts_in_term context
                (kind = Definition) depth base
            in
              if HOLset.member (target, normalized) then
                accumulator
              else
                add_axioms_for_term (depth + 1) [] normalized
                  (case kind of
                       Definition =>
                         (seen, normalized :: definitions,
                          HOLset.add (def_set, normalized),
                          nondefinitions, nondef_set)
                     | Nondefinition =>
                         (seen, definitions, def_set,
                          normalized :: nondefinitions,
                          HOLset.add (nondef_set, normalized)))
            end
        end
      and add_axioms_for_type depth ty accumulator =
        let
          val arguments =
            if Type.is_vartype ty then []
            else #Args (Type.dest_thy_type ty)
          val with_arguments = List.foldl
            (fn (argument, result) =>
              add_axioms_for_type depth argument result)
            accumulator arguments
          (* These axioms quantify over atom variables only (README,
             "Encodings"); the registration behind them is a fact used. *)
          val () = MFH.use_registration ty
          val encoding_axioms =
            if #max_bisim_depth context >= 0 andalso
               MFH.is_codatatype ty then
              MFH.codatatype_bisim_axioms context ty
            else if MFH.is_quot_type ty then
              MFH.optimized_quot_type_axioms context ty
            else if MFH.is_typedef ty then
              MFH.optimized_typedef_axioms ty
            else []
        in
          List.foldl (fn (axiom, result) =>
            add_axiom false depth axiom result) with_arguments
            encoding_axioms
        end
      and add_axioms_for_term depth bound term
            (accumulator as
               (seen, definitions, def_set, nondefinitions, nondef_set)) =
        if Term.is_const term orelse is_special_var term orelse
           is_generated_const term then
          let val already = HOLset.member (seen, term)
          in
            if already orelse MFH.is_built_in_const term then
              add_axioms_for_type depth (Term.type_of term) accumulator
            else if depth > axioms_max_depth then
              raise Refute_ModelFinder_Util.TOO_LARGE
                ("Refute_ModelFinder_Preproc.axioms_for_term",
                 "too many nested axioms")
            else
              let
                val next =
                  (HOLset.add (seen, term), definitions, def_set,
                   nondefinitions, nondef_set)
                val with_axioms =
                  if MFH.is_rep_fun term then
                    add_axioms_for_term depth [] (MFH.mate_of_rep_fun term)
                      next
                  else if MFH.is_constr term then
                    next
                  else if MFH.is_descr term then
                    List.foldl (fn (axiom, result) =>
                      add_axiom false depth axiom result) next
                      (MFH.equational_fun_axioms context term)
                  else if MFH.is_raw_inductive_pred context term then
                    (case MFH.fixpoint_refusal_reason context term of
                         SOME reason =>
                           raise Refute_ModelFinder_Util.NOT_SUPPORTED reason
                       | NONE => List.foldl (fn (axiom, result) =>
                           add_axiom true depth axiom result) next
                           (MFH.equational_fun_axioms context term))
                  else if MFH.is_fixpoint_bound_const term orelse
                          MFH.is_raw_equational_fun context term then
                    List.foldl (fn (axiom, result) =>
                      add_axiom true depth axiom result) next
                      (MFH.equational_fun_axioms context term)
                  else if MFH.is_choice_spec_fun context term then
                    List.foldl (fn (axiom, result) =>
                      add_axiom false depth axiom result) next
                      (MFH.choice_spec_props_for_const context term)
                  else
                    (case MFH.def_of_const context term of
                         SOME _ => List.foldl (fn (axiom, result) =>
                           add_axiom true depth axiom result) next
                           (MFH.equational_fun_axioms context term)
                       | NONE =>
                           (* HOL keeps no record of which constants are
                              unspecified: a typedef's bijections or a
                              specification it does not store reach here
                              too, so a constant with nothing sent leaves
                              the model Potential.  refuteTheory's own
                              constants (bisimulation, markers) are the
                              encodings' to pin. *)
                           let
                             val axioms =
                               if user_axioms = SOME false then []
                               else MFH.nondef_props_for_const nondef_table
                                      term
                             val unsent = #unsent_constants context
                           in
                             if null axioms andalso Term.is_const term andalso
                                #Thy (Term.dest_thy_const term) <> "refute"
                             then
                               unsent := term :: !unsent
                             else ();
                             List.foldl (fn (axiom, result) =>
                               add_axiom false depth axiom result) next
                               axioms
                           end)
              in
                add_axioms_for_type depth (Term.type_of term) with_axioms
              end
          end
        else if Term.is_var term then
          add_axioms_for_type depth (Term.type_of term) accumulator
        else if Term.is_comb term then
          let
            val (function, argument) = Term.dest_comb term
            val first = add_axioms_for_term depth bound function accumulator
          in
            add_axioms_for_term depth bound argument first
          end
        else if Term.is_abs term then
          let
            val (variable, body) = Term.dest_abs term
            val first = add_axioms_for_term depth (variable :: bound)
              body accumulator
          in
            add_axioms_for_type depth (Term.type_of variable) first
          end
        else
          accumulator
      fun eval_axiom (serial, term) =
        boolSyntax.mk_eq
          (MFN.mk_eval serial (Term.type_of term), term)
      val eval_axioms = map eval_axiom (Lib.enumerate 0 evals)
      val initial = add_axioms_for_term 1 [] negated
        (no_terms, [], no_terms, [], no_terms)
      val with_evals = List.foldr
        (fn (axiom, result) => add_axiom true 1 axiom result)
        initial eval_axioms
      val (final_seen, clauses, _, selected_nondefs, _) =
        if user_axioms = SOME true then
          (List.app MFH.use_fact mono_nondefs;
           List.foldl (fn (axiom, result) =>
             add_axiom false 1 axiom result) with_evals mono_nondefs)
        else
          with_evals
      (* Each defined constant's clauses become
         one assignment, unknown where none applies; a clause that is no
         assignment's is sent as an ordinary fact too. *)
      val ordered = rev clauses
      val heads = List.foldl (fn (clause, heads) =>
        add_aconv (MFH.term_under_def clause) heads) [] ordered
      fun group head =
        let
          val members = List.filter (fn clause =>
            Term.aconv (MFH.term_under_def clause) head) ordered
          val arity = List.foldl Int.max 0
            (List.mapPartial (Lib.total MFA.clause_arity) members)
          val matched = map (fn clause =>
            (clause, MFA.clause_of context is_schematic_var arity clause))
            members
        in
          {head = head, arity = arity,
           clauses = List.mapPartial #2 matched,
           unused = map #1 (List.filter (not o Option.isSome o #2) matched)}
        end
      val groups = map group heads
      val seen_list = HOLset.listItems final_seen
      val unproven =
        MFA.recursion_evidence context
          {assigned = map (fn {head, clauses, ...} => (head, clauses))
             groups,
           specifications = List.mapPartial (fn constant =>
             if Term.is_const constant andalso
                MFH.is_choice_spec_fun context constant then
               SOME (constant, List.filter (fn axiom =>
                 Term.free_in constant axiom) selected_nondefs)
             else NONE) seen_list,
           copies = map (fn entry as ((original, _, fixed), special) =>
             {copy = special, fixed = fixed, original = original,
              unspecialize = unspecialize entry})
             (#entries (!(#special_funs context)))}
      val _ = #underdetermined context :=
        unproven @ !(#underdetermined context)
      val assignments = map (fn {head, arity, clauses, ...} =>
        MFA.assignment context head arity clauses) groups
      (* Two assigned heads agree through their assignments, or one has no
         evidence and every model is Potential, so their congruence is not
         sent: its premise reads true where the fixed term has no atom.
         Otherwise a congruence only rules out disagreeing values: an
         unassigned head's values lie within an assigned one's, and two
         unassigned heads are compatible wherever both have a value. *)
      fun is_assigned head =
        List.exists (fn {head = other, clauses, ...} =>
          not (null clauses) andalso Term.aconv other head) groups
      val assigned_side = is_assigned o #1 o HolKernel.strip_comb
      fun as_assignment axiom =
        let
          val (premises, conclusion) = boolSyntax.strip_imp_only axiom
          val (first, second) = boolSyntax.dest_eq conclusion
          val (mode, left, right) =
            if assigned_side first then (MFA.Within, second, first)
            else if assigned_side second then (MFA.Within, first, second)
            else (MFA.Compat, first, second)
          (* Both copies' parameters and the congruence variables. *)
          val variables = schematic_vars_in [axiom]
          val atoms = Lib.mapi (fn index => fn variable =>
            MFN.mk_atom_var index (Term.type_of variable)) variables
          val rename = Term.subst (ListPair.map (fn (redex, residue) =>
            {redex = redex, residue = residue}) (variables, atoms))
        in
          boolSyntax.list_mk_forall (atoms,
            boolSyntax.list_mk_imp (map rename premises,
              boolSyntax.mk_eq
                (rename left, MFA.mk_assign mode (rename right))))
        end
      val congruence_axioms = map as_assignment
        (special_congruence_axioms context final_seen is_assigned)
      val got_all_mono_user_axioms =
        user_axioms = SOME true orelse null mono_nondefs
    in
      (negated :: selected_nondefs @ List.concat (map #unused groups),
       assignments @ congruence_axioms,
       got_all_mono_user_axioms, null poly_nondefs)
    end

  fun uncurry_prefix_for count prefix =
    MFN.uncurry_prefix ^ Int.toString count ^ "@" ^
    Int.toString prefix ^ MFN.name_sep

  fun uncurry_name term =
    case Lib.total Term.dest_thy_const term of
        SOME {Thy, Name, ...} => Thy ^ MFN.name_sep ^ Name
      | NONE => #1 (Term.dest_var term)

  (* The uncurry table is a map from a constant
     to the fewest arguments it was seen with. *)
  fun empty_uncurry_table () = Redblackmap.mkDict Term.compare

  fun add_to_uncurry_table context term table =
    let
      fun update constant arity entries =
        case Redblackmap.peek (entries, constant) of
            NONE => Redblackmap.insert (entries, constant, arity)
          | SOME old =>
              Redblackmap.insert (entries, constant, Int.min (old, arity))
      fun skippable candidate =
        MFH.is_built_in_const candidate orelse
        MFH.is_nonfree_constr candidate orelse
        MFN.is_sel (uncurry_name candidate)
      fun recurse candidate arguments entries =
        if Term.is_comb candidate then
          let
            val (function, argument) = Term.dest_comb candidate
            val entries = recurse argument [] entries
          in recurse function (argument :: arguments) entries end
        else if Term.is_abs candidate then
          recurse (#2 (Term.dest_abs candidate)) [] entries
        else if Term.is_const candidate orelse
                is_generated_const candidate then
          if skippable candidate then entries
          else update candidate (length arguments) entries
        else entries
    in
      recurse term [] table
    end

  fun uncurry_term table term =
    let
      fun lookup candidate = Redblackmap.peek (table, candidate)
      fun recurse candidate arguments =
        if Term.is_comb candidate then
          let val (function, argument) = Term.dest_comb candidate
          in recurse function (recurse argument [] :: arguments) end
        else if Term.is_abs candidate then
          let val (variable, body) = Term.dest_abs candidate
          in MFH.s_betapplys
            (Term.mk_abs (variable, recurse body []), arguments) end
        else if Term.is_const candidate orelse
                is_generated_const candidate then
          (case lookup candidate of
               SOME arity =>
                 if arity < 2 then MFH.s_betapplys (candidate, arguments)
                 else
                   let
                     val (all_argument_tys, result_ty) =
                       boolSyntax.strip_fun (Term.type_of candidate)
                     val argument_tys = List.take (all_argument_tys, arity)
                     val prefix =
                       if MFH.is_iterator_type (hd argument_tys) then 1
                       else
                         let
                           fun count [] result = result
                             | count (ty :: tys) result =
                                 if ty = Type.bool then count tys (result + 1)
                                 else result
                         in count argument_tys 0 end
                     val tuple_count = arity - prefix
                   in
                     if tuple_count < 2 then
                       MFH.s_betapplys (candidate, arguments)
                     else
                       let
                         val before_arguments = List.take (arguments, prefix)
                         val tuple_arguments = List.take
                           (List.drop (arguments, prefix), tuple_count)
                         val after_arguments = List.drop (arguments, arity)
                         val before_tys = List.take (argument_tys, prefix)
                         val tuple_tys = List.drop (argument_tys, prefix)
                         val remaining_argument_tys =
                           List.drop (all_argument_tys, arity)
                         val tuple_ty = pairSyntax.list_mk_prod tuple_tys
                         val new_ty = boolSyntax.list_mk_fun
                           (before_tys @ [tuple_ty] @ remaining_argument_tys,
                            result_ty)
                         val name = uncurry_prefix_for tuple_count prefix ^
                           uncurry_name candidate
                         val uncurried = MFN.mk_reserved_var name new_ty
                       in
                         MFH.s_betapplys
                           (uncurried,
                            before_arguments @
                            [pairSyntax.list_mk_pair tuple_arguments] @
                            after_arguments)
                       end
                   end
             | NONE => MFH.s_betapplys (candidate, arguments))
        else MFH.s_betapplys (candidate, arguments)
    in
      recurse term []
    end

  (* Uncurrying packs an assignment's parameters
     into a tuple.  The tuple becomes one parameter and its components are
     selected from it, so that boxing it keeps one atom per column: boxed
     leaves would make a box value that may not be in scope. *)
  fun regroup_parameters term =
    let
      val (params, matrix) = boolSyntax.strip_forall term
      val (premises, equation) = boolSyntax.strip_imp_only matrix
      val (left, right) = boolSyntax.dest_eq equation
      val (head, arguments) = HolKernel.strip_comb left
      fun selectors tuple [_] = [tuple]
        | selectors tuple (_ :: rest) =
            pairSyntax.mk_fst tuple :: selectors (pairSyntax.mk_snd tuple) rest
        | selectors _ [] = []
      fun regroup (argument, (made, substitution, kept)) =
        let val leaves = pairSyntax.strip_pair argument
        in
          if length leaves < 2 orelse
             not (List.all (fn leaf => Util.aconv_member leaf kept) leaves)
          then (made @ [argument], substitution, kept)
          else
            let
              val tuple = MFN.mk_param_var (length params + length made)
                (Term.type_of argument)
            in
              (made @ [tuple],
               substitution @ ListPair.map (op |->)
                 (leaves, selectors tuple leaves),
               List.filter (fn param => not (Util.aconv_member param leaves))
                 kept @ [tuple])
            end
        end
      val (arguments', substitution, params') =
        List.foldl regroup ([], [], params) arguments
    in
      if null substitution orelse not (isSome (MFA.dest_assign right)) then
        term
      else
        boolSyntax.list_mk_forall (params',
          boolSyntax.list_mk_imp (map (Term.subst substitution) premises,
            boolSyntax.mk_eq (HolKernel.list_mk_comb (head, arguments'),
              Term.subst substitution right)))
    end
    handle HOL_ERR _ => term

  (* A constructor or built-in constant applied to
     fewer arguments than it takes, one of the missing arguments having a
     function type, is eta-expanded before boxing, so that its binders are
     boxed like any binder of the goal.  The encoder would otherwise expand
     it itself, over the unboxed types of the signature.  One result per
     distinct subterm. *)
  fun eta_expand_partial context original =
    let
      val memo = ref (Redblackmap.mkDict Term.compare)
      fun arity head =
        if MFH.is_constr head then
          SOME (length (MFH.constructor_arg_types head))
        else if Term.is_const head then MFH.arity_of_built_in_const head
        else NONE
      fun domains 0 _ = []
        | domains count ty =
            let val (domain, range) = Type.dom_rng ty
            in domain :: domains (count - 1) range end
      fun walk candidate =
        if Term.is_comb candidate orelse Term.is_abs candidate then
          (case Redblackmap.peek (!memo, candidate) of
               SOME result => result
             | NONE =>
                 let val result = step candidate
                 in memo := Redblackmap.insert (!memo, candidate, result);
                    result
                 end)
        else step candidate
      and step candidate =
        if Term.is_abs candidate then
          let val (variable, body) = Term.dest_abs candidate
          in Term.mk_abs (variable, walk body) end
        else
          let
            val (head, arguments) = HolKernel.strip_comb candidate
            val head' = if Term.is_abs head then walk head else head
            val rebuilt = Term.list_mk_comb (head', map walk arguments)
            val supplied = length arguments
          in
            case arity head of
                SOME total =>
                  if total > supplied andalso
                     List.exists MFH.is_fun_type
                       (List.drop (domains total (Term.type_of head),
                                   supplied))
                  then MFH.eta_expand rebuilt (total - supplied)
                  else rebuilt
              | NONE => rebuilt
          end
    in walk original end

  fun polarity_index Util.Pos = 0
    | polarity_index Util.Neg = 1
    | polarity_index Util.Neut = 2

  (* Boxing works on shared terms, one result per
     distinct (subterm, polarity) under one environment of renamed binders,
     one per distinct (term, type) in the coercions.  An environment carries
     its own table, since a binder's replacement changes what its body
     becomes. *)
  fun box_fun_and_pair_core context original =
    MFH.with_sharing_memo (fn () =>
    let
      val original_vars = Term.all_vars original
      fun boxes_by_polarity polarity existential =
        polarity = Util.Neut orelse
        (polarity = Util.Pos andalso existential) orelse
        (polarity = Util.Neg andalso not existential)
      (* A pair-typed binder with more leaves
         than a relation has columns is boxed whatever its polarity. *)
      fun is_wide_tuple ty =
        MFH.is_pair_type ty andalso
        length (MFH.factor_types ty) > Refute_Forl.max_arity 2
      fun type_size ty =
        if Type.is_vartype ty then 1
        else 1 + List.foldl (op +) 0
          (map type_size (#Args (Type.dest_thy_type ty)))
      (* A congruence that only rules out disagreeing values compares its
         sides unboxed: a box reads none outside its atoms. *)
      fun unbox_common left_ty right_ty =
        if left_ty = right_ty then left_ty
        else
          let
            fun parts is_box is_plain dest ty =
              if is_box ty then
                let val args = MFH.boxed_type_args ty
                in SOME (hd args, List.nth (args, 1)) end
              else if is_plain ty then SOME (dest ty)
              else NONE
            val function =
              parts MFH.is_funbox_type MFH.is_fun_type Type.dom_rng
            val pair =
              parts MFH.is_pairbox_type MFH.is_pair_type pairSyntax.dest_prod
          in
            case (function left_ty, function right_ty) of
                (SOME (domain, left_range), SOME (_, right_range)) =>
                  Type.--> (domain, unbox_common left_range right_range)
              | _ =>
                  case (pair left_ty, pair right_ty) of
                      (SOME (left_first, left_second),
                       SOME (right_first, right_second)) =>
                        pairSyntax.mk_prod
                          (unbox_common left_first right_first,
                           unbox_common left_second right_second)
                    | _ => raise err "unbox_common" "incompatible types"
          end
      type environment =
        {pairs : (term * term) list,
         memo : ((term * int), term) Redblackmap.dict ref}
      fun new_environment pairs : environment =
        {pairs = pairs,
         memo = ref (Redblackmap.mkDict (fn ((t1, p1), (t2, p2)) =>
           case Term.compare (t1, t2) of
               EQUAL => Int.compare (p1, p2)
             | order => order))}
      fun env_lookup ({pairs, ...} : environment) =
        AList.lookup (Lib.uncurry Term.aconv) pairs
      fun rebind ({pairs, ...} : environment) variable new_ty body =
        let
          val environment = pairs
          val (name, _) = Term.dest_var variable
          (* A changed binder type may coincide with a free representation
             variable.  Also avoid replacements of outer binders whose
             formerly distinct types collapse under boxing. *)
          val variable' = Term.variant
            (original_vars @ map #2 environment)
            (Term.mk_var (name, new_ty))
        in
          (variable', body,
           new_environment ((variable, variable') :: environment))
        end
      fun quantifier environment polarity existential candidate =
        let
          val (variable, body) =
            if existential then boolSyntax.dest_exists candidate
            else boolSyntax.dest_forall candidate
          val old_ty = Term.type_of variable
          (* A function-typed binder is boxed, whatever the quantifier and
             its polarity: a universal over a box below its exact card keeps
             the incomplete-type guard of [choose_reps_in_nut].  Other types
             keep the polarity rule: a boxed pair-typed universal is one box
             atom that is never split.  Otherwise a pair stays flat, with
             the functions inside it boxed. *)
          val new_ty =
            case parameter_type variable of
                SOME ty => ty
              | NONE =>
                (* a wide tuple is boxed (see [is_wide_tuple]) *)
                if is_wide_tuple old_ty then
                  MFH.box_type context MFH.InPair old_ty
                else if MFH.is_fun_type old_ty orelse
                   boxes_by_polarity polarity existential then
                  MFH.box_type context MFH.InFunLHS old_ty
                else MFH.box_type context MFH.InConstrArg old_ty
          val (variable', body', environment') =
            rebind environment variable new_ty body
          val transformed = recurse environment' polarity body'
        in
          if existential then boolSyntax.mk_exists (variable', transformed)
          else boolSyntax.mk_forall (variable', transformed)
        end
      (* An assignment's atom parameter ranges over the atoms of its
         argument's type in the boxed head, so the assignment fixes the head
         on its whole domain. *)
      and parameter_type variable =
        if not (ranges_over_atoms variable) then NONE
        else
          let
            val matrix = #2 (boolSyntax.strip_forall original)
            val (left, right) =
              boolSyntax.dest_eq (#2 (boolSyntax.strip_imp_only matrix))
            (* A congruence's parameter may sit on its right side only. *)
            val sides =
              case MFA.dest_assign right of
                  SOME (MFA.Exact, _) => [left]
                | SOME (_, body) => [left, body]
                | NONE => [left]
            (* Uncurrying packs parameters into tuples. *)
            fun find (argument, domain) =
              if Term.aconv variable argument then SOME domain
              else if pairSyntax.is_pair argument then
                let
                  val (left, right) = pairSyntax.dest_pair argument
                  val (left_ty, right_ty) =
                    if MFH.is_pair_type domain then pairSyntax.dest_prod domain
                    else
                      let val args = MFH.boxed_type_args domain
                      in (hd args, List.nth (args, 1)) end
                in
                  case find (left, left_ty) of
                      NONE => find (right, right_ty)
                    | found => found
                end
              else NONE
            fun from_side side =
              let val (head, arguments) = HolKernel.strip_comb side
              in
                if MFH.is_descr head then NONE
                else
                  Lib.get_first find (ListPair.zip (arguments,
                    #1 (boolSyntax.strip_fun (Term.type_of (constant head)))))
              end
          in
            Lib.get_first from_side sides
          end
          handle HOL_ERR _ => NONE
      and equality environment left right =
        let
          val left' = recurse environment Util.Neut left
          val left_ty = Term.type_of left'
        in
          case MFA.dest_assign right of
              SOME (MFA.Exact, body) =>
                let val body' = recurse environment Util.Neut body
                in
                  boolSyntax.mk_eq (left', MFA.mk_assign MFA.Exact
                    (MFH.coerce_term context left_ty (Term.type_of body')
                       body'))
                end
            | SOME (mode, body) =>
                let
                  val body' = recurse environment Util.Neut body
                  val body_ty = Term.type_of body'
                  val common = unbox_common left_ty body_ty
                in
                  boolSyntax.mk_eq
                    (MFH.coerce_term context common left_ty left',
                     MFA.mk_assign mode
                       (MFH.coerce_term context common body_ty body'))
                end
            | NONE =>
                let
                  val right' = recurse environment Util.Neut right
                  val right_ty = Term.type_of right'
                  val common =
                    if type_size left_ty <= type_size right_ty then left_ty
                    else right_ty
                in
                  boolSyntax.mk_eq
                    (MFH.coerce_term context common left_ty left',
                     MFH.coerce_term context common right_ty right')
                end
        end
      and application environment function argument =
        let
          val function' = recurse environment Util.Neut function
          val function_ty = Term.type_of function'
          val (callable, domain_ty) =
            if MFH.is_fun_type function_ty then
              (function', #1 (Type.dom_rng function_ty))
            else if MFH.is_funbox_type function_ty then
              let
                val arguments = MFH.boxed_type_args function_ty
                val domain = List.nth (arguments, 0)
                val range = List.nth (arguments, 1)
                val constructor = hd
                  (MFH.data_type_constrs context function_ty)
                val underlying_ty = Type.-->(domain, range)
              in
                (MFH.select_nth_constr_arg context constructor function' 0
                   underlying_ty, domain)
              end
            else raise err "box_fun_and_pair_in_term"
              "application operator has a nonfunction type"
          val argument' = recurse environment Util.Neut argument
          val old_argument_ty = Term.type_of argument'
        in
          MFH.s_betapply
            (callable, MFH.coerce_term context domain_ty old_argument_ty
              argument')
        end
      (* A built-in keeps its signature, with each
         type variable instantiated by a type that has a function type in it
         taken as the box type a bound variable of that type has: [TC] over
         sets is [TC] over the boxes of sets.  An operand of function type
         stays an unboxed value, as the encoder reads it, and no coercion
         between the signature and a boxed operand makes a binder over an
         unboxed function type. *)
      and built_in_signature candidate ty =
        case Lib.total Term.dest_thy_const candidate of
            NONE => ty
          | SOME {Thy, Name, ...} =>
              let
                fun has_function candidate_ty =
                  MFH.is_fun_type candidate_ty orelse
                  (not (Type.is_vartype candidate_ty) andalso
                   List.exists has_function
                     (#Args (Type.dest_thy_type candidate_ty)))
                val generic = Term.type_of
                  (Term.prim_mk_const {Thy = Thy, Name = Name})
                val boxed = map (fn {redex, residue} =>
                  {redex = redex,
                   residue =
                     if has_function residue then
                       MFH.box_type context MFH.InFunLHS residue
                     else residue})
                  (Type.match_type generic ty)
              in Type.type_subst boxed generic end
              handle HOL_ERR _ => ty
      and constant candidate =
        let
          val ty = Term.type_of candidate
          val new_ty =
            if (case Lib.total Term.dest_var candidate of
                    SOME (name, _) => MFN.is_quot_normal_name name
                  | NONE => false) then
              let
                val (domain, _) = Type.dom_rng ty
                val boxed = MFH.box_type context MFH.InFunLHS domain
              in Type.-->(boxed, boxed) end
            else if MFH.is_descr candidate andalso MFH.is_fun_type ty then
              let
                val result_ty = #2 (Type.dom_rng ty)
                val boxed_result =
                  MFH.box_type context MFH.InFunLHS result_ty
              in
                Type.-->(Type.-->(boxed_result, Type.bool), boxed_result)
              end
            else if MFH.is_built_in_const candidate then
              built_in_signature candidate ty
            else if MFH.is_nonfree_constr candidate then
              MFH.box_type context MFH.InConstr ty
            else if (case Lib.total Term.dest_var candidate of
                        SOME (name, _) => MFN.is_sel name
                      | NONE => MFH.is_record_get context candidate) then
              MFH.box_type context MFH.InSel ty
            else MFH.box_type context MFH.InExpr ty
        in
          MFH.retype_constant "box" candidate new_ty
        end
      and recurse (environment : environment) polarity candidate =
        if Term.is_comb candidate orelse Term.is_abs candidate then
          let
            val _ = MFH.tally MFH.box_counts
            val key = (candidate, polarity_index polarity)
          in
            case Redblackmap.peek (!(#memo environment), key) of
                SOME result => result
              | NONE =>
                  let
                    val _ = MFH.enter MFH.box_counts
                    val result = recurse_step environment polarity candidate
                  in
                    #memo environment :=
                      Redblackmap.insert (!(#memo environment), key, result);
                    result
                  end
          end
        else recurse_step environment polarity candidate
      and recurse_step environment polarity candidate =
        if boolSyntax.is_forall candidate then
          quantifier environment polarity false candidate
        else if boolSyntax.is_exists candidate then
          quantifier environment polarity true candidate
        else if boolSyntax.is_eq candidate then
          let val (left, right) = boolSyntax.dest_eq candidate
          in equality environment left right end
        else if boolSyntax.is_neg candidate then
          boolSyntax.mk_neg (recurse environment
            (Util.flip_polarity polarity) (boolSyntax.dest_neg candidate))
        else if boolSyntax.is_imp_only candidate then
          let val (left, right) = boolSyntax.dest_imp candidate
          in boolSyntax.mk_imp
            (recurse environment (Util.flip_polarity polarity) left,
             recurse environment polarity right)
          end
        else if boolSyntax.is_conj candidate then
          let val (left, right) = boolSyntax.dest_conj candidate
          in boolSyntax.mk_conj
            (recurse environment polarity left,
             recurse environment polarity right)
          end
        else if boolSyntax.is_disj candidate then
          let val (left, right) = boolSyntax.dest_disj candidate
          in boolSyntax.mk_disj
            (recurse environment polarity left,
             recurse environment polarity right)
          end
        else if Term.is_comb candidate then
          let val (function, argument) = Term.dest_comb candidate
          in application environment function argument end
        else if Term.is_abs candidate then
          let
            val (variable, body) = Term.dest_abs candidate
            (* A lambda binder is boxed like a quantifier's. *)
            val variable_ty = Term.type_of variable
            val (variable', body', environment') =
              rebind environment variable
                (* a wide tuple is boxed *)
                (if is_wide_tuple variable_ty then
                   MFH.box_type context MFH.InPair variable_ty
                 else if MFH.is_fun_type variable_ty then
                   MFH.box_type context MFH.InFunLHS variable_ty
                 else MFH.box_type context MFH.InConstrArg variable_ty)
                body
          in
            Term.mk_abs (variable', recurse environment' Util.Neut body')
          end
        else if Term.is_var candidate then
          (case env_lookup environment candidate of
               SOME replacement => replacement
             | NONE =>
                 if is_generated_const candidate then
                   constant candidate
                 else
                   (* Upstream boxes a Free unconditionally and consults its
                      definition's left-hand side only for a schematic Var
                      (nitpick_preproc.ML, [do_term]).  HOL4 has no kernel
                      Var, and a definition's variables are bound atom
                      variables here, so every free variable is boxed. *)
                   let val (name, ty) = Term.dest_var candidate
                   in Term.mk_var (name, MFH.box_type context MFH.InExpr ty)
                   end)
        else if Term.is_const candidate then constant candidate
        else candidate
    in
      recurse (new_environment []) Util.Pos original
    end)

  (* Tests compare each result with the
     unshared implementation's; it is called with the context, the pass's
     input and its output. *)
  val box_check : (context -> term -> term -> unit) ref =
    ref (fn _ => fn _ => fn _ => ())

  fun box_fun_and_pair_in_term context original =
    let val result = box_fun_and_pair_core context original
    in (!box_check) context original result; result end

  fun do_tail context destroy_constrs term =
    let
      val destroyed_sets = destroy_set_Collect term
      val pulled =
        if destroy_constrs then
          destroyed_sets
          |> pull_out_universal_constrs context
          |> pull_out_existential_constrs context
        else
          destroyed_sets
    in
      pulled
      |> destroy_pulled_out_constrs context destroy_constrs
      |> curry_assms
      |> destroy_universal_equalities
      |> destroy_existential_equalities
      |> simplify_constrs_and_sels context
      |> distribute_quantifiers
      |> push_quantifiers_inward
      |> close_form_boxed context (simplify_constrs_and_sels context)
    end

  (* A test sees each preprocessed problem: it is
     given a function that makes a fresh context for the problem, the
     context that was used, the negated goal and the result. *)
  val preprocess_check :
    ((unit -> context) -> context -> term ->
     term list * term list * term list * bool * bool * bool -> unit) ref =
    ref (fn _ => fn _ => fn _ => fn _ => ())

  (* The passes of preprocessing report to
     [note] before each starts, the passes over the axioms before each
     axiom, and [note] may end the call there.  [pass_observer] sees the
     same text after it; a test makes a pass slow with it. *)
  val pass_observer : (string -> unit) ref = ref (fn _ => ())

  fun counted pass done total =
    pass ^ ", " ^ Int.toString done ^ " of " ^ Int.toString total

  fun preprocess_formulas_noting (note : string -> unit)
        (context as
          {binary_ints, destroy_constrs, needs, ...} : context)
        negated =
    let
      (* a pass reports to [note] *)
      fun pass text = (note text; !pass_observer text)
      (* [f] over [items], each counted before it starts. *)
      fun map_counted name f items =
        let
          val total = length items
          val done = ref 0
        in
          map (fn item =>
            (pass (counted name (!done) total);
             done := !done + 1;
             f item)) items
        end
      (* the passes over the goal, one by one *)
      val _ = pass "unfolding the goal"
      val unfolded = MFH.unfold_defs_in_term context negated
      val _ = pass "closing and skolemizing the goal"
      val skolemized = unfolded
        |> close_form
        |> skolemize_term_and_more context max_skolem_depth
      val _ = pass "specializing constants of the goal"
      val prepared = specialize_consts_in_term context false 0 skolemized
      (* a pass reports before it starts *)
      val _ = pass "collecting axioms"
      val (nondefinitions, definitions, got_all_mono_user_axioms,
           no_poly_user_axioms) =
        axioms_for_term context prepared
      val _ = pass ("choosing binary integers over " ^
        Int.toString (length nondefinitions) ^ " axioms and " ^
        Int.toString (length definitions) ^ " definitions")
      (* A concrete-width word is its own numeric carrier: the encoder reads
         a word atom's value from its universe index, which is its Kodkod
         integer only while [int_bounds] stays sequential - that is, while
         binarization is off.  The numeral inside a word literal ([5w] is
         [n2w 5]) would otherwise switch binarization on and leave every
         word atom without an integer value, so a word type vetoes the smart
         choice.  [:char] is the same carrier and vetoes for the same reason,
         its literals being [CHR] of a numeral.  A typedef over [num] or
         [int] vetoes it for a second reason: binarized, its bound is a
         numeral needing a carrier atom of its own, which no scope the search
         grows in lockstep provides.  A forced [binary_ints] still wins in
         every case; the encoder then refuses the word or char operation by
         name, and reaches the typedef only at a hand-named [card num]. *)
      val all_axioms = nondefinitions @ definitions
      val vetoes_binarization = MFH.binarization_veto_test ()
      val binarize =
        case binary_ints of
            SOME false => false
          | _ =>
              List.all may_use_binary_ints all_axioms andalso
              (binary_ints = SOME true orelse
               (List.exists should_use_binary_ints all_axioms andalso
                not (List.exists vetoes_binarization all_axioms)))
      val box = MFH.boxes_anything context
      val needed_terms =
        case needs of
            SOME terms =>
              (List.app MFN.assert_user_goal terms;
               map_counted "unfolding the needed values"
                 (MFH.unfold_defs_in_term context) terms)
          | NONE => []
      (* The needed values pass through [uncurry_term] too, so the table
         is built from them as well: a constant they apply to fewer
         arguments than the axioms do is uncurried at that arity. *)
      val uncurry_terms =
        if binarize then
          map_counted "binarizing the axioms and needed values"
            binarize_nat_and_int_in_term (all_axioms @ needed_terms)
        else all_axioms @ needed_terms
      val uncurry_table =
        if box then
          let
            val total = length uncurry_terms
            val done = ref 0
          in
            (* each term is counted *)
            List.foldl (fn (term, table) =>
              (pass (counted "building the uncurry table" (!done) total);
               done := !done + 1;
               add_to_uncurry_table context term table))
              (empty_uncurry_table ()) uncurry_terms
          end
        else empty_uncurry_table ()
      fun before_box term =
        let
          val binarized =
            if binarize then binarize_nat_and_int_in_term term else term
        in
          if box then
            binarized
            |> eta_expand_partial context
            |> uncurry_term uncurry_table
            |> regroup_parameters
          else binarized
        end
      fun do_middle term =
        if box then box_fun_and_pair_in_term context (before_box term)
        else before_box term
      val need_ts =
        case needs of
            (* counted *)
            SOME _ => map_counted "boxing the needed values"
              do_middle needed_terms
          (* Upstream leaves automatic needed-value inference as a FIXME.
             NONE therefore deliberately enables no needed-value reasoning. *)
          | NONE => []
      (* the axioms and definitions are counted *)
      val nondefinitions' = map_counted "boxing the axioms" (fn term =>
        do_tail context destroy_constrs (do_middle term))
        nondefinitions
      val definitions' = map_counted "boxing the definitions" (fn term =>
        do_tail context destroy_constrs (do_middle term))
        definitions
      (* the box invariant is checked on the result *)
      val _ = pass "checking the box invariant"
      (* nothing is boxed when the configuration turns boxing off *)
      val _ = if box then MFH.check_boxed_binders
                (nondefinitions' @ definitions' @ need_ts)
              else ()
    in
      (nondefinitions', definitions', need_ts,
       got_all_mono_user_axioms, no_poly_user_axioms, binarize)
    end

  (* the unnoted form *)
  fun preprocess_formulas context negated =
    preprocess_formulas_noting (fn _ => ()) context negated
end
