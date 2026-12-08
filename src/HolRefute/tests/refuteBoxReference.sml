(* The boxing pass as it was before it worked on shared terms, kept as the
   reference the selftest compares the shared pass with: [reference_box]
   is the pass with its coercions and eta-contraction, each walking a term
   as a tree.  Copied from the model finder's source before the change; do
   not "improve" it. *)
structure refuteBoxReference =
struct
  (* holdep sees a dependency only from an [open] or a qualified name, not
     from the right-hand side of a structure alias. *)
  local open Refute_ModelFinder_Names Refute_ModelFinder_Preproc
            Refute_ModelFinder_Util Refute_ModelFinder_Assign in end
  open Refute_ModelFinder_HOL
  structure MFH = Refute_ModelFinder_HOL
  structure MFN = Refute_ModelFinder_Names
  structure MFP = Refute_ModelFinder_Preproc
  structure MFA = Refute_ModelFinder_Assign
  structure Util = Refute_ModelFinder_Util
  infix |>
  fun err function message =
    Feedback.mk_HOL_ERR "refuteBoxReference" function message
  val is_generated_const = MFP.is_generated_const

  fun reference_eta_contract term =
    if Term.is_abs term then
      let
        val (variable, body) = Term.dest_abs term
        val contracted_body = reference_eta_contract body
      in
        if Term.is_comb contracted_body andalso
           Term.aconv (#2 (Term.dest_comb contracted_body)) variable andalso
           not (Term.free_in variable
             (#1 (Term.dest_comb contracted_body))) then
          reference_eta_contract (#1 (Term.dest_comb contracted_body))
        else
          Term.mk_abs (variable, contracted_body)
      end
    else if Term.is_comb term then
      let val (function, argument) = Term.dest_comb term
      in Term.mk_comb (reference_eta_contract function, reference_eta_contract
        argument) end
    else
      term

  fun reference_construct_value context constructor raw_arguments =
    let val arguments = map reference_eta_contract raw_arguments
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

  fun reference_coerce_term context new_ty old_ty term =
    if new_ty = old_ty then term
    else if is_funbox_type new_ty then
      let
        val arguments = boxed_type_args new_ty
        val domain = List.nth (arguments, 0)
        val range = List.nth (arguments, 1)
        val function_ty = Type.-->(domain, range)
        val function = reference_coerce_term context function_ty old_ty term
      in
        reference_construct_value context (boxed_constructor context new_ty)
          [function]
      end
    else if is_funbox_type old_ty then
      let
        val arguments = boxed_type_args old_ty
        val domain = List.nth (arguments, 0)
        val range = List.nth (arguments, 1)
        val expanded = constr_expand context old_ty term
        val function = hd (#2 (HolKernel.strip_comb expanded))
      in
        reference_coerce_term context new_ty (Type.-->(domain, range)) function
      end
    else if is_fun_type new_ty andalso is_fun_type old_ty then
      let
        val (new_domain, new_range) = Type.dom_rng new_ty
        val (old_domain, old_range) = Type.dom_rng old_ty
        val variable = Term.variant (Term.all_vars term)
          (Term.mk_var ("x", new_domain))
        val old_argument = reference_coerce_term context old_domain new_domain
          variable
        val body = Term.mk_comb (term, old_argument)
      in
        Term.mk_abs (variable,
          reference_coerce_term context new_range old_range body)
      end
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
            reference_coerce_term context new_arg old_arg argument)
          (ListPair.zip (new_args, old_args), arguments)
      in
        if is_pair_type new_ty then pairSyntax.mk_pair
          (List.nth (coerced, 0), List.nth (coerced, 1))
        else reference_construct_value context (boxed_constructor context
          new_ty)
          coerced
      end
    else
      raise err "reference_coerce_term"
        ("incompatible types " ^ Parse.type_to_string old_ty ^ " and " ^
         Parse.type_to_string new_ty)

  fun reference_box context original =
    let
      val original_vars = Term.all_vars original
      fun positive_existential polarity existential =
        (polarity = Util.Pos andalso existential) orelse
        (polarity = Util.Neg andalso not existential)
      (* as in the pass it is compared with *)
      fun is_wide_tuple ty =
        MFH.is_pair_type ty andalso
        length (MFH.factor_types ty) > Refute_Forl.max_arity 2
      fun type_size ty =
        if Type.is_vartype ty then 1
        else 1 + List.foldl (op +) 0
          (map type_size (#Args (Type.dest_thy_type ty)))
      (* As in the pass it is compared with: a congruence that only rules
         out disagreeing values compares its sides unboxed. *)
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
      val env_lookup = AList.lookup (Lib.uncurry Term.aconv)
      fun rebind environment variable new_ty body =
        let
          val (name, _) = Term.dest_var variable
          (* A changed binder type may coincide with a free representation
             variable.  Also avoid replacements of outer binders whose
             formerly distinct types collapse under boxing. *)
          val variable' = Term.variant
            (original_vars @ map #2 environment)
            (Term.mk_var (name, new_ty))
        in (variable', body, (variable, variable') :: environment) end
      fun quantifier environment polarity existential candidate =
        let
          val (variable, body) =
            if existential then boolSyntax.dest_exists candidate
            else boolSyntax.dest_forall candidate
          val old_ty = Term.type_of variable
          (* a function-typed binder is boxed whatever its polarity, as in
             the pass it is compared with *)
          val new_ty =
            case parameter_type variable of
                SOME ty => ty
              | NONE =>
                if is_wide_tuple old_ty then
                  MFH.box_type context MFH.InPair old_ty
                else if MFH.is_fun_type old_ty orelse
                   polarity = Util.Neut orelse
                   positive_existential polarity existential then
                  MFH.box_type context MFH.InFunLHS old_ty
                else MFH.box_type context MFH.InConstrArg old_ty
          val (variable', body', environment') =
            rebind environment variable new_ty body
          val transformed = recurse environment' polarity body'
        in
          if existential then boolSyntax.mk_exists (variable', transformed)
          else boolSyntax.mk_forall (variable', transformed)
        end
      (* As in the pass it is compared with: an assignment's atom parameter
         takes its argument's type in the boxed head, and its body the type
         of its left side. *)
      and parameter_type variable =
        if not (MFN.ranges_over_atoms
                  (#1 (Term.dest_var variable))) then NONE
        else
          let
            val matrix = #2 (boolSyntax.strip_forall original)
            val (left, right) =
              boolSyntax.dest_eq (#2 (boolSyntax.strip_imp_only matrix))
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
          handle Feedback.HOL_ERR _ => NONE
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
                    (reference_coerce_term context left_ty
                       (Term.type_of body') body'))
                end
            | SOME (mode, body) =>
                let
                  val body' = recurse environment Util.Neut body
                  val body_ty = Term.type_of body'
                  val common = unbox_common left_ty body_ty
                in
                  boolSyntax.mk_eq
                    (reference_coerce_term context common left_ty left',
                     MFA.mk_assign mode
                       (reference_coerce_term context common body_ty body'))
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
                    (reference_coerce_term context common left_ty left',
                     reference_coerce_term context common right_ty right')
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
            else raise err "reference_box"
              "application operator has a nonfunction type"
          val argument' = recurse environment Util.Neut argument
          val old_argument_ty = Term.type_of argument'
        in
          MFH.s_betapply
            (callable, reference_coerce_term context domain_ty old_argument_ty
              argument')
        end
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
      (* a built-in's signature with the types
         that have a function type in them boxed, as in the pass this is
         compared with *)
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
              handle Feedback.HOL_ERR _ => ty
      and recurse environment polarity candidate =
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
            val variable_ty = Term.type_of variable
            val (variable', body', environment') =
              rebind environment variable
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
                   let val (name, ty) = Term.dest_var candidate
                   in Term.mk_var (name, MFH.box_type context MFH.InExpr ty)
                   end)
        else if Term.is_const candidate then constant candidate
        else candidate
    in
      recurse [] Util.Pos original
    end
end
