structure HOL_to_ACL2 :> HOL_to_ACL2 =
struct

open HolKernel boolLib bossLib Elim_Lambda
     pairTheory listTheory hol_to_acl2Theory

open HOLsexp List;

val ERR = mk_HOL_ERR  "HOL_to_ACL2";

(*---------------------------------------------------------------------------*)
(* Basic definitions underpinning examples                                   *)
(*---------------------------------------------------------------------------*)

val basis_defs =
  [cond_thm, COMMA_def, FST, SND, suc_thm, leq_thm, HD, null_thm]

(*---------------------------------------------------------------------------*)
(* Tags on elements to be translated                                         *)
(*---------------------------------------------------------------------------*)

fun mk_implicit ty =
    mk_thy_type{Tyop="implicit",Thy="hol_to_acl2", Args = [ty]};

val THM_const  = prim_mk_const{Thy="hol_to_acl2",Name="THM"}
val GOAL_const = prim_mk_const{Thy="hol_to_acl2",Name="GOAL"}
val SPEC_const = prim_mk_const{Thy="hol_to_acl2",Name="SPEC"};

fun mk_named_thm name thm =
 let val v = mk_var(name,bool)
 in
   THM_def |> SPEC v |> SPEC (concl thm) |> GSYM |> C EQ_MP TRUTH
 end

fun dest_named_thm thm =
 let val (c,[v,th]) = strip_comb $ concl thm
 in if same_const THM_const c then
       (fst $ dest_var v,th)
    else failwith ""
 end
 handle _ => raise ERR "dest_named_thm" "";

fun mk_named_goal name tm =
 let val v = mk_var(name,bool)
 in
   GOAL_def |> SPEC v |> SPEC tm |> SYM |> C EQ_MP TRUTH
 end

fun dest_named_goal thm =
 let val (c,[v,tm]) = strip_comb $ concl thm
 in if same_const GOAL_const c then
       (fst $ dest_var v,tm)
    else failwith ""
 end
 handle _ => raise ERR "dest_named_goal" "";

fun mk_spec clist thm =
 let val tys = map type_of clist
     val consts_var = mk_var("consts", list_mk_fun(tys,bool))
     val consts_comb = list_mk_comb(consts_var, clist)
 in
   SPEC_def |> ISPEC consts_comb |> SPEC (concl thm) |> GSYM |> C EQ_MP TRUTH
 end

fun dest_spec thm =
 let val (c,[consts,tm]) = strip_comb $ concl thm
 in if same_const SPEC_const c then
       (snd $ strip_comb consts,tm)
    else failwith ""
 end
 handle _ => raise ERR "dest_spec" "";

(*---------------------------------------------------------------------------*)
(* A variable with a prime (') in its name is not a valid ACL2 identifier.   *)
(* Use numbers instead.                                                      *)
(*---------------------------------------------------------------------------*)

fun mk_bind a b = {redex=a, residue=b}

fun flip {redex,residue} = mk_bind residue redex

fun tick c = c = #"'"

fun tick_free s =
    let open Substring
    in isEmpty $ snd $ splitl (not o tick) (full s) end

fun tick_free_var v =
    is_var v andalso tick_free $ fst $ dest_var v

fun tick_free_const c =
    is_const c andalso tick_free (fst $ dest_const c)

fun untick s =
  let open Substring
      fun num_of ticks = full $ Int.toString $ size ticks
      fun splits ss =
          let val (ss1,ss2) = splitl (not o tick) ss
          in if isEmpty ss2 then
                [ss1]
             else
               let val (ss2a,ss2b) = splitl tick ss2
               in ss1 :: num_of ss2a :: splits ss2b end
          end
  in
     Substring.concat $ splits $ full s
  end

fun untick_var v =
    mk_var $ (untick ## I) $ dest_var v

fun remove_free_ticks tm =
    let val fvs = free_vars tm
        val fvs' = map untick_var fvs
        val theta = map2 mk_bind fvs fvs'
    in (subst theta tm, theta) end

val remove_bound_ticks =
    let fun trav t =
        if is_abs t then
           let val (v,body) = dest_abs t
               val s = fst $ dest_var v
           in rename_bvar (untick s) $ mk_abs(v, trav body) end else
        if is_comb t then
           mk_comb (trav $ rator t, trav $ rand t)
        else
           t
   in trav end

fun remove_ticks t =
    let val (t',theta) = remove_free_ticks t
    in (remove_bound_ticks t',theta) end

(*---------------------------------------------------------------------------*)
(* NB: invocation of ALPHA will fail in case free vars have ticks removed.   *)
(* So the above code is more general ... should be OK because all thms sent  *)
(* to ACL2 should be fully quantified.                                       *)
(*---------------------------------------------------------------------------*)

fun rm_ticks th =
    EQ_MP (ALPHA (concl th) (fst $ remove_ticks $ concl th)) th

fun const_has_ticks c =
    is_const c andalso not $ tick_free_const c

fun wf_term t theta =
    Lib.all tick_free_var $ all_vars t
     andalso
    aconv t (subst (map flip theta) t)
     andalso
    null (find_terms const_has_ticks t)

fun test_tick_elim t = uncurry wf_term $ remove_ticks t

(*---------------------------------------------------------------------------*)
(* Get rid of lambdas in a term/theorem by creating definitions for them.    *)
(*---------------------------------------------------------------------------*)

fun unlambda_term t =
  case Elim_Lambda.lift_lambdas t
    of NONE => ([],REFL t)
     | SOME (equiv,defs) => (defs, equiv)

fun unlambda thm =
  case Elim_Lambda.lift_lambdas (concl thm)
    of NONE => ([],thm)
     | SOME (equiv,defs) => (defs, EQ_MP equiv thm)

(*---------------------------------------------------------------------------*)
(* Top-level universal quantifiers shouldn't be unlambda'ed. A special case  *)
(* is conjunctions of the form                                               *)
(*                                                                           *)
(*   (!x1 ... xn. P1 x1 .. xn) /\ ... /\ (!y1 ... yk. Pj y1 ... yk)          *)
(*                                                                           *)
(* Taken naively, all the universals would get unlambda'ed, but the handling *)
(* on the ACL2(zfc) side treats each conjunct separately, and the top-level  *)
(* universals for each conjunct get added to a variable context so unlambda  *)
(* should not be done. This should only apply for definitions. Theorems and  *)
(* goals should have only universal binders at the prefix and no binding     *)
(* constructs otherwise.                                                     *)
(*---------------------------------------------------------------------------*)

fun unlambda_conj thm =
  case CONJUNCTS thm
    of [] => raise ERR "unlambda_conj" "empty conjuncts (error!)"
     | conjs =>
       let val unconjs = map unlambda conjs
           val (locals,unlambs) = unzip unconjs
       in (List.concat locals, LIST_CONJ unlambs) end

(*---------------------------------------------------------------------------*)
(* Lambda-lifting means that entities destined for translation to defhol     *)
(* format aren't single objects anymore, but bundles of auxiliary            *)
(* definitions plus the lifted entity (when lifting is needed).              *)
(*                                                                           *)
(* There is an extra complication that may arise when lifting a recursive    *)
(* definition. Elimination of lambda expressions from a definition happens   *)
(* after the definition is made. The new auxiliary definitions can introduce *)
(* what seem to be mutual recursions. Consider                               *)
(*                                                                           *)
(*   fact n = case n of 0 => 1 | _ => n * fact (n - 1)                       *)
(*                                                                           *)
(* The surface syntax renders a RHS that is actually                         *)
(*                                                                           *)
(*   num_CASE n 1 (\v1. n * fact (n-1))                                      *)
(*                                                                           *)
(* Lambda lifting makes the auxiliary definition                             *)
(*                                                                           *)
(*   Lam_31 n v1 = n * fact (n − 1)                                          *)
(*                                                                           *)
(* and also delivers the lifted version of the original:                     *)
(*                                                                           *)
(*   fact n = num_CASE n 1 (Lam_31 n)                                        *)
(*                                                                           *)
(* It may seem as though there is now a mutual recursion between "fact" and  *)
(* "Lam_31". But this is an illusion. This relationship has been created     *)
(* post-definition  of fact and shouldn't be taken as being part of the      *)
(* recursion equations to be solved.                                         *)
(*                                                                           *)
(* On the ACL2(zfc) side, the attitude is that the HOL-side definition event *)
(* has introduced some constants and asserted some axioms, and only those    *)
(* steps have to be replicated. But we have to take into consideration that  *)
(* constants need to be installed in the signature before they are mentioned *)
(* in formulas. So we divide the auxiliary defs into those that stand by     *)
(* themselves, and those that are in "pseudo-mutual-recursion" with the      *)
(* original constant(s) being defined. The latter get put into a defhol form *)
(* with the lifted original definition.                                      *)
(*                                                                           *)
(* For the above example, this means that the auxiliary definitions are      *)
(* split into (A) zero independent definitions and (B) one joint defhol      *)
(* combining the definition for Lam_31 with that of the lifted original.     *)
(*---------------------------------------------------------------------------*)

datatype bundle
  = THM  of string * thm * (thm list * thm) option
  | GOAL of string * term * (thm list * term) option
  | DEF  of thm * (thm list * thm list * thm) option
  | SPEC of term list * thm * (thm list * thm list * thm) option
  | DTYPE of hol_type * term list * term list

val head = fst o strip_comb
fun dest_atom t = dest_var t handle _ => dest_const t
val eqn_head = head o lhs o snd o strip_forall
fun conj_heads conj = op_mk_set aconv (map eqn_head (strip_conj conj))

(*---------------------------------------------------------------------------*)
(* Normalize possibly mutually recursive equations. Most of the code in      *)
(* sort_defs builds to a call to Defn.sort_eqns, followed by a phase of      *)
(* figuring out which, if any, auxiliary eqns have been dragged into a       *)
(* clique with the lifted original.                                          *)
(*---------------------------------------------------------------------------*)

fun sort_defs (aux,lifted) =
 let val aux_eqns = map concl aux
     val aux_conjs = List.concat (map strip_conj aux_eqns)
     val bare_aux_conjs = map (snd o strip_forall) aux_conjs
     val lifted_eqns = concl lifted
     val bare_lifted_conjs = map (snd o strip_forall) (strip_conj lifted_eqns)
     val aux_consts = map eqn_head bare_aux_conjs
     val lifted_consts = op_mk_set aconv (map eqn_head bare_lifted_conjs)
     val aux_vars = map (mk_var o dest_const) aux_consts
     val lifted_vars = map (mk_var o dest_const) lifted_consts
     val theta = map2 (curry op |->) (aux_consts @ lifted_consts) (aux_vars @ lifted_vars)
     val all_veqns = map (subst theta) (bare_aux_conjs @ bare_lifted_conjs)
     val sorted = Defn.sort_eqns (list_mk_conj all_veqns)
     val sorted_heads = map conj_heads sorted
     val lifted_vars' = first (op_mem aconv (hd lifted_vars)) sorted_heads
     val aux_vars' = op_set_diff aconv aux_vars lifted_vars'
     val aux_vars'_names = map (fst o dest_var) aux_vars'
     fun is_aux' th = mem (fst $ dest_atom $ eqn_head $ concl th) aux_vars'_names
     val (aux',aux'') = partition is_aux' aux
 in
   (aux', aux'')
 end handle e => raise wrap_exn "HOL_to_ACL2" "sort_defs" e;

fun thm_bundle name thm =
    let val (aux,revised) = unlambda thm
        val opt = if null aux then NONE else SOME(aux,revised)
    in THM (name, thm, opt) end

fun goal_bundle name tm =
    let val (aux,equiv) = unlambda_term tm
        val opt = if null aux then NONE else SOME(aux,rhs(concl equiv))
    in GOAL (name, tm, opt) end

fun def_bundle thm =
    let val (aux,def') = unlambda_conj thm
    in if null aux then
          DEF (thm, NONE)
       else
        let val (aux', aux'') = sort_defs (aux,def')
        in DEF (thm, SOME(aux', aux'', def')) end
    end

fun spec_bundle consts thm =
    let val (aux,thm') = unlambda_conj thm
    in if null aux then
          SPEC(consts,thm,NONE)
       else
        let val (aux', aux'') = sort_defs (aux,thm')
        in SPEC (consts, thm, SOME(aux', aux'', thm')) end
    end

(*---------------------------------------------------------------------------*)
(* Nullary polymorphic constructors become functions over their tyvars       *)
(*---------------------------------------------------------------------------*)

fun label_implicit tyv =
    HOLFlags.trace ("Kernel.Vartype_Format_Complaint",0) mk_vartype
    $ "!!"^dest_vartype tyv

fun dest_implicit tyv =
    let val s = dest_vartype tyv
    in if String.isPrefix "!!" s then
          String.extract(s,2,NONE)
       else raise ERR "dest_implicit" ""
    end handle _ => raise ERR "dest_implicit" ""

val is_implicit = can dest_implicit

(*---------------------------------------------------------------------------*)
(* Identify "implicit" type variables and put them at the beginning of a     *)
(* constructor's type.                                                       *)
(*---------------------------------------------------------------------------*)

fun dtype_bundle ty =
    let fun fiddle c =
        let val (cname,cty) = dest_const c
            val (atys,rty) = strip_fun cty (* rty is constructed type *)
            val all_tyvars = type_vars rty
            val dom_tyvars = type_varsl atys
            val sorted_tyvars = Listsort.sort Type.compare all_tyvars
            val implicits = set_diff sorted_tyvars dom_tyvars
        in mk_var(cname,list_mk_fun(map label_implicit implicits,cty))
        end
       val constrs = TypeBase.constructors_of ty
   in
     DTYPE (ty, constrs, map fiddle constrs)
   end

fun constr_app clause =
    clause |> strip_forall |> snd
           |> dest_eq |> fst
           |> rand

fun constr_apps dty =
    TypeBase.axiom_of dty
       |> concl
       |> strip_forall |> snd
       |> strip_exists |> snd
       |> strip_conj
       |> map constr_app
       |> filter (equal dty o type_of)

fun dty_accessors dty =
    let val capps = constr_apps dty
        val tyName = fst $ dest_type dty
        val tyax = TypeBase.axiom_of dty
        fun mk_def name tm =
            Prim_rec.new_recursive_definition
              {name = name^"_def", rec_axiom = tyax, def = tm}
        fun mk_constr_defs capp =
            let val (c,args) = strip_comb capp
                val proj_name = tyName^"_" ^ (fst $ dest_const c) ^ "_proj"
                fun mk_proj_name i = proj_name^"_"^Int.toString i
            in case args
               of [] => (c,[])
                | [a] =>
                  let val proj_var = mk_var(proj_name,dty --> type_of a)
                      val eqn = mk_eq (mk_comb(proj_var,capp), a)
                  in (c,[mk_def proj_name eqn])
                  end
               | multi =>
                 let val proj_names = map mk_proj_name $ upto 1 (length args)
                     val tys = map (fn a => dty --> type_of a) args
                     val proj_vars = map2 (curry mk_var) proj_names tys
                     val proj_apps = map (C (curry mk_comb) capp) proj_vars
                     val eqns = map2 (curry mk_eq) proj_apps args
                 in (c, map2 mk_def proj_names eqns) end
            end
    in
      map mk_constr_defs capps
    end

fun dty_cases dty accessors =
    let val v = mk_var("x",dty)
        fun dest_acc th =
            th |> concl
               |> strip_forall |> snd
               |> dest_eq |> fst |> dest_comb
        fun mk_clause (c,[]) = mk_eq(v,c)
          | mk_clause (c,accs) =
            let val pairs = map dest_acc accs
                val projns = map fst pairs
                val papps = map (C (curry mk_comb) v) projns
                val capp = list_mk_comb(c,papps)
            in mk_eq(v,capp) end
        val clauses = map mk_clause accessors
        val goal = mk_forall(v,list_mk_disj clauses)
        val rwts = List.concat $ map snd accessors
    in
      prove(goal,Cases >> SIMP_TAC bool_ss rwts)
    end

fun dty_defs dty =
    let fun is_dty_size th =
            th |> concl
               |> strip_forall |> snd
               |> lhs |> rand |> type_of
               |> equal dty
        val dty_size =
            dty |> TypeBase.size_of |> snd
                |> CONJUNCTS
                |> filter is_dty_size
                |> LIST_CONJ
    in
      ([TypeBase.case_def_of dty, dty_size],
       dty_accessors dty)
    end

fun dty_thms dty accessors =
    let open TypeBase
        val tyName = fst $ dest_type dty
        fun cat s = strcat tyName s
        val lift_foralls = SIMP_RULE bool_ss [PULL_FORALL]
    in [(cat "_one_one",  lift_foralls $ one_one_of dty),
        (cat "_distinct", lift_foralls $ distinct_of dty),
        (cat "_cases",    dty_cases dty accessors)] end

fun full_dtype_bundle dty =
    let val (defs, accessors) = dty_defs dty
        val accessor_defs = List.concat $ map snd accessors
    in dtype_bundle dty ::
       (map def_bundle (defs @ accessor_defs)) @
       (map (uncurry thm_bundle) $ dty_thms dty accessors) end

fun pp_const c =
    let open HOLPP
        val (n,ty) = dest_const c
    in block CONSISTENT 0
          [add_string n, add_string " ", pp_type ty] end

fun pp_bundle_comment (THM(name,orig,NONE)) =
    let open HOLPP
    in block CONSISTENT 0
         [add_string "#|", NL,
          add_string ("Theorem: "^name), NL, NL,
          add_string"   ", block CONSISTENT 3 [pp_thm orig], NL,
          add_string "|#",NL] end
  | pp_bundle_comment (THM(name,orig,SOME(aux,final))) =
    let open HOLPP
    in block CONSISTENT 0
         [add_string "#|", NL,
          add_string ("Theorem: "^name), NL, NL,
          add_string"   ", block CONSISTENT 3 [pp_thm orig], NL,NL,
          add_string "Auxiliary definitions:", NL, NL,
          add_string"   ",
          block CONSISTENT 3 (pr_list pp_thm [NL] aux), NL,NL,
          add_string "Lifted theorem:", NL,NL,
          add_string"   ",block CONSISTENT 3 [pp_thm final], NL,
          add_string "|#",NL] end
  | pp_bundle_comment (GOAL(name,orig,NONE)) =
    let open HOLPP
    in block CONSISTENT 0
         [add_string "#|", NL,
          add_string ("Goal: "^name), NL, NL,
          add_string"   ", block CONSISTENT 3 [pp_term orig], NL,
          add_string "|#",NL] end
  | pp_bundle_comment (GOAL(name,orig,SOME(defs,final))) =
    let open HOLPP
    in block CONSISTENT 0
         [add_string "#|", NL,
          add_string ("Goal: "^name), NL, NL,
          add_string"   ", block CONSISTENT 3 [pp_term orig], NL,NL,
          add_string "Auxiliary definitions:", NL, NL,
          add_string"   ",
          block CONSISTENT 0 (pr_list pp_thm [NL] defs), NL,NL,
          add_string "Lifted goal:", NL,NL,
          add_string"   ", block CONSISTENT 3 [pp_term final], NL,
          add_string "|#",NL] end
  | pp_bundle_comment (DEF(orig,NONE)) =
    let open HOLPP
    in block CONSISTENT 0
         [add_string "#|", NL,
          add_string "Definition:", NL,NL,
          add_string"   ",
          block CONSISTENT 3 [pp_thm orig], NL,
          add_string "|#",NL] end
  | pp_bundle_comment (DEF(orig,SOME(aux,aux',final))) =
    let open HOLPP
    in block CONSISTENT 0
        ([add_string "#|", NL,
          add_string "Definition:", NL, NL,
          add_string"   ",
          block CONSISTENT 3 [pp_thm orig], NL, NL]
          @
          (if not $ null aux then
              [add_string "Auxiliary definitions:",
               NL, NL,
               add_string"   ",
               block CONSISTENT 3 (pr_list pp_thm [NL] aux), NL,NL]
           else [])
          @
          (if not $ null aux' then
              [add_string "Auxiliary definitions (pseudo mutual recursion):",
               NL, NL,
               add_string"   ",
               block CONSISTENT 3 (pr_list pp_thm [NL] aux'), NL,NL]
           else [])
          @
          [add_string "Lifted definition:", NL,NL,
           add_string"   ", block CONSISTENT 3 [pp_thm final],NL,
           add_string "|#",NL]
         )
    end
  | pp_bundle_comment (SPEC(consts,orig,NONE)) =
    let open HOLPP
    in block CONSISTENT 0
         [add_string "#|", NL,
          add_string "Constant specification:", NL, NL,
          add_string"   ",
          block CONSISTENT 3 (pr_list pp_const [NL] consts), NL,NL,
          add_string"   ", block CONSISTENT 3 [pp_thm orig], NL,
          add_string "|#",NL] end
  | pp_bundle_comment (SPEC(consts,orig,SOME(aux,aux',final))) =
    let open HOLPP
    in block CONSISTENT 0
         ([add_string "#|", NL,
           add_string "Original constant specification:", NL, NL,
           add_string"   ",
           block CONSISTENT 3 (pr_list pp_const [NL] consts), NL,NL,
           add_string"   ", block CONSISTENT 3 [pp_thm orig], NL,NL]
          @
          (if not $ null aux then
              [add_string "Auxiliary definitions:",
               NL, NL,
               add_string"   ",
               block CONSISTENT 3 (pr_list pp_thm [NL] aux), NL,NL]
           else [])
          @
          (if not $ null aux' then
              [add_string "Auxiliary definitions (pseudo mutual recursion):",
               NL, NL,
               add_string"   ",
               block CONSISTENT 3 (pr_list pp_thm [NL] aux'), NL,NL]
           else [])
          @
          [add_string "Lifted specification:", NL,NL,
           add_string"   ", block CONSISTENT 3 [pp_thm final],NL,
           add_string "|#",NL]
         ) end
  | pp_bundle_comment (DTYPE(ty,constrs,fconstrs)) =
    let open HOLPP Parse
        val dtystring = pp_to_string 75 pp_type_without_colon ty
        fun pp_constr c =
            let val (n,ty) = dest_const c
            in add_string (String.concat
                 [n, " : ", pp_to_string 75 pp_type_without_colon ty]) end
    in block CONSISTENT 0
         [add_string "#|", NL,
          add_string ("Datatype "^dtystring), NL,
          add_string "Constructors:", NL,
          add_string"   ",
          block CONSISTENT 3 (pr_list pp_constr [NL] constrs), NL,
          add_string "|#",NL] end

val _ =
  let fun pp depth _ (b : bundle) = pp_bundle_comment b
  in PolyML.addPrettyPrinter pp
  end;

(*---------------------------------------------------------------------------*)
(* Types                                                                     *)
(*---------------------------------------------------------------------------*)

fun drop_tick s =
    if String.isPrefix "'" s then
       String.extract(s,1,NONE)
    else s

fun tyvar_name tyv = drop_tick $ dest_vartype tyv

fun tyop_dict s =
  case s
   of "fun" => ":arrow*"
    | "prod" => ":hash"
    | otherwise => ":"^s

(*---------------------------------------------------------------------------*)
(* A HOL type is essentially a first order term: either a variable or a      *)
(* type operator applied to a list of types.                                 *)
(*---------------------------------------------------------------------------*)

fun ty_sexp ty =
    if is_implicit ty then
       Cons (Symbol ":implicit",
             List [Symbol $ drop_tick $ dest_implicit ty]) else
    if is_vartype ty then
       Symbol (tyvar_name ty)
    else
    case dest_type ty
     of (s,[]) => Symbol (tyop_dict s)
      | ("fun",_) =>
          let val tylist = (op@ o (I ## single) o strip_fun) ty
          in Cons(Symbol(tyop_dict "fun"),List (map ty_sexp tylist)) end
      | (s,args) => Cons(Symbol(tyop_dict s),List (map ty_sexp args))


(*---------------------------------------------------------------------------*)
(* example type s-expressions                                                *)
(*---------------------------------------------------------------------------*)

(*
map ty_sexp [bool, alpha --> beta, bool --> alpha --> beta, ``:num list``];
*)

(*---------------------------------------------------------------------------*)
(* Terms                                                                     *)
(*---------------------------------------------------------------------------*)

fun bvar_sexp v =
    let val (s,ty) = dest_var v
    in Cons(Symbol s,List [ty_sexp ty]) end

fun var_sexp t = Symbol $ fst $ dest_var t

fun mk_typ ty = Cons(Symbol "typ", List [ty_sexp ty])

fun typed_symbol (s,ty) = Cons(Symbol s,List [mk_typ ty])

fun const_sexp c =
    let val {Name,Thy,Ty} = dest_thy_const c
        val generic = prim_mk_const{Name=Name,Thy=Thy}
        val gty = type_of generic
        val theta = match_type gty Ty
        val (atys,rty) = strip_fun gty
        val all_tyvars = type_vars rty
        val dom_tyvars = type_varsl atys
        val sorted_tyvars = Listsort.sort Type.compare all_tyvars
        val generic_implicits = set_diff sorted_tyvars dom_tyvars
        fun tyv_assoc tyv =
            case subst_assoc (equal tyv) theta
             of NONE => label_implicit tyv
              | SOME ty =>
                if is_vartype ty then
                   label_implicit ty
                else mk_implicit ty
        val itys = map tyv_assoc generic_implicits
        val ty = list_mk_fun(itys,Ty)
     in
       typed_symbol(Name,ty)
     end

fun numeral_sexp t =
    let open numSyntax
        val n = dest_numeral t
        val ns = Arbnum.toString n
    in Cons (Symbol "hp-num", List [Symbol ns]) end

fun hap_star [] = raise ERR "hap_star" "empty list"
  | hap_star [atom] = atom
  | hap_star sexps = Cons(Symbol "hap*", List sexps)

(*---------------------------------------------------------------------------*)
(* Mapping a HOL term to a prebuilt definition in ACL2(zfc). We check that   *)
(* the term is an application of a builtin constant and also check that it's *)
(* applied to the expected number of arguments. If the checks succeed, then  *)
(* there is no need to do a hap*. If they fail then do a                     *)
(* (hap* (name (ty <ty>)) a1 ... an).                                        *)
(*---------------------------------------------------------------------------*)

val builtin_const_map =
  [(“(=)”,  ("hp=",2)),
   (“(,)”,  ("hp-comma",2)),
   (“NIL”,  ("hp-nil",0)),
   (“CONS”, ("hp-cons",2)),
   (“NONE”, ("hp-none",0)),
   (“SOME”, ("hp-some",1)),
   (“T”,    ("hp-true",0)),
   (“F”,    ("hp-false",0)),
   (“(~):bool->bool”, ("hp-not",1)),
   (“(/\)”, ("hp-and",2)),
   (“(\/)”, ("hp-or",2)),
   (“(==>)”,("hp-implies",2)),
   (“(!)”,  ("hp-forall",1)),
   (“(?)”,  ("hp-exists",1)),
   (“(+):num->num->num”, ("hp+",2)),
   (“$* :num->num->num”, ("hp*",2)),
   (“(<):num->num->bool”,("hp<",2))
  ];

fun lookup_builtin c = total (op_assoc same_const c) builtin_const_map;

(*---------------------------------------------------------------------------*)
(* Nullary polymorphic constructors get special treatment for their type     *)
(* argument. The ACL2(zfc) side is able to reconstruct the type of a nullary *)
(* constructor instance like ``NIL: num list`` from just ``:num``. When      *)
(* given (hp-nil (type :num)) from the translation ACL2 will do the          *)
(* necessary to create value NIL living in set (:list :num).                 *)
(*                                                                           *)
(* This does not work for constants in general, where the full type is       *)
(* needed.                                                                   *)
(*---------------------------------------------------------------------------*)

fun fully_applied_builtin c acl2_name arg_sexps =
  let open listSyntax optionSyntax
  in if same_const c nil_tm then
        typed_symbol(acl2_name, dest_list_type (type_of c)) else
     if same_const c none_tm then
        typed_symbol (acl2_name,dest_option (type_of c))
     else
       Cons (Symbol acl2_name, List arg_sexps) end

(*---------------------------------------------------------------------------*)
(* A num literal can be 0 (a constant) or an application (numeral > 0). We   *)
(* therefore handle numerals specially before doing consts and applications. *)
(*---------------------------------------------------------------------------*)

fun tm_sexp t =
  if is_var t then
     var_sexp t else
  if numSyntax.is_numeral t then
     numeral_sexp t else
  case strip_comb t of
  (f,args) =>
   let val arg_sexps = map tm_sexp args
   in if is_var f then
         hap_star (var_sexp f::arg_sexps) else
      if is_const f then
         (case lookup_builtin f
           of NONE => hap_star (const_sexp f::arg_sexps)
            | SOME (acl2_name,arity) =>
              if length args < arity then  (* partial application *)
                 hap_star (const_sexp f::arg_sexps)
              else
                 fully_applied_builtin f acl2_name arg_sexps)
      else
        String "<!unexpected term structure!>" end

fun fns_entry c =
   let val {Name,Thy,Ty} = dest_thy_const c
   in List [Symbol Name, ty_sexp Ty]
   end

fun list_mk_forall_sexp vs sexp =
  if null vs then
     sexp
  else Cons(Symbol":forall",
            List [List (map bvar_sexp vs), sexp])

fun list_mk_forall_term vs = list_mk_forall_sexp vs o tm_sexp

(*---------------------------------------------------------------------------*)
(* Theorems come with a name                                                 *)
(*---------------------------------------------------------------------------*)

fun thm_sexp thm =
 let val thm' = rm_ticks thm
     val (name,tm) = dest_named_thm thm'
     val (vs,body) = strip_forall tm
 in (name,
     Cons (Symbol "defhol",
           List [Cons(Symbol ":name", Symbol name),
                 Cons(Symbol ":thm",  list_mk_forall_term vs body)]))
 end

(*---------------------------------------------------------------------------*)
(* Goals are just like theorems, except they have a ":goal" slot in place of *)
(* the ":thm" slot.                                                          *)
(*---------------------------------------------------------------------------*)

fun goal_sexp thm =
 let val thm' = rm_ticks thm
     val (name,tm) = dest_named_goal thm'
     val (vs,body) = strip_forall tm
 in (name,
     Cons (Symbol "defhol",
           List [Cons(Symbol ":name", Symbol name),
                 Cons(Symbol ":goal",  list_mk_forall_term vs body)]))
 end

(*---------------------------------------------------------------------------*)
(* Constant specifications require the defined constants to be supplied      *)
(*---------------------------------------------------------------------------*)

fun spec_sexp thm =
 let val thm' = rm_ticks thm
     val (fns,tm) = dest_spec thm'
     val {Name,...} = dest_thy_const(hd fns)
     val (vs,(left,right)) = (I##dest_eq) $ strip_forall tm
     val bare_def = Cons(Symbol"equal", List (map tm_sexp[left,right]))
 in
   (Name,
    Cons (Symbol "defhol",
          List [Cons(Symbol ":fns", List (map fns_entry fns)),
                Cons(Symbol ":defs",List [list_mk_forall_sexp vs bare_def])]))
 end

(*---------------------------------------------------------------------------*)
(* Definitions. A definition is a list of equations (clauses). A definition  *)
(* can also be a mutual recursion, introducing a list of constants.          *)
(* So a definition renders down into a list of constants paired with a list  *)
(* of clauses.                                                               *)
(*---------------------------------------------------------------------------*)

fun dest_clause_body tm = (strip_comb##I) (dest_eq tm)
fun dest_clause t = ((I ## dest_clause_body) o strip_forall) t

fun cls_qvars (vs,((c,args),r)) = vs
fun cls_lhs   (vs,((c,args),r)) = (c,args)
fun cls_rhs   (vs,((c,args),r)) = r
fun cls_const cls = fst(cls_lhs cls)

fun dest_def th =
 let open boolSyntax
     val eqns = strip_conj (concl th)
     val clauses = map dest_clause eqns
 in
   {fns = op_mk_set Term.aconv (map cls_const clauses),
    defs = clauses}
 end

(*---------------------------------------------------------------------------*)
(* Clause in a definition looks like "!vs. f a1 ... ak = rhs"                *)
(*---------------------------------------------------------------------------*)

fun clause_sexp (vs,((chd,args),r)) =
 let val {Name,Thy,Ty} = dest_thy_const chd
     val cty_sexp = Cons(Symbol"typ", List[ty_sexp Ty])
     val chd_sexp = List [Symbol Name, cty_sexp]
     val lhs_sexp = Cons(Symbol"hap*", List (chd_sexp::map tm_sexp args))
     val bare_def = Cons(Symbol"equal", List [lhs_sexp, tm_sexp r])
  in
    list_mk_forall_sexp vs bare_def
  end

fun def_sexp th =
 let val th' = rm_ticks th
     val {fns,defs} = dest_def th'
     val {Name,...} = dest_thy_const(hd fns)
 in (Name,
     Cons (Symbol "defhol",
           List [Cons(Symbol ":fns",   List (map fns_entry fns)),
                 Cons(Symbol ":defs",  List (map clause_sexp defs))]))
 end
 handle _ => raise ERR "def_sexp" "";

(*---------------------------------------------------------------------------*)
(* datatype decl                                                             *)
(*---------------------------------------------------------------------------*)

fun dtype_sexp (ty,fconstrs) =
    let val {Tyop=name,...} = dest_thy_type ty
        fun dest_atom t = dest_const t handle HOL_ERR _ => dest_var t
        fun constr c =
            let val (Name,Ty) = dest_atom c
            in List [Symbol Name, ty_sexp Ty] end
    in (name,
        Cons (Symbol "defhol",
              List [Cons(Symbol ":datatype", ty_sexp ty),
                    Cons(Symbol ":constructors",
                         List (map constr fconstrs))])) end

(*---------------------------------------------------------------------------*)
(* Prettyprinting for sexps. Adapted from <holdir>/portableML/HOL_sexp.sml   *)
(*---------------------------------------------------------------------------*)

fun break_sexp_list s =
  let fun recurse A (Cons(s1,s2)) = recurse (s1::A) s2
        | recurse A s = (List.rev A, s)
  in
    recurse [] s
  end

val translate_symbol = String.translate (String.str o Char.toLower);

fun pp_sexp t =
 let open HOLPP HOLsexp_dtype
 in
   case t
    of Symbol s => add_string (translate_symbol s)
     | String s => add_string (Portable.mlquote s)
     | Integer i => add_string (if i < 0 then "-" ^ Int.toString (~i) else Int.toString i)
     | Cons _ =>
        let val (els, last) = break_sexp_list t
        in block INCONSISTENT 1 (
             add_string "(" ::
             pr_list pp_sexp [add_break(1,0)] els @
             (case last
               of Symbol "nil" => [add_string ")"]
                | t => [add_string " .", add_break(1,0), pp_sexp t, add_string ")"])
           )
        end
 end

(*---------------------------------------------------------------------------*)
(* Prettyprint defhol sexp                                                   *)
(*---------------------------------------------------------------------------*)

fun pp_defhol s =
  let open HOLPP HOLsexp_dtype
      fun dest_def_sexp s =
          let val Cons(Symbol"defhol", Cons(fns_elt, Cons(defs_elt, Symbol"nil"))) = s
              val Cons(Symbol":fns", fns) = fns_elt
              val Cons(Symbol":defs", defs) = defs_elt
          in (fns,defs)
          end
      fun dest_named_thm_sexp s =
          let val Cons(Symbol"defhol", Cons(name_elt, Cons(thm_elt, Symbol"nil"))) = s
              val Cons(Symbol":name", Symbol n) = name_elt
              val Cons(Symbol":thm", thm) = thm_elt
          in (n,thm)
          end
      fun dest_named_goal_sexp s =
          let val Cons(Symbol"defhol", Cons(name_elt, Cons(goal_elt, Symbol"nil"))) = s
              val Cons(Symbol":name", Symbol n) = name_elt
              val Cons(Symbol":goal", goal) = goal_elt
          in (n,goal)
          end
      fun dest_dtype_sexp s =
          let val Cons(Symbol"defhol", Cons(ty_elt, Cons(constrs_elt, Symbol"nil"))) = s
              val Cons(Symbol":datatype", tysexp) = ty_elt
              val Cons(Symbol":constructors", ctors_sexp) = constrs_elt
              val (ctors, Symbol "nil") = break_sexp_list ctors_sexp
          in (tysexp,ctors)
          end
  in case total dest_def_sexp s
      of SOME(fns,defs) =>
          block CONSISTENT 3 (
              [add_string "(defhol", add_newline,
               add_string ":fns ", block CONSISTENT 1 [pp_sexp fns], add_newline,
               add_string ":defs ", block CONSISTENT 1 [pp_sexp defs], add_string ")"])
       | NONE =>
     case total dest_named_thm_sexp s
       of SOME(name,thm) =>
          block CONSISTENT 3 (
              [add_string "(defhol", add_newline,
               add_string ":name ", block CONSISTENT 1 [pp_sexp (Symbol name)], add_newline,
               add_string ":thm ", block CONSISTENT 1 [pp_sexp thm], add_string ")"])
        | NONE =>
     case total dest_named_goal_sexp s
       of SOME(name,thm) =>
          block CONSISTENT 3 (
              [add_string "(defhol", add_newline,
               add_string ":name ", block CONSISTENT 1 [pp_sexp (Symbol name)], add_newline,
               add_string ":goal ", block CONSISTENT 1 [pp_sexp thm], add_string ")"])
        | NONE =>
     case total dest_dtype_sexp s
       of SOME(tysexp,ctors) =>
          block CONSISTENT 3 (
              [add_string "(defhol", add_newline,
               add_string ":datatype ", block CONSISTENT 1 [pp_sexp tysexp], add_newline,
               add_string ":constructors (",
               block CONSISTENT 15 (pr_list pp_sexp [NL] ctors),
               add_string "))"])
        | NONE => pp_sexp s
  end

fun bundle_to_sexps (THM(name,orig,NONE)) =
      [thm_sexp (mk_named_thm name orig)]
  | bundle_to_sexps (THM(name,orig,SOME(aux,lifted))) =
      map def_sexp aux @ [thm_sexp (mk_named_thm name lifted)]
  | bundle_to_sexps (GOAL(name,orig,NONE)) =
      [goal_sexp (mk_named_goal name orig)]
  | bundle_to_sexps (GOAL(name,orig,SOME(aux,lifted))) =
      map def_sexp aux @ [goal_sexp (mk_named_goal name lifted)]
  | bundle_to_sexps (DEF(orig,NONE)) =
      [def_sexp orig]
  | bundle_to_sexps (DEF(orig,SOME(aux,pseuds,lifted))) =
      let val def = LIST_CONJ (pseuds @ CONJUNCTS lifted)
      in map def_sexp aux @ [def_sexp def] end
  | bundle_to_sexps (SPEC(consts,orig,NONE)) =
      [spec_sexp (mk_spec consts orig)]
  | bundle_to_sexps (SPEC(consts,orig,SOME(aux,pseuds,lifted))) =
      let val spec = LIST_CONJ (pseuds @ CONJUNCTS lifted)
          val pconsts = map (eqn_head o concl) pseuds
          val allconsts = consts @ pconsts
      in map def_sexp aux @ [spec_sexp (mk_spec allconsts spec)] end
  | bundle_to_sexps (DTYPE(ty,constrs,fconstrs)) =
      [dtype_sexp (ty,fconstrs)]

(*---------------------------------------------------------------------------*)
(* install pp_defhol in REPL                                                 *)
(*---------------------------------------------------------------------------*)

val _ =
  let fun pp depth _ (s : HOLsexp.t) = pp_defhol s
  in PolyML.addPrettyPrinter pp
  end;

(*---------------------------------------------------------------------------*)
(* For defhol files, print out each source object inside a Common Lisp       *)
(* comment just above the translation of the object.                         *)
(*---------------------------------------------------------------------------*)

fun pp_bundle_as_defhols bundle =
    let open HOLPP
        val header = pp_bundle_comment bundle
        val sexps = map snd (bundle_to_sexps bundle)
        val defhols = pr_list pp_defhol [NL,NL] sexps
    in block CONSISTENT 0 (header :: NL :: defhols)
    end

(*---------------------------------------------------------------------------*)
(* Output bundles                                                            *)
(*---------------------------------------------------------------------------*)

fun print_bundles ostrm bs =
  let open HOLPP
      fun outfn s = TextIO.output(ostrm,s)
      val pp = block CONSISTENT 0 (pr_list pp_bundle_as_defhols [NL,NL] bs)
  in
    HOLPP.prettyPrint(outfn,78) pp
  end

val print_bundles_to_stdout = print_bundles TextIO.stdOut;

fun print_bundles_to_file fname bundles =
  let val ostrm = TextIO.openOut fname
  in print_bundles ostrm bundles
  end
  handle e => raise wrap_exn "HOL_to_ACL2" "print_bundles_to_file" e

end
