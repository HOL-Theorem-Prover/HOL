(* ===================================================================== *)
(* FILE          : Thm.sml                                               *)
(* DESCRIPTION   : The abstract data type of theorems.                   *)
(*                                                                       *)
(* AUTHORS       : (c) Mike Gordon, University of Cambridge              *)
(*                     Konrad Slind, University of Calgary               *)
(*                                   University of Cambridge             *)
(*                     Bruno Barras, University of Cambridge and INRIA   *)
(* DATE          : September 10, 1991, Konrad Slind                      *)
(* Modified      : September 23, 1997, Ken Larsen                        *)
(*               : 1999, Bruno Barras                                    *)
(*               : July 2000, Konrad Slind                               *)
(*               : May 2023, Oskar Abrahamsson                           *)
(* ===================================================================== *)

structure Thm =
struct

open Feedback Lib Term Tag Dep

type 'a set = 'a HOLset.set;
type depdisk = (string * int) * ((string * int list) list);

val --> = Type.-->;
infixr 3 -->;
infix 5 |-> ;

val kernelid = "otknl"

(*---------------------------------------------------------------------------
       Exception handling
 ---------------------------------------------------------------------------*)

val thm_err = mk_HOL_ERR "Thm"
fun ERR f m = raise thm_err f m
fun Assert b s1 s2 = if b then () else ERR s1 s2


(*---------------------------------------------------------------------------*
 * Miscellaneous syntax routines.                                            *
 *---------------------------------------------------------------------------*)

val bool      = Type.bool
val alpha     = Type.alpha
fun dom ty    = fst (Type.dom_rng ty)
fun rng ty    = snd (Type.dom_rng ty);
val EQ        = Term.fast_term_eq
val empty_tag = Tag.empty_tag



(*---------------------------------------------------------------------------*
 * The type of theorems and some basic operations on it.                     *
 *---------------------------------------------------------------------------*)

datatype thm_id = SavedName of string | SavedAnon of int

datatype thm = THM of Tag.tag * term HOLset.set * term * proof ProofLink.t
and proof =
  Axiom_prf
| Disk_prf of string * thm_id
| deleted_prf
| ASSUME_prf of term
| REFL_prf of term
| BETA_CONV_prf of term
| ABS_prf of term * premise
| DISCH_prf of term * concluded
| MP_prf of concluded * premise
| SUBST_prf of (term,premise)Lib.subst *
      (term, term) ProofLink.with_payload * concluded
| INST_TYPE_prf of (hol_type,hol_type)Lib.subst * premise
| INST_prf of (term,term)Lib.subst * premise
| ALPHA_prf of term * term
| GEN_ABS_prf of (term option, term option) ProofLink.with_payload *
      term list * premise
| SYM_prf of premise
| TRANS_prf of premise * premise
| MK_COMB_prf of premise * premise
| AP_TERM_prf of term * premise
| AP_THM_prf of premise * term
| EQ_MP_prf of premise * premise
| EQ_IMP_RULE1_prf of concluded
| EQ_IMP_RULE2_prf of concluded
| SPEC_prf of term * concluded
| GEN_prf of term * concluded
| GENL_prf of term list * concluded
| EXISTS_prf of term * term * premise
| CHOOSE_prf of (term, term HOLset.set) ProofLink.with_payload *
      concluded * concluded
| CONJ_prf of concluded * concluded
| CONJUNCT1_prf of concluded
| CONJUNCT2_prf of concluded
| DISJ1_prf of concluded * term
| DISJ2_prf of term * concluded
| DISJ_CASES_prf of concluded * concluded *
      (premise, term HOLset.set) ProofLink.with_payload
| NOT_INTRO_prf of concluded
| NOT_ELIM_prf of concluded
| CCONTR_prf of term * premise
| Beta_prf of concluded
| Mk_comb_prf of premise * premise * premise
| Mk_abs_prf of concluded * term * premise
| Specialize_prf of term * concluded
| Def_tyop_prf of hol_type list * concluded * hol_type
| Def_const_prf of term * term
| Def_const_list_prf of stated * term list
| Def_spec_prf of concluded * term list
| deductAntisym_prf of premise * premise
| compute_prf of (proof_compute_args * concluded list) *
      (term, term) ProofLink.with_payload
| save_dep_prf of premise
| Exported_prf of string * thm_id
  (* Stub left behind by export_proof: the full inference tree lives in an
     external .tr.gz file (first field) under the saved name (second). *)
| Mark_prf of string * premise
  (* No-op wrapper inserted by the `mark` rule (below); identical at the
     logical level to its argument, but visible in the trace as a named
     boundary for source-level instrumentation. *)
| Sequent_prf of Tag.tag * term HOLset.set * term * premise
withtype premise = (thm, proof) ProofLink.premise
and concluded = (thm, proof, term) ProofLink.premise_with
and stated = (thm, proof, term HOLset.set * term) ProofLink.premise_with
and proof_compute_args =
  { cval_terms : (string * term) list,
    cval_type : hol_type,
    num_type : hol_type,
    char_eqns : (string * (thm, proof) ProofLink.premise) list }

type compute_args =
  { cval_terms : (string * term) list,
    cval_type : hol_type,
    num_type : hol_type,
    char_eqns : (string * thm) list }

fun proof (THM(_,_,_,p)) = ProofLink.get p
fun premise th = ProofLink.premise th (proof th)
fun concluded (th as THM(_,_,c,p)) =
    ProofLink.premise_with th (ProofLink.get p) (fn () => c)
fun stated (th as THM(_,h,c,p)) =
    ProofLink.premise_with th (ProofLink.get p) (fn () => (h,c))
fun rhs_premise th rhs =
    ProofLink.premise_with th (proof th) (fn () => rhs)

fun delete_proof (THM(_,_,_,p)) =
  let fun delete_inner (THM(_,_,_,inner)) =
        ProofLink.set inner deleted_prf
  in
    (case ProofLink.get p of
       save_dep_prf inner => ProofLink.delete_premise delete_inner inner
     | Mark_prf (_,inner) => ProofLink.delete_premise delete_inner inner
     | _ => ());
    ProofLink.set p deleted_prf
  end

(* Full statements are needed at leaves, and optionally for debugging. *)
fun record_proof (t,h,c,p) =
  ProofLink.with_statement
    (fn () => !TraceMode.full_sequents orelse
      (case p of Axiom_prf => true | Disk_prf _ => true
               | Exported_prf _ => true | _ => false))
    (fn inner => Sequent_prf (t,h,c,inner)) p

fun export_stub (THM(t,h,c,_)) (file, id) =
  THM(t, h, c, ProofLink.make (record_proof (t,h,c,Exported_prf (file,id))))

fun single_hyp tm = HOLset.singleton Term.compare tm
val empty_hyp = Term.empty_tmset
fun list_hyp tml = HOLset.addList(empty_hyp,tml)

fun tag  (THM(tg,_,_,_))  = tg
fun concl(THM(_,_,c,_))   = c
fun hypset  (THM(_,asl,_,_)) = asl
fun hyplist (THM(_,asl,_,_)) = HOLset.listItems asl
val hyp = hyplist   (* backwards compatibility *)

(*---------------------------------------------------------------------------
    Registered bool constants.

    Each ref is set exactly once by the corresponding register_* function,
    which checks that the definition theorem has the expected RHS (built
    from primitives and previously-registered constants) before storing the
    LHS constant.  Kernel rules read from these refs instead of doing
    name-based lookups, so that even if a constant is later redefined,
    the rules of inference still use the original, correct version.
 ---------------------------------------------------------------------------*)

val T_const     : term option ref = ref NONE
val forall_const: term option ref = ref NONE
val exists_const: term option ref = ref NONE
val F_const     : term option ref = ref NONE
val neg_const   : term option ref = ref NONE
val conj_const  : term option ref = ref NONE
val disj_const  : term option ref = ref NONE
val tydef_const : term option ref = ref NONE

fun registered_roles () =
  List.mapPartial (fn (name, r) => Option.map (fn tm => (name,tm)) (!r))
    [("T", T_const), ("!", forall_const), ("?", exists_const),
     ("F", F_const), ("~", neg_const), ("/\\", conj_const),
     ("\\/", disj_const), ("TYPE_DEFINITION", tydef_const)]

fun force_const r name =
  case !r of SOME c => c | NONE => ERR name "bool constant not yet registered"

(* Registration helpers *)
fun check_def_thm fname th =
    let
      val _ = null (hyp th) orelse
              ERR fname "definition theorem must have no hypotheses"
      val t = tag th
      val t = Tag.isEmpty t orelse Tag.isDisk t orelse
              ERR fname "definition theorem cannot be tagged"
      val (lhs, rhs, _) = Term.dest_eq_ty (concl th)
                          handle HOL_ERR _ =>
                                 ERR fname "definition not an equation"
      val _ = Term.is_const lhs orelse
              ERR fname "LHS of definition theorem must be a constant"
    in
      (lhs, rhs)
    end

fun register_once r fname th expected_rhs =
  case !r of
    SOME _ => ()
  | NONE =>
    let val (lhs, rhs) = check_def_thm fname th
    in if aconv rhs expected_rhs
       then r := SOME lhs
       else ERR fname "definition RHS does not match expected term"
    end

(* T = (\x:bool. x) = (\x:bool. x) *)
fun register_T th =
  let val x = mk_var("x", bool)
      val lam = mk_abs(x, x)
      val expected = Term.prim_mk_eq (bool --> bool) lam lam
  in register_once T_const "register_T" th expected
  end

(* ! = \P:'a->bool. P = \x. T *)
fun register_forall th =
  let val T = force_const T_const "register_forall"
      val P = mk_var("P", alpha --> bool)
      val x = mk_var("x", alpha)
      val expected = mk_abs(P,
                      Term.prim_mk_eq (alpha --> bool)
                        P (mk_abs(x, T)))
  in register_once forall_const "register_forall" th expected
  end

(* ? = \P:'a->bool. P ($@ P) *)
fun register_exists th =
  let val P = mk_var("P", alpha --> bool)
      val selc = mk_thy_const{Name="@", Thy="min",
                              Ty=(alpha --> bool) --> alpha}
      val expected = mk_abs(P, mk_comb(P, mk_comb(selc, P)))
  in register_once exists_const "register_exists" th expected
  end

(* F = !t. t *)
fun register_F th =
  let val forallc = force_const forall_const "register_F"
      val t = mk_var("t", bool)
      val expected = mk_comb(inst[alpha |-> bool] forallc, mk_abs(t, t))
  in register_once F_const "register_F" th expected
  end

(* ~ = \t. t ==> F *)
fun register_neg th =
  let val Fc = force_const F_const "register_neg"
      val t = mk_var("t", bool)
      val expected = mk_abs(t, Term.prim_mk_imp t Fc)
  in register_once neg_const "register_neg" th expected
  end

(* /\ = \t1 t2. !t. (t1 ==> t2 ==> t) ==> t *)
fun register_conj th =
  let val forallc = force_const forall_const "register_conj"
      val t1 = mk_var("t1", bool)
      val t2 = mk_var("t2", bool)
      val t  = mk_var("t", bool)
      val body = Term.prim_mk_imp
                   (Term.prim_mk_imp t1 (Term.prim_mk_imp t2 t)) t
      val expected = mk_abs(t1, mk_abs(t2,
                      mk_comb(inst[alpha |-> bool] forallc,
                              mk_abs(t, body))))
  in register_once conj_const "register_conj" th expected
  end

(* \/ = \t1 t2. !t. (t1 ==> t) ==> (t2 ==> t) ==> t *)
fun register_disj th =
  let val forallc = force_const forall_const "register_disj"
      val t1 = mk_var("t1", bool)
      val t2 = mk_var("t2", bool)
      val t  = mk_var("t", bool)
      val body = Term.prim_mk_imp (Term.prim_mk_imp t1 t)
                   (Term.prim_mk_imp (Term.prim_mk_imp t2 t) t)
      val expected = mk_abs(t1, mk_abs(t2,
                      mk_comb(inst[alpha |-> bool] forallc,
                              mk_abs(t, body))))
  in register_once disj_const "register_disj" th expected
  end

(* TYPE_DEFINITION =
     \P:'a->bool. \rep:'b->'a.
       (!x' x''. (rep x' = rep x'') ==> (x' = x'')) /\
       (!x. P x = (?x'. x = rep x')) *)
fun register_type_definition th =
  let val forallc = force_const forall_const "register_type_definition"
      val existsc = force_const exists_const "register_type_definition"
      val conjc   = force_const conj_const   "register_type_definition"
      val beta = Type.mk_vartype "'b"
      val P   = mk_var("P", alpha --> bool)
      val rep = mk_var("rep", beta --> alpha)
      val x'  = mk_var("x'", beta)
      val x'' = mk_var("x''", beta)
      val x   = mk_var("x", alpha)
      val inj = mk_comb(inst[alpha |-> beta] forallc,
                  mk_abs(x', mk_comb(inst[alpha |-> beta] forallc,
                    mk_abs(x'',
                      Term.prim_mk_imp
                        (Term.prim_mk_eq alpha
                          (mk_comb(rep, x')) (mk_comb(rep, x'')))
                        (Term.prim_mk_eq beta x' x'')))))
      val surj = mk_comb(forallc,
                   mk_abs(x,
                     Term.prim_mk_eq bool
                       (mk_comb(P, x))
                       (mk_comb(inst[alpha |-> beta] existsc,
                         mk_abs(x',
                           Term.prim_mk_eq alpha x (mk_comb(rep, x')))))))
      val body = list_mk_comb(conjc, [inj, surj])
      val expected = mk_abs(P, mk_abs(rep, body))
  in register_once tydef_const "register_type_definition" th expected
  end

(*---------------------------------------------------------------------------
    The following are here because I didn't want to Thm to be dependent
    on some derived syntax (now in boolSyntax).
    Now implemented via registered constant refs.
 ---------------------------------------------------------------------------*)

fun get_F () = force_const F_const "get_F"

fun mk_neg M =
  let val negc = force_const neg_const "mk_neg"
  in mk_comb(negc, M)
  end

fun mk_forall v tm =
  let val forallc = force_const forall_const "mk_forall"
  in mk_comb(inst[alpha |-> type_of v] forallc, mk_abs(v, tm))
  end

fun mk_conj (M, N) =
  let val conjc = force_const conj_const "mk_conj"
  in list_mk_comb(conjc, [M, N])
  end

fun mk_disj (M, N) =
  let val disjc = force_const disj_const "mk_disj"
  in list_mk_comb(disjc, [M, N])
  end


local val DEST_IMP_ERR = thm_err "dest_imp" ""
in
fun dest_imp M =
 let val (Rator,conseq) = with_exn dest_comb M DEST_IMP_ERR
 in if is_comb Rator
    then let val (Rator,ant) = dest_comb Rator
         in if Rator=Term.imp then (ant,conseq) else raise DEST_IMP_ERR
         end
    else let val nc = force_const neg_const "dest_imp"
         in if same_const Rator nc then (conseq, get_F())
            else raise DEST_IMP_ERR
         end
 end
end;

local val err = thm_err "dest_exists" ""
in
fun dest_exists tm =
 let val (Rator,Rand) = with_exn dest_comb tm err
     val ec = force_const exists_const "dest_exists"
 in if same_const Rator ec
    then with_exn dest_abs Rand err
    else raise err
 end
end;

(* Compatible with old code. *)
fun dest_thm(t as THM(_,asl,w,_)) = (hyplist t,w)

fun sdest_thm(THM(_,asl,w,_)) = (asl,w)
(* internal only. When TraceMode is NoTrace, the supplied proof variant is
   discarded and the thm's proof is deleted_prf instead.
   The proof argument is still constructed by the caller (one tuple alloc
   that immediately becomes nursery garbage), but the inference tree it
   references is never retained. *)
fun make_thm R (x,y,z,p) = (
  Count.inc_count R;
  THM (x,y,z,
       ProofLink.make (case !TraceMode.mode of
                         TraceMode.NoTrace => deleted_prf
                       | _ => record_proof (x,y,z,p))))

fun thm_frees (t as THM(_,asl,c,_)) = free_varsl (c::hyplist t);

fun add_hyp h asl = HOLset.add(asl,h)
fun union_hyp asl1 asl2 = HOLset.union(asl1, asl2)

fun tag_hyp_union thm_list =
  (itlist (Tag.merge o tag) (tl thm_list) (tag (hd thm_list)),
   itlist (union_hyp o hypset) thm_list empty_hyp);

fun var_occursl v l = isSome (HOLset.find (var_occurs v) l);

fun hypset_all P s = not (isSome (HOLset.find (not o P) s))
fun hypset_exists P s = isSome (HOLset.find P s)
fun hypset_map f s = HOLset.foldl(fn(i,s0) => HOLset.add(s0,f i)) empty_hyp s

fun hyp_tyvars th =
   HOLset.foldl (fn (h,tys) =>
                        List.foldl (fn (tyv,tys) => HOLset.add(tys,tyv))
                                   tys
                                   (Term.type_vars_in_term h))
                    (HOLset.empty Type.compare)
                    (hypset th)

fun hyp_frees th =
  HOLset.foldl (fn (h,tms) => Term.FVL[h] tms) empty_tmset (hypset th);

fun is_bool tm = (type_of tm = bool);


(*---------------------------------------------------------------------------
 *                THE PRIMITIVE RULES OF INFERENCE
 *---------------------------------------------------------------------------*)


(*---------------------------------------------------------------------------*
 *                                                                           *
 *       ---------  ASSUME M                           [M is boolean]        *
 *         M |- M                                                            *
 *---------------------------------------------------------------------------*)

fun ASSUME tm =
   (Assert (is_bool tm) "ASSUME" "not a proposition";
    make_thm Count.Assume (empty_tag,single_hyp tm,tm,ASSUME_prf tm));


(*---------------------------------------------------------------------------*
 *                                                                           *
 *         ---------  REFL M                                                 *
 *         |- M = M                                                          *
 *---------------------------------------------------------------------------*)

val mk_eq_nocheck = Term.prim_mk_eq;

fun refl_nocheck ty tm =
  make_thm Count.Refl (
    empty_tag, empty_hyp, mk_eq_nocheck ty tm tm, REFL_prf tm
  );

fun REFL tm = refl_nocheck (type_of tm) tm;


(*---------------------------------------------------------------------------*
 *                                                                           *
 *         ------------------------  BETA_CONV "(\v.M) N"                    *
 *         |- (\v.M) N = M [v|->N]                                           *
 *---------------------------------------------------------------------------*)

fun BETA_CONV tm =
   make_thm Count.Beta (
     empty_tag,
     empty_hyp,
     mk_eq_nocheck (type_of tm) tm (beta_conv tm),
     BETA_CONV_prf tm
   ) handle HOL_ERR _ => ERR "BETA_CONV" "not a beta-redex"


(*---------------------------------------------------------------------------
 * ltheta is a substitution mapping from the template to the concl of
 * the given theorem. It checks that the template is an OK abstraction of
 * the given theorem. rtheta maps the template to another theorem, in which
 * the lhs in the first theorem have been replaced by the rhs in the second
 * theorem. The replacements provide the lhs and rhs.
 *---------------------------------------------------------------------------*)

fun SUBST replacements template (th as THM(O,asl,c,_)) =
 let val fvs = Term.FVL [template] Term.empty_varset
     val (ltheta, rtheta, hyps, oracles) =
         itlist (fn {redex, residue = THM(ocls,h,c,_)} =>
                 fn (tuple as (ltheta,rtheta,hyps,Ocls)) =>
                    if HOLset.member(fvs,redex)
                     then let val (lhs,rhs,_) = Term.dest_eq_ty c
                          in ((redex |-> lhs)::ltheta,
                              (redex |-> rhs)::rtheta,
                              union_hyp h hyps,
                             Tag.merge ocls Ocls)
                          end
                     else tuple)
                replacements ([],[],asl,O)
 in
   if aconv (subst ltheta template) c then
     let val result = subst rtheta template
         val repl = ProofLink.map_premises
           (fn {redex,residue} => redex |-> premise residue) replacements
     in make_thm Count.Subst (
          oracles, hyps, result,
          SUBST_prf(repl, ProofLink.with_payload template (fn () => result),
                    concluded th))
     end
   else th
 end;

(*---------------------------------------------------------------------------*
 *        A |- t1 = t2                                                       *
 *   ------------------------  ABS x            [Where x is not free in A]   *
 *    A |- (\x.t1) = (\x.t2)                                                 *
 *---------------------------------------------------------------------------*)

fun ABS v (th as THM(ocl,asl,c,_)) =
 let val (lhs,rhs,ty) = Term.dest_eq_ty c handle HOL_ERR _
                      => ERR "ABS" "not an equality"
     val vty = snd(dest_var v) handle HOL_ERR _
                      => ERR "ABS" "first argument is not a variable"
 in if var_occursl v asl
     then ERR "ABS" "The variable is free in the assumptions"
     else make_thm Count.Abs
            (ocl, asl, mk_eq_nocheck (vty --> ty)
                                     (mk_abs(v,lhs))
                                     (mk_abs(v,rhs)),ABS_prf(v,premise th))
 end;

(*---------------------------------------------------------------------------*
 *   A |- t1 = t2                                                            *
 *  ------------------------------------  GEN_ABS f [v1,...,vn]              *
 *   A |- (Q v1...vn.t1) = (Q v1...vn.t2)    (where no vi is free in A)      *
 *---------------------------------------------------------------------------*)

fun GEN_ABS opt vlist (th as THM(ocl,asl,c,_)) =
 let open HOLset
     val vset = addList(Term.empty_varset,vlist)
     val hset = hyp_frees th
 in if isEmpty (intersection(vset,hset)) then
      let val (lhs,rhs,ty) = with_exn Term.dest_eq_ty c
                                      (thm_err "GEN_ABS" "not an equality")
          val lhs' = list_mk_binder opt (vlist,lhs)
          val rhs' = list_mk_binder opt (vlist,rhs)
      in
        make_thm Count.GenAbs (
          ocl,
          asl,
          mk_eq_nocheck (Term.type_of lhs') lhs' rhs',
          GEN_ABS_prf(ProofLink.with_payload opt
                        (fn () => Option.map (fn _ => lhs') opt),
                      vlist,premise th)
        )
      end
    else ERR "GEN_ABS" "variable(s) free in the assumptions"
 end

(*---------------------------------------------------------------------------
 *         A |- M
 *  --------------------  INST_TYPE theta
 *  theta(A) |- theta(M)
 *
 *---------------------------------------------------------------------------*)

fun INST_TYPE [] th = th
  | INST_TYPE theta (th as THM(ocl,asl,c,_)) =
     make_thm Count.InstType (
       ocl,
       hypset_map (inst theta) asl,
       inst theta c,
       INST_TYPE_prf(theta,premise th)
     )

(*---------------------------------------------------------------------------
 *          A |- M
 *  ---------------------- DISCH tm
 *     A - tm |- tm ==> M
 *
 * The term tm need not occur in A. All terms in A that are
 * alpha-convertible to tm are removed.
 *---------------------------------------------------------------------------*)

fun DISCH w (th as THM(ocl,asl,c,_)) =
  (Assert (is_bool w) "DISCH" "not a proposition";
   make_thm Count.Disch
      (ocl,
       HOLset.delete(asl, w) handle HOLset.NotFound => asl,
       Term.prim_mk_imp w c,
       DISCH_prf(w,concluded th)));


(*---------------------------------------------------------------------------
 *          A |- M ==> N ,  B |- M'
 *  ----------------------------------  MP
 *              A u B |- N
 *
 * M and M' must be alpha-convertible
 *---------------------------------------------------------------------------*)

fun MP (th1 as THM(o1,asl1,c1,_)) (th2 as THM(o2,asl2,c2,_)) =
 let val (ant,conseq) = dest_imp c1
 in Assert (aconv ant c2) "MP"
      "antecedent of first thm not alpha-convertible to concl. of second";
    make_thm Count.Mp
             (Tag.merge o1 o2, union_hyp asl1 asl2, conseq,
              MP_prf(concluded th1,premise th2))
 end;


(*---------------------------------------------------------------------------*
 * Derived Rules -- these are here for efficiency purposes, and so that all  *
 * invocations of mk_thm are in Thm. The following derived rules do not use  *
 * any axioms of boolTheory:                                                 *
 *                                                                           *
 *   ALPHA, SYM, TRANS, MK_COMB, AP_TERM, AP_THM, EQ_MP, EQ_IMP_RULE,        *
 *   Beta, Mk_comb, Mk_abs                                                   *
 *                                                                           *
 *---------------------------------------------------------------------------*)

(*---------------------------------------------------------------------------
 * Equivalence of alpha-convertible terms
 *
 *     t1, t2 alpha-convertable
 *     -------------------------
 *            |- t1 = t2
 *
 * fun ALPHA t1 t2 = TRANS (REFL t1) (REFL t2)
 *---------------------------------------------------------------------------*)

fun ALPHA t1 t2 =
   if aconv t1 t2 then
     make_thm Count.Alpha (empty_tag, empty_hyp,
                           mk_eq_nocheck (type_of t1) t1 t2,
                           ALPHA_prf(t1,t2))
   else ERR "ALPHA" "Terms not alpha-convertible";

(*---------------------------------------------------------------------------*
 *  Symmetry of =
 *
 *       A |- t1 = t2
 *     ----------------
 *       A |- t2 = t1
 *
 * fun SYM th =
 *   let val (t1,t2) = dest_eq(concl th)
 *       val v = genvar(type_of t1)
 *   in
 *   SUBST [(th,v)] (mk_eq(v,t1)) (REFL t1)
 *   end
 *   handle _ =>  ERR "SYM" "";
 *---------------------------------------------------------------------------*)

fun SYM th =
 let val (lhs,rhs,ty) = Term.dest_eq_ty (concl th)
  in make_thm Count.Sym
        (tag th, hypset th, mk_eq_nocheck ty rhs lhs, SYM_prf(premise th))
 end
 handle HOL_ERR _ => ERR "SYM" "";

(*---------------------------------------------------------------------------
 * Transitivity of =
 *
 *   A1 |- t1 = t2  ,  A2 |- t2 = t3
 *  ---------------------------------
 *        A1 u A2 |- t1=t3
 *
 * fun TRANS th1 th2 =
 *   let val (t1,t2) = dest_eq(concl th1)
 *       and (t2',t3) = dest_eq(concl th2)
 *       val v = genvar(type_of t1)
 *   in
 *   SUBST [(th2,v)] (mk_eq(t1,v)) th1
 *   end
 *   handle _ =>  ERR{function = "TRANS",message = ""};
 *
 *---------------------------------------------------------------------------*)

fun TRANS th1 th2 =
   let val (lhs1,rhs1,ty) = Term.dest_eq_ty (concl th1)
       and (lhs2,rhs2,_)  = Term.dest_eq_ty (concl th2)
       val   _  = Assert (aconv rhs1 lhs2) "" ""
       val hyps = union_hyp (hypset th1) (hypset th2)
       val ocls = Tag.merge (tag th1) (tag th2)
   in
     make_thm Count.Trans
              (ocls, hyps, mk_eq_nocheck ty lhs1 rhs2,
               TRANS_prf(premise th1,premise th2))
   end
   handle HOL_ERR _ => ERR "TRANS" "";


(*---------------------------------------------------------------------------
 *     A1 |- f = g    A2 |- x = y
 *     ---------------------------
 *       A1 u A2 |- f x = g y
 *
 * fun MK_COMB (funth,argth) =
 *   let val f = lhs (concl funth)
 *       and x = lhs (concl argth)
 *   in
 *   SUBS_OCCS [([2], funth), ([2], argth)] (REFL (Comb(f,x))))
 *   ? failwith `MK_COMB`;
 *---------------------------------------------------------------------------*)

fun MK_COMB (funth,argth) =
   let val (f,g,ty) = Term.dest_eq_ty (concl funth)
       val (x,y,_)  = Term.dest_eq_ty (concl argth)
   in
     make_thm Count.MkComb (
       Tag.merge (tag funth) (tag argth),
       union_hyp (hypset funth) (hypset argth),
       mk_eq_nocheck (rng ty) (mk_comb(f,x)) (mk_comb(g,y)),
       MK_COMB_prf(premise funth,premise argth)
     )
   end
   handle HOL_ERR _ => ERR "MK_COMB" "";

(*---------------------------------------------------------------------------
 * Application of a term to a theorem
 *
 *    A |- t1 = t2
 * ------------------
 *  A |- t t1 = t t2
 *
 * fun AP_TERM tm th =
 *   let val (t1,_) = dest_eq(concl th)
 *       val th1 = REFL (--`^tm ^t1`--)
 *       (* th1 = |- t t1 = t t1 *)
 *       and v  = genvar(type_of t1)
 *   in
 *   SUBST [(th,v)] (--`^tm ^t1 = ^tm ^v`--) th1
 *   end
 *   handle _ =>  ERR{function = "AP_TERM",message = ""};
 *---------------------------------------------------------------------------*)

fun AP_TERM f th =
 let val (lhs,rhs,_) = Term.dest_eq_ty (concl th)
 in
   make_thm Count.ApTerm (
     tag th, hypset th,
     mk_eq_nocheck (rng (type_of f)) (mk_comb(f,lhs)) (mk_comb(f,rhs)),
     AP_TERM_prf(f,premise th)
   )
 end
 handle HOL_ERR _ => ERR "AP_TERM" "";


(*---------------------------------------------------------------------------
 * Application of a theorem to a term
 *
 *    A |- t1 = t2
 *   ----------------
 *   A |- t1 t = t2 t
 *
 * fun AP_THM th tm =
 *   let val (t1,_) = dest_eq(concl th)
 *       val th1 = REFL (--`^t1 ^tm`--)
 *       (* th1 = |- t1 t = t1 t *)
 *       and v   = genvar(type_of t1)
 *   in
 *   SUBST [(th,v)] (--`^t1 ^tm = ^v ^tm`--) th1
 *   end
 *   handle _ =>  ERR{function = "AP_THM",message = ""};
 *---------------------------------------------------------------------------*)

fun AP_THM th tm =
 let val (lhs,rhs,ty) = Term.dest_eq_ty (concl th)
 in
   make_thm Count.ApThm (
     tag th,
     hypset th,
     mk_eq_nocheck (rng ty) (mk_comb(lhs,tm)) (mk_comb(rhs,tm)),
     AP_THM_prf(premise th,tm)
   )
 end
 handle HOL_ERR _ => ERR "AP_THM" "";

(*---------------------------------------------------------------------------
 *  Modus Ponens for =
 *
 *
 *   A1 |- t1 = t2  ,  A2 |- t1
 *  ----------------------------
 *        A1 u A2 |- t2
 *
 * fun EQ_MP th1 th2 =
 *   let val (t1,t2) = dest_eq(concl th1)
 *       val v = genvar(type_of t1)
 *   in  SUBST [(th1,v)] v th2
 *   end handle _ =>  ERR{function = "EQ_MP",message = ""};
 *---------------------------------------------------------------------------*)

fun EQ_MP th1 th2 =
   let val (lhs,rhs,_) = Term.dest_eq_ty (concl th1)
       val _ = Assert (aconv lhs (concl th2)) "" ""
   in
    make_thm Count.EqMp (
      Tag.merge (tag th1) (tag th2),
      union_hyp (hypset th1) (hypset th2),
      rhs,
      EQ_MP_prf(premise th1,premise th2)
    )
   end handle HOL_ERR _ => ERR "EQ_MP" "";

(*---------------------------------------------------------------------------
 *              A |- t1 = t2
 *    ------------------------------------
 *     A |- t1 ==> t2      A |- t2 ==> t1
 *
 * fun EQ_IMP_RULE th =
 *   let val (t1,t2) = dest_eq(concl th)
 *   in
 *   (DISCH t1 (EQ_MP th (ASSUME t1)),
 *    DISCH t2 (EQ_MP (SYM th)(ASSUME t2)))
 *   end
 *   handle _ =>  ERR{function = "EQ_IMP_RULE",message = ""};
 *---------------------------------------------------------------------------*)

fun EQ_IMP_RULE th =
 let val (lhs,rhs,ty) = Term.dest_eq_ty (concl th)
     and A = hypset th
     and O = tag th
 in if ty = Type.bool then
      (make_thm Count.EqImpRule
                (O, A, Term.prim_mk_imp lhs rhs,
                 EQ_IMP_RULE1_prf (concluded th)),
       make_thm Count.EqImpRule
                (O, A, Term.prim_mk_imp rhs lhs,
                 EQ_IMP_RULE2_prf (concluded th))
      )
    else ERR "" ""
 end
 handle HOL_ERR _ => ERR "EQ_IMP_RULE" "";

(*---------------------------------------------------------------------------
 * Specialization
 *
 *    A |- !(\x.u)
 *  --------------------   (where t is free for x in u)
 *    A |- u[t/x]
 *
 * fun SPEC t th =
 *   let val {Rator=F,Rand=body} = dest_comb(concl th)
 *   in
 *   if (not(#Name(dest_const F)="!"))
 *   then ERR{function = "SPEC",message = ""}
 *   else let val {Bvar=x,Body=u} = dest_abs body
 *        and v1 = genvar(type_of F)
 *        and v2 = genvar(type_of body)
 *        val th1 = SUBST[{var = v1,
 *                         thm = INST_TYPE[{redex   = (==`:'a`==),
 *                                          residue = type_of x}] FORALL_DEF}]
 *                       (--`^v1 ^body`--) th
 *        (* th1 = |- (\P. P = (\x. T))(\x. t1 x) *)
 *        val th2 = BETA_CONV(concl th1)
 *        (* th2 = |- (\P. P = (\x. T))(\x. t1 x) = ((\x. t1 x) = (\x. T)) *)
 *        val th3 = EQ_MP th2 th1
 *        (* th3 = |- (\x. t1 x) = (\x. T) *)
 *        val th4 = SUBST [{var= v2, thm=th3}] (--`^body ^t = ^v2 ^t`--)
 *                        (REFL (--`^body ^t`--))
 *        (* th4 = |- (\x. t1 x)t = (\x. T)t *)
 *        val {lhs=ls,rhs=rs} = dest_eq(concl th4)
 *        val th5 = TRANS(TRANS(SYM(BETA_CONV ls))th4)(BETA_CONV rs)
 *        (* th5 = |- t1 t = T *)
 *        in
 *        EQT_ELIM th5
 *        end
 *   end
 *   handle _ => ERR{function = "SPEC",message = ""};
 *
 *
 * pre-dB manner:
 * fun SPEC t th =
 *   let val {Bvar,Body} = dest_forall(concl th)
 *   in
 *   make_thm Count.(hypset th, subst[{redex = Bvar, residue = t}] Body)
 *   end
 *   handle _ => ERR{function = "SPEC",message = ""};
 *---------------------------------------------------------------------------*)

fun SPEC t th =
 let val (Rator,Rand) = dest_comb(concl th)
     val fc = force_const forall_const "SPEC"
 in
   Assert (same_const Rator fc)
          "SPEC" "Theorem not universally quantified";
   make_thm Count.Spec
       (tag th, hypset th, beta_conv(mk_comb(Rand, t)),
        SPEC_prf(t,concluded th))
       handle HOL_ERR _ =>
              raise thm_err "SPEC"
                    "Term argument's type not equal to bound variable's"
 end;


(*---------------------------------------------------------------------------
 * Generalization
 *
 *         A |- t
 *   -------------------   (where x not free in A)
 *       A |- !(\x.t)
 *
 * fun GEN x th =
 *   let val th1 = ABS x (EQT_INTRO th)
 *     (* th1 = |- (\x. t1 x) = (\x. T)  --ABS does not behave this way --KLS*)
 *      val abs = `\^x. ^(concl th)`
 *      and v1 = genvar `:(^(type_of x) -> bool) -> bool`
 *      and v2 = genvar `:bool`
 *      val th2 = SUBST [(INST_TYPE[(type_of x, `:'a`)]FORALL_DEF,v1)]
 *                      `($! ^abs) = (^v1 ^abs)`
 *                      (REFL `$! ^abs`)
 *      (* th2 = |- (!x. t1 x) = (\P. P = (\x. T))(\x. t1 x) *)
 *      val th3 = TRANS th2 (BETA_CONV(snd(dest_eq(concl th2))))
 *      (* th3 = |- (!x. t1 x) = ((\x. t1 x) = (\x. T)) *)
 *      in
 *      SUBST [(SYM th3, v2)] v2 th1
 *      end
 *      handle _ => ERR{function = "GEN",message = ""};
 *---------------------------------------------------------------------------*)


fun GEN x th =
  let val (asl,c) = sdest_thm th
  in if var_occursl x asl
     then ERR  "GEN" "variable occurs free in hypotheses"
     else make_thm Count.Gen
            (tag th, asl, mk_forall x c, GEN_prf(x,concluded th))
          handle HOL_ERR _ => ERR "GEN" ""
  end;

fun GENL vs th = let
  val (asl,c) = sdest_thm th
in
  if exists (fn v => var_occursl v asl) vs then
    ERR "GENL" "variable occurs free in hypotheses"
  else
    make_thm
      Count.Gen(tag th, asl,
                list_mk_binder (SOME (force_const forall_const "GENL"))
                               (vs,c),
                GENL_prf(vs,concluded th))
    handle HOL_ERR _ => ERR "GENL" ""
end



(*---------------------------------------------------------------------------
 * Existential introduction
 *
 *    A |- t[t']
 *  --------------  EXISTS ("?x.t[x]", "t'")  ( |- t[t'] )
 *   A |- ?x.t[x]
 *
 *
 *
 * fun EXISTS (fm,tm) th =
 *   let val (x,t) = dest_exists fm
 *       val th1 = BETA_CONV `(\(^x). ^t) ^tm`
 *       (* th1 = |- (\x. t x)t' = t t' *)
 *       val th2 = EQ_MP (SYM th1) th
 *       (* th2 = |- (\x. t x)t' *)
 *       val th3 = SELECT_INTRO th2
 *       (* th3 = |- (\x. t x)(@x. t x) *)
 *       val th4 = AP_THM(INST_TYPE[(type_of x, `:'a`)]EXISTS_DEF) `\(^x).^t`
 *       (* th4 = |- (?x. t x) = (\P. P($@ P))(\x. t x) *)
 *       val th5 = TRANS th4 (BETA_CONV(snd(dest_eq(concl th4))))
 *       (* th5 = |- (?x. t x) = (\x. t x)(@x. t x) *)
 *   in
 *   EQ_MP (SYM th5) th3
 *   end
 *   handle _ => ERR{function = "EXISTS",message = ""};
 *
 *---------------------------------------------------------------------------*)

local
  val mesg1 = "First argument not of form `?x. P`"
  val mesg2 = "(2nd argument)/(bound var) in body of 1st argument \
              \is not theorem's conclusion"
  val err = thm_err "EXISTS" mesg1
in
fun EXISTS (w,t) th =
 let val (ex,Rand) = with_exn dest_comb w err
     val ec = force_const exists_const "EXISTS"
     val _ = Assert (same_const ex ec) "EXISTS" mesg1
     val _ = Assert (aconv (beta_conv(mk_comb(Rand,t))) (concl th))
                    "EXISTS" mesg2
   in make_thm Count.Exists (tag th, hypset th, w, EXISTS_prf(w,t,premise th))
   end
end;

(*---------------------------------------------------------------------------
 * Existential elimination
 *
 *   A1 |- ?x.t[x]   ,   A2, "t[v]" |- t'
 *   ------------------------------------     (variable v occurs nowhere)
 *            A1 u A2 |- t'
 *
 * fun CHOOSE (v,th1) th2 =
 *   let val (x,body) = dest_exists(concl th1)
 *       and t'     = concl th2
 *       and v1     = genvar `:bool`
 *       val th3 = AP_THM(INST_TYPE[(type_of v, `:'a`)]EXISTS_DEF)`\(^x).^body`
 *       (* th3 = |- (?x. t x) = (\P. P($@ P))(\x. t x) *)
 *       val th4 = EQ_MP th3 th1
 *       (* th4 = |- (\P. P($@ P))(\x. t x) *)
 *       val th5 = EQ_MP (BETA_CONV(concl th4)) th4
 *       (* th5 = |- (\x. t x)(@x. t x) *)
 *       val th6 = BETA_CONV `(\(^x).^body)^v`
 *       (* th6 = |- (\x. t x)v = t v *)
 *       val Pa = snd(dest_eq(concl th6))
 *       val th7 = UNDISCH(SUBST [(SYM th6,v1)] `^v1 ==> ^t'` (DISCH Pa th2))
 *       (* th7 = |- t' *)
 *   in
 *   SELECT_ELIM th5 (v,th7)
 *   end
 *   handle _ => ERR{function = "CHOOSE",message = ""};
 *---------------------------------------------------------------------------*)

fun disch(w,wl) = HOLset.delete(wl,w) handle HOLset.NotFound => wl

fun CHOOSE (v,xth) bth =
  let val (x_asl, x_c) = sdest_thm xth
      val (b_asl, b_c) = sdest_thm bth
      val (Bvar,Body)  = dest_exists x_c
      val A2_hyps = disch (subst [Bvar |-> v] Body, b_asl)
      val newhyps = union_hyp x_asl A2_hyps
      val occursv = var_occurs v
      val _ = Assert (not(occursv x_c) andalso
                      not(occursv b_c) andalso
                      not(hypset_exists occursv A2_hyps)) "" ""
    (* Need not check for occurrence of v in A1: one can imagine
       implementing a derived rule on top of a more restrictive one that
       instantiated the occurrence of v in A1 to something else, applied
       the restrictive rule, and then instantiated it back again.

       Credit for pointing out this optimisation to Jim Grundy and
       Tom Melham. *)
  in make_thm Count.Choose
       (Tag.merge (tag xth) (tag bth), newhyps, b_c,
        CHOOSE_prf(ProofLink.with_payload v (fn () => newhyps),
                   concluded xth,concluded bth))
  end
  handle HOL_ERR _ => ERR "CHOOSE" "";


(*---------------------------------------------------------------------------
 * Conjunction introduction rule
 *
 *   A1 |- t1  ,  A2 |- t2
 *  -----------------------
 *    A1 u A2 |- t1 /\ t2
 *
 * fun CONJ th1 th2 = MP (MP (SPEC (concl th2)
 *                             (SPEC (concl th1) AND_INTRO_THM))
 *                          th1)
 *                      th2;
 *---------------------------------------------------------------------------*)

fun CONJ th1 th2 =
   make_thm Count.Conj
        (Tag.merge (tag th1) (tag th2),
         union_hyp (hypset th1) (hypset th2),
         mk_conj(concl th1, concl th2), CONJ_prf(concluded th1,concluded th2))
   handle HOL_ERR _ => ERR "CONJ" "";


(*---------------------------------------------------------------------------
 * Left conjunct extraction
 *
 *   A |- t1 /\ t2
 *   -------------
 *      A |- t1
 *
 * fun CONJUNCT1 th =
 *   let val (t1,t2) = dest_conj(concl th)
 *   in
 *   MP (SPEC t2 (SPEC t1 AND1_THM)) th
 *   end
 *   handle _ => ERR{function = "CONJUNCT1",message = ""};
 *
 *---------------------------------------------------------------------------*)

fun conj1 tm =
  let val (c,M) = dest_comb (rator tm)
      val cc = force_const conj_const "CONJUNCT1"
  in
    if same_const c cc then M else ERR "" ""
  end


fun CONJUNCT1 th =
  make_thm Count.Conjunct1
           (tag th, hypset th, conj1 (concl th), CONJUNCT1_prf (concluded th))
  handle HOL_ERR _ => ERR "CONJUNCT1" "";


(*---------------------------------------------------------------------------
 *  Right conjunct extraction
 *
 *   A |- t1 /\ t2
 *   -------------
 *      A |- t2
 *
 * fun CONJUNCT2 th =
 *   let val (t1,t2) = dest_conj(concl th)
 *   in
 *   MP (SPEC t2 (SPEC t1 AND2_THM)) th
 *   end
 *   handle _ => ERR{function = "CONJUNCT2",message = ""};
 *---------------------------------------------------------------------------*)

fun conj2 tm =
  let val (Rator,M) = dest_comb tm
      val cc = force_const conj_const "CONJUNCT2"
  in
     if same_const (rator Rator) cc then M else ERR "" ""
  end

fun CONJUNCT2 th =
    make_thm Count.Conjunct2
             (tag th, hypset th, conj2 (concl th), CONJUNCT2_prf (concluded th))
  handle HOL_ERR _ => ERR "CONJUNCT2" "";


(*---------------------------------------------------------------------------
 * Left disjunction introduction
 *
 *      A |- t1
 *  ---------------
 *   A |- t1 \/ t2
 *
 * fun DISJ1 th t2 = MP (SPEC t2 (SPEC (concl th) OR_INTRO_THM1)) th
 *           handle _ => ERR{function = "DISJ1",message = ""};
 *---------------------------------------------------------------------------*)

fun DISJ1 th w = make_thm Count.Disj1
 (tag th, hypset th, mk_disj (concl th, w), DISJ1_prf(concluded th,w))
 handle HOL_ERR _ => ERR "DISJ1" "";


(*---------------------------------------------------------------------------
 * Right disjunction introduction
 *
 *      A |- t2
 *  ---------------
 *   A |- t1 \/ t2
 *
 * fun DISJ2 t1 th = MP (SPEC (concl th) (SPEC t1 OR_INTRO_THM2)) th
 *          handle _ => ERR{function = "DISJ2",message = ""};
 *---------------------------------------------------------------------------*)

fun DISJ2 w th = make_thm Count.Disj2
 (tag th, hypset th, mk_disj(w,concl th), DISJ2_prf(w,concluded th))
 handle HOL_ERR _ => ERR "DISJ2" "";


(*---------------------------------------------------------------------------
 * Disjunction elimination
 *
 *   A |- t1 \/ t2   ,   A1,t1 |- t   ,   A2,t2 |- t
 *   -----------------------------------------------
 *               A u A1 u A2 |- t
 *
 * fun DISJ_CASES th1 th2 th3 =
 *   let val (t1,t2) = dest_disj(concl th1)
 *       and t = concl th2
 *       val th4 = SPEC t2 (SPEC t1 (SPEC t OR_ELIM_THM))
 *   in
 *   MP (MP (MP th4 th1) (DISCH t1 th2)) (DISCH t2 th3)
 *   end
 *   handle _ => ERR{function = "DISJ_CASES",message = ""};
 *---------------------------------------------------------------------------*)

fun dest_disj tm =
  let val (Rator,N) = dest_comb tm
      val (c,M)     = dest_comb Rator
      val dc = force_const disj_const "dest_disj"
  in
    if same_const c dc then (M,N) else ERR "" ""
  end


fun DISJ_CASES dth ath bth =
  let val _ = Assert (aconv (concl ath) (concl bth)) "" ""
      val (disj1,disj2) = dest_disj (concl dth)
      val hyps = union_hyp (hypset dth)
        (union_hyp (disch(disj1, hypset ath)) (disch(disj2, hypset bth)))
  in
   make_thm Count.DisjCases
       (itlist Tag.merge [tag dth, tag ath, tag bth] empty_tag,
        hyps, concl ath,
        DISJ_CASES_prf(concluded dth, concluded ath,
          ProofLink.with_payload (premise bth) (fn () => hyps)))
  end
  handle HOL_ERR _ => ERR "DISJ_CASES" "";


(*---------------------------------------------------------------------------
 * NOT introduction
 *
 *     A |- t ==> F
 *     ------------
 *       A |- ~t
 *
 * fun NOT_INTRO th =
 *   let val (t,_) = dest_imp(concl th)
 *   in MP (SPEC t IMP_F) th
 *   end
 *   handle _ => ERR{function = "NOT_INTRO",message = ""};
 *---------------------------------------------------------------------------*)

fun NOT_INTRO th =
  let val (ant,c) = dest_imp(concl th)
  in Assert (c = get_F ()) "" "";
     make_thm Count.NotIntro
       (tag th, hypset th, mk_neg ant, NOT_INTRO_prf (concluded th))
  end
  handle HOL_ERR _ => ERR "NOT_INTRO" "";


(*---------------------------------------------------------------------------
 * Negation elimination
 *
 *       A |- ~ t
 *     --------------
 *      A |- t ==> F
 *
 * fun NOT_ELIM th =
 *   let val (_,t) = dest_comb(concl th)
 *   in MP (SPEC t F_IMP) th
 *   end
 *   handle _ => ERR{function = "NOT_ELIM",message = ""};
 *---------------------------------------------------------------------------*)

fun NOT_ELIM th =
  let val nc = force_const neg_const "NOT_ELIM"
      val (Rator,Rand) = with_exn dest_comb (concl th) (thm_err "NOT_ELIM" "")
  in if same_const Rator nc then
       make_thm Count.NotElim (
         tag th,
         hypset th,
         Term.prim_mk_imp Rand (get_F ()),
         NOT_ELIM_prf (concluded th)
       )
     else ERR "NOT_ELIM" ""
  end;


(*---------------------------------------------------------------------------*
 * Classical contradiction rule                                              *
 *                                                                           *
 *   A,"~t" |- F                                                             *
 *   --------------                                                          *
 *       A |- t                                                              *
 *                                                                           *
 * fun CCONTR t th =                                                         *
 * let val th1 = RIGHT_BETA(AP_THM NOT_DEF t)                                *
 *     and v   = genvar (--`:bool`--)                                        *
 *     val th2 = EQT_ELIM (ASSUME (--`^t = T`--))                            *
 *     val th3 = SUBST [(th1,v)] (--`^v ==> F`--) (DISCH (--`~ ^t`--) th)    *
 *     val th4 = SUBST[(ASSUME(--`^t = F`--),v)] (--`(^v ==>F)==>F`--)th3    *
 *     val th5 = MP th4 (EQT_ELIM (CONJUNCT2 IMP_CLAUSE4))                   *
 *     val th6 = EQ_MP (SYM(ASSUME (--`^t = F`--))) th5                      *
 * in                                                                        *
 * DISJ_CASES (SPEC t BOOL_CASES_AX) th2 th6                                 *
 * end handle _ => ERR{function = "CCONTR",message = ""}                     *
 *---------------------------------------------------------------------------*)

fun CCONTR w fth =
  (Assert (concl fth = get_F ()) "CCONTR" "";
   make_thm Count.Ccontr
       (tag fth, disch(mk_neg w, hypset fth), w, CCONTR_prf(w,premise fth))
     handle HOL_ERR _ => ERR "CCONTR" "");


(*---------------------------------------------------------------------------*
 * Instantiate free variables in a theorem                                   *
 *---------------------------------------------------------------------------*)

fun INST [] th = th
  | INST theta th =
      if List.all (is_var o #redex) theta then
        let
          val substf = subst theta
        in
          make_thm Count.Inst
            (tag th, hypset_map substf (hypset th), substf (concl th),
             INST_prf(theta,premise th))
          handle HOL_ERR _ => ERR "INST" ""
        end
      else
        raise ERR "INST" "can only instantiate variables"

(*---------------------------------------------------------------------------*
 * Now some derived rules optimized for computations, avoiding most          *
 * of useless type-checking, using pointer equality and delayed              *
 * substitutions. See computeLib for further details.                        *
 *---------------------------------------------------------------------------*)

(*---------------------------------------------------------------------------*
 *    A |- t = (\x.m) n                                                      *
 *  --------------------- Beta                                               *
 *     A |- t = m{x\n}                                                       *
 *                                                                           *
 * Other implementation (less efficient not using explicit subst.):          *
 *   val Beta = Drule.RIGHT_BETA                                             *
 *---------------------------------------------------------------------------*)

fun Beta th =
   let val (lhs, rhs, ty) = Term.dest_eq_ty (concl th)
   in make_thm Count.Beta
        (tag th, hypset th, mk_eq_nocheck ty lhs (Term.lazy_beta_conv rhs),
         Beta_prf (rhs_premise th rhs))
   end
   handle HOL_ERR _ => ERR "Beta" "";


(* --------------------------------------------------------------------------
    This rule behaves like a tactic: given a goal (reducing the rhs of thm),
    it returns two subgoals (reducing the rhs of th1 and th2), together
    with a validation (mkthm), that builds the normal form of t from the
    normal forms of u and v.
    NB:
     1. we do not have to typecheck the rator u,
     2. there used to just be a pointer equality check in the Assert lines,
        but this may cause unintended failures as gc-movement of values may
        make things that are "morally" pointer-equal not compare equal.

        The aconv test uses a pointer equality test as a fast-path option, so
        this should still be quick most of the time.

                        |- u = u    (th1)        |- v = v    (th2)
          (thm)             ...                     ...
       A |- t = u v    A' |- u = u' (th1')     A'' |- v = v' (th2')
     ----------------------------------------------------------------
                   A u A' u A'' |- t = u' v'

    Could be implemented outside Thm as:
      fun Mk_comb th =
        let val {Rator,Rand} = dest_comb(rhs (concl th))
            fun mka th1 th2 = TRANS th (MK_COMB(th1,th2)) in
        (REFL Rator, REFL Rand, mka)
        end
  --------------------------------------------------------------------------- *)

fun Mk_comb thm =
   let val (lhs, rhs, ty) = Term.dest_eq_ty (concl thm)
       val (Rator,Rand) = dest_comb rhs
       fun mkthm th1' th2' =
         let val (lhs1, rhs1, _) = Term.dest_eq_ty (concl th1')
             val _ = Assert (aconv lhs1 Rator) "" ""
             val (lhs2, rhs2, _) = Term.dest_eq_ty (concl th2')
             val _ = Assert (aconv lhs2 Rand) "" ""
             val (ocls,hyps) = tag_hyp_union [thm, th1', th2']
         in
           make_thm Count.MkComb (
             ocls,
             hyps,
             mk_eq_nocheck ty lhs (mk_comb(rhs1,rhs2)),
             Mk_comb_prf (premise thm,premise th1',premise th2')
           )
         end
         handle HOL_ERR _ => ERR "Mk_comb" "";
       val aty = type_of Rand    (* typing! *)
       val th1 = refl_nocheck (aty --> ty) Rator
       val th2 = refl_nocheck aty Rand
   in (th1,th2,mkthm)
   end
   handle HOL_ERR _ => ERR "Mk_comb" "";

(* --------------------------------------------------------------------------
                         |- u = u    (th1)
          (thm)              ...
       A |- t = \x.u    A' |- u = u' (th1')
     ---------------------------------------- x not in FV(A')
               A u A' |- t = \x.u'

    Could be implemented outside Thm as:
      fun Mk_abs th =
        let val {Bvar,Body} = dest_abs(rhs (concl th)) in
        (Bvar, REFL Body, (fn th1 => TRANS th (ABS Bvar th1)))
        end

    See comment accompanying Mk_comb for discussion of use of aconv in first
    Assert.
   -------------------------------------------------------------------------- *)

fun Mk_abs thm =
   let val (lhs, rhs, ty) = Term.dest_eq_ty (concl thm)
       val (Bvar,Body) = dest_abs rhs
       fun mkthm th1' =
         let val (lhs1, rhs1, _) = Term.dest_eq_ty (concl th1')
             val _ = Assert (aconv lhs1 Body) "" ""
             val _ = Assert (not (var_occursl Bvar (hypset th1'))) "" ""
             val (ocls,hyps) = tag_hyp_union [thm, th1']
         in
           make_thm Count.Abs (
             ocls,
             hyps,
             mk_eq_nocheck ty lhs (mk_abs(Bvar, rhs1)),
             Mk_abs_prf (rhs_premise thm rhs,Bvar,premise th1')
           )
         end
         handle HOL_ERR _ => ERR "Mk_abs" ""
       val th1 = refl_nocheck (rng ty) Body
   in (Bvar,th1,mkthm)
   end
   handle HOL_ERR _ => ERR "Mk_abs" "";

(*---------------------------------------------------------------------------*
 * Same as SPEC, but without propagating the substitution.  Spec = SPEC.     *
 *---------------------------------------------------------------------------*)

fun Specialize t th =
   let val (Rator,Rand) = dest_comb(concl th)
       val fc = force_const forall_const "Specialize"
   in
     Assert (same_const Rator fc) "" "";
     make_thm Count.Spec
        (tag th, hypset th, Term.lazy_beta_conv(mk_comb(Rand,t)),
         Specialize_prf(t,concluded th))
   end
   handle HOL_ERR _ => ERR "Specialize" "";

(*---------------------------------------------------------------------------*
 * Construct a theorem directly and attach the given tag to it.              *
 *---------------------------------------------------------------------------*)

fun mk_proof_oracle_thm p tg (asl,c) =
  (Assert (Lib.all is_bool (c::asl)) "mk_oracle_thm"  "not a proposition"
   ; Assert (tg <> "DISK_THM") "mk_oracle_thm"  "invalid user tag"
   ; make_thm Count.Oracle (Tag.read tg,list_hyp asl,c, p));

val mk_oracle_thm = mk_proof_oracle_thm Axiom_prf
fun mk_proof_thm p = mk_proof_oracle_thm p "MK_THM"
val mk_thm = mk_proof_thm Axiom_prf

fun add_tag (tag1, THM(tag2, h,c,p)) = THM(Tag.merge tag1 tag2, h, c,p)

(*---------------------------------------------------------------------------*
 *    The following two are only used internally
 *---------------------------------------------------------------------------*)

fun mk_axiom_thm (r,c) =
   (Assert (type_of c = bool) "mk_axiom_thm"  "Not a proposition!";
    make_thm Count.Axiom (Tag.ax_tag r, empty_hyp, c, Axiom_prf))

val defn_callback = ref (K ())
fun set_definition_callback f = defn_callback := f
fun clear_definition_callback () = defn_callback := K ()

fun mk_defn_thm (witness_tag, c, p) =
   (Assert (type_of c = bool) "mk_defn_thm"  "Not a proposition!";
    let val th = make_thm Count.Definition (witness_tag,empty_hyp,c, p)
        val _  = (!defn_callback) th
        in th end)

(* ----------------------------------------------------------------------
    Current-theory guard state (mirrors std-thm.ML; keep in sync).
   ---------------------------------------------------------------------- *)

fun is_sealed s   = KernelSig.is_sealed_thy s
fun mark_sealed s = KernelSig.mark_sealed_thy s

fun getCT () = Context.current_thy (Context.snapshot())

fun setCT s =
    if s = "min" orelse is_sealed s then
      raise mk_HOL_ERR "Thm" "setCT"
        ("cannot set current theory to sealed \"" ^ s ^ "\"")
    else
      Context.update (Context.map_current_thy (fn _ => SOME s))

(* ----------------------------------------------------------------------
    Primitive Definition Principles
   ---------------------------------------------------------------------- *)

val ERR = mk_HOL_ERR "Thm"
val TYDEF_ERR = ERR "prim_type_definition"
val DEF_ERR   = ERR "new_definition"
val SPEC_ERR  = ERR "new_specification"

fun current_thy_or_die fname =
    case getCT () of
        NONE   => raise ERR fname
                        "no current theory (kernel state uninitialised)"
      | SOME s => s

val TYDEF_FORM_ERR = TYDEF_ERR "expected a theorem of the form \"?x. P x\""
val DEF_FORM_ERR   = DEF_ERR   "expected a term of the form \"v = M\""

(* some simple term manipulation functions *)
fun mk_exists (absrec as (Bvar,_)) =
  let val ec = force_const exists_const "mk_exists"
  in mk_comb(inst[alpha |-> type_of Bvar] ec, mk_abs absrec)
  end

fun nstrip_exists 0 t = ([],t)
  | nstrip_exists n t =
     let val (Bvar, Body) = dest_exists t
         val (l,t'') = nstrip_exists (n-1) Body
     in (Bvar::l, t'')
     end;

(* standard checks *)
fun check_null_hyp th f =
  if null(hyp th) then ()
  else raise f "theorem must have no assumptions";

fun check_free_vars tm f =
  case free_vars tm
   of [] => ()
    | V  => raise f (String.concat
            ("Free variables in rhs of definition: "
             :: commafy (map (Lib.quote o fst o dest_var) V)));

fun check_vars tm vars f =
 case Lib.set_diff (free_vars tm) vars
  of [] => ()
   | extras =>
      raise f (String.concat
         ("Unbound variable(s) in definition: "
           :: commafy (map (Lib.quote o fst o dest_var) extras)));

fun check_tyvars body_tyvars ty f =
 case Lib.set_diff body_tyvars (Type.type_vars ty)
  of [] => ()
   | extras =>
      raise f (String.concat
         ("Unbound type variable(s) in definition: "
           :: commafy (map (Lib.quote o Type.dest_vartype) extras)));

fun okConstName cnm =
    CharVector.all (fn c => Char.isGraph c) cnm

fun prim_type_definition (Tyop, thm) = let
  val Thy       = current_thy_or_die "prim_type_definition"
  val name      = {Thy = Thy, Tyop = Tyop}
  val c         = concl thm
  val _         = Term.uptodate_term c orelse
                  raise TYDEF_ERR "Witness theorem is out-of-date"
  val (bv,Body) = with_exn dest_exists c TYDEF_FORM_ERR
  val (P,v)     = with_exn dest_comb Body TYDEF_FORM_ERR
  val _         = assert_exn (equal bv) v TYDEF_FORM_ERR
  val Pty       = type_of P
  val (dom,rng) = with_exn Type.dom_rng Pty TYDEF_FORM_ERR
  val tyvars    = Listsort.sort Type.compare (type_vars_in_term P)
  val checked   = check_null_hyp thm TYDEF_ERR
  val checked   =
      assert_exn null (free_vars P)
                 (TYDEF_ERR "subset predicate must be a closed term")
  val checked   = assert_exn okConstName Tyop
                             (TYDEF_ERR ("Type operator name: \"" ^ Tyop ^
                                         "\" invalid"))
  val checked   = assert_exn (op=) (rng,bool)
                             (TYDEF_ERR "subset predicate has the wrong type")
  val newty     = Type.prim_mk_new_type name tyvars
  val repty     = newty --> dom
  val rep       = mk_primed_var("rep", repty)
  val TYDEF     = inst[alpha |-> dom, Type.mk_vartype "'b" |-> newty]
                      (force_const tydef_const "prim_type_definition")
in
  mk_defn_thm(
    tag thm,
    mk_exists(rep, list_mk_comb(TYDEF,[P,rep])),
    Def_tyop_prf(tyvars,concluded thm,newty)
  )
end

(* subsumed by gen_prim_specification
fun prim_constant_definition Thy M = let
  val (lhs, rhs) = with_exn dest_eq M DEF_FORM_ERR
  val {Name, Thy, Ty} =
      if is_const lhs then let
          val r as {Name, Ty, ...} = dest_thy_const lhs
          (* note how we ignore the constant's theory; this is because the
             user may be defining another version of an earlier constant *)
        in
          {Name = Name, Thy = Thy, Ty = Ty}
        end
      else if is_var lhs then let
          val (n, ty) = dest_var lhs
        in
          {Name = n, Ty = ty, Thy = Thy}
        end
      else raise DEF_FORM_ERR
  val checked = check_free_vars rhs DEF_ERR
  val checked = check_tyvars (type_vars_in_term rhs) Ty DEF_ERR
  val new_lhs = Term.prim_new_const {Name = Name, Thy = Thy} Ty
in
  mk_defn_thm(empty_tag, mk_eq(new_lhs, rhs),Def_const_prf(rhs, new_lhs))
end
*)

fun bind thy s ty =
    Term.prim_new_const {Name = s, Thy = thy} ty

fun prim_specification cnames th = let
  val thyname   = current_thy_or_die "prim_specification"
  val con       = concl th
  val checked   = check_null_hyp th SPEC_ERR
  val checked   = check_free_vars con SPEC_ERR
  val checked   =
      assert_exn (op=) (length(mk_set cnames),length cnames)
                 (SPEC_ERR "duplicate constant names in specification")
  val checked   =
      case List.find (not o okConstName) cnames of
          NONE => ()
        | SOME n => raise SPEC_ERR ("Constant name: \""^n^"\" invalid")
  val (V,body)  =
      with_exn (nstrip_exists (length cnames)) con
               (SPEC_ERR "too few existentially quantified variables")
  fun vOK V v   = check_tyvars V (type_of v) SPEC_ERR
  val checked   = List.app (vOK (type_vars_in_term body)) V
  fun addc v s  = v |-> bind thyname s (snd(dest_var v))
  val sigma     = map2 addc V cnames
in
  mk_defn_thm (tag th, subst sigma body,
               Def_spec_prf(concluded th,map #residue sigma))
end

fun gen_prim_specification th = let
  val thyname     = current_thy_or_die "gen_prim_specification"
  val hyps        = hypset th
  val body        = concl th
  val _ = Term.uptodate_term body orelse
          raise SPEC_ERR "Out-of-date conclusion to theorem"
  val stys        =
    let
      fun foldthis (tm,stys) =
        let
          val (l,r)   =
              with_exn dest_eq tm (SPEC_ERR "non-equational hypothesis")
          val (s,ty)  =
              with_exn dest_var l (SPEC_ERR "lhs of hyp not a variable")
          val checked = check_free_vars r SPEC_ERR
          val checked = check_tyvars (type_vars_in_term r) ty SPEC_ERR
          val _ = Term.uptodate_term tm orelse
                  raise SPEC_ERR "Out-of-date hypothesis"
        in
          (s,ty)::stys
        end
    in
      HOLset.foldl foldthis [] hyps
    end
  val cnames      = List.map fst stys
  val checked     =
      assert_exn (op=) (length(mk_set cnames),length cnames)
                 (SPEC_ERR "duplicate constant names in specification")
  val checked   =
      case List.find (not o okConstName) cnames of
          NONE => ()
        | SOME n => raise SPEC_ERR ("Constant name: \""^n^"\" invalid")
  val checked     = check_vars body (List.map mk_var stys) SPEC_ERR
  fun addc (s,ty) = (mk_var (s,ty)) |-> bind thyname s ty
  val sigma = List.map addc stys
  val prf = Def_const_list_prf(stated th,map #residue sigma)
  val prf =
    case sigma of [{residue, ...}] => if HOLset.member(hyps,body) then
      Def_const_prf(Term.rand body, residue)
    else prf | _ => prf
in
  (cnames, mk_defn_thm (tag th, subst sigma body, prf))
end







(* ----------------------------------------------------------------------
    Creating a theorem from disk
   ---------------------------------------------------------------------- *)

local
  val mk_disk_thm  = make_thm Count.Disk
in
fun disk_thm prov ((d,ocl), termlist) = let
  val c = hd termlist
  val asl = tl termlist
in
  mk_disk_thm (Tag.read_disk_tag (d,ocl),list_hyp asl,c,Disk_prf prov)
end
end; (* local *)

(* ----------------------------------------------------------------------
    Saving dependencies of a theorem
   ---------------------------------------------------------------------- *)

(* This reference is automatically reset to 0 each time you create
   a theory. *)
val thm_order = ref 0

fun save_dep thy (th as (THM(t,h,c,p))) =
  let
    val did = (thy,!thm_order)
    val dl  = (transfer_thydepl o dep_of o tag) th
    val dep = DEP_SAVED(did,dl)
  in
    thm_order := (!thm_order) + 1;
    THM(Tag.set_dep dep t,h,c,ProofLink.make (save_dep_prf (premise th)))
  end

(* mark: no-op inference wrapper. Preserves tag/hyps/concl; leaves a named
   Mark_prf as the proof so the marker is visible in the trace. Does
   not touch the Count counters because it is logically an identity rule. *)
fun mark label (th as THM(t,h,c,_)) =
  THM(t, h, c, ProofLink.make (Mark_prf (label, premise th)))

(* Some OpenTheory kernel rules *)
fun deductAntisym (th1 as THM(o1,a1,c1,p1)) (th2 as THM(o2,a2,c2,p2)) = let
  val a1' = disch (c2,a1)
  val a2' = disch (c1,a2)
in make_thm Count.Axiom (
    Tag.merge o1 o2,
    union_hyp a1' a2',
    mk_eq_nocheck bool c1 c2,
    deductAntisym_prf(premise th1,premise th2)
  )
end

(* ----------------------------------------------------------------------
    Computing with first-order lisp-style values
   ---------------------------------------------------------------------- *)

local
  infix ##;
  fun dest_code_eqn th =
    case total ((List.null ## I) o dest_thm) th of
      SOME (true,tm) => tm
    | _ => raise ERR "compute" "code equation with hypotheses";
  fun safe_mk_eq l r =
    let
      val tyl = type_of l
    in
      if tyl = type_of r then
        Term.prim_mk_eq tyl l r
      else
        raise ERR "compute" "types of lhs and rhs disagree"
    end;
  val merge_tags = foldr (uncurry Tag.merge)
in
  fun compute {cval_terms, cval_type, num_type, char_eqns} =
    let
      val tag0 = merge_tags empty_tag (List.map (tag o snd) char_eqns)
      val proof_args = {cval_terms = cval_terms, cval_type = cval_type,
        num_type = num_type,
        char_eqns = ProofLink.map_premises (fn (name,th) =>
          (name,premise th)) char_eqns}
      val char_eqns = List.map (I ## dest_thm) char_eqns
      val _ = List.all (List.null o fst o snd) char_eqns orelse
              raise ERR "compute" "Characteristic equation with hypotheses"
      val tc0 = Compute.term_compute
                 { cval_terms = cval_terms,
                   cval_type = cval_type,
                   num_type = num_type,
                   char_eqns = List.map (I ## snd) char_eqns }
    in
      fn code_eqs =>
        let
          val tag1 = merge_tags tag0 (List.map tag code_eqs)
          val eqs = List.map dest_code_eqn code_eqs
          val tc1 = tc0 eqs
          val code_proofs = ProofLink.map_premises (fn th =>
            ProofLink.premise_with th (proof th)
              (fn () => #2 (Term.dest_eq (concl th)))) code_eqs
          val args = (proof_args, code_proofs)
        in
          fn tm =>
            let
              val tm' = tc1 tm
              val eqn = safe_mk_eq tm tm'
            in
              make_thm Count.Compute (
                tag1,
                empty_hyp,
                eqn,
                compute_prf (args, ProofLink.with_payload tm (fn () => tm'))
              )
            end
        end
    end;
end (*local *)

end (* Thm *)
