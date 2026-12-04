(*-------------------------------------------------------------------
 * UNWIND_EXISTS_CONV : conv
 * UNWIND_FORALL_CONV : conv
 *
 * DESCRIPTION
 *
 * UNWIND_EXISTS_CONV eliminates existential
 * quantifiers where the quantified variable
 * is restricted to a single point via an equality in the
 * conjuncts of the body.  Given a term of the form
 *    ?x1 x2 ... xn. P1[x1..xn] /\ P2[x1..xn] /\ ... /\ Pm[x1..xn]
 * where one of Pk is
 *        "x1 = F[x2...xn]"
 *   or   "F[x2...xn] = x1"
 *   or   "x1"
 *   or   "~x1"
 * UNWIND_EXISTS_CONV eliminates the variable x1 from the existential
 * quantification and converts the term to
 *     ?x2...xn. P1'[x2...xn] /\ ...P(m-1)'[x2...xn]
 * where P1' through Pm-1' have any occurrences of x1 substituted as
 * F[x2...xn].
 *
 * UNWIND_FORALL_CONV eliminates universal
 * quantifiers where the quantified variable
 * is restricted to a single point via an equality in the
 * conjuncts of the body.  Given a term of the form
 *    !x1 x2 ... xn. P1[x1..xn] ==> P2[x1..xn] ==> ... ==> Pm[x1..xn]
 * where one of Pk (k < m) is
 *        "x1 = F[x2...xn]"
 *   or   "F[x2...xn] = x1"
 *   or   "x1"
 *   or   "~x1"
 * UNWIND_FORALL_CONV eliminates the variable x1 from the
 * quantification and converts the term to
 *     !x2...xn. P1'[x2...xn] ==> ...P(m-1)'[x2...xn] ==> Pm[x1..xn]
 * where P1' through Pm-1' have any occurrences of x1 substituted as
 * F[x2...xn], and Pk has been removed.
 *
 * The constraint can also occur within conjuncts of P1, P2 ... P(m-1).
 *
 * USES
 *
 * Eliminating trivial existential and universal quantifiers.
 *
 * EXAMPLES
 *
 * - UNWIND_EXISTS_CONV (--`?inp. inp /\ P inp`--);
 * |- (?inp. inp /\ P inp) = P T : thm
 *
 * - UNWIND_EXISTS_CONV (--`?inp (f:'a->num). (inp = f x)  /\ P f inp`--);
 * |- (?inp f. (inp = f x) /\ P f inp) = (?f. P f (f x)) : thm
 *
 * - UNWIND_EXISTS_CONV (--`?inp. ~inp /\ P inp`--);
 * |- (?inp. ~inp /\ P inp) = P F : thm
 *
 * UNWIND_FORALL_CONV (--`!x. (x = 3) ==> P x`--);
 * UNWIND_FORALL_CONV (--`!x. (x = 3) /\ Q x ==> P x`--);
 * UNWIND_FORALL_CONV (--`!x. (3 = x) /\ Q x ==> P x`--);
 * UNWIND_FORALL_CONV (--`!x. (x < y) ==> (x = 3) /\ Q x ==> P x`--);
 * UNWIND_FORALL_CONV (--`!Q R. (x = 3) /\ Q /\ P x ==> R Q`--);
 * UNWIND_FORALL_CONV (--`!Q R. (x = 3) /\ ~Q /\ P x ==> R Q`--);
 *
 * TESTING CODE
 *
 *------------------------------------------------------------------------*)


structure Unwind :> Unwind =
struct

open refuteLib HolKernel liteLib boolLib Trace AC Ho_Rewrite;

infix THEN THENC ##;

fun WRAP_ERR x = STRUCT_WRAP "Unwind" x;

fun binop_view opr tm =
  if is_comb tm then
    let val (f,r) = dest_comb tm in
      if is_comb f then
        let val (c,l) = dest_comb f
        in if same_const opr c then SOME (l,r) else NONE end
      else NONE
    end
  else NONE
  handle Interrupt => raise Interrupt | _ => NONE

val conj_view = binop_view conjunction
val disj_view = binop_view disjunction

fun neg_view tm =
  if is_comb tm then
    let val (c,arg) = dest_comb tm
    in if same_const negation c then SOME arg else NONE end
  else NONE
  handle Interrupt => raise Interrupt | _ => NONE

(* Like dest_imp, treat negation as implication to F. *)
fun imp_view tm =
  case binop_view implication tm of
    NONE => Option.map (fn arg => (arg,F)) (neg_view tm)
  | result => result

(* A restricting conjunct supplies a value that does not contain var. *)
fun restricts var conj =
  (case binop_view equality conj of
    SOME (left,right) =>
      if aconv var left then not (var_occurs var right)
      else aconv var right andalso not (var_occurs var left)
  | NONE =>
      case neg_view conj of
        SOME arg => aconv var arg orelse aconv var conj
      | NONE => aconv var conj)
  handle HOL_ERR _ => false

fun find_conj pred tm =
  let
    fun seek [] = NONE
      | seek (t :: rest) =
          case conj_view t of
              SOME (l,r) => seek (l :: r :: rest)
            | NONE => if pred t then SOME t else seek rest
  in
    seek [tm]
  end

(*-------------------------------------------------------------------
 * MOVE_EXISTS_RIGHT_CONV : term list * term -> conv
 *
 * If we find that a quantified variable does have a value waiting for
 * it, then we need to move it rightwards as far as possible in the
 * string of existentially quantified variables.  To do this, we develop
 * [[MOVE_{EXISTS,FORALL}_RIGHT_CONV]] that perform just this action.
 *
 *------------------------------------------------------------------------*)

fun MOVE_EXISTS_RIGHT_CONV (vs, body) tm =
  case vs of
    [] => failwith "MOVE_EXISTS_RIGHT_CONV"
  | [_] => ALL_CONV tm
  | (v::others) => let
      val reordered_vars = others @ [v]
      val asm = ASSUME body
      fun one_direction old new = let
        val thm =
            foldr (fn (v, th) => EXISTS (mk_exists(v, concl th),v) th) asm new
        fun foldthis (v, th) = let
          val hyp_t = hd (hyp th)
        in
          CHOOSE (v, ASSUME (mk_exists(v, hyp_t))) th
        end
      in
        DISCH_ALL (List.foldr foldthis thm old)
      end
    in
      IMP_ANTISYM_RULE (one_direction vs reordered_vars)
                       (one_direction reordered_vars vs)

    end

fun MOVE_FORALL_RIGHT_CONV tm =
  if (is_forall tm) then
    let val (curvar,  subterm) = dest_forall tm in
      if (is_forall subterm) then
        (SWAP_VARS_CONV THENC BINDER_CONV MOVE_FORALL_RIGHT_CONV) tm
      else REFL tm
    end
  else failwith "MOVE_FORALL_RIGHT_CONV";



(*-------------------------------------------------------------------
 * Utils
 *------------------------------------------------------------------------*)

fun split_at f [] = raise failwith"split_at"
  | split_at f (hd::tl) =
       if (f hd)
       then ([],hd,tl)
       else let val (fr,el,back) = split_at f tl
            in (hd::fr,el,back)
             end;

(*-------------------------------------------------------------------
 * CONJ_TO_FRONT_CONV
 *
 * An conjunct nesting is of the form
 *     T1 /\ T2
 * where each Ti is a conjunct nesting, or a single term T which
 * is not a conjunct.
 *
 * CONJ_TO_FRONT_CONV takes a conjunct nesting and a special conjunct
 * Txx, and converts the conjunct nesting to
 *     Txx /\ T1 /\ T2 /\ ... /\ Tn
 * where T1 ... TN are the conjuncts in the conjunct nesting (apart
 * from Txx).  Thus the conjunct nesting is also flattened.
 *
 * The implementation of this function may eventually be changed to
 * maintain the structure of the nestings T1, T2 etc.
 *
 * EXAMPLES
 * profile CONJ_TO_FRONT_CONV (--`x = 3`--,--`(x = 3)`--);
 * profile CONJ_TO_FRONT_CONV (--`x = 3`--,--`(x = 3) /\ P x`--);
 * profile CONJ_TO_FRONT_CONV (--`x = 3`--,--`(x = 3) /\ P x /\ Q x`--);
 * profile CONJ_TO_FRONT_CONV(--`(P:num->bool) x`--,--`(x = 3)/\P x /\ Q x`--);
 * profile CONJ_TO_FRONT_CONV (--`(Q:num->bool) x`--,--`(x = 3)/\P x/\Q x`--);
 *------------------------------------------------------------------------*)

(* Index the conjunct theorems while keeping the first representative
   of each alpha-equivalence class, as CONJ_ACI does. *)
fun indexed_conj_aci (left,right) =
  let
    fun collect (th, tab) =
      case conj_view (concl th) of
          NONE => Termtab.default (concl th, th) tab
        | SOME _ => collect (CONJUNCT2 th, collect (CONJUNCT1 th, tab))
    fun prove tab tm =
      case conj_view tm of
          SOME (l,r) => CONJ (prove tab l) (prove tab r)
        | NONE => valOf (Termtab.lookup tab tm)
    fun implication from to =
      DISCH_ALL (prove (collect (ASSUME from, Termtab.empty)) to)
  in
    IMP_ANTISYM_RULE (implication left right) (implication right left)
  end

fun CONJ_TO_FRONT_CONV conj term =
    let val conjs = strip_conj term
        val (front,e,back) = split_at (term_eq conj) conjs
            handle HOL_ERR _ => failwith "CONJ_TO_FRONT_CONV"
        val rhs = list_mk_conj (e::(front @ back))
        val n = length conjs
    in
      if n >= 96 then indexed_conj_aci (term,rhs)
      else CONJ_ACI (mk_eq(term,rhs))
    end;

(*-------------------------------------------------------------------
 * IMP_TO_FRONT_CONV
 *
 * An antecedant nesting is of the form
 *     T1 ==> T2 ==> ... ==> C
 * where each Ti is a conjunct nesting.
 *
 * IMP_TO_FRONT_CONV transforms an antecedant nesting into the form
 *    Txx ==> T1a ==> T1b ==> ... ==> T2a ==> ... ==> C
 * where Txx is a special member of one of the conjunct nestings,
 * and T1a..T1x are the members of conjunct nesting T1 (and so on
 * for T2, T3 etc.), excluding Txx which is now at the front.
 *
 * The implementation of this function may eventually be changed to
 * maintain the structure of nestings T1, T2 etc.
 *
 * NOTE
 *   The implementation of this routine uses tautLib.  A more
 * efficient implementation may be possible, but gross
 * to code up!!  Please  supply one if you can work out
 * the fiddly details of the proof strategy.
 *
 * EXAMPLES
 *   profile IMP_TO_FRONT_CONV (--`x = 3`--) (--`(x = 3) ==> P x`--);
 *   profile IMP_TO_FRONT_CONV (--`x = 3`--) (--`(x = 3) /\ Q x ==> P x`--);
 *   profile IMP_TO_FRONT_CONV (--`x = 3`--) (--`(Q x) ==> (x = 3) /\ Q x ==> P x`--);
 *  profile IMP_TO_FRONT_CONV(--`Q:bool`--)(--`(x = 3) /\ Q /\ P x ==> R Q`--);
 *   profile IMP_TO_FRONT_CONV (--`Q:bool`--)(--`(x = 3)/\P x/\Q ==> R Q`--);
 * IMP_CONJ_CANON (mk_thm([],(--`P ==> Q ==> R`--)));
 * IMP_CONJ_CANON (mk_thm([],(--`P /\ Q ==> R`--)));
 * IMP_CONJ_CANON (mk_thm([],(--`P ==> (Q /\ R) ==> Q`--)));

 *------------------------------------------------------------------------*)

(* Search the negative positions of disjunctions and implications. *)
fun find_univ pred tm =
  let
    fun seek [] = NONE
      | seek (t :: rest) =
          case disj_view t of
              SOME (l,r) => seek (l :: r :: rest)
            | NONE =>
                case imp_view t of
                    NONE => seek rest
                  | SOME (h,c) =>
                      case find_conj pred h of
                          NONE => seek (c :: rest)
                        | found => found
  in
    seek [tm]
  end

(* elim_term returns a term option option with the following semantics:
     NONE          indicates that the et term wasn't found within tm at all
     SOME NONE     indicates that the et term was exactly ~tm
     SOME (SOME t) indicates that after removing et from tm, t was left
   If elim_term returns SOME (SOME t) then et ==> t is equivalent to tm;
   it eliminates et from a negative position with tm.
   If elim_term returns SOME NONE then et ==> F is equivalent to tm.

   If elim_term_neg returns SOME (SOME t) then et /\ t is equivalent to tm.
   If elim_term_neg returns SOME NONE then et is equivalent to tm
*)
fun elim_term_neg et tm =
  if is_conj tm then let
    val (c1, c2) = dest_conj tm
  in
    case elim_term_neg et c1 of
      NONE => let
      in
        case elim_term_neg et c2 of
          NONE => NONE
        | SOME NONE => SOME (SOME c1)
        | SOME (SOME t) => SOME (SOME (mk_conj(c1, t)))
      end
    | SOME NONE => SOME (SOME c2)
    | SOME (SOME t) => SOME (SOME (mk_conj(t, c2)))
  end
  else if term_eq et tm then
    SOME NONE
  else NONE

fun elim_term et tm =
  if is_imp tm   (* want ~P to be considered an implication *)
  then let val (h,c) = dest_imp tm
           val (mk_imp, new_c) =
                  if is_neg tm then ((fn (t1, c) => mk_neg t1), NONE)
                               else (mk_imp, SOME c)
       in case elim_term_neg et h
           of NONE => let in
                case elim_term et c
                 of NONE => NONE
                  | SOME NONE => SOME (SOME (mk_neg h))
                  | SOME (SOME t) => SOME (SOME (mk_imp(h,t)))
                end
            | SOME NONE => SOME new_c
            | SOME (SOME t) => SOME (SOME (mk_imp(t, c)))
       end
  else
  if is_disj tm
  then let val (d1, d2) = dest_disj tm
       in case elim_term et d1
           of NONE => let in
                 case elim_term et d2
                  of NONE => NONE
                   | SOME NONE => SOME (SOME d1)
                   | SOME (SOME t) => SOME (SOME (mk_disj(d1,t)))
                 end
            | SOME NONE => SOME (SOME d2)
            | SOME (SOME t) => SOME (SOME (mk_disj(t,d2)))
       end
  else NONE

val CONJ_IMP_THM = GSYM AND_IMP_INTRO

val NOT_CONJ_THM =
  let val th = boolTheory.DE_MORGAN_THM
      val (l,_) = strip_forall (concl th)
      val th1 = CONJUNCT1 (SPEC_ALL th)
  in GENL l th1
  end;

val NOT_IMP_THM =
  let val A = Term.mk_var("A",bool)
  in GEN A (RIGHT_BETA (AP_THM NOT_DEF A))
  end;

(* turns top level of term into series of disjunctions *)
fun disjunctify tm =
  if is_disj tm then
    Conv.BINOP_CONV disjunctify tm
  else if is_neg tm then let
    val h = dest_neg tm
  in
    if is_conj h then (REWR_CONV NOT_CONJ_THM THENC disjunctify) tm
    else ALL_CONV tm
  end
  else if is_imp tm then let
    val (h,c) = dest_imp tm
  in
    if is_conj h then (REWR_CONV CONJ_IMP_THM THENC disjunctify) tm
    else (REWR_CONV IMP_DISJ_THM THENC RAND_CONV disjunctify) tm
  end
  else ALL_CONV tm


fun IMP_TO_FRONT_CONV ante tm =
  case elim_term ante tm of
    SOME tt => let
      val newtm =
        case tt of
          SOME t => mk_imp (ante, t)
        | NONE => mk_neg ante
      val dtm = QCONV disjunctify tm
      val dnewtm = SYM (QCONV disjunctify newtm)
      val eq3 = AC_CONV (DISJ_ASSOC, DISJ_COMM)
                   (mk_eq (rhs (concl dtm), lhs (concl dnewtm)))
      val eq4 = TRANS dtm (TRANS (EQT_ELIM eq3) dnewtm)
    in
      if is_neg newtm
        then TRANS eq4 (SPEC (dest_neg newtm) NOT_IMP_THM)
        else eq4
    end
  | _ => failwith "IMP_TO_FRONT_CONV"

(*-------------------------------------------------------------------
 * ENSURE_CONJ_CONV
 *   Prove a term is equal to a term which is a conjunct
 * by introduing T if necessary, as in
 *     P = P /\ T
 *------------------------------------------------------------------------*)

val TRUTH_CONJ_INTRO_THM =
 let val P = Term.mk_var("P", bool)
 in GEN P (SYM (el 2 (CONJUNCTS (SPEC P AND_CLAUSES))))
 end;

fun ENSURE_CONJ_CONV tm =
   if (is_conj tm) then REFL tm else SPEC tm TRUTH_CONJ_INTRO_THM;

(*-------------------------------------------------------------------
 * ENSURE_VAR_EQ_CONV
 *   Make a term into an equality with a particular
 * variable on the left in the case it is
 * of the form P (where P is not an equality) or ~P, otherwise
 * leave it alone.
 *    <P>  P -> P = T
 *    <P>  ~P -> P = F
 *    <P>  P = Q -> P = Q
 *    <P>  Q = P -> P = Q
 * ENSURE_EQ_CONV (--`P:bool`--) (--`P:bool`--);
 * ENSURE_EQ_CONV (--`P:bool`--) (--`~P:bool`--);
 * ENSURE_EQ_CONV (--`P:bool`--) (--`P = (Q:bool)`--);
 * ENSURE_EQ_CONV (--`P:bool`--) (--`Q = (P:bool)`--);
 *------------------------------------------------------------------------*)

(*---------------------------------------------------------------------------
     !P. ~P = (P = F)
     !P. P = (P = T)
 ---------------------------------------------------------------------------*)

val EQF_INTRO_THM =
let val P = Term.mk_var("P", bool)
 in GEN P (SYM (el 4 (CONJUNCTS (SPEC P EQ_CLAUSES))))
 end;

val EQT_INTRO_THM =
let val P = Term.mk_var("P", bool)
 in GEN P (SYM (el 2 (CONJUNCTS (SPEC P EQ_CLAUSES))))
 end;

fun ENSURE_EQ_CONV var tm =
   if is_eq tm then
     if aconv (lhs tm) var then REFL tm else SYM_CONV tm
   else if is_neg tm then
     SPEC (dest_neg tm) EQF_INTRO_THM
   else SPEC tm EQT_INTRO_THM;

(*-------------------------------------------------------------------
 * ELIM_EXISTS_CONV :
 *    Eliminate an existential witnessed by an equality somewhere
 * in the conjunct nesting immediately below the existential.
 *
 * EXAMPLES
 *
 * val inp = --`inp:bool`--;
 * - profile (ELIM_EXISTS_CONV (inp,inp)) (--`?inp. inp /\ P inp`--);
 * - profile (ELIM_EXISTS_CONV (inp, --`inp:bool = y`--))
 *           (--`?inp. Q inp /\ (inp:bool = y)  /\ P inp`--);
 * - ELIM_EXISTS_CONV (inp,--`~inp`--) (--`?inp. Q inp /\ ~inp /\ P inp`--);
 *
 * IMPLEMENTATION:
 *    1. Convert the body by:
 *         a. Moving the appropriate conjunct to the front of the conjunct
 *            nesting.
 *         b. Abstract the other conjuncts by the
 *            appropriate variable.
 *         c. Ensure the conjunct is an equality (P --> (P = T) etc.) with
 *            the variable to eliminate on the left.
 *    2. Now apply ELIM_EXISTS_THM
 *------------------------------------------------------------------------*)

fun ELIM_EXISTS_CONV (var,conj) =
  RAND_CONV (ABS_CONV
         (CONJ_TO_FRONT_CONV conj THENC ENSURE_CONJ_CONV THENC
          LAND_CONV (ENSURE_EQ_CONV var)))
  THENC HO_REWR_CONV UNWIND_THM2;

(*-------------------------------------------------------------------
 * ELIM_FORALL_CONV :
 *    Eliminate an universal witnessed by an equality somewhere
 * in the antecedant nesting immediately below the quantification.
 *
 *
 * EXAMPLES
 *
 * val inp = --`inp:bool`--;
 * - profile (ELIM_FORALL_CONV (inp,inp)) (--`!inp. inp ==> Q inp ==> P inp`--) handle e => Raise e;
 * - profile (ELIM_FORALL_CONV (inp, --`inp:bool = y`--)) (--`!inp. Q inp ==> (inp:bool = y)  ==> P inp`--);
 * - profile (ELIM_FORALL_CONV (inp,--`~inp`--)) (--`!inp. Q inp /\ R inp ==> ~inp ==> P inp`--);
 *
 * IMPLEMENTATION:
 *    1. Convert the body by:
 *         a. Moving the appropriate antecedent to the front of the
 *           antecedent nesting.
 *         b. Abstract the other antecedents and conclusion by the
 *            appropriate variable.
 *         c. Ensure the antecedent is an equality (P --> (P = T) etc.) with
 *            the variable to eliminate on the left.
 *    2. Now apply ELIM_FORALL_THM
 *------------------------------------------------------------------------*)

fun ELIM_FORALL_CONV (var,conj) =
  RAND_CONV (ABS_CONV
         (IMP_TO_FRONT_CONV conj THENC LAND_CONV (ENSURE_EQ_CONV var)))
  THENC HO_REWR_CONV UNWIND_FORALL_THM2;


(*-------------------------------------------------------------------
 * UNWIND_EXISTS_CONV
 *
 * Like ELIM_EXISTS_CONV but does variable reordering as well to
 * work on the top quantifier in a sequence of existenial quantifications.
 *------------------------------------------------------------------------*)

fun UNWIND_EXISTS_CONV tm =
  let val (vars, body) = strip_exists tm
  in if null vars then failwith "UNWIND_EXISTS_CONV: not applicable" else
  let val conj =
        case find_conj (restricts (hd vars)) body of
            SOME c => c
          | NONE => failwith "UNWIND_EXISTS_CONV: can't eliminate"
  in (MOVE_EXISTS_RIGHT_CONV (vars, body)
      THENC LAST_EXISTS_CONV (ELIM_EXISTS_CONV (hd vars,conj))) tm
  end
  end;

(*------------------------------------------------------------------------
 * UNWIND_EXISTS_TAC
 * UNWIND_EXISTS_RULE
 *
 *------------------------------------------------------------------------*)

val UNWIND_EXISTS_TAC = CONV_TAC (TOP_DEPTH_CONV UNWIND_EXISTS_CONV)
val UNWIND_EXISTS_RULE = CONV_RULE UNWIND_EXISTS_CONV

(*-------------------------------------------------------------------
 * UNWIND_FORALL_CONV
 *
 * Like ELIM_FORALL_CONV but does variable reordering as well to
 * work on any existential in a grouping of existentials.
 *
 *------------------------------------------------------------------------*)

fun UNWIND_FORALL_CONV tm =
  let val (vars, body) = strip_forall tm
  in if null vars then failwith "UNWIND_FORALL_CONV: not applicable" else
  let val ant =
        case find_univ (restricts (hd vars)) body of
            SOME a => a
          | NONE => failwith "UNWIND_FORALL_CONV: no value to eliminate"
  in (MOVE_FORALL_RIGHT_CONV
      THENC LAST_FORALL_CONV (ELIM_FORALL_CONV (hd vars,ant))) tm
  end
  end;

(*------------------------------------------------------------------------
 * UNWIND_FORALL_TAC
 * UNWIND_FORALL_RULE
 *
 *------------------------------------------------------------------------*)

val UNWIND_FORALL_TAC = CONV_TAC (TOP_DEPTH_CONV UNWIND_FORALL_CONV)
val UNWIND_FORALL_RULE = CONV_RULE UNWIND_FORALL_CONV

end (* struct *)
