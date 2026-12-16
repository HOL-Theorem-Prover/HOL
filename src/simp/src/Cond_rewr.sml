structure Cond_rewr :> Cond_rewr =
struct

open Abbrev

local
open Feedback Lib Type Term Thm boolTheory boolSyntax Drule
     Conv Rewrite BoundedRewrites liteLib Trace
in

type controlled_thm = BoundedRewrites.controlled_thm

fun WRAP_ERR x = STRUCT_WRAP "Cond_rewr" x;
fun ERR x      = STRUCT_ERR "Cond_rewr" x;

val stack_limit = ref 4;

(* Which rewrites fired, for a human watching a simplification.  This is
   an interactive convenience, so it is exposed as one bracketing
   function that hands back the list with the result rather than as a
   flag to set and a list to read afterwards.

   The accumulator is per-thread and doubles as the switch: an untouched
   thread, or NONE, means nobody is watching and nothing is recorded.
   Nothing outside `with_tracking` can see it, so there is no flag for a
   caller to leave set and no shared list for a second proof to append
   to.  Nested tracking reports only the inner extent. *)
local
  val slot : thm list option ThreadLocal.t = ThreadLocal.new ()
  fun peek () = case ThreadLocal.get slot of SOME s => s | NONE => NONE
in
  fun note_rewrite th =
      case peek () of
          NONE => ()
        | SOME l => ThreadLocal.set (slot, SOME (th :: l))
  fun with_tracking f x =
      let
        val saved = peek ()
        val () = ThreadLocal.set (slot, SOME [])
        fun stop () =
            let val got = peek ()
            in
              ThreadLocal.set (slot, saved);
              case got of NONE => [] | SOME l => List.rev l
            end
        val res = f x handle e => (ignore (stop ()); raise e)
      in
        (res, stop ())
      end
end

(* -----------------------------------------------------------------------*
 * A total ordering on terms.  The behaviour of the simplifier depends    *
 * on this, so don't change it without thinking.                          *
 *                                                                        *
 * Based on some code in Isabelle.                                        *
 *                                                                        *
 * A strict (not reflexive) linear well-founded AC-compatible ordering    *
 * for terms.                                                             *
 *                                                                        *
 * Modified by DRS to have certain AC properties.  Vars are always        *
 * bigger than constants (hence move to the right).  They are             *
 * also bigger than unary comb functions.  They can't be bigger than      *
 * 2 or more argument functions as AC rewriting then loops (you           *
 * need var < f(var2,var3))                                               *
 * -----------------------------------------------------------------------*)

(* Count an abstraction's body without opening its binder. *)
val size_under_binders =
    Term.raw_fold {atom = fn _ => fn _ => 1,
                   bv = fn _ => fn _ => 1,
                   comb = fn _ => fn f => fn x => f + x,
                   abs = fn _ => fn _ => fn b => 1 + b} 0

fun size_of_term tm =
  if is_comb tm then
    let val (f,x) = dest_comb tm
    in size_of_term f + size_of_term x end
  else if is_abs tm then size_under_binders tm
  else 1

val op lex_cmp = pair_compare
infix lex_cmp

fun dest_hd env t =
    case dest_term t of
      VAR (s, ty) => let
      in
        case Termtab.lookup env t of
          NONE => (((s, ""), 0), ty)
        | SOME n => ((("", ""), ~n), Type.alpha)
      end
    | CONST {Name, Thy, Ty} => (((Name, Thy), 1), Ty)
    | LAMB (bv, body) => ((("", ""), 2), type_of bv)
    | COMB _ => ((("", ""), 3), Type.alpha) (* should never happen *)

fun hd_compare (env1, env2) (t1, t2) =
    (String.compare lex_cmp String.compare lex_cmp Int.compare
     lex_cmp Type.compare)
    (dest_hd env1 t1, dest_hd env2 t2)

fun ac_term_ord0 n e (pair as (tm1, tm2)) =
  (* Under binders, a shared term can have different environments. *)
  if n = 0 andalso fast_term_eq tm1 tm2 then EQUAL
  else
    case Int.compare (size_of_term tm1, size_of_term tm2) of
      EQUAL => ac_term_ord_equal_size n e pair
    | ord => ord
and ac_term_ord_equal_size n (e as (env1, env2)) (tm1, tm2) =
  if is_abs tm1 then
    if is_abs tm2 then
      let
        val (bv1, bdy1) = dest_abs tm1
        val (bv2, bdy2) = dest_abs tm2
      in
        case Type.compare (type_of bv1, type_of bv2) of
          EQUAL =>
            ac_term_ord_equal_size (n + 1)
              (Termtab.update (bv1, n) env1, Termtab.update (bv2, n) env2)
              (bdy1, bdy2)
        | ord => ord
      end
    else GREATER
  else if is_abs tm2 then LESS
  else
    let
      val (f, xs) = strip_comb tm1
      val (g, ys) = strip_comb tm2
    in
      case hd_compare e (f, g) of
        EQUAL =>
          let
            fun args ([], []) = EQUAL
              | args ([x], [y]) =
                  (* The heads and preceding arguments have equal weights. *)
                  if n = 0 andalso fast_term_eq x y then EQUAL
                  else ac_term_ord_equal_size n e (x, y)
              | args (x::xs, y::ys) =
                  (case ac_term_ord0 n e (x, y) of
                     EQUAL => args (xs, ys)
                   | ord => ord)
              | args _ = raise Fail "ac_term_ord: unequal arity"
          in
            case Int.compare (length xs, length ys) of
              EQUAL =>
                if is_abs f orelse is_abs g then
                  list_compare (ac_term_ord0 n e) (xs, ys)
                else args (xs, ys)
            | ord => ord
          end
      | ord => ord
    end
val empty_dict = Termtab.empty
val ac_term_ord = ac_term_ord0 0 (empty_dict, empty_dict)

(* bad old implementation, has a loop between

  (x + y) + 1  >  x + (y + 1)  >  x + (1 + y)  >  1 + (x + y)  >  (x + y) + 1

 remembering that 1 is really NUMERAL (NUMERAL_BIT1 ALT_ZERO)

fun ac_term_ord(tm1,tm2) =
   case (dest_term tm1, dest_term tm2) of
      (VAR _,CONST _) => GREATER
    | (VAR _, COMB (Rator,Rand)) => if is_comb Rator then LESS else GREATER
    | (CONST _, VAR _) => LESS
    | (COMB (Rator,Rand), VAR _) => if is_comb Rator then GREATER else LESS
    | (VAR v1, VAR v2) => String.compare(fst v1, fst v2)
    | (CONST c1, CONST c2) =>
        (case String.compare(#Name c1,#Name c2)
          of EQUAL => String.compare(#Thy c1,#Thy c2)
           | other => other)
    | (dt1,dt2) =>
      (case Int.compare (size_of_term tm1,size_of_term tm2) of
       EQUAL =>
         (case (dt1,dt2) of
            (LAMB l1,LAMB l2) => ac_term_ord(snd l1, snd l2)
          | _ => let val (con,args) = strip_comb tm1
                     val (con2,args2) = strip_comb tm2
                 in case ac_term_ord (con,con2) of
                    EQUAL => list_ord ac_term_ord (args,args2)
                  | ord => ord
                 end)
       | ord => ord)

*)

   (* ---------------------------------------------------------------------
    * COND_REWR_CONV
    * ---------------------------------------------------------------------*)

   fun vperm(tm1,tm2) =
    case (dest_term tm1, dest_term tm2)
     of (VAR v1,VAR v2)   => (snd v1 = snd v2)
      | (LAMB t1,LAMB t2) => vperm(snd t1, snd t2)
      | (COMB t1,COMB t2) => vperm(fst t1,fst t2) andalso vperm(snd t1,snd t2)
      | (x,y) => aconv tm1 tm2

   fun is_var_perm(tm1,tm2) =
       vperm(tm1,tm2) andalso
       HOLset.equal(FVL [tm1] empty_tmset, FVL [tm2] empty_tmset)

   type config =
     {solver : term list -> term -> thm, stack : term list,
      cond_depth : int option, term_ord : term * term -> order}
   type runners =
     {legacy : (term list -> term -> thm) -> term list -> conv,
      configured : config -> conv}

   (* Construction validates a chain of implications ending in an
      equality. Instantiation preserves the operators on that chain. *)
   fun rewrite_lhs 0 tm = rand (rator tm)
     | rewrite_lhs n tm = rewrite_lhs (n - 1) (rand tm)

   fun rewrite_parts n tm =
     let
       val (f,r) = dest_comb tm
       val l = rand f
     in
       if n = 0 then ([],(l,r))
       else let val (conditions,eqn) = rewrite_parts (n - 1) r
            in (l::conditions,eqn) end
     end

   (* The matcher preserves the implication spine. Count its antecedents
      here, and keep the dest_eq diagnostic for unsupported conclusions. *)
   fun checked_equation n tm =
     if is_comb tm then
       let val (f,r) = dest_comb tm in
         if is_comb f then
           let val (c,l) = dest_comb f in
             if same_const c boolSyntax.equality then (n,(l,r))
             else if same_const c boolSyntax.implication then
               checked_equation (n + 1) r
             else (n,dest_eq tm)
           end
         else (n,dest_eq tm)
       end
     else (n,dest_eq tm)

   fun prepare th =
      let val (nconds,eqn) = checked_equation 0 (concl th)
          val isperm = is_var_perm eqn
          val instth = HO_PART_MATCH (rewrite_lhs nconds) th
                       handle HOL_ERR _ => ERR("COND_REWR_CONV",
                         "bad theorem argument (not a conditional equation)")
      in (nconds,isperm,instth) end

   fun solve_conditions (nm,th,isperm) solver stack tm conditions eqn =
     let
       val _ = trace(if isperm then 2 else 1, REWRITING(nm,tm,th))
       val new_stack = conditions @ stack
       fun solve condition =
         let
           val _ = trace(2,SIDECOND_ATTEMPT condition)
           val res = solver new_stack condition
             handle e as HOL_ERR _ =>
               (trace(1,SIDECOND_NOT_SOLVED condition); raise e)
         in
           trace(2,SIDECOND_SOLVED res);
           res
         end
     in
       (* Run every solver before discharging any antecedent. *)
       rev_itlist (C MP) (map solve conditions) eqn
     end

   fun apply (nm,th,bounded,nconds,isperm,instth)
         depth term_ord solver stack tm =
       (let val conditional_eqn = instth tm
            val (conditions,(l,r)) =
                rewrite_parts nconds (concl conditional_eqn)
            val _ = if not (null stack) andalso
                       exists (C (op_mem aconv) stack) conditions
                        then (trace(1, TEXT "looping - cut");
                              failwith "looping!") else ()
            val _ = if length stack + nconds > depth
                    then (trace(1, TEXT "looping - stack limit reached");
                          failwith "stack limit") else ()
            val _ =
              if Term.aconv l r then
                (trace(4, IGNORE ("Rewrite loops", conditional_eqn));
                 failwith "looping rewrite")
              else ()

            val _ = if isperm andalso not bounded andalso
                       term_ord(l, r) <> GREATER
                    then
                      (trace(4, IGNORE("possibly looping",conditional_eqn));
                       failwith "permutative rewr: not applied")
                    else ()
            val disch_eqn =
                case conditions of
                    [] => conditional_eqn
                  | _ => solve_conditions (nm,th,isperm) solver stack tm
                                          conditions conditional_eqn
            val final_thm = if aconv l tm then disch_eqn
                            else TRANS (ALPHA tm l) disch_eqn
            val _ = if null conditions then
              trace(if isperm then 2 else 1, REWRITING(nm,tm,th))
                    else ()
            (* note_rewrite is a no-op unless someone is tracking *)
            val _ = if null stack then note_rewrite th else ()
        in trace(if isperm then 3 else 2,PRODUCE(tm,nm,final_thm));
            final_thm
        end
        handle e => WRAP_ERR("COND_REWR_CONV (application)",e))

   (* Keep the ordinary runner's depth check and term order inline. *)
   fun COND_REWR_CONV (nm,th) bounded =
      let val (nconds,isperm,instth) = prepare th
      in
      fn solver => fn stack => fn tm =>
       (let val conditional_eqn = instth tm
            val (conditions,(l,r)) =
                rewrite_parts nconds (concl conditional_eqn)
            val _ = if not (null stack) andalso
                       exists (C (op_mem aconv) stack) conditions
                        then (trace(1, TEXT "looping - cut");
                              failwith "looping!") else ()
            val _ = if length stack + nconds > (!stack_limit)
                    then (trace(1, TEXT "looping - stack limit reached");
                          failwith "stack limit") else ()
            val _ =
              if Term.aconv l r then
                (trace(4, IGNORE ("Rewrite loops", conditional_eqn));
                 failwith "looping rewrite")
              else ()

            val _ = if isperm andalso not bounded andalso
                       ac_term_ord(l, r) <> GREATER
                    then
                      (trace(4, IGNORE("possibly looping",conditional_eqn));
                       failwith "permutative rewr: not applied")
                    else ()
            val disch_eqn =
                case conditions of
                    [] => conditional_eqn
                  | _ => solve_conditions (nm,th,isperm) solver stack tm
                                          conditions conditional_eqn
            val final_thm = if aconv l tm then disch_eqn
                            else TRANS (ALPHA tm l) disch_eqn
            val _ = if null conditions then
              trace(if isperm then 2 else 1, REWRITING(nm,tm,th))
                    else ()
            (* note_rewrite is a no-op unless someone is tracking *)
            val _ = if null stack then note_rewrite th else ()
        in trace(if isperm then 3 else 2,PRODUCE(tm,nm,final_thm));
            final_thm
        end
        handle e => WRAP_ERR("COND_REWR_CONV (application)",e))
      end
      handle e  => WRAP_ERR("COND_REWR_CONV (construction) ",e);

   fun COND_REWR_CONVS (nm,th) bounded =
     let val (nconds,isperm,instth) = prepare th
     in
       (* The paired runners sample the default on entry to the conversion.
          The ordinary runner above reads it only at the depth check. *)
       {legacy = fn solver => fn stack => fn tm =>
          apply (nm,th,bounded,nconds,isperm,instth)
            (!stack_limit) ac_term_ord solver stack tm,
        configured = fn {solver,stack,cond_depth,term_ord} => fn tm =>
          let
            val depth = case cond_depth of
                NONE => !stack_limit
              | SOME n => n
          in
            apply (nm,th,bounded,nconds,isperm,instth)
              depth term_ord solver stack tm
          end}
     end
     handle e => WRAP_ERR("COND_REWR_CONV (construction) ",e)


val BOUNDED_t = mk_thy_const {Thy = "bool", Name = "BOUNDED",
                              Ty = bool --> bool}
fun loops (l,r) = let
  (* Follow find_term's traversal, opening binders with body. *)
  fun contains t =
    aconv l t orelse
    (if is_abs t then contains (body t)
     else if is_comb t then
       let val (f,x) = dest_comb t
       in (contains f handle HOL_ERR _ => false) orelse contains x end
     else false)
in
  if is_var l then free_in l r
  else (contains r handle Interrupt => raise Interrupt | _ => false)
end handle HOL_ERR _ => failwith "loops"


(*-------------------------------------------------------------------------
 * IMP_CONJ_THM
 * IMP_CONJ_RULE
 * CONJ_DISCH
 *
 * CONJ_DISCH discharges a list of assumptions, and conjoins them as
 * a single antecedent.
 *
 * EXAMPLE
 *
 * CONJ_DISCH [`P:bool`,`Q:bool`] (mk_thm([`P:bool`,`Q:bool`,`R:bool`],`T`));
 * val it = [R] |- P /\ Q ==> T : thm
 *------------------------------------------------------------------------*)


val CONJ_DISCH =
  let val IMP_CONJ_RULE =
      let val (t1,t2,t3) = triple_of_list(fst(strip_forall(concl AND_IMP_INTRO)))
          val IMP_CONJ_THM = fst(EQ_IMP_RULE (SPEC_ALL AND_IMP_INTRO))
      in fn th =>
        let val (p,qr) = dest_imp(concl th)
            val (q,r) = dest_imp qr
        in MP (INST [t1 |-> p, t2 |-> q, t3 |-> r] IMP_CONJ_THM) th
        end
      end;
  in fn asms => fn th =>
    itlist (fn tm => (fn th => IMP_CONJ_RULE th
                      handle HOL_ERR _ => th) o DISCH tm)
    asms th
  end;



  (* ----------------------------------------------------------------------
   * IMP_EQ_CANON
   *
   * Put a theorem into canonical form as a conditional equality.
   *
   * Makes the set of rewrites from a given theorem.
   * Split a theorem into a list of theorems suitable for rewriting:
   *   1. Specialize all variables (SPEC_ALL).
   *   2. Move all conditions into assumptions
   *   3. Then do the following:
   *     A |- t1 /\ t2     -->    [A |- t1 ; A |- t2]
   *   4. Then A |- t --> [A |- t = T]
   *           A |- ~(t1 = t2) -> [A |- (t1 = t2) = F; A |- (t2 = t1) = F]
   *           A |- ~t --> A |- [t = F]
   *           A |- F --> thrown away  (hmmm... a bit suss)
   *           A |- T --> thrown away
   *   5. Discharge all conditions as one single conjoined condition.
   *   6. Existentially quantify variables free in the conditions
   *      but not free in the equation.
   *
   * EXAMPLES
   *
   * IMP_EQ_CANON [mk_thm([],`foo (s1,s2) ==> P s2`];
   * IMP_EQ_CANON (mk_thm([],`foo (s1,s2) ==> (v1 = v2)`));
   * ----------------------------------------------------------------------*)
(* Only explicit implications contribute rewrite conditions. *)
fun explicit_imp tm =
  if is_comb tm then
    let val (f,r) = dest_comb tm in
      if is_comb f then
        let val (c,l) = dest_comb f
        in if aconv c boolSyntax.implication then SOME (l,r) else NONE end
      else NONE
    end
  else NONE

fun UNDISCH_ALL th =
  case explicit_imp (concl th) of
    SOME _ => UNDISCH_ALL (UNDISCH th)
  | NONE => th

fun undisch_conditions th conditions =
  case explicit_imp (concl th) of
    SOME (ant,_) => undisch_conditions (UNDISCH th) (ant :: conditions)
  | NONE => (List.rev conditions,th)

val truth_tm = boolSyntax.T
val false_tm = boolSyntax.F
val Abbrev_tm = prim_mk_const {Name = "Abbrev", Thy = "marker"}
val x_eq_false = SPEC (mk_eq(genvar bool, false_tm)) FALSITY
val TF_EQ_F = PROVE_HYP (UNDISCH_ALL (NOT_ELIM (CONJUNCT1 BOOL_EQ_DISTINCT)))
                        (UNDISCH_ALL x_eq_false)
val FT_EQ_F = PROVE_HYP (UNDISCH_ALL (NOT_ELIM (CONJUNCT2 BOOL_EQ_DISTINCT)))
                        (UNDISCH_ALL x_eq_false)

fun in_hypotheses th v =
  isSome (HOLset.find (Term.var_occurs v) (hypset th))

fun in_term_or_hypotheses th tm v =
  Term.var_occurs v tm orelse in_hypotheses th v

fun IMP_EQ_CANON (thm,bnd) = let
  val (conditions, undisch_thm) = undisch_conditions thm []
  val conc = concl undisch_thm
  fun IMP_EQ_CANONb th = IMP_EQ_CANON (th, bnd)
  val undisch_rewrites =
      case total dest_eq conc of
        SOME (l,r) =>
          if bnd = BoundedRewrites.UNBOUNDED andalso loops (l,r) then
            (trace(1,IGNORE("looping rewrite (but adding EQT versions)",thm));
             [(EQT_INTRO undisch_thm, bnd), (EQT_INTRO (SYM undisch_thm), bnd)])
          else if aconv l truth_tm then
            if aconv r false_tm then [(PROVE_HYP undisch_thm TF_EQ_F, bnd)]
            else [(CONV_RULE (REWR_CONV EQ_SYM_EQ) undisch_thm, bnd)]
          else if aconv l false_tm then
            if aconv r truth_tm then [(PROVE_HYP undisch_thm FT_EQ_F,bnd)]
            else [(CONV_RULE (REWR_CONV EQ_SYM_EQ) undisch_thm, bnd)]
          else
            let
              fun safelhs t =
                not (is_var t) orelse type_of t <> bool orelse
                bnd <> BoundedRewrites.UNBOUNDED orelse in_hypotheses thm t
              fun available v = in_term_or_hypotheses thm l v
              val rhs_bound =
                if is_var r then available r
                else
                  let val rhs_fvs = FVL [r] empty_tmset
                  in
                    case HOLset.numItems rhs_fvs of
                        0 => true
                      | 1 => HOLset.foldl (fn (v,_) => available v) true rhs_fvs
                      | _ =>
                          HOLset.isSubset (rhs_fvs, FVL [l] (hyp_frees thm))
                  end
              val base =
                  if rhs_bound andalso safelhs l
                  then undisch_thm
                  else
                    (trace(1,IGNORE("rewrite with existential vars (adding \
                                    \EQT version(s))",thm));
                     EQT_INTRO undisch_thm)
              fun simple_rhs t =
                  (if is_eq t then
                    let
                      val (l,r) = dest_eq t
                    in
                      (is_var l andalso is_const r) orelse (is_const l andalso is_var r)
                    end
                  else true)
              val flip_eqp = let val (l,r) = dest_eq (concl base)
                             in
                               is_eq l andalso (simple_rhs r)
                             end
            in
              if flip_eqp then
                [(base, bnd),
                 (CONV_RULE (LAND_CONV (REWR_CONV EQ_SYM_EQ)) base, bnd)]
              else [(base,bnd)]
            end
      | NONE => if is_neg conc then
        let
          val n = dest_neg conc
        in
          if is_eq n then
            [(EQF_INTRO undisch_thm, bnd), (EQF_INTRO (GSYM undisch_thm), bnd)]
          else if is_var n andalso not (in_hypotheses thm n) then
            (trace(1, IGNORE ("boolean variable conclusion", thm)); [])
          else
            [(EQF_INTRO undisch_thm, bnd)]
        end
      else if conc ~~ truth_tm then
        (trace(2,IGNORE ("pointless rewrite",thm)); [])
      else if aconv conc false_tm then [(MP x_eq_false undisch_thm, bnd)]
      else if is_comb conc andalso same_const (rator conc) Abbrev_tm then let
          val rnd = rand conc
          fun funeqconv t =
              if is_abs (rhs t) then
                (REWR_CONV FUN_EQ_THM THENC
                 BINDER_CONV (RAND_CONV BETA_CONV THENC funeqconv)) t
              else REWR_CONV EQ_SYM_EQ t
        in
          if is_eq rnd then let
              val bth = undisch_thm
                          |> CONV_RULE (REWR_CONV markerTheory.Abbrev_def)
              val base_eqns = bth |> SYM |> IMP_EQ_CANONb
            in
              if is_abs (rhs rnd) then
                base_eqns @
                (bth |> CONV_RULE funeqconv |> SPEC_ALL |> IMP_EQ_CANONb)
              else
                base_eqns
            end
          else []
        end
      else if is_var conc andalso not (in_hypotheses thm conc) then
        (trace(1, IGNORE ("boolean variable conclusion", thm)); [])
      else
        [(EQT_INTRO undisch_thm, bnd)]
in
  map (fn (th,bnd) => (CONJ_DISCH conditions th, bnd)) undisch_rewrites
end handle e => WRAP_ERR("IMP_EQ_CANON",e);


fun QUANTIFY_CONDITIONS (thm, bnd) =
    (case explicit_imp (concl thm) of
      SOME (condition, consequent) =>
      let
        val condition_fvs = FVL [condition] empty_tmset
        val free_in_conditions =
            case HOLset.numItems condition_fvs of
                0 => []
              | 1 =>
                  (* A single occurrence test can stop at the first hit. *)
                  HOLset.foldl
                    (fn (v,_) =>
                       if in_term_or_hypotheses thm consequent v
                       then [] else [v])
                    [] condition_fvs
              | _ =>
                  let
                    val candidates = HOLset.difference
                          (condition_fvs, FVL [consequent] empty_tmset)
                  in
                    if HOLset.isEmpty candidates then []
                    else HOLset.listItems
                           (HOLset.difference (candidates, hyp_frees thm))
                  end
        fun quantify fv = CONV_RULE (HO_REWR_CONV LEFT_FORALL_IMP_THM) o GEN fv
        val quan_thm = itlist quantify free_in_conditions thm
      in
        [(quan_thm, bnd)]
      end
    | NONE => [(thm, bnd)])
 handle e => WRAP_ERR("QUANTIFY_CONDITIONS",e)

fun imp_canon_munge acc antthlist =
    case antthlist of
      [] => acc
    | ((ants, th, bnd) :: rest) =>
      imp_canon_munge ((List.foldl (uncurry DISCH) th ants, bnd) :: acc) rest

fun IMP_CANON acc thl =
    case thl of
      [] => imp_canon_munge [] acc
    | (ants, th, bnd)::ths => let
        val w = concl th
      in
        if is_conj w then let
            val (th1, th2) = CONJ_PAIR th
          in
            IMP_CANON acc ((ants, th1, bnd) :: (ants, th2, bnd) :: ths)
          end
        else
          case explicit_imp w of
            SOME (ant,c) =>
            if is_conj ant then let
                val (conj1,conj2) = dest_conj ant
                val newth =
                    DISCH conj1 (DISCH conj2 (MP th (CONJ (ASSUME conj1)
                                                          (ASSUME conj2))))
              in
                IMP_CANON acc ((ants, newth, bnd) :: ths)
              end
            else if is_disj ant then let
                val (disj1,disj2) = dest_disj ant
                val newth1 = DISCH disj1 (MP th (DISJ1 (ASSUME disj1) disj2))
                val newth2 = DISCH disj2 (MP th (DISJ2 disj1 (ASSUME disj2)))
              in
                IMP_CANON acc
                          ((ants, newth1, bnd) :: (ants, newth2, bnd) :: ths)
              end
            else if is_exists ant then let
                val (Bvar,Body) = dest_exists ant
                val bv' = variant (thm_frees th) Bvar
                val body' = subst [Bvar |-> bv'] Body
                val newth =
                    DISCH body' (MP th (EXISTS(ant, bv') (ASSUME body')))
              in
                IMP_CANON acc ((ants, newth, bnd) :: ths)
              end
            else if aconv c boolSyntax.F then
              IMP_CANON ((ants, NOT_INTRO th, bnd) :: acc) ths
              (* we want [.] |- F theorems to rewrite to [.] |- x = F,
                 done above in IMP_EQ_CANON, but we don't want this to
                 be done for |- P ==> F, which would set up a rewrite
                 of the form |- P ==> (x = F), which would match any
                 boolean term and force endless attempts to prove P.
                 Instead, convert to |- ~P *)
            else
              IMP_CANON acc ((ant::ants, UNDISCH th, bnd)::ths)
          | NONE =>
              if is_forall w then
                IMP_CANON acc ((ants, SPEC_ALL th, bnd) :: ths)
              else if is_res_forall w then let
                  val newth = CONV_RULE (REWR_CONV RES_FORALL_THM THENC
                                         QUANT_CONV (RAND_CONV BETA_CONV)) th
                in
                  IMP_CANON acc ((ants, newth, bnd) :: ths)
                end
              else IMP_CANON ((ants, th, bnd)::acc) ths
      end

val IMP_CANON = (fn (th,bnd) => IMP_CANON [] [([], th, bnd)])

infix oo;
fun f oo g = fn x =>
    case g x of
        [y] => f y
      | ys => flatten (map f ys);

fun mk_cond_rewrs l =
    (QUANTIFY_CONDITIONS oo IMP_EQ_CANON oo IMP_CANON) l
    handle e as HOL_ERR _ => WRAP_ERR("mk_cond_rewrs",e);

(* Binding happens at tracked construction, not at projection. No shadow
   allowance: aliases/conjuncts may deliberately supply the same reference.
   Only a successful application spends an allowance. *)
datatype prepared = Prepared of
  {shape : runners, bounded : bool, bound : runners}
fun is_bounded BoundedRewrites.UNBOUNDED = false
  | is_bounded (BoundedRewrites.BOUNDED _) = true
fun bind (shape : runners) control =
  case control of
      BoundedRewrites.UNBOUNDED => shape
    | BoundedRewrites.BOUNDED r =>
        {legacy = fn solver => fn stack => fn tm =>
           if !r = 0 then failwith "exceeded rewrite bound"
           else #legacy shape solver stack tm before Portable.dec r,
         configured = fn ctxt => fn tm =>
           if !r = 0 then failwith "exceeded rewrite bound"
           else #configured shape ctxt tm before Portable.dec r}
fun prepare nmth control =
  let
    val bounded = is_bounded control
    val shape = COND_REWR_CONVS nmth bounded
  in Prepared {shape=shape,bounded=bounded,bound=bind shape control} end

(* Replay can bind a new actual control to an already prepared matcher.
   Bounded status affects permutation checking inside that matcher, so it
   cannot be changed by rebinding. No preparation or tracing happens here. *)
fun rebind (Prepared {shape,bounded,...}) control =
  if bounded = is_bounded control then
    Prepared {shape=shape,bounded=bounded,bound=bind shape control}
  else raise ERR ("rebind","cannot change prepared bounded status")
fun runners (Prepared {bound,...}) = bound

end

end;


(* TESTS:
 SIMP_CONV sum_ss [] (--`ISL y ==> (y = INL (OUTL y))`--);


val th1 = ASSUME (--`!(x:num) (y:num). Q x y ==> R x`--);

    SIMP_CONV (merge_ss [bool_ss,SATISFY_ss]) [th1] (--`Q 1 3 ==> R 1`--);



*)
