structure Opening :>  Opening =
struct

open Abbrev

local
open Feedback Lib Type Term Thm boolSyntax Drule Conv Trace
in

val dest_imp = liteLib.dest_imp


fun samerel t1 t2 =
    Portable.pointer_eq (t1, t2) orelse can (match_term t1) t2

type congproc  = term -> (* relation *)
                 {solver : term -> thm,
                  freevars: term list,
                  depther : thm list * term -> conv} -> conv


fun WRAP_ERR x = liteLib.STRUCT_WRAP "Opening" x;
fun ERR x = liteLib.STRUCT_ERR "Opening" x;

(* ---------------------------------------------------------------------
 * is_congruence
 *    Test if a term is a valid conclusion of a congruence rule,
 *
 * EXAMPLES
 *   is_congruence (--`(A ==> B) = (A' ==> B')`--);
 *   is_congruence (--`(A ==> B) ==> (A' ==> B')`--);
 *   is_congruence (--`(A ==> B) <== (A' ==> B')`--);
 *   is_congruence (--`(!x:'a. P x) <== (!x:'a. P' x)`--);
 *   is_congruence (--`(A <== A') ==> (A ==> B) ==> (A' ==> B')`--); (*false*)
 *
 * rel_of_congruence
 *   Discover the relation a congruence is expressed over.
 *
 * EXAMPLES
 *   rel_of_congrule imp_imp_rule;
 *   rel_of_congrule imp_pmi_rule;
 *   rel_of_congrule pmi_imp_rule;
 *   rel_of_congrule pmi_neg_rule;
 *   rel_of_congrule imp_forall_rule;
 *
 * nconds_of_congrule
 *   Discover how many side conditions a congruence rule has.  Nb. Can't
 * just call strip_imp as the congruence may be expressed over (--`$==>`--)
 *
 *   nconds_of_congrule imp_imp_rule;  (* 2 *)
 *   nconds_of_congrule imp_pmi_rule;  (* 2 *)
 *   nconds_of_congrule pmi_imp_rule;  (* 2 *)
 *   nconds_of_congrule pmi_neg_rule;  (* 1 *)
 *   nconds_of_congrule pmi_forall_rule;  (* 1 *)
 *   nconds_of_congrule imp_forall_rule;  (* 1 *)
 * ---------------------------------------------------------------------*)

fun dest_binop t = let
  val (fx,y) = dest_comb t
  val (f,x) = dest_comb fx
in
  (f,x,y)
end

fun head_of t = if is_comb t then head_of (rator t) else t

fun is_congruence tm =
    is_eq tm orelse let
      val (rel,left,right) = dest_binop tm
    in
      (can (HolKernel.ho_match_term [] empty_tmset left) right) andalso
      (can (HolKernel.ho_match_term [] empty_tmset right) left)
    end
   handle HOL_ERR _ => false

fun congrule_body th =
  let val tm = concl th
  in if is_forall tm then #2 (strip_forall tm) else tm end

fun rel_of_congrule thm = let
  fun aux tm = if is_congruence tm then #1 (dest_binop tm)
               else aux (snd (dest_imp tm))
in
  aux (congrule_body thm)
end handle e => WRAP_ERR("rel_of_congrule",e)

fun nconds_of_congrule thm = let
  fun aux tm = if is_congruence tm then 0 else aux (snd(dest_imp tm)) + 1
in
  aux (congrule_body thm)
end handle e => WRAP_ERR("nconds_of_congrule",e)

(* ---------------------------------------------------------------------
 * CONGPROC : REFL -> congrule -> congproc
 *
 * ---------------------------------------------------------------------*)

fun congrule_conditions th =
  let
    fun collect n reversed tm =
      if is_congruence tm then (n,List.rev reversed,tm)
      else
        let val (ant, consequent) = dest_imp tm
        in collect (n+1) (ant::reversed) consequent end
  in
    (* GSPEC has stripped the leading quantifiers. *)
    collect 0 [] (concl th)
  end handle e => WRAP_ERR("congrule_conditions",e)

fun skip_n_imp 0 tm = tm
  | skip_n_imp n tm = skip_n_imp (n - 1) (#2 (dest_imp tm))

fun strip_ncomb 0 A tm = SOME (tm, A)
  | strip_ncomb n A tm =
    case Lib.total dest_comb tm of
        NONE => NONE
      | SOME (fxs,x) => strip_ncomb (n - 1) (x::A) fxs

(* ---------------------------------------------------------------------
 * strip_imp_until_rel
 *
 * this function strips implications off a sub-congruence until
 * it is a relation (i.e. the rhs is a variable [is_result] accepts)
 * or it is no longer an implication (in which case the sub-congruence
 * may be a side condition). The flag records an accepted bare result
 * so the caller can avoid checking it again.
 *
 * ---------------------------------------------------------------------*)


fun strip_imp_until_rel is_result tm =
  let val right = rand tm
  in
    if is_var right andalso is_result right then ([],tm,true)
    else
      let
        val (x,y) = dest_imp tm
        val (z,w,result) = strip_imp_until_rel is_result y
      in (x::z,w,result) end handle HOL_ERR _ => ([],tm,false)
  end;

(* ---------------------------------------------------------------------
 * beta_reduce_rebuilt
 *
 * A congruence rule whose conclusion applies a higher-order variable to
 * the bound variables of the subterm that variable stands for -- as
 * (?x. P x /\ f x) = (?x. Q x /\ g x) applies Q and g -- has that
 * variable instantiated below with the abstraction the sub-rewrite was
 * generalised into, which leaves every such application a beta redex.
 * A rebuilt term is not traversed again, so the redex would survive into
 * the result and no rule stated in the source spelling could read it.
 * Rules that mention the variable unapplied -- MAP_CONG's MAP f' l2 --
 * instantiate to no redex and are left alone.
 *
 * Only the rebuilt term is reduced.  The conclusion's left-hand side is
 * the term the traversal asked about; it can hold redexes of its own,
 * and an equation about a reduced form of it answers a question nobody
 * asked -- the caller that composes the result rejects it.  The integer
 * is the number of antecedents still to be discharged, which is how deep
 * the rebuilt term sits under the conclusion's implications.
 * ---------------------------------------------------------------------*)

fun beta_reduce_rebuilt nconds abstraction thm =
  let
    fun reduce term =
      if aconv (rator term) abstraction then BETA_CONV term
      else liteLib.failwith "beta_reduce_rebuilt"
    fun rebuilt 0 = RAND_CONV (liteLib.DEPTH_CONV reduce)
      | rebuilt n = RAND_CONV (rebuilt (n - 1))
  in
    CONV_RULE (rebuilt nconds) thm
    handle HOL_ERR _ => thm | UNCHANGED => thm
  end

(* ---------------------------------------------------------------------
 * CONGPROC : REFL -> congrule -> congproc
 * THREADED_CONGPROC : REFL -> congrule -> congproc
 *
 * The threaded variant also lets an antecedent state an intermediate
 * result that a later antecedent consumes, and beta-reduces the rebuilt
 * term (see beta_reduce_rebuilt).
 * ---------------------------------------------------------------------*)

val equality = boolSyntax.equality

fun GEN_CONGPROC threaded refl congrule =
let

   (* this discharges each antecedent of the congruence rule.  Each
      antecedent is either a side condition or a sub-congruence.
      Side conditions must be passed to the solver, sub-congruences
      must be passed to the depther. *)

   val congrule' = GSPEC (GEN_ALL congrule)
   val (nconds,conditions,conc) = congrule_conditions congrule'
   val (rel_head,left,right) = dest_binop conc
   (* Outside unconditional equalities, relation discovery can run
      higher-order matching with warnings and fresh variables. *)
   val rel =
       if nconds = 0 andalso is_eq conc then rel_head
       else rel_of_congrule congrule'
   val normal =
       can (match_term left) right andalso can (match_term right) left
   val matcher =
      HO_PART_MATCH (rator o skip_n_imp nconds) congrule'
   (* A left-hand side applying a constant to n arguments matches only
      an application of that constant to n arguments *)
   val (left_head,left_args) = strip_comb left
   fun applies n t =
       if n = 0 then same_const left_head t
       else is_comb t andalso applies (n - 1) (rator t)
   val may_match =
       if is_const left_head then applies (length left_args) else K true

 (* work out whether context assumptions need to be reprocessed *)
 (* e.g "~g" in the "else" branch of COND_CONG needs to be.     *)

   val vars = if nconds = 0 then [] else free_vars (concl congrule')
   fun reprocess_flag assum = if is_var assum then false else true;
   val reprocess_flags =
       map (map reprocess_flag o #1 o
            strip_imp_until_rel (fn v => op_mem aconv v vars) o
            #2 o strip_forall)
           conditions

   (* Instantiating a rule variable can leave a beta redex in the rebuilt
      term only where it is an operator or sits inside the arguments of a
      non-constant operator (a matched variable may become an abstraction
      that applies it); a variable renamed by the matcher is not a rule
      variable and is always reduced.  Only threaded construction
      reduces. *)
   val may_leave_redex =
       if not threaded orelse nconds = 0 then K false
       else
       let
           fun applicable tm acc =
               case dest_term tm of
                   COMB _ =>
                     let val (f,args) = strip_comb tm
                     in
                       if is_const f then itlist applicable args acc
                       else map (#1 o dest_var) (free_vars tm) @ acc
                     end
                 | LAMB (_,b) => applicable b acc
                 | _ => acc
           val applied_names = applicable right []
           val var_names = map (#1 o dest_var) vars
         in
           fn (genv,res) =>
             is_abs res andalso
             let val name = #1 (dest_var genv)
             in not (mem name var_names) orelse mem name applied_names end
       end

   fun discharge_conditions solver depther match_thm = let
    val conc = skip_n_imp nconds (concl match_thm)
    (* The results the traversal has to supply.  Ordinarily these are the
       genvars of the right-hand side.  Threaded: every rule variable the
       match did not determine is a result, whether the conclusion names
       it or a later antecedent does.  Reading them off the conclusion
       alone would call an antecedent that states an intermediate result
       -- the rebuilt form a further antecedent consumes -- a side
       condition, and hand a term with an unknown in it to the solver.
       Look up results on demand. A short rule can search for the few
       variables it needs; rules with more premises use a shared set. *)
    fun result_in tm =
        if nconds <= 2 then fn v => var_occurs v tm
        else
          let val fvs = Susp.delay (fn () => FVL [tm] empty_tmset)
          in fn v => HOLset.member (Susp.force fvs, v) end
    val in_rhs = result_in (rand conc)
    val in_conclusion = if threaded then result_in (concl match_thm)
                        else K false
    fun is_result v = is_genvar v andalso (in_rhs v orelse in_conclusion v)

    (* this function does all the work of solving the side conditions
       one by one.  The integer is the number of side conditions
       remaining to be discharged.  Most of the side conditions
       will be sub-congruences of the form (--`A = ?A`--)  *)

    fun process_subgoals (0,match_thm,_,allunch) = (match_thm, allunch)
      | process_subgoals (_,_,[],_) = raise Fail "process_subgoals BIND"
      | process_subgoals (n,match_thm,flags::more_flags,allunch) =
        let val condition = #1 (dest_imp (concl match_thm))

           (* work out whether the condition is a congruence condition
              or a side condition.  If it is two place and the
              head combinator of the rhs is one of the subterms
              in the congruence (see subterms above) then it
              is a congruence condition *)
            val (ho_vars,bdy1) = strip_forall condition
            val (assums,bdy2,bare_result) = strip_imp_until_rel is_result bdy1
            fun discharge oper orig genv =
              let
                val assum_thms = map ASSUME assums
                fun reprocess thm flag =
                  if flag then CONV_RULE (depther ([],equality)) thm
                    handle HOL_ERR _ =>
                    (trace(5,PRODUCE(concl thm,"UNCHANGED",thm));thm)
                  else thm
                val reprocessed_assum_thms = map2 reprocess assum_thms flags
                val (rewr_thm,changed) =
                  (depther (reprocessed_assum_thms,oper) orig,true)
                  handle HOL_ERR _ =>
                  let val thm = refl {Rinst = oper, arg = orig}
                  in (trace(5,PRODUCE(orig,"UNCHANGED",thm));(thm,false))
                  end
                val arity = length ho_vars
                val abs_rewr_thm =
                    if arity = 0 then rewr_thm
                    else
                      let
                        val r = rand (concl rewr_thm)
                        fun absify () =
                          CONV_RULE (RAND_CONV (liteLib.MK_ABSL_CONV ho_vars))
                                    rewr_thm
                        fun independent f =
                          case ho_vars of
                            [v] => not (var_occurs v f)
                          | _ =>
                              let val fvs = FVL [f] empty_tmset
                              in
                                List.all
                                  (fn v => not (HOLset.member (fvs,v))) ho_vars
                              end
                      in
                        case strip_ncomb arity [] r of
                            NONE => absify ()
                          | SOME (fxs, sfx) =>
                            if list_eq aconv sfx ho_vars andalso independent fxs
                            then rewr_thm
                            else absify ()
                      end
                val disch_abs_rewr_thm = itlist DISCH assums abs_rewr_thm
                val gen_abs_rewr_thm = GENL ho_vars disch_abs_rewr_thm
                val gen_abs_res =
                    funpow arity rator (rand (concl abs_rewr_thm))
                val spec_match_thm = SPEC gen_abs_res (GEN genv match_thm)
                val rebuilt_thm = MP spec_match_thm gen_abs_rewr_thm
                val new_match_thm =
                    if may_leave_redex (genv,gen_abs_res) then
                      beta_reduce_rebuilt (n - 1) gen_abs_res rebuilt_thm
                    else rebuilt_thm
              in
                process_subgoals (n-1,new_match_thm,more_flags,
                                  allunch andalso not changed)
              end
            fun side_condition () = let
              fun output() =
                  "Instantiated congruence condition is a side condition: "^
                  Hol_pp.term_to_string condition
              val _ = trace (6, LZ_TEXT output)
              val side_condition_thm = solver condition
              val new_match_thm = MP match_thm side_condition_thm
            in process_subgoals (n-1,new_match_thm,more_flags,allunch)
            end
        in
          case (SOME (dest_binop bdy2) handle HOL_ERR _ => NONE) of
              SOME (oper,orig,res) =>
                if bare_result then discharge oper orig res
                else if is_comb res then
                  let val genv = head_of res
                  in if is_result genv then discharge oper orig genv
                     else side_condition ()
                  end
                else side_condition ()
            | NONE => side_condition ()
        end

   in
    process_subgoals (nconds,match_thm,reprocess_flags,normal)
   end

in fn relation =>
  if not (same_const rel relation) andalso not (samerel rel relation) then
    liteLib.failwith "not applicable"
  else
    fn {solver,depther,freevars=_} => fn tm =>
      let
        val _ = if may_match tm then () else liteLib.failwith "no match"
        val from_type = #1 (dom_rng (type_of relation))
        val to_type = type_of tm
        val relation' =
            if from_type = to_type then relation
            else Term.inst (match_type from_type to_type) relation
        val match_thm = matcher (mk_comb (relation',tm))
        val _ = trace(3,OPENING(tm,match_thm))
        val (final_thm,allunch) =
            if nconds = 0 then (match_thm,normal)
            else discharge_conditions solver depther match_thm
      in
        if allunch then
          (* Traverse.FIRSTCQC_CONV stops on this exception. *)
          raise UNCHANGED
        else (trace(3,PRODUCE(tm,"congruence rule",final_thm)); final_thm)
      end
end;

val CONGPROC = GEN_CONGPROC false
val THREADED_CONGPROC = GEN_CONGPROC true


(* ---------------------------------------------------------------------
 * EQ_CONGPROC
 *
 *  Opening through HOL terms under HOL equality.
 * ---------------------------------------------------------------------*)

fun EQ_CONGPROC relation =
 if not (same_const relation boolSyntax.equality) then
   liteLib.failwith "not applicable"
 else
 fn {depther,solver,freevars} => fn tm =>
 case dest_term tm
  of COMB(Rator,Rand) =>
      (let val th = depther ([],equality) Rator
      in  MK_COMB (th, depther ([],equality)  Rand)
        handle HOL_ERR _ => AP_THM th Rand
      end
       handle HOL_ERR _ => AP_TERM Rator (depther ([],equality)  Rand))
   | LAMB(Bvar,Body) =>
     if op_mem aconv Bvar freevars then
     let val v = variant (freevars@free_vars Body) Bvar
         val th1 = ALPHA_CONV v tm handle e as HOL_ERR _
         => (trace(0,REDUCE("SIMPLIFIER ERROR: bug when alpha converting",tm));
             trace(0,REDUCE("trying to alpha convert to",v));
             Raise e)
         val rhs' = rhs(concl th1)
         val Body' = body rhs' (* v = Bvar *)
         val body_thm = depther ([],equality) Body'
         val eq_thm' = ABS v body_thm
     in
        TRANS th1 eq_thm'
     end
     else let val _ = trace(4,TEXT "no alpha conversion")
              val Bth = depther ([],equality) Body
          in ABS Bvar Bth
          end
   | _ => raise UNCHANGED


end

end (* struct *)
