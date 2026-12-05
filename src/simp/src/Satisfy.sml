structure Satisfy :> Satisfy =
struct

open HolKernel boolLib Sequence liteLib Unify Trace;

(*-----------------------------------------------------------------
 * satisfy_in_envs
 *
 * Return the unifications of a single term against a list of facts,
 * over a sequence of environments. Start scanning the facts for an
 * environment when its results are pulled. Omit instantiations local
 * to the facts, which may be universally quantified.
 *
 * satisfyl_in_envs
 *
 * This correpsonds to unifying a set of subgoals with unknowns
 * against a set of facts.
 *
 * satisfyl
 *
 * Satisfy a list of goals via a set of facts.
 *----------------------------------------------------------------*)

fun satisfy_in_envs consts tms (tm1,envs) =
  let
    fun unify env tm2 =
      let val new_env = simp_unify_terms_in_env consts tm1 tm2 env
      in
        (* The unifier binds variables. A few bindings are cheaper to
           check directly than through a free-variable set. *)
        case new_env of
            [] => []
          | [{redex,...}] => if var_occurs redex tm2 then [] else new_env
          | [_,_] =>
              List.filter (fn {redex,...} => not (var_occurs redex tm2))
                new_env
          | _ =>
              let val locals = FVL [tm2] empty_varset
              in
                if HOLset.isEmpty locals then new_env
                else List.filter (fn {redex,...} =>
                       not (HOLset.member (locals, redex))) new_env
              end
      end
    fun next_env remaining_envs () =
      case seq_pull remaining_envs of
          NONE => NONE
        | SOME (env, rest_envs) => scan env tms rest_envs ()
    and scan _ [] rest_envs () = next_env rest_envs ()
      | scan env (tm2 :: rest) rest_envs () =
          case (SOME (unify env tm2)
                handle Interrupt => raise Interrupt | _ => NONE) of
              NONE => scan env rest rest_envs ()
            | SOME env' => SOME (env', mk_seq (scan env rest rest_envs))
  in
    mk_seq (next_env envs)
  end;

fun satisfyl_in_envs consts tms1 tms2 envs =
    seq_iterate (satisfy_in_envs consts tms1) (seq_of_list tms2,envs);

fun satisfy consts tms1 tms2 =
    seq_hd (satisfyl_in_envs consts tms1 tms2 (seq_single []))
    handle HOL_ERR _ => failwith "satisfy: could not satisfy goals";

(*==================================================================
 * Existential Satisfaction
 *
 * These are reasoning tools based on satisfaction via unification,
 * designed to find suitable instantiations of existential variables
 * for trivial cases.
 *
 * SATISFY_CHOOSE_TAC
 *  constructs a tactics which will choose
 *  values for existentials iff all conjuncts can be satisfied
 *  by the given facts
 *================================================================*)

type factdb = (term list * thm list)  (* this may change *)

fun satisfy1 (consts,facts) gl =
  let val (vars,g) = strip_exists gl
      val _ = if null vars then failwith "satisfy1" else ()
      val _ = trace(3,REDUCE("trying SATISFY on",g))
      val gvars = map (genvar o type_of) vars  (* rename to avoid clashes *)
      val g' = subst (map2 (curry op |->) vars gvars) g
      val goals = strip_conj g'
      val facts' = map (snd o strip_forall o concl) facts
      fun choose choices v =
        deref_tmenv choices v handle HOL_ERR _ => mk_select(v,T)
      val choices = satisfy (op_union aconv consts (free_vars gl)) facts' goals
  in map (choose choices) gvars
  end;

fun SATISFY (consts,facts) gl =
    let val choices = satisfy1 (consts,facts) gl
    in TAC_PROOF ((op_U aconv (map hyp facts),gl),
                  EVERY (map EXISTS_TAC choices) THEN
                  REPEAT CONJ_TAC THEN FIRST (map MATCH_ACCEPT_TAC facts))
    end;


fun SATISFY_CONV factdb tm =
    let val thm = EQT_INTRO (SATISFY factdb tm)
    in trace(1,PRODUCE(tm,"SATISFY",thm)); thm
    end;

fun SATISFY_TAC (asms,gl) =
  CONV_TAC (SATISFY_CONV (free_varsl asms,map ASSUME asms)) (asms,gl);

fun GSPEC thm = SPEC(genvar(type_of(bvar(rand(concl thm))))) thm;

fun is_fact_conj tm =
  is_comb tm andalso
  let val f = rator tm
  in is_comb f andalso same_const conjunction (rator f) end

(* Visit conjuncts left to right so GSPEC draws fresh variables in order. *)
fun collect_facts (thm, acc) =
  let val c = concl thm in
    if is_fact_conj c then
      let val acc' = collect_facts (CONJUNCT1 thm, acc)
      in collect_facts (CONJUNCT2 thm, acc') end
    else if is_forall c then collect_facts (GSPEC thm, acc)
    else thm :: acc
  end;


fun add_facts (consts,facts) thms =
  (op_union aconv consts (op_U aconv (map (free_varsl o hyp) thms)),
   List.revAppend (List.foldl collect_facts [] thms, facts));

end (* struct *)



(*

TESTS:

Assumption usage problems: (corrected)

SIMP_QCONV tspec_ss [] (--`!c'.
    T_SPEC(p,c,q) /\ T_SPEC(q,c',r) ==> T_SPEC(p,MK_SEQ(c,c'),r)`--);
SIMP_CONV tspec_ss [] (--`
    T_SPEC(p,c,q) /\ T_SPEC(q,c',r) ==> T_SPEC(p,MK_SEQ(c,c'),r)`--);

fun mk_facts tms = #2 (add_facts ([], []) (map ASSUME tms));
val facts = mk_facts
val facts = mk_facts [`!x:'a. P x (b:'a)`, `!x y:'a. Q x y`, `!z:'a. R x z`];
fun S f =
  let val facts = mk_facts f
      in satisfy1 (U (map (freesl o hyp) facts)) (map concl facts)
        end;
S [`!x:'a. P x (b:'a)`]  `?a b:'a. P a b`;
S [`P (a:'a) (b:'a):bool`]  `?a b:'a. P a b`;
S [`!x:'a. P x (a:'a):bool`]  `?b:'a. P a b`;
S [`!x:'a. P x (a:'a):bool`,`Q (a:'a):bool`]  `?b:'a. P a b /\ Q b`;
S [`!x:'a. P x (a:'a):bool`,`Q (b:'a):bool`]  `?b:'a. P a b /\ Q b`; (* NO *)
S [`!z:'a. R (x:'a) z`] `R (x:'a) z`;
S [`!x:'a. P x (b:'a)`, `!z:'a. R (x:'a) z`] `?a b:'a. P a b`;
S [`!x:'a. P x (b:'a)`, `Q (a:'a) (b:'a):bool`, `!z:'a. R (x:'a) z`] `?a b:'a. P a b /\ R (x:'a) (z:'a) /\ Q a b`;


open Satisfy;
val a = `a:'a`;
val b = `b:'a`;
val c = `c:'a`;
val e = `e:'a`;
val g = `g:'a`;
val m = `m:num`;
val n = `n:num`;
val x = `x:'a`;
val y = `y:'a`;
val z = `z:'a`;
val P = `(P:'a->'a->'a->bool)`;

list_of_s (satisfyl [`^(P) a b c`--,([a,b,c],[]))] [`^(P) g e f`--,([],[]))]);
list_of_s (satisfyl [`^(P) a b c`--,([a,b],[]))] [`^(P) g e f`--,([],[]))]);
list_of_s (satisfyl
            [`^(P) a b c`--,([a,b,c],[]))]
            [`^(P) g e f`--,([],[])),
             `^(P) x y z`--,([],[]))]);
list_of_s (satisfyl
            [`^(P) a b a`--,([a,b],[]))]
            [`^(P) g e g`--,([],[])),
             `^(P) x y z`--,([],[]))]);
list_of_s (satisfyl
            [`^(P) a b a`--,([a,b],[]))]
            [`^(P) g e g`--,([],[])),
             `^(P) x y z`--,([z],[]))]);

(* this one's a bit odd - the substitutions returned are empty because
neither a nor b need get bound.
*)
list_of_s (satisfyl
            [`^(P) a b a`--,([a,b],[]))]
            [`^(P) g e g`--,([g,e,g],[])),
             `^(P) x y z`--,([x,y,z],[]))]);
list_of_s (satisfyl
            [`^(P) a b a`--,([a,b],[])),
             `^(Pnum) 1 2 n`--,([n],[]))]
            [`^(P) g e g`--,([g,e,g],[])),
             `^(P) x y z`--,([x,y,z],[]))]);

list_of_s (satisfyl
            [`^(P) a b a`--,([a,b],[])),
             `^(Pnum) 1 2 n`--,([n],[]))]
            [`^(P) g e g`--,([],[])),
             `^(Pnum) 1 2 m`--,([],[]))]);



*)
