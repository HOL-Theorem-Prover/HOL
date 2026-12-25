(* =====================================================================
 * FILE          : traverse.sml
 * DESCRIPTION   : A programmable term traversal engine
 *
 * AUTHOR        : Donald Syme
 *                 Based loosely on original HOL rewriting by
 *                 Larry Paulson et al.
 * ===================================================================== *)

(* =====================================================================
 * The Traversal/Reduction Engine.  Its pretty simple really
 *   - start with an intial context
 *   - collect context that arises from congruence rules
 *   - apply reducers where possible, "rewriters" at high priority and
 *     "dprocs" at low.
 * =====================================================================*)


structure Traverse :> Traverse =
struct

open HolKernel Drule Conv Psyntax Abbrev liteLib Trace Travrules Opening;

infix THENQC THENCQC ORELSEC IFCQC

val ERR   = mk_HOL_ERR "Traverse" ;

val equality = boolSyntax.equality;

(* ---------------------------------------------------------------------
 * reducers and contexts
 * ---------------------------------------------------------------------*)

type context = exn   (* well known SML hack to allow any kind of data *)

type reducer_config_data =
  {name : string option, initial : context,
   addcontext : context * thm list -> context,
   apply : {solver : term list -> term -> thm,
            conv : term list -> term -> thm, context : context,
            stack : term list, cond_depth : int option,
            term_ord : term * term -> order,
            relation : term * (term -> thm)} -> conv}
type reducer_context_data =
  {name : string option, initial : context,
   addcontext : context * thm list -> context,
   apply : {solver : term list -> term -> thm,
            conv : term list -> term -> thm, context : context,
            stack : term list, cond_depth : int,
            term_ord : term * term -> order,
            relation : term * (term -> thm)} -> conv}

(* The form the traversal loop applies.  plain_reducer_data gives the
   other forms this form, closed over the traversal's side-condition
   depth and term order. *)
type plain_reducer =
  {name : string option, initial : context,
   addcontext : context * thm list -> context,
   apply : {solver : term list -> term -> thm,
            conv : term list -> term -> thm, context : context,
            stack : term list, relation : term * (term -> thm)} -> conv}

datatype reducer =
    REDUCER of plain_reducer
  | CONTEXT_REDUCER of reducer_context_data
  | CONFIG_REDUCER of reducer_config_data

fun reducer_name (REDUCER {name,...}) = name
  | reducer_name (CONTEXT_REDUCER {name,...}) = name
  | reducer_name (CONFIG_REDUCER {name,...}) = name

fun addctxt ths (REDUCER {name,initial,addcontext,apply}) =
    REDUCER{name = name, initial = addcontext(initial,ths), apply = apply,
            addcontext = addcontext}
  | addctxt ths (CONTEXT_REDUCER {name,initial,addcontext,apply}) =
    CONTEXT_REDUCER {name=name, initial=addcontext (initial,ths),
                     addcontext=addcontext, apply=apply}
  | addctxt ths (CONFIG_REDUCER {name,initial,addcontext,apply}) =
    CONFIG_REDUCER {name=name, initial=addcontext (initial,ths),
                    addcontext=addcontext, apply=apply}

(* An unset depth reaches a CONFIG_REDUCER as NONE: rewrites read
   Cond_rewr.stack_limit themselves, at each application. *)
fun plain_reducer_data _ _ (REDUCER x) : plain_reducer = x
  | plain_reducer_data cond_depth term_ord
      (CONTEXT_REDUCER {name,initial,addcontext,apply}) =
      {name=name, initial=initial, addcontext=addcontext,
       apply=fn {solver,conv,context,stack,relation} =>
         apply {solver=solver, conv=conv, context=context, stack=stack,
                cond_depth=(case cond_depth of
                                NONE => !Cond_rewr.stack_limit
                              | SOME n => n),
                term_ord=term_ord, relation=relation}}
  | plain_reducer_data cond_depth term_ord
      (CONFIG_REDUCER {name,initial,addcontext,apply}) =
      {name=name, initial=initial, addcontext=addcontext,
       apply=fn {solver,conv,context,stack,relation} =>
         apply {solver=solver, conv=conv, context=context, stack=stack,
                cond_depth=cond_depth, term_ord=term_ord,
                relation=relation}}

fun dest_reducer r = plain_reducer_data NONE Cond_rewr.ac_term_ord r

(* ---------------------------------------------------------------------
 * Configured traversals: side-condition provers, child-first order,
 * root-only rewriting, and callbacks.
 * ---------------------------------------------------------------------*)

type simp_prover_ctxt =
  {stack : term list, context_thms : thm list, recurse : term -> thm}
type ssolver = {name : string, solve : simp_prover_ctxt -> term -> thm}
type subgoaler = simp_prover_ctxt -> term -> thm

type child_first_policy =
  {charge : unit -> unit, keep_abstraction : term -> bool}
datatype traversal_policy = ParentFirst | ChildFirst of child_first_policy

fun charge_only charge = {charge=charge, keep_abstraction=fn _ => false}

type traverse_config =
  {subgoaler : subgoaler option, solvers : ssolver list,
   cond_depth : int option, term_ord : (term * term -> order) option}

val default_config : traverse_config =
  {subgoaler=NONE, solvers=[], cond_depth=NONE, term_ord=NONE}

(* How one traversal runs *)
type run_config =
  {policy : traversal_policy, subgoaler : subgoaler option,
   solvers : ssolver list, root_only : bool,
   check_abort : (unit -> unit) option, observer : (term -> unit) option}

val plain_run : run_config =
  {policy = ParentFirst, subgoaler = NONE, solvers = [], root_only = false,
   check_abort = NONE, observer = NONE}


(* ---------------------------------------------------------------------
 * Traversal states
 *    - stores the state of the reducers during the simpl. process
 * ---------------------------------------------------------------------*)

datatype trav_state =
  TSTATE of {contexts1 : context list,
             contexts2 : context list,
             context_thms : thm list,
             freevars : term list};

fun get_relation (TRAVRULES{relations,...}) rel =
    let val PREORDER(_,TRANS,refl) = find_relation rel relations
    in PREORDER (rel,TRANS,refl) end

fun initial_context (rewriters : plain_reducer list)
                    (dprocs : plain_reducer list) =
  TSTATE {contexts1=map #initial rewriters,
          contexts2=map #initial dprocs,
          context_thms=[], freevars=[]}

(* ---------------------------------------------------------------------
 * add_context
 *
 * ---------------------------------------------------------------------*)

(* The side-condition provers see a bounded rewrite without its bound *)
fun unbounded th =
  if HOLset.isEmpty (hypset th) then th
  else #1 (BoundedRewrites.DEST_BOUNDED th) handle HOL_ERR _ => th

fun context_freevars thms =
  HOLset.listItems
    (List.foldl (fn (thm, fvs) => FVL (hyp thm) fvs) empty_tmset thms)

fun trace_context thms = List.app (fn thm => trace(2,MORE_CONTEXT thm)) thms

(* With collect_thms, the theorems are also kept for the side-condition
   provers of a configured traversal. *)
fun add_context collect_thms (rewriters : plain_reducer list)
                (dprocs : plain_reducer list) = let
  val rewrite_collectors' = map #addcontext rewriters
  val dproc_collectors' = map #addcontext dprocs
  fun doit (context, thms) = let
    val TSTATE {contexts1,contexts2,context_thms,freevars} = context
  in
    if null thms then context
    else let
        val more_freevars = context_freevars thms
        val _ = trace_context thms
        fun mk_privcontext maker privcontext = maker (privcontext,thms)
        val newcontexts1 = map2 mk_privcontext rewrite_collectors' contexts1
        val newcontexts2 = map2 mk_privcontext dproc_collectors' contexts2
        val newfreevars =
          if null more_freevars then freevars
          else more_freevars@freevars
      in
        TSTATE{contexts1=newcontexts1,
               contexts2=newcontexts2,
               context_thms=if collect_thms then map unbounded thms @
                                                 context_thms
                            else context_thms,
               freevars=newfreevars}
      end
  end
in
  doit
end

(* Theorems for the side-condition provers (and for capture avoidance
   under binders) that the reducers do not see. *)
fun add_solver_context collect_thms (context, thms) =
  if null thms then context
  else
    let
      val TSTATE {contexts1,contexts2,context_thms,freevars} = context
      val more_freevars = context_freevars thms
      val _ = trace_context thms
    in
      TSTATE
        {contexts1=contexts1, contexts2=contexts2,
         context_thms=if collect_thms then context_thms @ thms
                      else context_thms,
         freevars=if null more_freevars then freevars
                  else freevars @ more_freevars}
    end


(* ---------------------------------------------------------------------
 * Quick, General conversion routines.  These work for any preorder,
 * not just equality.
 * ---------------------------------------------------------------------*)

fun GEN_THENQC (PREORDER(_,TRANS,_)) (conv1,conv2) tm =
  let val th1 = conv1 tm
  in TRANS th1 (conv2 (rand (concl th1)))
     handle HOL_ERR _ => th1
  end
  handle HOL_ERR _ => conv2 tm

fun GEN_THENCQC  (PREORDER(_,TRANS,_)) (conv1,conv2) tm =
  let val th1 = conv1 tm
  in let val th2 = conv2(rand(concl th1))
     in TRANS th1 th2
     end
     handle HOL_ERR _ => th1
  end;;

(* perform continuation with argumnt indicating whether a change occurred *)
fun GEN_IFCQC  (PREORDER(_,TRANS,_)) (conv1,conv2) tm =
  let val th1 = conv1 tm
  in let val th2 = conv2 true (rand(concl th1))
     in TRANS th1 th2
     end
     handle HOL_ERR _ => th1
  end
  handle HOL_ERR _ => conv2 false tm;;


fun GEN_REPEATQC rel =
   let val op THENCQC = GEN_THENCQC rel
       fun REPEATQC conv =
           let fun repeat tm = (conv THENCQC repeat) tm
           in repeat end
   in REPEATQC
   end;

(* This code is used just once, to do the right thing with the
   application of congruence rules: if a congruence succeeds by not
   changing anything, then don't go onto try other congruences.  Doing
   so will ultimately lead to the standard equality congruences being
   used, and this traversal of the term will result in basically all
   of the succeeding congruence's work being done again.  If the
   sub-terms include further matches for the first congruence (as in p
   ==> q ==> r, say), then you'll get an explosion of work being
   duplicated.

   Note that the exception being caught is exactly that generated by
   Opening.CONGPROC, so there's a tight link between there and here.
   Don't change one without changing the other! *)

fun FIRSTCQC_CONV [] t = failwith "no conversion worked"
  | FIRSTCQC_CONV (c::cs) t = let
    in
      c t
      handle UNCHANGED => failwith "unchanged" (* Need to raise a HOL_ERR *)
           | HOL_ERR _ => FIRSTCQC_CONV cs t
    end

(* And another thing.  The current simplifer doesn't allow users to
   get their hands on the possibility of flipping to relations other
   than equality.  This means that weakenprocs below are always [].
   If this was to change, then the code probably should still use
   FIRST_CONV, and not FIRSTCQC_CONV above because weakening
   congruences should probably all get a bite at the cherry. *)

(* A function argument written as [\x. f x] names the same head as [f].
   Contracting it before visiting the body keeps that head available to a
   parent rewrite unless the policy keeps the abstraction. Walk the
   application spine from the last argument to the first and lift the
   equality only after a contraction succeeds. *)
fun eta_argument (policy : child_first_policy) tm =
  let
    fun find t =
      if not (is_comb t) then NONE
      else
        let
          val x = rand t
          fun in_rator () =
            case find (rator t) of
                NONE => NONE
              | SOME th => SOME (AP_THM th x)
        in
          if is_abs x andalso
             not (boolSyntax.is_exists t orelse
                  boolSyntax.is_forall t orelse boolSyntax.is_select t)
             andalso not (#keep_abstraction policy t)
          then
            (case (SOME (AP_TERM (rator t) (ETA_CONV x))
                   handle HOL_ERR _ => NONE) of
                 SOME th => SOME th
               | NONE => in_rator ())
          else in_rator ()
        end
  in
    case find tm of SOME th => th | NONE => NO_CONV tm
  end

(* ---------------------------------------------------------------------
 * Callback aborts
 *
 * Conditional rewriting and conversion combinators can turn a callback's
 * exception into HOL_ERR, which reads as a failed attempt.  A protected
 * callback records its first exception in a cell, and raises it again
 * on every later call; with_callbacks raises it at the end.
 * ---------------------------------------------------------------------*)

fun protect_callback failure callback argument =
  case !failure of
      SOME e => raise e
    | NONE => callback argument
        handle e => (failure := SOME e; raise e)

fun check_callback_abort failure () =
  case !failure of NONE => () | SOME e => raise e

(* The cell is empty while operation runs, and holds its previous value
   again afterwards, so that a reentrant use of a shared cell restores
   the enclosing failure. *)
fun with_callbacks failure operation argument =
  let
    val previous = !failure
    fun run argument =
      let
        val _ = failure := NONE
        val result = operation argument
      in case !failure of NONE => result | SOME e => raise e end
      handle e =>
        (case !failure of NONE => raise e | SOME original => raise original)
  in
    Portable.finally (fn () => failure := previous) run argument
  end

fun protect_policy failure
                   ({charge,keep_abstraction} : child_first_policy) =
  {charge=protect_callback failure charge,
   keep_abstraction=protect_callback failure keep_abstraction}

(* ---------------------------------------------------------------------
 * TRAVERSE_IN_CONTEXT
 *
 * NOTES
 *   - Rewriters/Dprocs should always fail if unchanged (but not with
 *     UNCHANGED).
 *   - Congruence rule procs should only fail if they do not match.
 *     They can fail with UNCHANGED if nothing changes.
 *   - The depther should only fail with UNCHANGED.
 *   - A plain traversal (parent-first, no abort check, no observer)
 *     cannot abort, and skips the abort bookkeeping on its hot paths.
 *   - The congruence procedures are built once per context: in a plain
 *     traversal with the context, otherwise at the first descent, after
 *     the policy's charge.
 *   - A child-first loop is offered its normal subterms again after each
 *     rewrite above them.  An attempt that fails without a reduction or
 *     a call of the solver or conv continuation depends only on the
 *     term, the loop's context and whether the limit is exhausted.  The
 *     loop can replay a recent failure after spending its charges.
 * ---------------------------------------------------------------------*)

fun TRAVERSE_IN_CONTEXT (config : run_config) limit rewriters dprocs
                        travrules add_context' root_rel ctxt tm = let
  open Uref
  val {policy,subgoaler,solvers,root_only,check_abort=check_external_abort,
       observer} = config
  val TRAVRULES {congprocs,weakenprocs,...} = travrules
  val configured = not (null solvers) orelse isSome subgoaler
  val get_relation' = get_relation travrules
  val lim_r = Uref.new limit
  val plain =
      case (check_external_abort,observer,policy) of
          (NONE,NONE,ParentFirst) => true
        | _ => false
  (* Callback aborts must survive reducer dispatch, which reads HOL_ERR
     as a failed attempt *)
  val aborted = ref (NONE : exn option)
  fun check_abort () =
    case check_external_abort of
        NONE => check_callback_abort aborted ()
      | SOME check => protect_callback aborted check ()
  val policy =
    case policy of
        ParentFirst => ParentFirst
      | ChildFirst {charge,keep_abstraction} =>
          ChildFirst
            {charge=charge,
             keep_abstraction=protect_callback aborted keep_abstraction}
  fun limit_exhausted () =
    case !lim_r of NONE => false | SOME n => n <= 0
  fun check_limit () =
    if limit_exhausted () then
      (trace(2,TEXT "Limit exhausted");
       raise ERR "TRAVERSE_IN_CONTEXT" "Limit exhausted")
    else ()
  fun dec r = case !r of NONE => ()
    | SOME n => r := SOME (n - 1)
  fun observe tm =
    (check_abort ();
     case observer of
        NONE => ()
      | SOME visit => protect_callback aborted visit tm)
  fun count r = r := !r + 1
  val charges = ref 0
  (* Reductions, and calls of the solver and conv continuations *)
  val activity = ref 0
  fun spend charge = (protect_callback aborted charge (); count charges)
  fun charge tm =
    (check_abort ();
     case policy of
        ParentFirst => ()
      | ChildFirst {charge,...} => (observe tm; spend charge))
  fun remember_failures charge run =
    let
      (* In f a a the failure of f a intervenes between the two visits
         to a. Keeping just these two failures avoids indexing every
         prefix of a deep term by structural comparison. *)
      val latest = ref NONE
      val previous = ref NONE
      fun recharge n =
        if n = 0 then () else (check_abort (); spend charge; recharge (n - 1))
      fun record tm =
        let
          val active = !activity
          val charged = !charges
        in
          run tm
          handle e as HOL_ERR _ =>
            (if !activity = active then
               (previous := !latest;
                latest := SOME (tm, !charges - charged, limit_exhausted (), e))
             else ();
             raise e)
        end
      fun replay tm NONE = ()
        | replay tm (SOME (prev, spent, exhausted, e)) =
            if aconv prev tm andalso exhausted = limit_exhausted () then
              (recharge spent; raise e)
            else ()
    in
      fn tm => (replay tm (!latest); replay tm (!previous); record tm)
    end
  (* The root_only entry applies the reducers at the root only; every
     recursive context, side conditions included, uses the full loop. *)
  fun trav_with_rel select_root rel_info stack context  = let
    val PREORDER(relname , _, _) = rel_info
    fun apply_relation f = f relname
    val congprocs' = mapfilter apply_relation congprocs
    val weakenprocs' = mapfilter apply_relation weakenprocs
    val op IFCQC = GEN_IFCQC rel_info
    val op THENCQC = GEN_THENCQC rel_info
    val op THENQC = GEN_THENQC rel_info
    val REPEATQC = GEN_REPEATQC rel_info
    fun mkrefl t = let
        val PREORDER(_, _, irefl) = rel_info
    in
        irefl {Rinst = relname, arg = t}
    end

    fun trav stack context = trav_entry false stack context
    and trav_entry select_root stack context = let
      val TSTATE {contexts1,contexts2,context_thms,freevars,...} = context
      fun trav_with_rel' new_relation stack context =
          if samerel relname new_relation then trav stack context
          else
            trav_with_rel false (get_relation' new_relation) stack context

      (* A side condition is first simplified (by the subgoaler, or the
         traversal itself); what is left that is not T goes to the
         solvers in turn. *)
      fun prove_condition stack tm = let
        fun recurse tm = let
          val _ = check_abort ()
          val old = !lim_r
        in
          trav_with_rel' equality stack context tm
          handle HOL_ERR _ => (lim_r := old; REFL tm)
        end
        val prover_ctxt =
          {stack=stack, context_thms=context_thms, recurse=recurse}
        fun first_solver [] _ =
              raise ERR "TRAVERSE_IN_CONTEXT" "Unsolved condition"
          | first_solver (({solve,...} : ssolver) :: rest) tm =
              (check_abort (); solve prover_ctxt tm)
              handle HOL_ERR _ => first_solver rest tm
        val eq = case subgoaler of
                     NONE => recurse tm
                   | SOME subgoal =>
                       (check_abort (); subgoal prover_ctxt tm)
        val tm' = rand (concl eq)
      in
        if aconv tm' boolSyntax.T then EQT_ELIM eq
        else
          (if plain orelse aconv tm' tm then () else observe tm';
           EQ_MP (SYM eq) (first_solver solvers tm'))
      end
      fun ctxt_solver stack tm = let
        val _ = count activity
        val _ = if plain then () else observe tm
        val old = !lim_r
      in
        (if configured then prove_condition stack tm
         else EQT_ELIM (trav_with_rel' equality stack context tm))
        handle e as HOL_ERR _ => (lim_r := old ; raise e)
      end
      fun ctxt_conv stack tm = let
        val _ = count activity
        val old = !lim_r
      in
        trav_with_rel' equality stack context tm
        handle e as HOL_ERR _ => (lim_r := old ; raise e)
      end
      fun apply_reducer (rdata : plain_reducer, context, tm) =
          ((if plain then () else charge tm);
           (#apply rdata) {solver=ctxt_solver,
                           conv=ctxt_conv,
                           context=context,
                           stack=stack, relation=(relname, mkrefl)}
                          tm before
           (dec lim_r; count activity))
      fun first_reducer tm (r::rs) (c::cs) =
            (apply_reducer (r, c, tm)
             handle HOL_ERR _ => first_reducer tm rs cs)
        | first_reducer tm _ _ = NO_CONV tm
      fun high_priority tm =
          (check_limit (); first_reducer tm rewriters contexts1)
      fun low_priority tm =
          (check_limit (); first_reducer tm dprocs contexts2)
      fun descend_in_context (thms,relation) =
        trav_with_rel' relation stack (add_context' (context,thms))
      (* A descent under the same relation that adds no context reuses
         this entry's loop.  The congruence procedures only descend while
         they run on a term, by which time the loop is set. *)
      val loop = ref NO_CONV
      fun descend_shared (args as (thms,relation)) =
        if null thms andalso Portable.pointer_eq (relname, relation)
        then !loop
        else descend_in_context args
      val depther =
        if plain then descend_shared
        else fn args => (check_abort (); descend_shared args)
      val congproc_args =
          {solver=(fn tm => ctxt_solver stack tm), (* do not eta-convert! *)
           depther=depther,
           freevars=freevars}
      fun apply_congproc congproc =
        if plain then congproc congproc_args
        else let
          val _ = check_abort ()
          val conversion = congproc congproc_args
        in
          (* FIRSTCQC_CONV reads HOL_ERR as a rejection, so check before
             each use of a procedure built earlier. *)
          fn tm => (check_abort (); conversion tm)
        end
      fun prepare combine procs =
        let
          fun build () = combine (mapfilter apply_congproc procs)
        in
          if select_root then NO_CONV
          else if plain then build ()
          else if null procs then (fn tm => (charge tm; combine [] tm))
          else
            let val conversion = Susp.delay build
            in
              fn tm => (charge tm; Susp.force conversion tm)
            end
        end
      val descend = prepare FIRSTCQC_CONV congprocs'
      val weaken = prepare FIRST_CONV weakenprocs'

      fun make_conversion loop =
        case policy of
            ParentFirst =>
              let
                (* Without a limit, an exhausted reducer list already
                   raises the same failure as an empty weakening
                   conversion. *)
                val low_or_weaken =
                  if plain andalso not (isSome limit) andalso null weakenprocs'
                  then low_priority
                  else low_priority ORELSEC weaken
                val after_change =
                  (high_priority ORELSEC low_or_weaken) THENCQC loop
                val after_no_change = low_or_weaken THENCQC loop
              in
                REPEATQC high_priority THENQC
                (descend IFCQC
                  (fn change => if change then after_change
                                else after_no_change))
              end
          | ChildFirst child_policy =>
              let
                val after_children =
                  (high_priority ORELSEC low_priority ORELSEC weaken)
                  THENCQC loop
                val descend_first = descend IFCQC (fn _ => after_children)
                fun preserve_head t =
                  (charge t; eta_argument child_policy t)
                val in_application =
                  (preserve_head THENCQC loop) ORELSEC descend_first
              in
                fn tm =>
                  if is_comb tm then in_application tm else descend_first tm
              end
      fun visit tm =
        ((if plain then () else check_abort ());
         trace(4,REDUCE ("Reducing",tm)))
    in
      if select_root then high_priority ORELSEC low_priority
      else
        let
          (* Share the conversion with recursive rewrites as well as
             same-context descents. *)
          val conversion = make_conversion (fn tm => !loop tm)
          fun run tm = (visit tm; conversion tm)
        in
          loop :=
            (case policy of
                 ParentFirst => run
               | ChildFirst {charge,...} =>
                   fn t => (loop := remember_failures charge run; !loop t));
          (* Only recursive visits can reuse a failure in this loop. *)
          run
        end
    end
  in
    trav_entry select_root stack context
  end
  val entry = trav_with_rel root_only root_rel [] ctxt
in
  if plain then entry tm else with_callbacks aborted entry tm
end

(* ---------------------------------------------------------------------
 * TRAVERSE
 *
 * ---------------------------------------------------------------------*)
type traverse_data = {limit : int option,
                      rewriters: reducer list,
                      dprocs: reducer list,
                      travrules: Travrules.travrules,
                      relation: term};
type xtraverse_data = traverse_data * traverse_config

(* The data with every reducer in the form the traversal loop applies *)
fun plain_data
      ({limit,rewriters,dprocs,travrules,relation} : traverse_data)
      ({cond_depth,term_ord,...} : traverse_config) =
  let
    val term_ord = Option.getOpt (term_ord, Cond_rewr.ac_term_ord)
    val convert = map (plain_reducer_data cond_depth term_ord)
  in
    {rewriters=convert rewriters, dprocs=convert dprocs, limit=limit,
     travrules=travrules, relation=relation}
  end

(* TRAVERSE adds the theorems to the contexts once, before returning a
   conversion. *)
fun TRAVERSE data thms =
   let
     val {limit,dprocs,rewriters,travrules,relation} =
         plain_data data default_config
     val add_context' = add_context false rewriters dprocs
     val context = initial_context rewriters dprocs
     val rel_info = get_relation travrules relation
     val context' = add_context' (context,thms)
   in
     TRAVERSE_IN_CONTEXT plain_run limit rewriters dprocs travrules
                         add_context' rel_info context'
   end;

(* The configured entry points add the theorems to the contexts at each
   application. *)
fun GEN_TRAVERSE_WITH_CONTEXT check_abort observer policy root_only
      ((data,config as {subgoaler,solvers,...}) : xtraverse_data)
      {reducer_context,solver_context} =
   let
     val run = {policy=policy, subgoaler=subgoaler, solvers=solvers,
                root_only=root_only, check_abort=check_abort,
                observer=observer}
     val {limit,dprocs,rewriters,travrules,relation} =
         plain_data data config
     val collect = not (null solvers) orelse isSome subgoaler
     val add_context' = add_context collect rewriters dprocs
     val context = initial_context rewriters dprocs
   in
     fn tm =>
       let
         val _ = case check_abort of NONE => () | SOME check => check ()
         val rel_info = get_relation travrules relation
         val context' =
           add_solver_context collect
             (add_context' (context,reducer_context),solver_context)
       in
         TRAVERSE_IN_CONTEXT run limit rewriters dprocs travrules
                             add_context' rel_info context' tm
       end
   end

fun XTRAVERSE xdata thms =
  GEN_TRAVERSE_WITH_CONTEXT NONE NONE ParentFirst false xdata
    {reducer_context=thms,solver_context=[]}
fun TRAVERSE_WITH_CONTEXT policy =
  GEN_TRAVERSE_WITH_CONTEXT NONE NONE policy false
fun CHILD_FIRST_WITH_ABORT check_abort observer policy =
  GEN_TRAVERSE_WITH_CONTEXT (SOME check_abort) observer (ChildFirst policy)
    false
val ROOT_REWRITE_WITH_CONTEXT =
  GEN_TRAVERSE_WITH_CONTEXT NONE NONE ParentFirst true

fun NORMALIZE_ARGUMENTS (policy : child_first_policy) child tm =
  let
    (* TRY_CONV and eta fallback treat HOL_ERR as conversion failure, not
       as a policy abort. Keep policy failures across those combinators.
       This state belongs to one application, including reentrant calls. *)
    val aborted = ref (NONE : exn option)
    val policy = protect_policy aborted policy
    val check_abort = check_callback_abort aborted
    fun guarded_child tm = (check_abort (); child tm)
    fun arguments tm =
      (check_abort ();
       if is_comb tm then
         Conv.THENC (RATOR_CONV arguments,
                     RAND_CONV (TRY_CONV guarded_child)) tm
       else if is_abs tm then ABS_CONV (TRY_CONV guarded_child) tm
       else REFL tm)
    fun normalize tm =
      let
        val _ = #charge policy ()
        val eta = QCONV (TRY_CONV (eta_argument policy)) tm
        val result = TRANS eta (QCONV arguments (rand (concl eta)))
        val next = rand (concl result)
      in
        if aconv tm next then result
        else TRANS result (normalize next)
      end
  in
    with_callbacks aborted normalize tm
  end


end (* struct *)
