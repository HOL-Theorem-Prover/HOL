(* HolRefute selftest: user-visible behaviour through the public Refute
   API only.  Level 1 (default) runs in a few minutes; HOLSELFTESTLEVEL=2
   adds the substrate matrix and the model-finder acceptance corpus. *)

open HolKernel Parse boolLib bossLib testutils
open refuteTheory refuteTableZooTheory refuteUnusedTheory
open Refute
open refutePersistentTypeTheory
local open Refute_Rat Refute_Real in end
local open byteTheory in end

(* Twenty-three deliberate reaches outside the [Refute] signature.  One is a
   registry entry point with no user outside these tests: the composed
   display callback a registration installs, aliased here.  The second is
   [Refute_QC.strategy_run], called by "an expired deadline never claims
   NoCounterexample" because every public route to that verdict is decided
   by the same budget it is testing.  The third is [Refute_EvalEnum]'s
   theory bracket, called by "a theory bracket leaves the global message
   flags alone": the defect it pins is a process-global flag held flipped
   while a sibling backend of the same call runs, and the only public
   observer would be a second backend racing the first.  The fourth is
   [Refute_Cert.equality_portfolio], called by "a looping srw_ss
   conversion stops at the step limit": the bound is on one replay step, and
   the only public observer of a looping step is the backend's time
   limit.  The fifth is [Refute_Cert_Model.certify_portfolio_detailed_rich],
   called by "a failed case split goes on to the next candidate" and "hole
   completions get search caps of their own": the order in which the model
   replay tries its candidates, and the caps each attempt gets, are not
   visible through [Refute].  The sixth is [Refute_Core.normal_conv], called by
   "a constructor equation beside a binder equation is unwound": the
   shape a goal is normalised to before the backends see it is not
   visible through [Refute].  The seventh is
   [Refute_ModelFinder_Util.apply_within_budget] with its clock
   [Refute_ThreadClock], called by the model finder's inner-proof budget
   tests: the budget is CPU time, which only a loaded machine would show
   through [Refute].  The eighth is [Refute_Core.search_context_for],
   called by the per-backend limit tests: through [Refute] a backend's
   limit shows only as a timer winning a race with the backend.  The ninth is
   [Refute_ModelFinder_Words], the word operation registry, whose rows
   and table builder no public route reaches one at a time.  The tenth is
   the boxing pass's hook [Refute_ModelFinder_Preproc.box_check], called by
   "every boxing call of the selftest agrees with the unshared pass": that
   the pass on shared terms computes what the unshared one did cannot be
   observed through a verdict.  The eleventh is the lookups
   the unfolding and the preprocessing consult ([Refute_ModelFinder_HOL]'s
   context counters and swappable [lookups], [preprocess_check], and the
   scanning reference in [refuteLookupReference.sml]): "how often a
   registry is enumerated" is invisible in a verdict, and the old scanning
   code is kept as the reference the indexed tables must agree with.
   "preprocessing keeps a premised clause as a premised axiom" also uses
   [preprocess_check], with the context's [simp_table] and
   [Refute_ModelFinder_Preproc.preprocess_formulas]: the user clause
   filter keeps every premised clause out of that table, so no public
   route hands preprocessing one.
   The twelfth is assembly's stages ([Refute_ModelFinder_Util]'s stage
   counters, [Refute_ModelFinder_Kodkod.assembly_calls] and
   [Refute_ModelFinder_Nut.exists_leaf]): that a stage ran once per
   instance, scope or variant, and where the unknown-value scan stopped,
   cannot be seen in a verdict.  The thirteenth is the
   representation pass's DAG ([Refute_ModelFinder_Nut]'s cache, [share_nut]
   and [expand_shared], and [Refute_ModelFinder_Kodkod.check_sharing] and
   its counters): that equal results are one node and that the shared form
   expands to the tree pass's output cannot be seen in a verdict.  The
   fourteenth is a backend's clock: its wait off the clock
   ([Refute_Core.off_the_clock]) and the deadline it moves
   ([Refute_Core.search_context_for]), called by the stub backends of "a
   backend's clock stops while it waits, and runs out after" and the test
   after it, its wait for another backend ([Refute_Core.await_backend]),
   called by "a backend's await of its own name returns at once", and the
   compiler's lock
   ([Refute_EvalSML.Private.with_compiler_lock]), held by "a backend's
   wait for another's compile is off its clock" and "exhaustive's
   extraction starts once random's ends": no selftest goal has a
   compile slow enough to show a wait through [Refute].  The fifteenth
   is [Refute_EvalSML.Private.before_extract], called by "exhaustive's
   extraction waits for random's, off its clock" and "exhaustive's
   extraction starts once random's ends": no selftest goal has an
   extraction slow enough to show the order through [Refute].  The
   sixteenth is the model finder's request to Kodkodi
   ([Refute_Forl.with_backend]) and [Refute_ModelFinder_Kodkod.ground_size],
   called by "a problem's conjuncts are sent cheapest first" and "ground
   size counts each node once per grounding": the order of a problem's
   conjuncts cannot be seen in a verdict.  The seventeenth is the box
   invariant check ([Refute_ModelFinder_HOL]'s [strict_binder_check],
   [unboxed_binders] and [check_boxed_binders]), on for every problem the
   selftest preprocesses and read by the box invariant's tests: that no
   bound variable is left with an unboxed function type cannot be seen in a
   verdict.  The eighteenth is [Refute_ModelFinder_Model.certify], called
   by "a map completed by replay that evaluates true keeps the model":
   whether a value replay chose itself made the goal true depends on the
   solver's model, which no goal fixes.  The nineteenth is the
   preprocessor's simplification ([Refute_ModelFinder_Preproc.after_boxing]
   on a [Refute_ModelFinder_HOL.make_context]), called by "FST and SND
   reduce on a pair with a pair component": a projection left unreduced
   gives the same verdict.  The twentieth is
   [Refute_Cert_Model.replay_universes], called by "a cut that keeps all 7
   atoms is no restriction" and the cut tests after it: which atoms a cut
   keeps shows through [Refute] only on goals whose models mention exactly
   those.  The twenty-first is [Refute_ModelFinder_Model]'s
   [prepare_certification] and [finish_certification], called by a
   registered backend in "a certificate completed before the replay cutoff
   is kept" and "the backend deadline defers until replay publication":
   where a backend's timer lands between replay and publication cannot be
   fixed through [Refute].  The twenty-second is
   [Refute_ModelFinder_Assign]'s [clause_of], [clause_arity] and
   [recursion_evidence], called by [has_evidence] in the recursion
   evidence tests: which clause sets have evidence shows through [Refute]
   only as a model's rating, which also depends on everything else the
   model reads.  The twenty-third is
   [Refute_ModelFinder_Rep.binary_rel_types], called by "a relation's
   carriers are read curried before paired": no goal reaches its paired
   reading. *)
val lookup_term_postprocessor =
  Refute_ModelFinder_Model.lookup_term_postprocessor

local
  open sortingTheory realTheory ratTheory lbtreeTheory pathTheory
       llistTheory ltreeTheory itreeTauTheory finite_mapTheory alistTheory
       finite_setTheory refuteHarvestTypeTheory refuteHarvestAbsTheory wordsLib stringLib
in end

(* [hol run] starts with no current theory; [no_theory] keeps that
   context for the test of a case split that cannot be proved. *)
val no_theory = Context.snapshot ()
val _ = Thm.setCT "scratch"
val _ = numLib.prefer_num ()
val _ = HOLFlags.set_flag (Refute_Core.Private.trace, 0)

val erc = ref 0
val _ = diemode := Remember erc

val selftest_level =
  case OS.Process.getEnv "HOLSELFTESTLEVEL" of
      NONE => 1
    | SOME text => (case Int.fromString text of NONE => 1 | SOME n => n)

(* ------------------------------------------------------------------- *)
(* Harness                                                             *)
(* ------------------------------------------------------------------- *)

(* Keep call details until the test is checked; formatting them only on
   failure keeps quiet/captured output unchanged. *)
val refute_calls = Synchronized.var "selftest refute calls"
  ([] : (unit -> string) list)

fun certainty_text Genuine = "Genuine"
  | certainty_text (QuasiGenuine reasons) =
      "QuasiGenuine: " ^ String.concatWith "; " reasons
  | certainty_text (Potential reasons) =
      "Potential: " ^ String.concatWith "; " reasons

fun witnesses_text kind witnesses =
  kind ^ " " ^ Int.toString (length witnesses) ^ " [" ^
  String.concatWith "; " (map (fn (c : counterexample) =>
    #backend c ^ "/" ^ #substrate c ^ " " ^ certainty_text (#certainty c))
    witnesses) ^ "]"

fun outcome_text (Counterexample cs) = witnesses_text "Counterexample" cs
  | outcome_text NoCounterexample = "NoCounterexample"
  | outcome_text (Model cs) = witnesses_text "Model" cs
  | outcome_text NoModel = "NoModel"
  | outcome_text (Unknown reasons) =
      "Unknown: " ^ String.concatWith "; " reasons

fun record_refute_call api (assumptions, goal) describe action =
  let
    val started = Time.now ()
    val finished = ref NONE
    fun details () =
      " " ^ api ^ ": " ^
      String.concatWith ", " (map Parse.term_to_string assumptions) ^
      " |- " ^ Parse.term_to_string goal ^ "\n    " ^
      (case !finished of
           NONE => "did not return"
         | SOME (elapsed, result) =>
             (case result of
                  Exn.Res value => describe value
                | Exn.Exn e => "raised: " ^ General.exnMessage e) ^
             " (" ^ Time.toString elapsed ^ " s)")
    (* Reserve the row before calling: a backend can call back into Refute. *)
    val _ = Synchronized.change refute_calls (fn calls => details :: calls)
    val result = Exn.capture action ()
    val _ = finished := SOME (Time.- (Time.now (), started), result)
  in
    Exn.release result
  end

(* A call's details name the back ends, substrate and deadline it ran
   with: an Unknown carries none of them. *)
fun config_text (cfg : config) =
  (case #backends cfg of
       SOME backends => String.concatWith ", " backends
     | NONE => "all back ends") ^ " on " ^
  (case #substrate (#qc cfg) of
       Auto => "Auto"
     | Compute => "Compute"
     | NativeSML => "NativeSML") ^ ", " ^
  Real.fmt (StringCvt.FIX (SOME 1)) (#timeout cfg) ^ " s per backend" ^
  String.concat (map (fn (name, value) =>
    ", " ^ name ^ " " ^ Real.fmt (StringCvt.FIX (SOME 1)) value ^ " s")
    (#backend_timeouts cfg))

fun refute cfg goal =
  record_refute_call ("refute (" ^ config_text cfg ^ ")") ([], goal)
    outcome_text (fn () => Refute.refute cfg goal)
fun refute_goal cfg goal =
  record_refute_call ("refute_goal (" ^ config_text cfg ^ ")") goal
    outcome_text (fn () => Refute.refute_goal cfg goal)
fun refute_with updates goal =
  record_refute_call "refute_with" ([], goal) outcome_text
    (fn () => Refute.refute_with updates goal)
fun quickcheck goal = record_refute_call "quickcheck" ([], goal) outcome_text
  (fn () => Refute.quickcheck goal)
fun try_refute cfg goal =
  record_refute_call ("try_refute (" ^ config_text cfg ^ ")") goal
  (fn NONE => "NONE (no counterexample returned)"
    | SOME (backend, result) => "SOME " ^ backend ^ ": " ^ outcome_text result)
  (fn () => Refute.try_refute cfg goal)

fun check_result P =
  testutils.check_result (fn r =>
    P r handle Interrupt => raise Interrupt
             | e => (print ("\n  raised: " ^ General.exnMessage e ^ "\n");
                     false))

(* CI shows only the end of the log, so the names of failed tests are
   printed again there, each with the last call it made: the one whose
   outcome failed the check, for a test that stops at its first failure *)
val failed_tests = ref ([] : (string * string) list)

fun test_msg name pred msg =
  let val failures = !erc in
    Synchronized.change refute_calls (K []);
    tprint name;
    require_msg (check_result pred) msg (fn () => ()) ();
    if !erc > failures then
      failed_tests :=
        (name, case Synchronized.value refute_calls of
                   details :: _ => "last call" ^ details ()
                 | [] => "no refute call") :: !failed_tests
    else ();
    Synchronized.change refute_calls (K [])
  end

fun test name pred =
  test_msg name pred (fn () =>
    name ^ " failed" ^ String.concat
      (Portable.mapi (fn i => fn details =>
         "\n  call " ^ Int.toString (i + 1) ^ details ())
        (rev (Synchronized.value refute_calls))))

fun section name = print ("\n== " ^ name ^ "\n")
fun skip name why = (tprint name; print ("skipped: " ^ why ^ "\n"))
(* Level-2 rows are silent at level 1; each level-2 section announces
   itself as skipped once. *)
fun level2_section name =
  (section name;
   if selftest_level < 2 then print "skipped: level 2 only\n" else ())

(* [raises_holerr name f (structure, function, message)]: NONE entries are
   not checked. *)
fun raises_holerr name f (str, fnm, msg) =
  test name (fn () =>
    (ignore (f ()); false)
    handle Feedback.HOL_ERR e =>
      (case str of NONE => true | SOME s => Feedback.top_structure_of e = s)
      andalso
      (case fnm of NONE => true | SOME s => Feedback.top_function_of e = s)
      andalso
      (case msg of NONE => true | SOME s => Feedback.message_of e = s))

fun capture_with seen level action =
  let
    val chunks = ref ([] : string list)
    fun output text = (chunks := text :: !chunks; seen text)
    val result = Lib.with_flag (Feedback.MESG_outstream, output)
      (Lib.with_flag (Feedback.WARNING_outstream, output)
        (HOLFlags.with_traces [("Refute.trace", level)] action)) ()
  in
    (result, String.concat (rev (!chunks)))
  end

fun capture level action = capture_with (fn _ => ()) level action

(* ------------------------------------------------------------------- *)
(* Outcome predicates                                                  *)
(* ------------------------------------------------------------------- *)

(* [outcome] carries terms and theorems, so it is not an equality type;
   [==] compares outcomes structurally. *)
fun outcome_eq (a : outcome) (b : outcome) =
  case (a, b) of
      (NoCounterexample, NoCounterexample) => true
    | (NoModel, NoModel) => true
    | (Unknown r1, Unknown r2) => r1 = r2
    | (Counterexample c1, Counterexample c2) =>
        ListPair.allEq (fn (x : counterexample, y : counterexample) =>
          ListPair.allEq (fn ((v, t), (w, u)) =>
                            Term.aconv v w andalso Term.aconv t u)
            (#bindings x, #bindings y)) (c1, c2)
    | (Model m1, Model m2) => length m1 = length m2
    | _ => false
infix 4 == =/=
fun a == b = outcome_eq a b
fun a =/= b = not (outcome_eq a b)

fun uncertified (cex : counterexample) = not (Option.isSome (#cert cex))

fun is_cex (Counterexample _) = true | is_cex _ = false
fun is_unknown (Unknown _) = true | is_unknown _ = false
fun not_refuted outcome = not (is_cex outcome)

fun first_cex (Counterexample (c :: _)) = SOME (c : counterexample)
  | first_cex _ = NONE

fun is_genuine (cex : counterexample) = #certainty cex = Genuine
fun is_potential (cex : counterexample) =
  case #certainty cex of Potential _ => true | _ => false
fun is_quasi (cex : counterexample) =
  case #certainty cex of QuasiGenuine _ => true | _ => false

fun cex_where P outcome =
  case first_cex outcome of SOME c => P c | NONE => false

fun single_cex_where P (Counterexample [c : counterexample]) = P c
  | single_cex_where _ _ = false

val genuine = cex_where is_genuine
val genuine_certified = cex_where (fn c => is_genuine c andalso
                                            Option.isSome (#cert c))
val genuine_uncertified = cex_where (fn c => is_genuine c andalso
                                              not (Option.isSome (#cert c)))
val potential = cex_where is_potential
(* A Potential model from the liberal problem: the sound one has none. *)
val liberal = cex_where (fn (c : counterexample) =>
  case #certainty c of
      Potential reasons =>
        List.exists (String.isPrefix "model comes from the liberal") reasons
    | _ => false)

fun reasons_of (Unknown rs) = rs | reasons_of _ = []

fun unknown_with needle outcome =
  is_unknown outcome andalso
  List.exists (String.isSubstring needle) (reasons_of outcome)
fun bounds_clean outcome =
  unknown_with "no counterexample within the tested scopes" outcome

fun binding (cex : counterexample) var =
  Option.map #2 (List.find (fn (v, _) => Term.aconv v var) (#bindings cex))

fun binding_is cex var value =
  case binding cex var of SOME v => Term.aconv v value | NONE => false

fun tag_clean thm = Tag.isEmpty (Thm.tag thm) orelse Tag.isDisk (Thm.tag thm)

(* The certificate of a genuine counterexample is the negated universal
   closure of the goal (leading universals of the goal included), proved
   without oracles. *)
fun certifies goal (cex : counterexample) =
  case #cert cex of
      NONE => false
    | SOME thm =>
        let
          val (gvars, gbody) = boolSyntax.strip_forall goal
          val (vars, body) =
            boolSyntax.strip_forall (boolSyntax.dest_neg (Thm.concl thm))
          fun set vs = HOLset.addList (Term.empty_tmset, vs)
        in
          null (Thm.hyp thm) andalso tag_clean thm andalso
          Term.aconv body gbody andalso
          HOLset.equal (set vars, set (Term.free_vars goal @ gvars))
        end handle HOL_ERR _ => false

fun scope_of (cex : counterexample) ty =
  case #scope cex of
      SOME rows =>
        Option.map #2 (List.find (fn (t, _) => Type.compare (t, ty) = EQUAL)
                                 rows)
    | NONE => NONE

fun footprint () =
  (Theory.current_theory (), map #1 (Theory.types "-"),
   map (#1 o Term.dest_const) (Theory.constants "-"),
   map (fn ((_, name), _) => name) (DB.thy "-"))

(* ------------------------------------------------------------------- *)
(* Configurations                                                      *)
(* ------------------------------------------------------------------- *)

val quiet = upd_quiet true
fun only bs = upd_search (Only bs)
val exhaustive = default_config |> only [Exhaustive] |> quiet
val random = default_config |> only [Random] |> quiet
val narrowing = default_config |> only [Narrowing] |> quiet
val qc = default_config |> upd_search QuickcheckBackends |> quiet
val mf = default_config |> only [ModelFinder] |> quiet
  |> upd_sequential true |> upd_max_threads 1 |> upd_timeout 120.0
  |> upd_batch_size 8 |> upd_card [(NONE, [1, 2, 3, 4, 5, 6])]
(* Default scope (cards 1..10): needed by whole-space claims over
   [bool |-> bool] and by witnesses longer than six elements. *)
val mf_wide = default_config |> only [ModelFinder] |> quiet
  |> upd_sequential true |> upd_timeout 120.0

fun with_compset thms body =
  let
    val saved = computeLib.the_compset ()
  in
    computeLib.put_compset (computeLib.add_thms thms saved);
    Portable.finally (fn () => computeLib.put_compset saved) body ()
  end

fun with_global_thread_count count body =
  let
    val saved = Multithreading.max_threads ()
  in
    Portable.finally (fn () => Multithreading.max_threads_update saved)
      (fn () => (Multithreading.max_threads_update count; body ())) ()
  end

(* The model finder is only exercised when kodkodi is installed. *)
val kodkodi_configured =
  refute (mf |> upd_timeout 30.0 |> upd_card [(NONE, [1])]) ``F``
  =/= Unknown ["no configured backend"]

fun mf_test name pred =
  if kodkodi_configured then test name pred
  else skip name "kodkodi not configured"

(* From here on every call of the boxing pass is compared with the unshared
   implementation's (the reference module), after the pass that follows
   boxing, so that every model-finder goal below checks the shared pass. *)
(* Likewise every nut the representation pass chooses for a definition or
   nondefinition is expanded from its shared form and compared with the tree
   pass's. *)
val _ = Refute_ModelFinder_Kodkod.check_sharing := true

(* Every problem preprocessed from here on is
   checked for the box invariant, and a violation raises. *)
val _ = Refute_ModelFinder_HOL.strict_binder_check := true

val box_compared = ref 0
val box_disagreed = ref ([] : string list)
val _ = Refute_ModelFinder_Preproc.box_check :=
  (fn context => fn input => fn output =>
    let
      val expected =
        SOME (refuteBoxReference.reference_box context input)
                     handle Interrupt => raise Interrupt | _ => NONE
      (* Both sides are simplified to a fixed point: the reference leaves the
         beta redex of a coerced lambda binder (a function-typed [LET]
         variable, say) that the shared pass reduces, and one simplification
         pass does not reach a projection of the reduced term. *)
      fun simplified term =
        let val term' = Refute_ModelFinder_Preproc.after_boxing context term
        in if Term.aconv term' term then term else simplified term' end
    in
      box_compared := !box_compared + 1;
      if (case expected of
              SOME e => Term.aconv (simplified e) (simplified output)
            | NONE => false)
      then ()
      else box_disagreed := Parse.term_to_string input :: !box_disagreed
    end)

(* Every preprocessed problem from here on is
   compared with the one the same problem gets when the unfolding asks its
   questions about a constant the way it did before they were answered from
   tables built once (the lookup reference module). *)
val preprocess_compared = ref 0
val preprocess_disagreed = ref ([] : string list)
val _ = Refute_ModelFinder_Preproc.preprocess_check :=
  (fn fresh => fn _ => fn negated => fn result =>
    let
      val reference = fresh ()
      val _ = #lookups reference := refuteLookupReference.scanning reference
      val expected =
        SOME (Refute_ModelFinder_Preproc.preprocess_formulas
                reference negated)
        handle Interrupt => raise Interrupt | _ => NONE
      fun same_terms (left, right) =
        ListPair.allEq (fn (l, r) => Term.aconv l r) (left, right)
    in
      preprocess_compared := !preprocess_compared + 1;
      if (case expected of
              SOME (nondefs, defs, needs, mono, poly, binarize) =>
                (case result of
                     (nondefs', defs', needs', mono', poly', binarize') =>
                       same_terms (nondefs, nondefs') andalso
                       same_terms (defs, defs') andalso
                       same_terms (needs, needs') andalso
                       mono = mono' andalso poly = poly' andalso
                       binarize = binarize')
            | NONE => false)
      then ()
      else preprocess_disagreed :=
             Parse.term_to_string negated :: !preprocess_disagreed
    end)

(* Registered stub backends: their [configured] flag is cleared after the
   test that uses them so they never join a later search. *)
fun stub_cex backend certainty : counterexample =
  {backend = backend, substrate = "stub", certainty = certainty,
   bindings = [], evals = [], cert = NONE, scope = NONE, model = NONE,
   stats = []}

fun stub name weight enabled run : backend =
  {name = name, family = OtherFamily, weight = weight,
   configured = fn () => !enabled,
   requires = AnyGoal, input = MonoInstances,
   certainty_ceiling = fn _ => fn _ => Genuine, run = run, render = NONE}

(* The ceiling a backend races under is a field, so a stub overrides just
   that one and keeps the rest. *)
fun with_ceiling ceiling (b : backend) : backend =
  {name = #name b, family = #family b, weight = #weight b,
   configured = #configured b,
   requires = #requires b, input = #input b,
   certainty_ceiling = ceiling, run = #run b, render = #render b}

fun with_family family (b : backend) : backend =
  {name = #name b, family = family, weight = #weight b,
   configured = #configured b,
   requires = #requires b, input = #input b,
   certainty_ceiling = #certainty_ceiling b, run = #run b,
   render = #render b}

fun with_enabled flags body =
  (app (fn f => f := true) flags;
   Portable.finally (fn () => app (fn f => f := false) flags) body ())

val _ = section "persistent registration APIs"

fun accepted f = (f (); true) handle Feedback.HOL_ERR _ => false
fun rejected f = (f (); false) handle Feedback.HOL_ERR _ => true
fun rejected_with message f =
  (f (); false) handle Feedback.HOL_ERR e => Feedback.message_of e = message

(* Restore only around isolated tests, never as export's rollback scheme. *)
fun registration_context body =
  let val ctxt = Context.snapshot ()
  in Portable.finally (fn () => Context.restore ctxt) body () end

val api_pair_registration =
  {ty = ``:('a, 'b) api_pair``, abs = ``api_pair_abs``,
   rep = ``api_pair_rep``, absrep_thms = [api_pair_bij]}
fun api_small_typedef laws =
  {ty = ``:api_small``, abs = ``api_small_abs``, rep = ``api_small_rep``,
   absrep_thms = laws}
val api_small_registration = api_small_typedef [api_small_bij]
val api_small_codata =
  {tyop = {Thy = "refutePersistentType", Tyop = "api_small"},
   case_const = ``api_small_case``, constructors = [``api_small_cons``],
   witness = (NONE : thm option)}
fun api_stream_registration witness =
  {tyop = {Thy = "refutePersistentType", Tyop = "api_stream"},
   case_const = ``api_stream_CASE``, constructors = [``api_scons``],
   witness = witness}
val api_local_registration =
  {tyop = {Thy = "refutePersistentType", Tyop = "api_local"},
   case_const = ``api_local_case``, constructors = [``api_local_cons``],
   witness = (NONE : thm option)}
val api_local_other_registration =
  {tyop = #tyop api_local_registration,
   constructors = [``api_local_other``],
   case_const = ``api_local_other_case``, witness = (NONE : thm option)}
fun api_quot_registration theorem =
  {qty = ``:api_quot``, rty = ``:bool``, abs = ``api_quot_abs``,
   rep = ``api_quot_rep``, equiv_thm = theorem}

val _ = test "singular exports use structural registration validation"
  (fn () => registration_context (fn () =>
    accepted (fn () => export_typedef api_pair_registration) andalso
    accepted (fn () => export_typedef api_small_registration) andalso
    accepted (fn () => export_codatatype
      (api_stream_registration (SOME api_stream_witness))) andalso
    accepted (fn () => export_codatatype (api_stream_registration NONE))
    andalso accepted (fn () => export_quotient
      (api_quot_registration api_partial_thm)) andalso
    accepted (fn () => export_quotient (api_quot_registration api_equiv))
    andalso rejected (fn () => export_quotient
      (api_quot_registration boolTheory.TRUTH)) andalso
    rejected (fn () => export_quotient (api_quot_registration
      (Drule.ADD_ASSUM boolSyntax.T api_equiv))) andalso
    rejected (fn () => export_codatatype (api_stream_registration
      (SOME (Drule.ADD_ASSUM boolSyntax.T api_stream_witness)))) andalso
    rejected (fn () => export_typedef
      (api_small_typedef [Drule.ADD_ASSUM boolSyntax.T api_small_bij]))
    andalso
    rejected (fn () => export_codatatype
      {tyop = #tyop api_local_registration,
       case_const = ``api_local_case``, constructors = [], witness = NONE})))

val _ = test "export rejects concrete and repeated type arguments"
  (fn () => registration_context (fn () =>
    rejected (fn () => export_typedef
      {ty = ``:('a, 'a) api_pair``,
       abs = ``api_pair_abs : 'a # 'a -> ('a, 'a) api_pair``,
       rep = ``api_pair_rep : ('a, 'a) api_pair -> 'a # 'a``,
       absrep_thms = [api_pair_bij]}) andalso
    rejected (fn () => export_typedef
      {ty = ``:(bool, num) api_pair``,
       abs = ``api_pair_abs : bool # num -> (bool, num) api_pair``,
       rep = ``api_pair_rep : (bool, num) api_pair -> bool # num``,
       absrep_thms = [api_pair_bij]}) andalso
    rejected (fn () => export_registrations [``:(bool, num) api_pair``])))

val _ = test "typedef exports preserve both theorem input forms"
  (fn () => registration_context (fn () =>
    let
      val first = Thm.CONJUNCT1 api_small_bij
      val second = Thm.CONJUNCT2 api_small_bij
      fun export laws = export_typedef (api_small_typedef laws)
    in
      accepted (fn () => export [first, second]) andalso
      accepted (fn () => export [second, first]) andalso
      accepted (fn () => export [Thm.CONJ first second]) andalso
      rejected (fn () => export [first, first])
    end))

val _ = test "selected exports retain registrations and deduplicate"
  (fn () => registration_context (fn () =>
    (register_codatatype api_local_registration;
     accepted (fn () => export_registrations [``:api_local``, ``:api_local``])
     andalso accepted (fn () => export_registrations [``:api_local``])
     andalso accepted (fn () => export_registrations []))))

val _ = test "a retired description is absent in the session"
  (fn () => registration_context (fn () =>
    let
      val case_name = "api_retired_case"
      val _ = Theory.new_constant
        (case_name, type_of (#case_const api_local_registration))
      val _ = export_codatatype
        {tyop = #tyop api_local_registration,
         case_const = Term.prim_mk_const
           {Thy = Theory.current_theory (), Name = case_name},
         constructors = #constructors api_local_registration, witness = NONE}
      val present = accepted (fn () => export_registrations [``:api_local``])
      val _ = Theory.delete_const case_name
      val absent =
        (export_registrations [``:api_local``]; false)
        handle Feedback.HOL_ERR e =>
          String.isSubstring "no exportable description" (Feedback.message_of e)
    in present andalso absent end))

val _ = test "register_codatatype rejects retired symbols"
  (fn () => registration_context (fn () =>
    let
      val case_name = "api_retired_registration_case"
      val _ = Theory.new_constant
        (case_name, type_of (#case_const api_local_registration))
      val case_const = Term.prim_mk_const
        {Thy = Theory.current_theory (), Name = case_name}
      val _ = Theory.delete_const case_name
    in
      rejected_with "registration refers to retired symbols" (fn () =>
        register_codatatype
          {tyop = #tyop api_local_registration, case_const = case_const,
           constructors = #constructors api_local_registration,
           witness = NONE})
    end))

val _ = test "restoring context removes descriptors and replay caches"
  (fn () => registration_context (fn () =>
    let
      val earlier_context = Context.snapshot ()
      val _ = export_codatatype api_local_registration
      val used = accepted (fn () => export_registrations [``:api_local``])
      val _ = Context.restore earlier_context
    in used andalso rejected
      (fn () => export_registrations [``:api_local``]) end))

val _ = test "a failed selected export installs none of its discoveries"
  (fn () => registration_context (fn () =>
    rejected (fn () => export_registrations [``:api_small``, ``:api_local``])
    andalso
    (* Discovery must have stayed in scratch state: after the rejected
       batch, this operator is still available for a codata registration. *)
    accepted (fn () => register_codatatype api_small_codata)))

val _ = test "persistent classification compatibility and Frac replacement"
  (fn () => registration_context (fn () =>
    (export_typedef api_small_registration;
     accepted (fn () => register_typedef api_small_registration) andalso
     rejected (fn () => export_quotient
       {qty = ``:api_small``, rty = ``:num``, abs = ``api_small_abs``,
        rep = ``api_small_rep``, equiv_thm = boolTheory.TRUTH}) andalso
     accepted (fn () => register_frac_type
       {tyop = {Thy = "refutePersistentType", Tyop = "api_small"},
        ersatz = []}) andalso
     rejected (fn () => export_registrations [``:api_small``]) andalso
     rejected (fn () => export_registrations [``:('a, 'b) fmap``]))))

val _ = test "a backend can register but cannot export"
  (fn () => registration_context (fn () =>
    let
      val enabled = ref false
      val rejected_export = ref false
      val registered = ref false
      fun run _ _ =
        (rejected_export := rejected (fn () =>
           export_codatatype api_local_registration);
         registered := accepted (fn () =>
           register_codatatype api_local_registration);
         Unknown [])
      val _ = register_backend
        (stub "selftest-export-environment" ~100 enabled run)
      val _ = with_enabled [enabled] (fn () =>
        refute (default_config |> only
          [RegisteredBackend "selftest-export-environment"] |> quiet) ``T``)
    in !rejected_export andalso !registered end))

val _ = mf_test "generic exported typedef works at two concrete instances"
  (fn () => registration_context (fn () =>
    (export_typedef api_pair_registration;
     genuine (refute (mf |> upd_card
       [(SOME ``:(bool, bool) api_pair``, [4]), (NONE, [2])])
       ``(x : (bool, bool) api_pair) = y``) andalso
     genuine (refute (mf |> upd_card
       [(SOME ``:(bool, num) api_pair``, [4]), (NONE, [2])])
       ``(x : (bool, num) api_pair) = y``))))

val _ = test "export under a context pin is rejected without residue"
  (fn () => registration_context (fn () =>
    Context.with_context (Context.snapshot ()) (fn () =>
      rejected (fn () => export_codatatype api_local_registration)) ()
    andalso rejected (fn () => export_registrations [``:api_local``])))

val _ = mf_test "a tactic captured before export keeps the earlier context"
  (fn () => registration_context (fn () =>
    let
      val earlier = Context.snapshot ()
      val _ = export_codatatype api_local_registration
      val goal = ([], ``api_local_case (api_local_cons s) (\_. T)``)
      val cfg = mf |> upd_card [(NONE, [1, 2])]
        |> upd_user_axioms (SOME false)
      fun holds expectation ctxt =
        accepted (fn () => ignore
          (REFUTE_CONFIG_TAC (cfg |> upd_expect expectation) goal ctxt))
      val captured = holds ExpectPotential earlier
      val current = holds ExpectUnknown (Context.snapshot ()) orelse
        holds ExpectNone (Context.snapshot ())
      (* The live lookup prepared a replay cache; restore must remove it
         together with the later descriptor. *)
      val _ = Context.restore earlier
    in
      captured andalso current andalso
      holds ExpectPotential (Context.snapshot ())
    end))

val _ = mf_test "re-exporting an earlier description replaces a later one"
  (fn () => registration_context (fn () =>
    let
      val _ = export_codatatype api_local_registration
      val _ = export_codatatype api_local_other_registration
      val _ = export_codatatype api_local_registration
      val cfg = mf |> upd_card [(NONE, [1, 2])]
        |> upd_user_axioms (SOME false)
    in
      not (is_cex (refute cfg ``api_local_case (api_local_cons s) (\_. T)``))
      andalso is_cex (refute cfg
        ``api_local_other_case (api_local_other s) (\_. T)``)
    end))

val _ = mf_test "a stale worker cache cannot overwrite a later registration"
  (fn () => registration_context (fn () =>
    let
      val _ = export_codatatype api_local_registration
      val mutex = Mutex.mutex ()
      val signal = ConditionVar.conditionVar ()
      val entered = ref false
      val released = ref false
      val finished = ref false
      val result = ref NONE
      fun sync f = Multithreading.synchronized "registration cache test"
        mutex f
      fun display tm =
        (sync (fn () =>
          let
            val _ = entered := true
            val _ = ConditionVar.broadcast signal
            fun wait () = if !released then ()
              else (ConditionVar.wait (signal, mutex); wait ())
          in wait () end);
         tm)
      val _ = register_term_postprocessor ``:api_local`` display
      val cfg = mf |> upd_card [(NONE, [1, 2])]
        |> upd_user_axioms (SOME false)
      val worker = Standard_Thread.fork
        {name = "registration cache worker", stack_limit = NONE,
         interrupts = false}
        (fn () =>
          let val outcome = Exn.capture
                (fn () => refute cfg
                  ``(s : api_local) <> api_local_cons s``) ()
          in sync (fn () =>
               (result := SOME outcome; finished := true;
                ConditionVar.broadcast signal)) end)
      val prepared = sync (fn () =>
        let fun wait () = if !entered orelse !finished then !entered
              else (ConditionVar.wait (signal, mutex); wait ())
        in wait () end)
      val replacement = Exn.capture (fn () =>
        register_codatatype api_local_other_registration) ()
      val _ = sync (fn () =>
        (released := true; ConditionVar.broadcast signal))
      val _ = Standard_Thread.join worker
      val _ = Exn.release replacement
      val outcome = Exn.release (valOf (!result))
    in
      prepared andalso is_cex outcome andalso
      not (is_cex (refute cfg
        ``api_local_other_case (api_local_other s) (\_. T)``)) andalso
      is_cex (refute cfg ``api_local_case (api_local_cons s) (\_. T)``)
    end))

(* ------------------------------------------------------------------- *)
(* Theories                                                            *)
(* ------------------------------------------------------------------- *)

val _ = section "theory ancestry"

val same_string_set : string list -> string list -> bool = Lib.set_eq

(* Ancestry is user-visible: a descendant theory inherits it.  [sorting] is
   declared but is not a computed parent -- [finite_map] already ancestors
   it, so HOL4's minimal-parent computation folds it in there.  [listRange]
   is one because the offset-interval rewrites are stated over
   [listRangeLHI]/[listRangeINC], [finite_set] because the finite-set
   chain theorems are stated over it, and [path] because the
   model-finder clauses for [first] and the lazy-list destructors restate
   its theorems and [llist]'s ([llist], like [sorting], is folded into a
   parent's ancestry). *)
fun refute_ancestry_is_exact () =
  same_string_set (Theory.parents "refute")
    ["words", "frac", "finite_map", "finite_set", "listRange", "path"]

val _ = test_msg "refuteTheory has exactly its declared parents"
  refute_ancestry_is_exact (fn () =>
    "refute parents: " ^ String.concatWith ", " (Theory.parents "refute"))

(* ------------------------------------------------------------------- *)
(* Facade and tactics                                                  *)
(* ------------------------------------------------------------------- *)

val _ = section "facade"

val arith = ``(x : num) - y + y = x``

val _ = test "quickcheck refutes arithmetic" (fn () =>
  is_cex (quickcheck arith))

val _ = test "refute_with applies updates" (fn () =>
  is_cex (refute_with [only [Random], quiet] arith))

val _ = raises_holerr "unmet expectation raises from Refute.expect"
  (fn () => refute (exhaustive |> upd_expect ExpectNone) arith)
  (SOME "Refute", SOME "expect", NONE)

val _ = test "expectation met is silent" (fn () =>
  is_cex (refute (exhaustive |> upd_expect ExpectCex) arith) andalso
  refute (exhaustive |> upd_expect ExpectNone) ``T`` == NoCounterexample)

val _ = test "parallel search refutes" (fn () =>
  is_cex (refute (exhaustive |> upd_sequential false) arith))

val _ = test "refute_goal honours assumptions; no_assms drops them"
  (fn () =>
    let val g = ([``b : bool``], ``b : bool``) in
      refute_goal exhaustive g == NoCounterexample andalso
      is_cex (refute_goal (exhaustive |> upd_no_assms true) g)
    end)

fun same_goal ((asl1, c1), (asl2, c2)) =
  Term.aconv c1 c2 andalso ListPair.allEq (Lib.uncurry Term.aconv) (asl1, asl2)

fun tactic_keeps tac g =
  case runtac tac g of ([g'], _) => same_goal (g, g') | _ => false

val _ = test "REFUTE_TAC leaves a refutable goal unchanged" (fn () =>
  tactic_keeps REFUTE_TAC ([``0 < (x : num)``], arith))

val _ = test "REFUTE_TAC leaves an inconclusive goal unchanged" (fn () =>
  tactic_keeps REFUTE_TAC ([], ``(x : ind) = x``))

val _ = test "preset tactics leave the goal unchanged" (fn () =>
  tactic_keeps QUICKCHECK_TAC ([], ``T``) andalso
  tactic_keeps NARROWING_TAC ([], ``T``) andalso
  tactic_keeps MODEL_REFUTE_TAC ([``T``], ``F``) andalso
  tactic_keeps (REFUTE_TAC_WITH [only [Random], upd_size 2])
    ([], arith))

val _ = test "REFUTE_TAC reads the stored configuration at application"
  (fn () =>
  let
    fun body () =
      (ignore (runtac REFUTE_TAC ([], arith)); false)
      handle Feedback.HOL_ERR e => Feedback.top_function_of e = "expect"
  in
    with_config (exhaustive |> upd_expect ExpectNone) body ()
  end)

val _ = test "REFUTE_TAC reads the configuration of its own context"
  (fn () =>
  let
    val ctxt =
      with_config (exhaustive |> upd_expect ExpectNone) Context.snapshot ()
  in
    (ignore (REFUTE_TAC ([], arith) ctxt); false)
    handle Feedback.HOL_ERR e => Feedback.top_function_of e = "expect"
  end)

val _ = raises_holerr "REFUTE_CONFIG_TAC honours the given expectation"
  (fn () => runtac
              (REFUTE_CONFIG_TAC (exhaustive |> upd_expect ExpectUnknown))
              ([``T``], ``F``))
  (SOME "Refute", SOME "expect", NONE)

val _ = test "current_config applies updates left to right" (fn () =>
  let
    val cfg = current_config [only [Exhaustive], upd_size 2, upd_size 7,
                              upd_quiet true]
  in
    #size (#qc cfg) = 7 andalso #quiet cfg andalso
    #backends cfg = SOME ["exhaustive"]
  end)

val _ = raises_holerr "empty backend selection is rejected"
  (fn () => upd_search (Only []) default_config)
  (SOME "Refute", SOME "upd_search", NONE)

(* A zero-instance configuration was admitted and then reported as a bare
   Unknown ["search space not exhausted"], never saying nothing was searched. *)
val _ = raises_holerr "an empty default_type is rejected"
  (fn () => default_config |> upd_finite_types false |> upd_default_type [])
  (SOME "Refute_Core", SOME "validate_qc_config",
   SOME "default_type: must be nonempty")

val _ = test "unknown reasons carry the backend name" (fn () =>
  let
    val enabled = ref false
    val _ = register_backend
      (stub "selftest-reason" ~100 enabled (fn _ => fn _ => Unknown ["pin"]))
  in
    with_enabled [enabled] (fn () =>
      refute (default_config |> only [RegisteredBackend "selftest-reason"]
                |> quiet) ``T``)
    == Unknown ["selftest-reason: pin"]
  end)

val _ = test "re-registering a backend name replaces it" (fn () =>
  let
    val enabled = ref false
    fun answer s = stub "selftest-replace" ~100 enabled
                     (fn _ => fn _ => Unknown [s])
    val _ = register_backend (answer "first")
    val _ = register_backend (answer "second")
  in
    with_enabled [enabled] (fn () =>
      refute (default_config |> only [RegisteredBackend "selftest-replace"]
                |> quiet) ``T``)
    == Unknown ["selftest-replace: second"]
  end)

val _ = test "QuickcheckBackends selects by backend family" (fn () =>
  let
    val enabled = ref false
    fun none _ _ = Unknown []
    val _ = register_backend (with_family QuickcheckFamily
      (stub "selftest-qc-family" ~100 enabled none))
    val _ = register_backend (stub "selftest-other-family" ~100 enabled none)
    val sort = Listsort.sort String.compare
  in
    Option.map sort (#backends (upd_search QuickcheckBackends default_config))
    = SOME ["exhaustive", "narrowing", "random", "selftest-qc-family"]
  end)

(* The live registry has moved the backend out of the family since the
   tactic's context was captured; reading it would skip the backend. *)
val _ = test "QUICKCHECK_TAC takes its backends from its context" (fn () =>
  let
    val enabled = ref false
    val runs = ref 0
    val probe = stub "selftest-qc-context" ~100 enabled
      (fn _ => fn _ => (runs := !runs + 1; Unknown []))
    val _ = register_backend (with_family QuickcheckFamily probe)
    (* Sequential, so the probe runs first by weight. *)
    val ctxt = with_config (default_config |> upd_sequential true |> quiet)
      Context.snapshot ()
    val _ = register_backend probe
  in
    with_enabled [enabled]
      (fn () => ignore (QUICKCHECK_TAC ([], ``T``) ctxt));
    !runs = 1
  end)

(* A datatype defined after the tactic's context was captured is absent
   from that context's TypeBase, so its constructors are not executable. *)
val before_ctx_late = Context.snapshot ()
val _ = Datatype.Datatype `ctx_late = CtxLateA | CtxLateB`
val _ = test "tactics read datatypes from their own context" (fn () =>
  let
    val goal = ([], ``!x. x = CtxLateA``)
    fun finds ctxt =
      (ignore (REFUTE_CONFIG_TAC (exhaustive |> upd_expect ExpectCex)
                 goal ctxt);
       true)
      handle HOL_ERR e =>
        if Feedback.top_function_of e = "expect" then false
        else raise HOL_ERR e
  in
    finds (Context.snapshot ()) andalso not (finds before_ctx_late)
  end)

val _ = test "preset tactics never run a registered backend" (fn () =>
  let
    val enabled = ref false
    val runs = ref 0
    val _ = register_backend (stub "selftest-probe" ~100 enabled
      (fn _ => fn _ => (runs := !runs + 1; Unknown [])))
    fun count tac = (runs := 0; ignore (runtac tac ([], ``T``)); !runs)
  in
    with_enabled [enabled] (fn () =>
      count QUICKCHECK_TAC = 0 andalso count NARROWING_TAC = 0 andalso
      count MODEL_REFUTE_TAC = 0 andalso
      count (REFUTE_CONFIG_TAC
               (default_config |> quiet
                  |> only [RegisteredBackend "selftest-probe"])) = 1)
  end)

val _ = test "quiet suppresses all output" (fn () =>
  let
    val (_, text) = capture 1 (fn () => refute (exhaustive) arith)
  in
    text = ""
  end)

val _ = test "quiet restores the output state after an exception" (fn () =>
  HOLFlags.with_traces [("Refute.trace", 4)] (fn () =>
    ((ignore (refute (exhaustive |> upd_expect ExpectNone) arith); false)
     handle HOL_ERR _ => HOLFlags.current_trace "Refute.trace" = 4)) ())

val _ = test "polymorphic goals never get a QC-only NoCounterexample"
  (fn () =>
    refute exhaustive ``T`` == NoCounterexample andalso
    not_refuted (refute exhaustive ``(x : 'a) = x``) andalso
    refute exhaustive ``(x : 'a) = x`` =/= NoCounterexample)

(* try_refute: quiet, sequential, seeded, returns the backend that hit. *)
val _ = test "try_refute reports a hit and a miss" (fn () =>
  (case try_refute default_config ([], arith) of
       SOME (backend, Counterexample _) =>
         Lib.mem backend ["exhaustive", "random", "narrowing", "kodkod"]
     | _ => false) andalso
  not (Option.isSome (try_refute default_config ([], ``T``))))

val _ = test "try_refute is quiet and deterministic" (fn () =>
  let
    val (r1, text) = capture 1 (fn () => try_refute default_config ([], arith))
    val r2 = try_refute default_config ([], arith)
  in
    text = "" andalso
    (case (r1, r2) of
         (SOME (b1, Counterexample (c1 :: _)),
          SOME (b2, Counterexample (c2 :: _))) =>
           b1 = b2 andalso
           ListPair.allEq (fn ((v, x), (w, y)) =>
             Term.aconv v w andalso Term.aconv x y)
             (#bindings c1, #bindings c2)
       | _ => false)
  end)

(* ------------------------------------------------------------------- *)
(* Configuration                                                       *)
(* ------------------------------------------------------------------- *)

val _ = section "configuration"

val _ = test "show_config prints every field" (fn () =>
  let
    val expected = String.concatWith "\n" [
      "timeout = 10.0", "backend_timeouts = []",
      "backends = NONE", "sequential = false",
      "genuine_only = false", "abort_potential = false", "quiet = true",
      "no_assms = false", "evals = 0 terms", "expect = NoExpectation",
      "max_counterexamples = 1", "tag = ", "widths = [1, 2, 3, 4]",
      "size = 10", "size_mode = IterativeDeepening", "iterations = 100",
      "depth = 10", "max_steps = 1000000", "finite_types = true",
      "finite_type_size = 3",
      "default_type = :num", "instantiate = []", "substrate = Auto",
      "seed = NONE", "allow_existentials = true", "finite_functions = true",
      "certify = false", "smart_quantifier = true",
      "smart_generators = true", "optimise_equality = true",
      "reorder_premises = true", "use_subtype = false",
      "allow_function_inversion = false",
      "mf.card = [NONE => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]",
      "mf.card_mode = IterativeDeepening", "mf.max = [NONE => [~1]]",
      "mf.mono = [NONE => NONE]", "mf.wf = [NONE => NONE]",
      "mf.sat_solver = smart", "mf.batch_size = 50", "mf.falsify = true",
      "mf.user_axioms = NONE", "mf.destroy_constrs = true",
      "mf.total_consts = NONE", "mf.peephole_optim = true",
      "mf.datatype_sym_break = 5", "mf.kodkod_sym_break = 15",
      "mf.max_potential = 1", "mf.max_genuine = 1",
      "mf.atoms = [NONE => []]", "mf.format = [NONE => [1]]",
      "mf.show_types = false", "mf.show_skolems = true",
      "mf.show_consts = false", "mf.debug = false", "mf.overlord = false",
      "mf.max_threads = 0", "mf.max_file_size = 1024",
      "mf.tac_timeout = 0.5", "mf.specialize = true",
      "mf.box = [NONE => NONE]", "mf.binary_ints = NONE",
      "mf.bits = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]",
      "mf.star_linear_preds = true",
      "mf.iter = [NONE => [0, 1, 2, 4, 8, 12, 16, 20, 24, 28]]",
      "mf.bisim_depth = [9]", "mf.finitize = [NONE => NONE]",
      "mf.whack = []", "mf.need = NONE", "mf.merge_type_vars = false"] ^ "\n"
    val (_, text) =
      with_config (upd_quiet true (upd_certify false default_config))
        (Lib.with_flag (Feedback.MESG_to_string, fn text => text)
          (fn () => capture 1 show_config)) ()
  in
    text = expected
  end)

val _ = test "bound updaters select the bound mode" (fn () =>
  #size_mode (#qc default_config) = IterativeDeepening andalso
  #size_mode (#qc (upd_size 10 default_config)) = FixedBound andalso
  #size_mode (#qc (upd_iterative_size 12 (upd_size 10 default_config)))
    = IterativeDeepening andalso
  #card_mode (#mf (upd_card [(NONE, [2])] default_config)) = FixedBound
  andalso
  #card_mode (#mf (upd_iterative_card [(NONE, [1, 2, 3])] default_config))
    = IterativeDeepening)

val _ = test "upd_card without a fallback row adds one" (fn () =>
  List.exists (fn (k, _) => not (Option.isSome k))
    (#card (#mf (upd_card [(SOME ``:num``, [2])] default_config))))

val _ = test "malformed updates are rejected with a message" (fn () =>
  let
    fun rejected (f, message) =
      (ignore (f ()); false)
      handle Feedback.HOL_ERR e => Feedback.message_of e = message
    val leaf = SOME ``ZooLeaf 0``
    val rows = [
      (fn () => upd_max [(leaf, [1])] default_config,
       "max: row key must be a constant or variable; got: ZooLeaf 0"),
      (fn () => upd_wf [(leaf, SOME true)] default_config,
       "wf: row key must be a constant or variable; got: ZooLeaf 0"),
      (fn () => upd_iter [(leaf, [1])] default_config,
       "iter: row key must be a constant or variable; got: ZooLeaf 0"),
      (fn () => upd_max_file_size 0 default_config,
       "max_file_size: must be at least 1 MiB; got 0"),
      (fn () => upd_max_file_size ~1 default_config,
       "max_file_size: must be at least 1 MiB; got ~1"),
      (fn () => upd_max_genuine 0 default_config,
       "max_genuine: must be at least 1"),
      (fn () => upd_max_potential ~1 default_config,
       "max_potential: must not be negative"),
      (fn () => upd_bits [0] default_config,
       "bits: values must lie between 1 and 31"),
      (fn () => upd_bits [32] default_config,
       "bits: values must lie between 1 and 31"),
      (fn () => upd_iter [] default_config,
       "iter: rows must contain values with a representable successor"),
      (fn () => upd_iter [(NONE, [~1])] default_config,
       "iter: rows must contain values with a representable successor"),
      (fn () => upd_bisim_depth [] default_config,
       "bisim_depth: values must be -1 or have a representable successor"),
      (fn () => upd_bisim_depth [~2] default_config,
       "bisim_depth: values must be -1 or have a representable successor"),
      (fn () => upd_default_type [] default_config,
       "default_type: must be nonempty")]
    fun raises f = (ignore (f ()); false) handle Feedback.HOL_ERR _ => true
  in
    List.all rejected rows andalso
    raises (fn () => upd_iterative_size 0 default_config) andalso
    raises (fn () => upd_iterative_card [(NONE, [1, 3])] default_config)
    andalso
    raises (fn () => upd_iterative_card [(NONE, [1, 2, 2])] default_config)
  end)

(* ------------------------------------------------------------------- *)
(* Registered backends: dispatch, admission, racing                    *)
(* ------------------------------------------------------------------- *)

val _ = section "registered backends"

val _ = test "backend input form selects instances or the original"
  (fn () =>
    let
      val enabled = ref false
      val mono_seen = ref ([] : instance list)
      val poly_seen = ref ([] : instance list)
      val _ = register_backend
        {name = "selftest-input-mono", family = OtherFamily, weight = ~94,
         configured = fn () => !enabled, requires = AnyGoal,
         input = MonoInstances,
         certainty_ceiling = fn _ => fn _ => Genuine,
         run = fn _ => fn insts => (mono_seen := insts; Unknown []),
         render = NONE}
      val _ = register_backend
        {name = "selftest-input-poly", family = OtherFamily, weight = ~93,
         configured = fn () => !enabled, requires = AnyGoal,
         input = PolyOriginal,
         certainty_ceiling = fn _ => fn _ => Genuine,
         run = fn _ => fn insts => (poly_seen := insts; Unknown []),
         render = NONE}
      val cfg = default_config |> quiet |> upd_sequential true
        |> upd_finite_type_size 3
        |> only [RegisteredBackend "selftest-input-mono",
                 RegisteredBackend "selftest-input-poly"]
      val poly_goal = ``p (x : 'a) /\ q (y : 'b)``
    in
      with_enabled [enabled] (fn () =>
        (ignore (refute cfg poly_goal);
         length (!mono_seen) = 3 andalso
         (case !poly_seen of
              [inst] => Term.aconv (#original inst) poly_goal andalso
                        length (Term.type_vars_in_term (#goal inst)) = 2
            | _ => false)))
    end)

val _ = test "Only runs backends in caller order, once per name" (fn () =>
  let
    val enabled = ref false
    val seen = ref ([] : string list)
    fun backend name weight = register_backend (stub name weight enabled
      (fn _ => fn _ => (seen := !seen @ [name]; Unknown [])))
    val _ = backend "selftest-order-low" ~90
    val _ = backend "selftest-order-high" ~80
  in
    with_enabled [enabled] (fn () =>
      (ignore (refute (default_config |> quiet |> upd_sequential true
        |> only [RegisteredBackend "selftest-order-high",
                 RegisteredBackend "selftest-order-low",
                 RegisteredBackend "selftest-order-high"]) ``T``);
       !seen = ["selftest-order-high", "selftest-order-low"]))
  end)

val _ = test "backends run concurrently unless sequential" (fn () =>
  let
    val enabled = ref false
    val mutex = Mutex.mutex ()
    val cond = ConditionVar.conditionVar ()
    val parties = ref 2
    val window = ref 1.0
    val inside = ref 0
    val peak = ref 0
    val arrived = ref 0
    val released = ref false
    (* Arrival of the [parties]th backend releases the barrier.  Concurrently
       that is all three, so the pin is decided by the meeting itself and
       [window] only keeps a lost meeting from wedging the run.  Sequentially
       a second arrival is already the regression, so there [window] is the
       waiting-for-nobody span whose expiry is the pass. *)
    fun barrier () =
      let
        val _ = Mutex.lock mutex
        val _ = inside := !inside + 1
        val _ = arrived := !arrived + 1
        val _ = if !inside > !peak then peak := !inside else ()
        val _ = if !inside >= !parties then released := true else ()
        val deadline = Time.+ (Time.now (), Time.fromReal (!window))
        fun wait () =
          if !released orelse Time.>= (Time.now (), deadline) then ()
          else (ignore (ConditionVar.waitUntil (cond, mutex, deadline));
                wait ())
      in
        wait ();
        ConditionVar.broadcast cond;
        inside := !inside - 1;
        Mutex.unlock mutex
      end
    val names = ["selftest-barrier-a", "selftest-barrier-b",
                 "selftest-barrier-c"]
    val _ = app (fn n => register_backend (stub n ~90 enabled
                  (fn _ => fn _ => (barrier (); Unknown [])))) names
    fun run sequential =
      (inside := 0; peak := 0; arrived := 0; released := false;
       parties := (if sequential then 2 else length names);
       window := (if sequential then 1.0 else 10.0);
       ignore (refute (default_config |> quiet
                         |> only (map RegisteredBackend names)
                         |> upd_sequential sequential |> upd_timeout 10.0)
                      ``T``);
       (!peak, !arrived))
  in
    with_enabled [enabled] (fn () =>
      with_global_thread_count 1 (fn () =>
        run false = (3, 3) andalso run true = (1, 3)))
  end)

val _ = test "admission is bounded by the timeout" (fn () =>
  let
    val enabled = ref false
    val _ = register_backend
      {name = "selftest-slow-admission", family = OtherFamily, weight = ~80,
       configured = fn () => !enabled,
       requires = ExecutableGoalUnless (fn _ => fn _ =>
         (OS.Process.sleep (Time.fromReal 1.0); true)),
       input = MonoInstances, certainty_ceiling = fn _ => fn _ => Genuine,
       run = fn _ => fn _ => Unknown ["ran"], render = NONE}
  in
    with_enabled [enabled] (fn () =>
      refute (default_config |> quiet |> upd_timeout 0.3
                |> only [RegisteredBackend "selftest-slow-admission"])
             ``q (!n : num. n = 0)``)
    == Unknown ["selftest-slow-admission admission timed out"]
  end)

(* No call-wide deadline: each backend's admission and its run have
   clocks of their own.  The stubs read the clock their run was given,
   so no verdict waits on a timer: a clock's start and its budget (from
   its start to its deadline) are exact. *)
fun run_clock cfg name =
  let val context = Refute_Core.search_context_for cfg name
  in (#started context, Time.- (#deadline context (), #started context)) end

(* The slow backend's admission, and in sequential mode its run, end
   before the other backend's run starts.  Under one deadline for the
   call, the other's clock had started with the call (parallel) or held
   half of what was left (sequential). *)
val _ = test "a slow backend does not shorten another's limit" (fn () =>
  let
    val enabled = ref false
    val admitted = ref (NONE : Time.time option)
    val ran = ref (NONE : Time.time option)
    val clock = ref (NONE : (Time.time * Time.time) option)
    fun nap_until stamp =
      (OS.Process.sleep (Time.fromReal 0.2); stamp := SOME (Time.now ()))
    val _ = register_backend
      {name = "selftest-clock-slow", family = OtherFamily, weight = ~70,
       configured = fn () => !enabled,
       requires = ExecutableGoalUnless (fn _ => fn _ =>
         (nap_until admitted; true)),
       input = MonoInstances, certainty_ceiling = fn _ => fn _ => Genuine,
       run = fn _ => fn _ => (nap_until ran; Unknown ["slept"]),
       render = NONE}
    val _ = register_backend (stub "selftest-clock-fresh" ~71 enabled
      (fn cfg => fn _ =>
        (clock := SOME (run_clock cfg "selftest-clock-fresh"); Unknown [])))
    val whole = Time.fromReal 45.0
    (* The fresh backend's clock started after [stamp] (the slow
       backend's admission or its run) and holds its whole limit. *)
    fun fresh_clock_after stamp sequential =
      (admitted := NONE; ran := NONE; clock := NONE;
       ignore (refute (default_config |> quiet |> upd_timeout 60.0
                         |> upd_backend_timeout "selftest-clock-fresh" 45.0
                         |> upd_sequential sequential
                         |> only [RegisteredBackend "selftest-clock-slow",
                                  RegisteredBackend "selftest-clock-fresh"])
                      ``q (!n : num. n = 0)``);
       case (!stamp, !clock) of
           (SOME stamped, SOME (started, budget)) =>
             Time.>= (started, stamped) andalso budget = whole
         | _ => false)
  in
    with_enabled [enabled] (fn () =>
      fresh_clock_after admitted false andalso fresh_clock_after ran true)
  end)

(* The short backend waits on a variable nothing ever changes, so only
   its timer ends it; the other answers at once under the shared limit.
   That the timer holds the short backend's own limit is the clock test
   above; no verdict reads the wall clock. *)
val _ = test "a backend's own limit ends its run" (fn () =>
  let
    val enabled = ref false
    val never = Synchronized.var "backend limit test" ()
    val _ = register_backend (stub "selftest-limit-short" ~66 enabled
      (fn _ => fn _ =>
        (Synchronized.guarded_access never (fn _ => NONE);
         Unknown ["returned"])))
    val _ = register_backend (stub "selftest-limit-other" ~65 enabled
      (fn _ => fn _ => Unknown ["answered"]))
    fun outcome sequential =
      refute (default_config |> quiet |> upd_timeout 600.0
                |> upd_backend_timeout "selftest-limit-short" 3.0
                |> upd_sequential sequential
                |> only [RegisteredBackend "selftest-limit-short",
                         RegisteredBackend "selftest-limit-other"])
             ``T``
    val expected =
      Unknown ["selftest-limit-short: selftest-limit-short timed out",
               "selftest-limit-other: answered"]
  in
    with_enabled [enabled] (fn () =>
      outcome false == expected andalso outcome true == expected)
  end)

(* A backend that polls its clock and stops on its own at the deadline
   ran out its limit as surely as one the timer interrupts.  This one
   takes interrupts only where it handles them (synchronously, at its
   test and its sleep), and returns once it has absorbed the timer's one
   interrupt and its clock says the deadline has passed, so the call
   always sees it return normally: "stopped" shows the reason is
   run_backend's, not the timer handler's.  Its 2 s limit leaves the stub
   time to turn interrupts synchronous before the timer fires; it gives
   up waiting after 30 s, so a timer that never fires fails the test
   instead of hanging it. *)
val _ = test "a backend stopping at its own deadline reports it timed out"
  (fn () =>
  let
    val enabled = ref false
    fun wait_out cfg =
      let
        val attributes = Thread.getAttributes ()
        val absorbed = ref false
        val give_up = Time.+ (Time.now (), Time.fromReal 30.0)
        fun wait () =
          if !absorbed andalso
             Refute_Core.search_expired cfg "selftest-limit-poll"
          then "stopped"
          else if Time.> (Time.now (), give_up) then
            "no interrupt within 30 s"
          else (((Thread.testInterrupt ();
                  OS.Process.sleep (Time.fromReal 0.05))
                 handle Interrupt => absorbed := true);
                wait ())
      in
        Thread.setAttributes [Thread.InterruptState Thread.InterruptSynch];
        Portable.finally (fn () => Thread.setAttributes attributes) wait ()
      end
    val _ = register_backend (stub "selftest-limit-poll" ~64 enabled
      (fn cfg => fn _ => Unknown [wait_out cfg]))
  in
    with_enabled [enabled] (fn () =>
      let
        val outcome =
          refute (default_config |> quiet |> upd_timeout 2.0
                    |> only [RegisteredBackend "selftest-limit-poll"])
                 ``T``
      in
        unknown_with "stopped" outcome andalso
        unknown_with "selftest-limit-poll timed out" outcome
      end)
  end)

(* A backend's clock stops while it waits for another's work and runs on
   after it: this one waits 3 s off its 10 s clock, which moves its
   deadline by the wait, then runs until its limit interrupts it.  The
   limit is long enough that a slow machine reaches the wait before the
   clock runs out.  The wait is measured, since a sleep can end early. *)
val _ = test "a backend's clock stops while it waits, and runs out after"
  (fn () =>
  let
    val enabled = ref false
    val moved = ref false
    val interrupted = ref false
    fun run _ _ =
      let
        val context =
          Refute_Core.search_context_for default_config "selftest-off-clock"
        val deadline = #deadline context ()
        val started = Time.now ()
        val slept = Refute_Core.off_the_clock (fn () =>
          let val start = Time.now ()
          in OS.Process.sleep (Time.fromReal 3.0); Time.- (Time.now (), start)
          end)
      in
        (let
           val waited = Time.- (Time.now (), started)
           val shift = Time.- (#deadline context (), deadline)
         in
           moved := (Time.>= (shift, slept) andalso
                     Time.<= (shift, waited));
           OS.Process.sleep (Time.fromReal 30.0);
           Unknown ["no interrupt within 30 s"]
         end)
        handle Interrupt => (interrupted := true; raise Interrupt)
      end
    val _ = register_backend (stub "selftest-off-clock" ~68 enabled run)
  in
    with_enabled [enabled] (fn () =>
      unknown_with "selftest-off-clock timed out"
        (refute (default_config |> quiet |> upd_timeout 10.0
                   |> only [RegisteredBackend "selftest-off-clock"]) ``T``)
      andalso
      (!moved andalso !interrupted orelse
       (print ("moved " ^ Bool.toString (!moved) ^ ", interrupted " ^
               Bool.toString (!interrupted) ^ "\n"); false)))
  end)

(* Interrupting the caller ends the waits off their clocks of backends
   running in the call's pool: each wait would last 60 s, and their clocks
   never run out while they last. *)
val _ = test "interrupting the caller reaches backends waiting off their clocks"
  (fn () =>
  let
    val enabled = ref false
    val waiting = Synchronized.var "selftest waiting" (0, false)
    val interrupted = Synchronized.var "selftest interrupted" 0
    fun run _ _ =
      (Refute_Core.off_the_clock (fn () =>
         (Synchronized.change waiting (fn (n, ended) => (n + 1, ended));
          OS.Process.sleep (Time.fromReal 60.0))
         handle Interrupt =>
           (Synchronized.change interrupted (fn n => n + 1);
            raise Interrupt));
       Unknown ["the wait ended"])
    val _ = register_backend (stub "selftest-off-clock-wait" ~69 enabled run)
    val _ = register_backend (stub "selftest-off-clock-wait-2" ~72 enabled run)
    val cfg = default_config |> quiet |> upd_timeout 2.0
      |> upd_sequential false
      |> only [RegisteredBackend "selftest-off-clock-wait",
               RegisteredBackend "selftest-off-clock-wait-2"]
    val caller_result = ref false
    fun call () =
      Portable.finally
        (fn () => Synchronized.change waiting (fn (n, _) => (n, true)))
        (fn () => caller_result := ((ignore (refute cfg ``T``); false)
                                    handle Interrupt => true)) ()
  in
    with_enabled [enabled] (fn () =>
      let
        val caller = Standard_Thread.fork
          {name = "selftest caller", stack_limit = NONE, interrupts = false}
          (fn () => Thread_Attributes.with_attributes
            Thread_Attributes.private_interrupts (fn _ => call ()))
        val both = Synchronized.guarded_access waiting
          (fn (n, ended) =>
             if n >= 2 orelse ended then SOME (n >= 2, (n, ended)) else NONE)
        val _ = if both then Standard_Thread.interrupt_unsynchronized caller
                else ()
        val _ = Standard_Thread.join caller
      in
        both andalso !caller_result andalso
        Synchronized.value interrupted = 2
      end)
  end)

val _ = test "upd_timeout clears every backend's own limit" (fn () =>
  let
    val cfg = default_config |> upd_backend_timeout "selftest-limit-own" 0.5
      |> upd_timeout 20.0
  in
    null (#backend_timeouts cfg) andalso Real.== (#timeout cfg, 20.0)
  end)

val _ = test "admission errors are reported in registry order" (fn () =>
  let
    val enabled = ref false
    fun failing name delay = register_backend
      {name = name, family = OtherFamily, weight = ~79,
       configured = fn () => !enabled,
       requires = ExecutableGoalUnless (fn _ => fn _ =>
         (OS.Process.sleep (Time.fromReal delay); raise Fail (name ^ " boom"))),
       input = MonoInstances, certainty_ceiling = fn _ => fn _ => Genuine,
       run = fn _ => fn _ => Unknown ["ran"], render = NONE}
    val _ = failing "selftest-admission-alpha" 0.3
    val _ = failing "selftest-admission-beta" 0.0
  in
    case with_enabled [enabled] (fn () =>
      refute (default_config |> quiet |> upd_timeout 10.0
                |> upd_sequential false
                |> only [RegisteredBackend "selftest-admission-alpha",
                         RegisteredBackend "selftest-admission-beta"])
             ``q (!n : num. n = 0)``) of
        Unknown [alpha, beta] =>
          String.isSubstring "selftest-admission-alpha boom" alpha andalso
          String.isSubstring "selftest-admission-beta boom" beta
      | _ => false
  end)

(* A backend's certainty ceiling is computed in its admission, on its
   clock: a slow one costs only its own backend. *)
val _ = test "a slow certainty ceiling excludes only its backend" (fn () =>
  let
    val enabled = ref false
    val _ = register_backend
      (with_ceiling (fn _ => fn _ =>
         (OS.Process.sleep (Time.fromReal 5.0); Genuine))
       (stub "selftest-ceiling-slow" ~63 enabled
          (fn _ => fn _ => Unknown ["ran"])))
    val _ = register_backend (stub "selftest-ceiling-fast" ~62 enabled
      (fn _ => fn _ => Unknown ["ran"]))
    fun outcome sequential =
      refute (default_config |> quiet |> upd_timeout 10.0
                |> upd_backend_timeout "selftest-ceiling-slow" 0.2
                |> upd_sequential sequential
                |> only [RegisteredBackend "selftest-ceiling-slow",
                         RegisteredBackend "selftest-ceiling-fast"])
             ``T``
    val expected =
      Unknown ["selftest-ceiling-slow admission timed out",
               "selftest-ceiling-fast: ran"]
  in
    with_enabled [enabled] (fn () =>
      outcome false == expected andalso outcome true == expected)
  end)

val _ = test "a raising certainty ceiling is its backend's admission error"
  (fn () =>
  let
    val enabled = ref false
    val _ = register_backend
      (with_ceiling (fn _ => fn _ => raise Fail "ceiling boom")
       (stub "selftest-ceiling-raises" ~61 enabled
          (fn _ => fn _ => Unknown ["ran"])))
  in
    case with_enabled [enabled] (fn () =>
      refute (default_config |> quiet |> upd_timeout 10.0
                |> only [RegisteredBackend "selftest-ceiling-raises"])
             ``T``) of
        Unknown [reason] =>
          String.isPrefix "selftest-ceiling-raises: " reason andalso
          String.isSubstring "ceiling boom" reason
      | _ => false
  end)

(* A backend calling back into Refute would compile a second substrate test
   inside the enclosing call's open theory bracket, then wait on a theory
   lock its own caller holds.  Refused, and the refusal reaches the caller
   as the backend's reason rather than as a hang. *)
val _ = test "a backend may not call refute re-entrantly" (fn () =>
  let
    val enabled = ref false
    val nested_runs = ref 0
    val _ = register_backend (stub "selftest-nested" ~77 enabled
      (fn _ => fn _ => (nested_runs := !nested_runs + 1; Unknown [])))
    val _ = register_backend (stub "selftest-outer" ~76 enabled
      (fn _ => fn _ =>
        (ignore (refute (default_config |> quiet |> upd_sequential true
                           |> only [RegisteredBackend "selftest-nested"])
                        ``T``);
         Unknown ["outer completed"])))
  in
    with_enabled [enabled] (fn () =>
      with_global_thread_count 1 (fn () =>
        unknown_with "called from a backend of a running Refute call"
          (refute (default_config |> quiet |> upd_sequential false
                     |> upd_timeout 10.0
                     |> only [RegisteredBackend "selftest-outer",
                              RegisteredBackend "selftest-nested"]) ``T``)
        (* Only the top-level selection of it, never the refused call. *)
        andalso !nested_runs = 1))
  end)

val _ = test "interrupting the caller unwinds the backends" (fn () =>
  let
    val enabled = ref false
    val mutex = Mutex.mutex ()
    val ready = ConditionVar.conditionVar ()
    val started = ref 0
    val unwound = ref 0
    fun blocking_run _ _ =
      let
        fun forever () =
          Multithreading.synchronized "selftest wait" mutex (fn () =>
            let
              (* Announce only after finally has installed unwind. *)
              val _ = (started := !started + 1; ConditionVar.broadcast ready)
              fun wait () = (ConditionVar.wait (ready, mutex); wait ())
            in wait () end)
        fun unwind () =
          Multithreading.synchronized "selftest unwind" mutex (fn () =>
            (unwound := !unwound + 1; ConditionVar.broadcast ready))
      in
        Portable.finally unwind forever (); Unknown []
      end
    val names = ["selftest-block-a", "selftest-block-b"]
    val _ = app (fn n => register_backend (stub n ~74 enabled blocking_run))
                names
    val cfg = default_config |> quiet |> upd_sequential false
      |> upd_timeout 10.0 |> only (map RegisteredBackend names)
    val caller_result = ref false
    fun call () =
      caller_result := ((ignore (refute cfg ``T``); false)
                        handle Interrupt => true)
  in
    with_enabled [enabled] (fn () =>
      let
        val caller = Standard_Thread.fork
          {name = "selftest caller", stack_limit = NONE, interrupts = false}
          (fn () => Thread_Attributes.with_attributes
            Thread_Attributes.private_interrupts (fn _ => call ()))
        val _ = Multithreading.synchronized "selftest parent" mutex (fn () =>
          let fun wait () = if !started = 2 then ()
                            else (ConditionVar.wait (ready, mutex);
                                  wait ())
          in wait () end)
        val _ = Standard_Thread.interrupt_unsynchronized caller
        val _ = Standard_Thread.join caller
      in
        !caller_result andalso !unwound = 2
      end)
  end)

(* A call that its caller's timeout ends with
   [Thread.kill] leaves the output scope it held; the next call takes it
   over instead of waiting on it for good.  The test has no wall-clock
   bound: a regression in the second call makes it hang, not fail on a
   loaded host. *)
val _ = test "a call ended by Thread.kill does not block the next call" (fn ()
  =>
  let
    val enabled = ref false
    val started = ref false
    val release = ref false
    fun spin () =
      if !release then ()
      else (OS.Process.sleep (Time.fromMilliseconds 10); spin ())
    fun run _ _ = (started := true; spin (); Unknown [])
    val _ = register_backend (stub "selftest-killed-owner" ~76 enabled run)
    val cfg = default_config |> quiet |> upd_sequential false
      |> upd_timeout 60.0 |> only [RegisteredBackend "selftest-killed-owner"]
    fun wait_started caller =
      if !started orelse not (Thread.isActive caller) then ()
      else (OS.Process.sleep (Time.fromMilliseconds 50); wait_started caller)
  in
    with_enabled [enabled] (fn () =>
      Portable.finally (fn () => release := true) (fn () =>
        let
          val caller = Standard_Thread.fork
            {name = "selftest killed caller", stack_limit = NONE,
             interrupts = false}
            (fn () => (ignore (refute cfg ``T``); ()) handle _ => ())
          val _ = wait_started caller
          val _ = Thread.kill caller
        in
          !started andalso
          is_cex (refute (exhaustive |> upd_timeout 20.0) ``F``)
        end) ())
  end)

(* Racing: a Genuine answer is never cut off by an earlier weaker one, a
   declared ceiling makes a weaker answer decisive, and merged Potential
   answers sort by backend weight. *)
local
  val enabled = ref false
  val genuine_may_start = ref false
  val slow_quasi_started = ref false
  fun cex_backend name weight certainty : backend =
    stub name weight enabled (fn _ => fn _ =>
      (genuine_may_start := true; Counterexample [stub_cex name certainty]))
  val _ = register_backend
    (cex_backend "selftest-race-potential" 50 (Potential ["stub"]))
  val quasi_ceiling = fn _ => fn _ => QuasiGenuine ["stub ceiling"]
  val _ = register_backend (with_ceiling quasi_ceiling
    (cex_backend "selftest-race-quasi" 50 (QuasiGenuine ["stub"])))
  val _ = register_backend (with_ceiling quasi_ceiling
    (stub "selftest-race-slow-quasi" 55 enabled (fn _ => fn _ =>
      (slow_quasi_started := true;
       Counterexample [stub_cex "selftest-race-slow-quasi"
                                (QuasiGenuine ["stub"])]))))
  val _ = register_backend
    {name = "selftest-race-genuine", family = OtherFamily, weight = 20,
     configured = fn () => !enabled, requires = ExecutableGoal,
     input = MonoInstances,
     certainty_ceiling = fn _ => fn _ => Genuine,
     run = fn _ => fn _ =>
       let
         fun wait () = if !genuine_may_start then ()
                       else (OS.Process.sleep (Time.fromReal 0.01); wait ())
       in
         wait (); OS.Process.sleep (Time.fromReal 0.05);
         Counterexample [stub_cex "selftest-race-genuine" Genuine]
       end,
     render = NONE}
  val _ = register_backend
    (cex_backend "selftest-merge-low" 10 (Potential ["stub"]))
  val _ = register_backend
    (cex_backend "selftest-merge-high" 60 (Potential ["stub"]))
  fun race expectation names goal =
    (genuine_may_start := false; slow_quasi_started := false;
     with_enabled [enabled] (fn () =>
       with_global_thread_count 1 (fn () =>
         refute (default_config |> quiet |> upd_timeout 5.0
                   |> upd_sequential false |> upd_expect expectation
                   |> only (map RegisteredBackend names)) goal)))
  fun won_by name outcome =
    case first_cex outcome of SOME c => #backend c = name | NONE => false
in
  val _ = test "a Potential answer does not cut off a Genuine one" (fn () =>
    race ExpectGenuine ["selftest-race-potential", "selftest-race-genuine"]
         ``T`` |> won_by "selftest-race-genuine")
  val _ = test "a QuasiGenuine answer does not cut off a Genuine one"
    (fn () =>
      race ExpectGenuine ["selftest-race-quasi", "selftest-race-genuine"]
           ``T`` |> won_by "selftest-race-genuine")
  val _ = test "an answer at the declared ceiling is decisive" (fn () =>
    (genuine_may_start := false; slow_quasi_started := false;
     with_enabled [enabled] (fn () =>
       refute (default_config |> quiet |> upd_sequential true
                 |> upd_expect ExpectQuasiGenuine
                 |> only [RegisteredBackend "selftest-race-quasi",
                          RegisteredBackend "selftest-race-slow-quasi"])
              ``zoo_spec = 1``)
     |> won_by "selftest-race-quasi") andalso not (!slow_quasi_started))
  val _ = test "merged Potential answers sort by weight" (fn () =>
    race ExpectPotential ["selftest-merge-low", "selftest-merge-high"] ``T``
    |> won_by "selftest-merge-low")
end

(* ------------------------------------------------------------------- *)
(* Fixtures                                                            *)
(* ------------------------------------------------------------------- *)

val _ = Datatype.Datatype `rg_enum = RGRed | RGGreen | RGBlue`
val _ = Datatype.Datatype `rg_triad = RGTriA | RGTriB | RGTriC`
val _ = Datatype.Datatype `rg_shallow = RGDeep rg_shallow | RGShallow`
val _ = Datatype.Datatype `rg_custom_matrix = RGCustomA | RGCustomB`
val _ = Datatype.Datatype `rg_record = <| rg_field : num |>`
val _ = Datatype.Datatype `rg_binary = RGBLeaf | RGBNode rg_binary rg_binary`
val _ = Datatype.Datatype `rg_tree = RGTip num | RGBin rg_tree rg_tree`
val _ = Datatype.Datatype `rg_rose = RGLeaf | RGNode (rg_rose list)`
val _ = Datatype.Datatype
  `rg_stream_record = <| rg_stream_field : num; rg_stream_flag : bool |>`
val _ = Datatype.Datatype `rg_custom = RGC0 | RGC1`
val _ = Datatype.Datatype `rg_reentrant = RGR0 | RGR1`
val _ = Datatype.Datatype `rg_avl = RGET | RGMKT num rg_avl rg_avl num`
val _ = Datatype.Datatype
  `rg_nest = RGNInt num | RGNArr ((num # rg_nest) list)`

val rx_enum_code_def = TotalDefn.Define
  `rx_enum_code RGRed = 0 /\ rx_enum_code RGGreen = 1 /\
   rx_enum_code RGBlue = 2`
val rx_binary_choice_def = TotalDefn.Define
  `rx_binary_choice RGBLeaf = (@n : num. n < 1) /\
   rx_binary_choice (RGBNode l r) = 1`
val rx_rose_def = TotalDefn.Define
  `rx_rose RGLeaf = 0 /\ rx_rose (RGNode []) = 1 /\
   rx_rose (RGNode (child :: children)) = SUC (rx_rose child)`
val rx_mem_def = TotalDefn.Define
  `rx_mem x ([] : 'a list) = F /\
   rx_mem x (y :: ys) = ((x = y) \/ rx_mem x ys)`
val rx_all_distinct_def = TotalDefn.Define
  `rx_all_distinct ([] : 'a list) = T /\
   rx_all_distinct (x :: xs) = (~rx_mem x xs /\ rx_all_distinct xs)`
val rx_list_rel_def = TotalDefn.Define
  `rx_list_rel P ([] : 'a list) ([] : 'b list) = T /\
   rx_list_rel P [] (y :: ys) = F /\
   rx_list_rel P (x :: xs) [] = F /\
   rx_list_rel P (x :: xs) (y :: ys) = (P x y /\ rx_list_rel P xs ys)`
val rx_avl_values_def = TotalDefn.Define
  `rx_avl_values RGET = [] /\
   rx_avl_values (RGMKT n l r h) = n :: (rx_avl_values l ++ rx_avl_values r)`
val rx_avl_height_def = TotalDefn.Define
  `rx_avl_height RGET = 0 /\
   rx_avl_height (RGMKT n l r h) =
     MAX (rx_avl_height l) (rx_avl_height r) + 1`
val rx_avl_ordered_def = TotalDefn.Define
  `rx_avl_ordered RGET = T /\
   rx_avl_ordered (RGMKT n l r h) =
     (EVERY (\m. m < n) (rx_avl_values l) /\
      EVERY (\m. n < m) (rx_avl_values r) /\
      rx_avl_ordered l /\ rx_avl_ordered r)`
val rx_avl_stored_height_def = TotalDefn.Define
  `rx_avl_stored_height RGET = 0 /\
   rx_avl_stored_height (RGMKT n l r h) = h`
val rx_avl_mkt_def = TotalDefn.Define
  `rx_avl_mkt n l r =
     RGMKT n l r (MAX (rx_avl_stored_height l) (rx_avl_stored_height r) + 1)`
val rx_avl_l_bal_def = TotalDefn.Define
  `rx_avl_l_bal (n, RGMKT ln ll lr h, r) =
     if rx_avl_stored_height ll < rx_avl_stored_height lr then
       case lr of
           RGET => RGET
         | RGMKT lrn lrr lrl lrh =>
             rx_avl_mkt lrn (rx_avl_mkt ln ll lrl) (rx_avl_mkt n lrr r)
     else rx_avl_mkt ln ll (rx_avl_mkt n lr r)`
val mf_wf_sortedp_def = TotalDefn.Define
  `mf_wf_sortedp ([] : num list) = T /\
   mf_wf_sortedp [x] = T /\
   mf_wf_sortedp (x :: y :: xs) = (x <= y /\ mf_wf_sortedp (y :: xs))`

val _ = Theory.new_constant ("refute_unmapped_eval", ``:bool``)

(* A custom random half: a linear congruential step over the public rng
   state, choosing between two terms. *)
fun coin a b : rng -> term * rng = fn state =>
  let
    val next = (state * 6364136223846793005 + 1442695040888963407)
               mod IntInf.pow (2, 64)
  in
    (if next div 65536 mod 2 = 0 then a else b, next)
  end

val _ = register_generator ``:rg_custom_matrix``
  {enumerate = SOME (fn _ => [``RGCustomA``, ``RGCustomB``]),
   random = SOME (fn _ => coin ``RGCustomA`` ``RGCustomB``)}
val _ = register_generator ``:rg_enum -> bool``
  {enumerate = SOME (fn _ => [``\x : rg_enum. T``, ``\x : rg_enum. F``]),
   random = SOME (fn _ => coin ``\x : rg_enum. T`` ``\x : rg_enum. F``)}
val _ = register_generator ``:rg_custom``
  {enumerate = SOME (fn _ => [``RGC0``, ``RGC1``]), random = NONE}
val _ = abstract_generator
  {ty = ``:rg_record``,
   constructors = [hd (TypeBasePure.constructors_of
                         (valOf (TypeBase.fetch ``:rg_record``)))],
   pred = SOME ``\x : rg_record. T``}
val _ = register_generator ``:rg_avl``
  {enumerate = SOME (fn _ =>
     [``RGMKT 0 RGET (RGMKT 1 RGET (RGMKT 2 RGET RGET 0) 1) 0``,
      ``RGMKT 4 RGET RGET 0``]),
   random = NONE}

(* ------------------------------------------------------------------- *)
(* Exhaustive backend                                                  *)
(* ------------------------------------------------------------------- *)

val _ = section "exhaustive backend"

val reverse_goal = ``REVERSE (xs : num list) = xs``

val _ = test "reverse is refuted with a list witness" (fn () =>
  refute (exhaustive |> upd_size 3) reverse_goal |> cex_where (fn c =>
    #substrate c = "native" andalso #backend c = "exhaustive" andalso
    certifies reverse_goal c andalso
    List.exists (fn (_, v) =>
      length (#1 (listSyntax.dest_list v)) >= 2 handle HOL_ERR _ => false)
      (#bindings c)))

val _ = test "a closed true goal is NoCounterexample" (fn () =>
  refute exhaustive ``T`` == NoCounterexample)

val _ = test "bounded quantifiers are decided and certified" (fn () =>
  List.all (fn goal => refute exhaustive goal |> cex_where (certifies goal))
    [``(!n : num. n < 3 ==> n * n < 4) <=> T``,
     ``(?n : num. n < 3 /\ n = 3) <=> T``,
     ``(!n : num. n <= 2 ==> n < 2) <=> T``,
     ``(?n : num. n <= 2 /\ n = 3) <=> T``,
     ``(!n : num. n IN count 3 ==> n < 2) <=> T``,
     ``(?n : num. n IN count 3 /\ n = 3) <=> T``,
     ``(!n : num. MEM n [0; 2] ==> n < 2) <=> T``,
     ``(?n : num. MEM n [0; 2] /\ n = 1) <=> T``,
     ``(!i : num. i < LENGTH l ==> EL i l <= 5) <=> T``,
     ``!z : num. z = z ==> (!n : num. 2 <= n /\ n < 5 ==> n * n < 10)``]
  andalso
  refute (exhaustive |> upd_sequential true |> upd_expect ExpectNone)
    ``(!n : num. n < 4 ==> n <= 4) <=> T`` == NoCounterexample andalso
  refute (exhaustive |> upd_sequential true |> upd_expect ExpectNone)
    ``(!n : num. 2 <= n /\ n < 5 ==> n * n < 100) <=> T`` == NoCounterexample)

val _ = test "dependent interval bound is certified by random" (fn () =>
  let val goal = ``!i : num. lo <= i /\ i < LENGTH l ==> EL i l <= k`` in
    refute (random |> upd_seed (SOME 1)) goal |> cex_where (certifies goal)
  end)

val _ = test "a stuck scrutinee is Unknown" (fn () =>
  is_unknown (refute exhaustive
    ``(if THE (NONE : bool option) then SOME 0 else NONE) = SOME (x : num)
      ==> F``))

val _ = test "non-executable goals report the gate reason" (fn () =>
  refute exhaustive ``q (!n : num. n = 0)``
    == Unknown ["not executable: unexpanded binder"] andalso
  unknown_with "refute_unmapped_eval"
    (refute exhaustive ``refute_unmapped_eval``)
  andalso
  unknown_with "GSPEC" (refute (exhaustive |> upd_size 4)
                          ``!x : num. x IN {y | y < 3}``))

(* A quantifier over the members of a set the goal spells out, directly
   or through non-recursive definitions (an [if] or a case whose branches
   are set literals or [{}], a predicate applied to a set literal,
   [set l]), is finite: the gate expands it, under every Quickcheck back
   end and substrate.  One over a set variable, [UNIV] or a recursively
   defined set stays refused. *)
local
  val _ = new_definition ("rf_set_pair_def",
    ``rf_set_pair (k : num) = {k; k + 1}``)
  val _ = new_definition ("rf_set_foot_def",
    ``rf_set_foot (b : bool) (d : (num # num # unit) option) =
        if b then option_CASE d {} (\(p, q, u : unit). {p; q})
        else rf_set_pair 7``)
  val _ = new_definition ("rf_set_list_def",
    ``rf_set_list (b : bool) (l : num list) = if b then set l else {0}``)
  val _ = new_definition ("rf_set_sep_def",
    ``rf_set_sep (st : num list) (s : num set) <=>
        (!l r. l IN s /\ ~MEM l st /\ MEM r st ==> l + 1 <> r) /\
        (!l l'. l IN s /\ l' IN s /\ ~MEM l st /\ ~MEM l' st /\ l <> l' ==>
                l + 1 <> l')``)
  val _ = Prim_rec.new_recursive_definition
    {name = "rf_set_upto_def", rec_axiom = prim_recTheory.num_Axiom,
     def = ``(rf_set_upto 0 = {0}) /\
             (!n. rf_set_upto (SUC n) = (n + 1) INSERT rf_set_upto n)``}
  val configs =
    List.concat (map (fn backend =>
      map (fn substrate =>
        default_config |> only [backend] |> quiet |> upd_substrate substrate)
        [NativeSML, Compute]) [Exhaustive, Random])
  fun refuted_everywhere goal =
    List.all (fn cfg =>
      case refute cfg goal of
          Counterexample (c :: _) => certifies goal c
        | _ => false) configs
  fun refused_everywhere reason goal =
    List.all (fn cfg => unknown_with reason (refute cfg goal)) configs
  val binder = "not executable: unexpanded binder"
in
  (* a literal, behind a guard and in both polarities; a set of sets;
     [if], an option case with a pair pattern and [set l] behind
     definitions; a case over literals; a predicate unfolded on a set
     literal *)
  val _ = test "quantifiers over a finite set are expanded" (fn () =>
    List.all refuted_everywhere
      [``!a b : num. (0 < a ==> !x. x IN {a; b} ==> x < 3) ==> a + b < 3``,
       ``!a b : num. ?x. x IN {a; b} /\ 5 < x``,
       ``!a : num. ?s. s IN {{a}; {5}} /\ 0 < a /\ ?x. x IN s /\ a < x``,
       ``!b d. (!w. w IN rf_set_foot b d ==> w < 8) ==> ~b``,
       ``!b l. (!w. w IN rf_set_list b l ==> w < 3) ==> ~b \/ l = []``,
       ``!n : num. (!x. x IN (case n of 2 => {2} | _ => {3}) ==> x < 4) ==>
                   n = 2``,
       ``!a b. rf_set_sep [] {a; b}``])

  (* narrowing searches the strict normal form; with an existential
     left in its prefix, the certificate replays that normalization
     ([Refute_Cert.normalize_to_pnf]) under the case tree that
     exhausts it *)
  val _ = test "narrowing refutes an expanded set quantifier, certified"
    (fn () =>
      List.all (fn goal =>
        case refute narrowing goal of
            Counterexample (c :: _) => is_genuine c andalso certifies goal c
          | _ => false)
        [``?y : rg_enum. !x. x IN {rx_enum_code y; 5} ==> x < 3``,
         ``?y : rg_enum. ?s. s IN {{rx_enum_code y}; {5}} /\
                             !x. x IN s ==> x = 3``,
         ``?y : rg_enum. !w. w IN rf_set_pair (rx_enum_code y) ==> w < 1``,
         ``?y : rg_enum. rf_set_sep [] {rx_enum_code y; rx_enum_code y + 1}``])

  val _ = test "quantifiers over an unbounded set stay refused" (fn () =>
    List.all (refused_everywhere binder)
      [``!s : num set. ?x. x IN s /\ 3 < x``,
       ``?x : num. x IN UNIV /\ 3 < x``,
       ``!n. ?x. x IN rf_set_upto n /\ 3 < x``])
end

(* [&] builds integers as [{}] builds sets: the compset has no rules
   keyed on it, yet a goal using it runs, on every Quickcheck back end and
   substrate at level 2. *)
val _ = test "the integer injection is executable" (fn () =>
  let
    val goal = ``!(n : num) (i : int). (i = &n) = (i = 0)``
    val configs =
      if selftest_level >= 2 then
        [(Exhaustive, NativeSML), (Exhaustive, Compute),
         (Random, NativeSML), (Random, Compute)]
      else [(Exhaustive, NativeSML)]
  in
    List.all (fn (backend, substrate) =>
      case refute (default_config |> only [backend] |> quiet
                     |> upd_substrate substrate) goal of
        Counterexample (c :: _) => certifies goal c
      | _ => false) configs
  end)

(* Constants only their theories define
   ([new_definition], [new_recursive_definition]: neither in [DefnBase]
   nor in the compset), in the current theory or a loaded one, are
   executable through those definitions, followed to what they call,
   under every Quickcheck back end and substrate, with certified
   counterexamples and the caller's compset unchanged.  A definition
   reaching [ARB] stays refused, and a constant defined again evaluates
   by its new definition. *)
local
  val _ = Datatype.Datatype
    `rf_thy_pkg = <| rf_thy_exports : num list; rf_thy_size : num |>`
  val _ = Datatype.Datatype `rf_thy_loc = RFThyA | RFThyB num`
  val _ = new_definition ("rf_thy_inc_def", ``rf_thy_inc (x : num) = x + 1``)
  val _ = new_definition ("rf_thy_twice_def",
    ``rf_thy_twice (x : num) = rf_thy_inc x * 2``)
  val _ = Prim_rec.new_recursive_definition
    {name = "rf_thy_sum_def", rec_axiom = prim_recTheory.num_Axiom,
     def = ``(rf_thy_sum 0 = 0) /\
             (!n. rf_thy_sum (SUC n) = rf_thy_twice n + rf_thy_sum n)``}
  val _ = Prim_rec.new_recursive_definition
    {name = "rf_thy_slot_def", rec_axiom = TypeBase.axiom_of ``:rf_thy_loc``,
     def = ``(rf_thy_slot RFThyA = rf_thy_twice 0) /\
             (!k. rf_thy_slot (RFThyB k) = rf_thy_inc k)``}
  val _ = new_definition ("rf_thy_package_def",
    ``rf_thy_package = rf_thy_pkg [rf_thy_inc 1] 2``)
  val _ = Datatype.Datatype
    `rf_thy_tree = RFTLeaf num | RFTNode rf_thy_forest ;
     rf_thy_forest = RFTNil | RFTCons rf_thy_tree rf_thy_forest`
  (* one theorem defines both, each calling the other *)
  val _ = Prim_rec.new_recursive_definition
    {name = "rf_thy_tsize_def",
     rec_axiom = TypeBase.axiom_of ``:rf_thy_tree``,
     def = ``(rf_thy_tsize (RFTLeaf n) = n) /\
             (rf_thy_tsize (RFTNode f) = rf_thy_fsize f + 1) /\
             (rf_thy_fsize RFTNil = 0) /\
             (rf_thy_fsize (RFTCons t f) = rf_thy_tsize t + rf_thy_fsize f)``}
  (* one theorem defines both, and only the second calls the first: the
     first is compiled without the second, which chooses *)
  val _ = Prim_rec.new_recursive_definition
    {name = "rf_thy_tleaf_def",
     rec_axiom = TypeBase.axiom_of ``:rf_thy_tree``,
     def = ``(rf_thy_tleaf (RFTLeaf n) = n) /\
             (rf_thy_tleaf (RFTNode f) = 0) /\
             (rf_thy_fbad RFTNil = @m : num. 0 < m) /\
             (rf_thy_fbad (RFTCons t f) = rf_thy_tleaf t + rf_thy_fbad f)``}
  val _ = new_definition ("rf_thy_opt_def",
    ``rf_thy_opt (x : num) = SOME (x + 1)``)
  val _ = new_definition ("rf_thy_arb_def",
    ``rf_thy_arb (x : num) = x + ARB``)
  val _ = new_definition ("rf_thy_small_def",
    ``rf_thy_small (l : num list) <=> !x. MEM x l ==> x < 3``)
  val configs =
    List.concat (map (fn backend =>
      map (fn substrate =>
        default_config |> only [backend] |> quiet |> upd_substrate substrate)
        [NativeSML, Compute]) [Exhaustive, Random])
  fun refuted_everywhere goal =
    List.all (fn cfg =>
      case refute cfg goal of
          Counterexample (c :: _) => certifies goal c
        | _ => false) configs
in
  val _ = if selftest_level < 2 then () else
    test "theory definitions outside the compset are executable" (fn () =>
      let
        fun keys () = map #1 (computeLib.listItems (computeLib.the_compset ()))
        val initial = keys ()
        val outside = not (List.exists (fn (name, _) => Lib.mem name
          ["rf_thy_inc", "rf_thy_twice", "rf_thy_sum", "rf_thy_slot",
           "rf_thy_package", "rf_thy_tsize", "rf_thy_arb", "rf_thy_small"])
          initial)
        val refuted = List.all refuted_everywhere
          [``!x. rf_thy_inc x = 0``, ``!x. rf_thy_twice x < 5``,
           ``!n. rf_thy_sum n < 3``, ``!l. rf_thy_slot l < 4``,
           ``rf_thy_package.rf_thy_exports = []``, ``!l. rf_thy_small l``,
           ``!t. rf_thy_tsize t < 3``, ``!t. rf_thy_tleaf t < 2``,
           ``!x n. rf_thy_opt x = SOME n ==> n < 3``,
           ``!x. zoo_thy_outer x < 9``]
        val refused = List.all (fn cfg =>
            refute cfg ``!x. rf_thy_arb x = 0``
              == Unknown ["not executable: ARB"]) configs
        val _ = new_definition ("rf_thy_again_def",
          ``rf_thy_again (x : num) = x + 1``)
        val first = refuted_everywhere ``!x. rf_thy_again x = 0``
        val _ = new_definition ("rf_thy_again_again_def",
          ``rf_thy_again (x : num) = x + 5``)
        val again = refuted_everywhere ``!x. rf_thy_again x = x + 1``
      in
        outside andalso refuted andalso refused andalso first andalso
        again andalso keys () = initial
      end)
end

val _ = test "an any-goal backend still receives gated instances" (fn () =>
  let
    val enabled = ref false
    val gated = ref false
    val _ = register_backend (stub "selftest-any-goal" ~99 enabled
      (fn _ => fn insts =>
        (gated := (not (null insts) andalso
                   List.all (Option.isSome o #qc_gate) insts);
         Unknown ["received non-executable instance"])))
  in
    with_enabled [enabled] (fn () =>
      refute (default_config |> quiet
                |> only [Exhaustive, RegisteredBackend "selftest-any-goal"])
             ``q (!n : num. n = 0)``)
    == Unknown ["not executable: unexpanded binder",
               "selftest-any-goal: received non-executable instance"]
    andalso !gated
  end)

val _ = test "search is never exhausted over an infinite type" (fn () =>
  is_unknown (refute (exhaustive |> upd_size 3 |> upd_substrate NativeSML)
                     ``(n : num) < 5``) andalso
  refute (exhaustive |> upd_size 3 |> upd_substrate NativeSML)
    ``(SND (SND p, FST p), FST (SND p, FST p)) = (p : bool # bool)``
  == NoCounterexample andalso
  refute (narrowing |> upd_timeout 5.0)
    ``(SND (SND p, FST p), FST (SND p, FST p)) = (p : bool # bool)``
  == NoCounterexample andalso
  is_unknown (refute (narrowing |> upd_timeout 5.0) ``(n : num) < SUC n``)
  andalso
  is_unknown (refute (narrowing |> upd_timeout 5.0 |> upd_size 1)
                     ``(n : num) < SUC n``))

val _ = test "smart_quantifier prunes a premise" (fn () =>
  let val goal = ``(xs : bool list) = REVERSE [T; T; T; T] ==> F`` in
    is_cex (refute (exhaustive |> upd_size 3 |> upd_smart_quantifier true)
                   goal) andalso
    is_unknown (refute (exhaustive |> upd_size 3
                          |> upd_smart_quantifier false) goal)
  end)

val update_goal =
  ``(f : refute$rf2 -> refute$rf2) rf2_1 = rf2_1 /\ f rf2_2 = rf2_2 ==> F``

val _ = test "function witnesses are UPDATE chains" (fn () =>
  refute (exhaustive |> upd_size 2) update_goal |> cex_where (fn c =>
    List.exists (fn (_, v) => not (null (#1 (combinSyntax.strip_update v))))
      (#bindings c)))

val _ = test "function witnesses use readable binder names" (fn () =>
  let
    val goal = ``(f : num -> num) x = x``
    val f = ``f : num -> num``
    fun witness cfg = Option.mapPartial (fn c => binding c f)
                        (first_cex (refute cfg goal))
  in
    case (witness (exhaustive |> upd_substrate NativeSML),
          witness (exhaustive |> upd_substrate Compute)) of
        (SOME a, SOME b) =>
          Term.aconv a b andalso
          not (String.isSubstring "refute_" (Parse.term_to_string a))
      | _ => false
  end)

val _ = test "certify false gives an uncertified Genuine" (fn () =>
  let
    val cfg = exhaustive |> upd_sequential true |> upd_substrate Compute
      |> upd_size 2 |> upd_evals [``x + 1 : num``] |> upd_certify false
      |> upd_quiet false
    val (outcome, text) = capture 1 (fn () => refute cfg ``(x : num) = 0``)
  in
    single_cex_where (fn c => is_genuine c andalso uncertified c andalso
                              null (#evals c)) outcome andalso
    String.isSubstring "Certification: uncertified" text
  end)

val _ = test "the whole space of a finite type is covered" (fn () =>
  refute exhaustive ``(b : bool) \/ ~b`` == NoCounterexample andalso
  refute exhaustive ``(x : refute$rf2) = rf2_1 \/ x = rf2_2``
    == NoCounterexample andalso
  is_unknown (refute exhaustive ``!n : num. n <= n``))

(* A deadline already gone before the first schedule entry must not leave
   the run claiming NoCounterexample: nothing was tested.  Driven through
   the backend body rather than [refute], because every public route arms
   [Timeout.apply] from the same budget the search reads, so an expired run
   reports "timed out" either way and the pin would be blind. *)
val _ = test "an expired deadline never claims NoCounterexample" (fn () =>
  let
    val enabled = ref false
    val seen = ref ([] : instance list)
    val _ = register_backend (stub "selftest-expired" ~92 enabled
      (fn _ => fn instances => (seen := instances; Unknown [])))
    val cfg = exhaustive |> only [RegisteredBackend "selftest-expired"]
    val _ = with_enabled [enabled]
      (fn () => ignore (refute cfg ``(b : bool) \/ ~b``))
    (* Substrate work uses the call's session even when driven directly. *)
    fun run_exhaustive config =
      Refute_Session.run (Context.snapshot ()) (fn () =>
        Refute_QC.strategy_run Refute_Eval.Exhaustive config (!seen))
  in
    not (null (!seen)) andalso
    run_exhaustive exhaustive == NoCounterexample andalso
    run_exhaustive (exhaustive |> upd_timeout 0.0) =/= NoCounterexample
  end)

val _ = test "literals of every kind are witnesses" (fn () =>
  List.all (fn goal => genuine (refute exhaustive goal))
    [``!n : num. n <> 2``, ``!c : char. c <> #"a"``,
     ``!s : string. s <> "x"``, ``~((x : int) = x)``,
     ``w2n ((a : word8) + b) = w2n a + w2n b``])

val _ = test "specialised and higher-order list functions" (fn () =>
  List.all (fn goal => genuine (refute exhaustive goal))
    [``MAP SUC (xs : num list) = xs``,
     ``FILTER ($= 0) (xs : num list) = xs``,
     ``MAP (f : refute$rf2 -> bool) [rf2_1; rf2_2] = [T; T]``,
     ``FILTER (p : refute$rf2 -> bool) [rf2_1; rf2_2] = []``,
     ``SORTED $= (xs : num list) ==> SORTED $= (x :: xs)``,
     ``ALL_DISTINCT (xs : num list ++ ys) <=>
       ALL_DISTINCT xs /\ ALL_DISTINCT ys``])

val _ = test "parallel and sequential agree" (fn () =>
  let
    fun run sequential goal =
      refute (default_config |> quiet |> only [Exhaustive, Random]
                |> upd_seed (SOME 1) |> upd_sequential sequential) goal
    fun agree goal =
      case (run true goal, run false goal) of
          (Counterexample _, Counterexample _) => true
        | (NoCounterexample, NoCounterexample) => true
        | (Unknown a, Unknown b) => a = b
        | _ => false
  in
    agree arith andalso agree ``!b : bool. b \/ ~b``
  end)

local
  val cfg = qc |> upd_timeout 60.0 |> upd_sequential true
    |> upd_seed (SOME 42) |> only [Exhaustive] |> upd_size 8
in
  val _ = test "deterministic existentials run and certify" (fn () =>
    genuine_certified (refute cfg
      ``!n : num. ?m. (if n < 3 then SOME (n + 1) else NONE) = SOME m /\
                      m < 3``) andalso
    genuine_certified (refute cfg
      ``!x : num. ?y. SOME (x + 1) = SOME y /\ y < 5``) andalso
    genuine_certified (refute cfg
      ``!x : num. ?a b. (x, x + 1) = (a, b) /\ b < 5``) andalso
    genuine_certified (refute cfg
      ``!x : num. 5 < x \/ ~(?y. SOME (x + 1) = SOME y /\ y < 5)``) andalso
    (* the negated existential where [SOME_11] cannot reduce the
       equation, at the top, in an antecedent, and under a disjunction *)
    genuine_certified (refute cfg
      ``!x : num. ~?y. (if x = 1 then SOME 1000 else NONE) = SOME y /\
                       0 < y``) andalso
    genuine_certified (refute cfg
      ``!x : num. (?y. (if x = 1 then SOME 1000 else NONE) = SOME y /\
                       0 < y) ==> x = 2``) andalso
    genuine_certified (refute cfg
      ``!x : num. x = 0 \/
                  ~?y. (if x = 1 then SOME 1000 else NONE) = SOME y /\
                       0 < y``) andalso
    (* a pair component that exposes an option equation *)
    genuine_certified (refute cfg
      ``!x : num. ?a b. ((if x < 3 then SOME (x + 1) else NONE), x) =
                        (SOME a, b) /\ a < 3``) andalso
    (* the equation is not the first conjunct: after a bound, in the
       middle, and under a negation *)
    genuine_certified (refute cfg
      ``!n : num. ?m. m <> 1 /\
                      (if n < 3 then SOME (n + 1) else NONE) = SOME m``)
    andalso
    genuine_certified (refute cfg
      ``!x : num. ?a b : num. b < 3 /\ (x, x + 1) = (a, b)``) andalso
    genuine_certified (refute cfg
      ``!x : num. ?m. 0 < x /\
                      SOME m = (if x < 3 then SOME (x + 1) else NONE) /\
                      m < 2``) andalso
    genuine_certified (refute cfg
      ``!x : num. ~?m. m < 2 /\
                       (if x < 3 then SOME (x + 1) else NONE) = SOME m``)
    andalso
    let
      val outcome = refute (cfg |> upd_timeout 2.0)
        ``!x : num. ?y. SOME (x + 1) = SOME y /\ 0 < y``
    in
      not_refuted outcome andalso
      not (unknown_with "not executable" outcome)
    end)

  (* binders the equation does not fix stay quantified, in either
     order *)
  val _ = test "an unwound existential keeps its other binders" (fn () =>
    genuine_certified (refute cfg
      ``!n : num. ?m (b : bool).
          (if n < 3 then SOME (n + 1) else NONE) = SOME m /\ (b \/ m < 2)``)
    andalso
    genuine_certified (refute cfg
      ``!n : num. ?(b : bool) m.
          (if n < 3 then SOME (n + 1) else NONE) = SOME m /\ (b \/ m < 2)``))

  (* a quantifier inside the unwound binder's matrix still joins the
     prefix, where the counterexample binds it *)
  val _ = test "quantifiers beside an unwound binder stay prenex"
    (fn () =>
      genuine_certified (refute cfg
        ``!n : num. 0 < n ==>
            !m. (if n < 3 then SOME n else NONE) = SOME m ==>
                !k : num. m + k < 4``) andalso
      genuine_certified (refute cfg
        ``!x : num. (?y. (if x < 3 then SOME x else NONE) = SOME y /\
                         ?k : num. y + k = 3) ==> x = 0``))

  val _ = test "constructor existentials unwind to a case split" (fn () =>
    genuine_certified (refute cfg
      ``!x : num. ?y. (if x = 0 then NONE else SOME x) = SOME y``) andalso
    genuine_certified (refute cfg
      ``!x : num. ?y. SOME y = (if x = 0 then NONE else SOME x)``) andalso
    genuine_certified (refute cfg
      ``!x : num. ?y. (if x < 2 then INL x else INR (x = 5)) = INL y``)
    andalso
    genuine_certified (refute cfg
      ``!n : num. ?h t. (if n = 0 then [] else [n; n]) = h :: t``)
    andalso
    genuine_certified (refute cfg ``!n : num. ?m. n = SUC m /\ m < 3``)
    andalso
    genuine_certified (refute cfg
      ``!x : num. (?y. (if x < 3 then SOME x else NONE) = SOME y /\ 0 < y)
                  ==> x = 1``))

  val _ = test "a pair equation with a non-pair side unwinds" (fn () =>
    genuine_certified (refute cfg
      ``!x : num. ?a b. (if x < 3 then (x, x + 1) else (0, 0)) = (a, b) /\
                        b < 3``) andalso
    genuine_certified (refute cfg
      ``!x : num. ?a b. (a, b) = (if x < 3 then (x, x + 1) else (0, 0)) /\
                        b < 3``) andalso
    genuine_certified (refute cfg
      ``!x : num. ?a b c.
          (if x < 3 then (x, x + 1, 0 : num) else (0, 0, 0)) =
          (a, b, c) /\ b < 3``))

  (* A component that is not a binder: no constructor match, so the
     equation is split into FST/SND equations, wherever it sits in the
     matrix's conjunction tree. *)
  val _ = test "a pair equation with a non-binder component splits"
    (fn () =>
      genuine_certified (refute cfg
        ``!x : num. ?a. (if x < 3 then (x, x + 1) else (0, 0)) =
                        (a, x + 1) /\ a < 3``) andalso
      genuine_certified (refute cfg
        ``!x : num. ?a. (x < 10 /\
                         (if x < 3 then (x, x + 1) else (0, 0)) =
                         (a, x + 1)) /\ a < 3``))
end

(* A binder fixed by the constructor equation and by another equation of
   the matrix ([n = LENGTH xs]): proving the case split could unwind it
   by the latter on one side only, and the proof failed, leaving the
   constructor equation in place: the result must split on [a0] and
   keep no equation on it.  Each shape is checked: either
   orientation, an implication and a negation (under a disjunction, as
   [normal_conv] strips the outer universals), binders the equation
   leaves quantified, and nothing else. *)
val _ = Datatype.Datatype `ubox = UBox num bool | UNone`

val _ = test "a constructor equation beside a binder equation is unwound"
  (fn () =>
    let
      val a0 = mk_var ("a0", ``:ubox``)
      fun equation_on_a0 t =
        is_eq t andalso (aconv (lhs t) a0 orelse aconv (rhs t) a0)
      fun case_on_a0 t =
        TypeBase.is_case t andalso aconv (#1 (TypeBase.strip_case t)) a0
      fun unwound tm =
        let
          val normal = rhs (concl (Refute_Core.normal_conv tm))
        in
          not (can (find_term equation_on_a0) normal) andalso
          can (find_term case_on_a0) normal
        end
      val goals =
        [``?n b xs. a0 = UBox n b /\ a1 = SOME xs /\ n = LENGTH xs /\
                    (b <=> NULL xs) /\ 0 < n``,
         ``?n b xs. a0 = UBox n b /\ a1 = SOME xs /\ LENGTH xs = n /\
                    (NULL xs <=> b) /\ 0 < n``,
         ``c \/ !n b xs. a0 = UBox n b /\ a1 = SOME xs /\
                         n = LENGTH xs /\ (b <=> NULL xs) ==> 0 < n``,
         ``c \/ !n b xs. ~(a0 = UBox n b /\ a1 = SOME xs /\
                           n = LENGTH xs /\ 0 < n)``,
         ``?n b k. k < n /\ a0 = UBox n b /\ EVEN k``,
         ``?n b. a0 = UBox n b``]
    in
      List.all unwound goals
    end)

val _ = Datatype.Datatype `rf_tri = RFTri num num num`

(* A constructor argument that is a nested pattern, a binder-free term or
   a repeated binder gets a case variable of its own and a test in the
   branch, so the quantifier unwinds one constructor at a time; before,
   only bare binders matched, the quantifier stayed, and exhaustive and
   random search refused the goal as not executable.  The matrix of
   shapes runs at level 2. *)
local
  val nested_goals =
    [``!x : num. ?y. (if x = 0 then INR T else INL (x, [] : num list)) =
                     INL (y, [])``,
     ``!x : num. x = 1 \/
                 !y. (if x = 0 then INR T else INL (x, [] : num list)) =
                     INL (y, []) ==> y = 1``,
     ``!x : num. ?a. (if x = 0 then NONE else SOME (x, x)) = SOME (a, 3)``,
     ``!x : num. ?a. (if x = 0 then NONE else SOME (x, x + 1)) =
                     SOME (a, a)``,
     ``!x : num. ?a b rest. (if x = 0 then [] else [(x, x)]) =
                            (a, b) :: rest``,
     ``!x : num. ?y. INL (y, [] : num list) =
                     (if x = 0 then INR T else INL (x, []))``,
     ``!x : num. ?a b.
         (if x = 0 then [] else [INL (x, []); INL (x, [])]) =
         [INL (a, [] : num list); INL (b, []) : num # num list + bool]``,
     ``!x : num. ?a. (if x = 0 then RFTri 0 1 2 else RFTri x x x) =
                     RFTri a a a``,
     ``!x : num. ?b a. (if x = 0 then INR T else INL (x + 1, x)) =
                       INL (a, b) /\ a = b + 1``,
     ``?a b. (e : num option list) = [SOME a; SOME b] /\ a < 3``]
  fun cfg backend = qc |> upd_timeout 60.0 |> upd_sequential true
    |> upd_seed (SOME 42) |> only [backend]
in
  val _ = if selftest_level < 2 then () else
    test "a nested constructor pattern unwinds and is refuted"
      (fn () =>
        List.all (fn tm =>
          genuine_certified (refute (cfg Exhaustive) tm) andalso
          genuine_certified (refute (cfg Random) tm)) nested_goals)
end

(* A binder the unwinding leaves at the head of a case branch is lifted
   out of the case, so the prefix stays prenex for narrowing, which
   would unfold it to a choice; what the unwinding removes inside the
   branch (a plain equation, a second constructor equation, a pair, a
   nested pattern's test) is still removed there.  Before, a flat
   match's leftover binders went outside the case, where a second
   constructor equation on them was left unwound, and a nested match
   with a leftover binder wasn't taken. *)
local
  fun has_quantifier tm =
    is_forall tm orelse is_exists tm orelse
    (is_abs tm andalso has_quantifier (body tm)) orelse
    (is_comb tm andalso
     (has_quantifier (rator tm) orelse has_quantifier (rand tm)))
  fun quantifier_under_case tm =
    if TypeBase.is_case tm then
      List.exists (fn (_, branch) => has_quantifier branch orelse
                                     quantifier_under_case branch)
        (#2 (TypeBase.strip_case tm))
    else if is_abs tm then quantifier_under_case (body tm)
    else if is_comb tm then
      quantifier_under_case (rator tm) orelse quantifier_under_case (rand tm)
    else false
  fun normal tm = rhs (concl (Refute_Core.normal_conv tm))
  val goals =
    [(* flat, a leftover binder, in each shape and either orientation *)
     ``?w z zs. xs = z :: zs /\ f w = (y : num) /\
                MAP (f : num -> num) zs = ys``,
     ``c \/ !w z zs. xs = z :: zs /\ f w = (y : num) ==>
                     MAP (f : num -> num) zs = ys``,
     ``c \/ !z zs w. ~(xs = z :: zs /\ f w = (y : num) /\
                       MAP (f : num -> num) zs = ys)``,
     ``?w z zs. z :: zs = xs /\ f w = (y : num) /\
                MAP (f : num -> num) zs = ys``,
     (* two leftover binders *)
     ``?v w z zs. xs = z :: zs /\ f v w = (y : num) /\
                  MAP (g : num -> num) zs = ys``,
     (* the goal's own quantifiers heading two branches *)
     ``case (xs : num list) of [] => (?a. P a) | h :: t => ?b. Q b h``,
     ``if c then (case (x : num option) of NONE => F | SOME w => P w)
       else ?s (t : num). R (s : num) t``,
     (* a binder shadowing the branch's own variable *)
     ``case (xs : num list) of [] => F | h :: t => ?h. P h t``,
     (* a second constructor equation fixes h2 t2, k is left *)
     ``?h1 h2 t1 t2 k. (a0 : num list) = h1 :: t1 /\
                       (a1 : num list) = h2 :: t2 /\ R h1 h2 k /\
                       LIST_REL (R k) t1 t2``,
     (* a second constructor equation mentions w without fixing it *)
     ``?h1 t1 w. (a0 : num list) = h1 :: t1 /\
                 (a1 : num option) = SOME (f w) /\ g w h1``,
     (* a pair equation, and a plain one, unwind w in the branch *)
     ``?h t w. (a0 : num list) = h :: t /\ (p : num # num) = (w, 3) /\
               g w h``,
     ``?w z zs. xs = z :: zs /\ w = z + 1 /\ f w = (y : num) /\
                MAP (f : num -> num) zs = ys``,
     (* overlapping later patterns *)
     ``?h t n b d. (xs : num list) = h :: t /\ (u : ubox) = UBox n b /\
                   (v : ubox) = UBox n d /\ P h t n b d``,
     ``?h t a b. (xs : num list) = h :: t /\ (u : ubox) = UBox a b /\
                 (v : ubox) = UBox a (Q a) /\ P h t a b``,
     (* nested patterns: a leftover binder *)
     ``?w y. (e : (num # num list) + bool) = INL (y, []) /\
             R (w : num) (y : num)``,
     ``c \/ !w y. ~((e : (num # num list) + bool) = INL (y, []) /\
                    R (w : num) (y : num))``,
     ``?w y. INL (y, []) = (e : (num # num list) + bool) /\
             R (w : num) (y : num)``,
     (* a plain equation between two binders of a nested pattern *)
     ``?h x y z. (a : num list) = [h; x; y] /\
                 (g : num -> num option) h = SOME z /\
                 x = (f : num -> num) y /\ R h y (z : num)``]
in
  val _ = test "no quantifier is left under a case" (fn () =>
    List.all (fn goal =>
        let val result = normal goal
        in
          can (find_term TypeBase.is_case) result andalso
          not (quantifier_under_case result)
        end) goals)

  val _ = test "narrowing refutes a goal with a binder the equation leaves"
    (fn () =>
      genuine_certified (refute (narrowing |> upd_sequential true)
        ``(MAP (f : num -> num) xs = y :: ys) =
          (?w z zs. xs = z :: zs /\ f w = y /\ MAP f zs = ys /\
                    z = (z' : num))``))
end

(* ------------------------------------------------------------------- *)
(* Random backend                                                      *)
(* ------------------------------------------------------------------- *)

val _ = section "random backend"

val seeded = random |> upd_seed (SOME 1) |> upd_size 4 |> upd_iterations 50
  |> upd_sequential true

val _ = test "random refutes reverse natively" (fn () =>
  refute seeded reverse_goal |> cex_where (fn c =>
    #backend c = "random" andalso #substrate c = "native"))

val _ = test "random refutes arithmetic" (fn () => is_cex (refute seeded arith))

fun same_bindings (c1 : counterexample) (c2 : counterexample) =
  ListPair.allEq (fn ((v, x), (w, y)) => Term.aconv v w andalso Term.aconv x y)
    (#bindings c1, #bindings c2)

val _ = test "an explicit seed is reproducible" (fn () =>
  case (first_cex (refute seeded reverse_goal),
        first_cex (refute seeded reverse_goal)) of
      (SOME a, SOME b) => same_bindings a b
    | _ => false)

val _ = test "max_counterexamples collects several" (fn () =>
  case refute (random |> upd_substrate Compute |> upd_iterations 10
                 |> upd_size 1 |> upd_seed (SOME 1)
                 |> upd_max_counterexamples 3) ``(x : num) = x + 1`` of
      Counterexample cexs => length cexs = 3
    | _ => false)

val _ = test "a seed draws the same values on every substrate" (fn () =>
  let
    fun run s = first_cex (refute (random |> upd_iterations 3 |> upd_size 10
                                     |> upd_seed (SOME ~1) |> upd_substrate s)
                                  ``(x : num) = x + 1``)
  in
    case (run Compute, run NativeSML) of
        (SOME a, SOME b) => same_bindings a b
      | _ => false
  end)

val _ = test "an unseeded run completes" (fn () =>
  case refute (random |> upd_iterations 2 |> upd_size 2) ``(x : num) = 0`` of
      Model _ => false
    | NoModel => false
    | _ => true)

val _ = test "random stays Genuine on a specialised relation" (fn () =>
  genuine (refute (seeded |> upd_max_counterexamples 1 |> upd_iterations 100
                     |> upd_timeout 300.0)
                  ``SORTED $= (xs : num list) ==> SORTED $= (x :: xs)``))

(* Generated whole and filtered, a list of length 40 almost never shows
   up; built from 40 element variables, every candidate meets the premise.
   Random testing alone, since narrowing reaches such a list without the
   plan. *)
val _ = test "a LENGTH premise generates lists of exactly that length"
  (fn () =>
    genuine_certified (refute (random |> upd_timeout 30.0
                                      |> upd_seed (SOME 42))
      ``!w : num list. LENGTH w = 40 ==> EVERY (\x. x = 0) w``))

(* Each list's elements are fresh variables, distinct from the other's;
   reusing names would generate one variable twice, and the Compute
   substrate would reject the plan. *)
val _ = test "two LENGTH premises of one element type both generate"
  (fn () =>
    genuine_certified (refute (exhaustive |> upd_substrate Compute
                                          |> upd_size 2 |> upd_sequential true)
      ``!xs ys : num list. LENGTH xs = 3 /\ LENGTH ys = 3 ==> xs = ys``))

(* ------------------------------------------------------------------- *)
(* Narrowing backend                                                   *)
(* ------------------------------------------------------------------- *)

val _ = section "narrowing backend"

val nar = narrowing |> upd_substrate NativeSML

(* A true goal's narrowing search must run through its size: a search the
   deadline ended, or one that gave up on part of the space, would leave
   the goal unrefuted having covered nothing in particular.  A give-up only
   adds its reason and the search goes on, so the size marker alone shows
   neither; the reasons must be exactly the exhaustion and the size.  At
   size 5 each such goal here takes under 0.2 s; one takes 2.6 s at
   size 6. *)
fun narrowing_ran_through size outcome =
  outcome == Unknown ["narrowing: narrowing search exhausted",
                      "narrowing: searched up to size " ^ Int.toString size]

fun narrowed_through cfg goal =
  narrowing_ran_through 5 (refute (cfg |> upd_size 5) goal)

fun has_hole tm = String.isSubstring "_" (Parse.term_to_string tm)

val _ = test "a ground hit is certified" (fn () =>
  refute (nar |> upd_size 1) ``(b : bool)`` |> single_cex_where (fn c =>
    #backend c = "narrowing" andalso #substrate c = "native" andalso
    certifies ``(b : bool)`` c andalso binding_is c ``b : bool`` ``F``))

(* Narrowing's shapes are shared by depth and type: at size 10 this
   type's shapes unfold to about 8^10 nodes.  Both extraction and the
   compile of the generated program must see each shape once, or the call
   never finishes. *)
val _ = Datatype.Datatype
  `rf_wide = RFWLeaf bool
           | RFWNode rf_wide rf_wide rf_wide rf_wide
                     rf_wide rf_wide rf_wide rf_wide`

val _ = test "narrowing refutes over a wide datatype's shapes in time" (fn () =>
  refute (nar |> upd_size 10) ``(t : rf_wide) <> RFWLeaf F``
  |> single_cex_where (fn c =>
    #backend c = "narrowing" andalso #substrate c = "native" andalso
    certifies ``(t : rf_wide) <> RFWLeaf F`` c))

val _ = test "a partial hit keeps its hole and is certified" (fn () =>
  let
    val cfg = nar |> upd_size 1 |> upd_evals [``xs : num list``]
      |> upd_quiet false
    val (outcome, text) = capture 1 (fn () =>
      refute cfg ``NULL (xs : num list)``)
  in
    single_cex_where (fn c =>
      certifies ``NULL (xs : num list)`` c andalso
      (case #evals c of [(_, v)] => Term.aconv v ``[0] : num list``
                      | _ => false) andalso
      (case #bindings c of [(_, v)] => has_hole v | _ => false)) outcome
    andalso String.isSubstring "_" text
  end)

val _ = test "certify false keeps the hole, drops the certificate" (fn () =>
  refute (nar |> upd_size 1 |> upd_certify false) ``NULL (xs : num list)``
  |> single_cex_where (fn c =>
       is_genuine c andalso uncertified c andalso
       (case #bindings c of [(_, v)] => has_hole v | _ => false)))

val exists_goal = ``?x : rg_enum. rx_enum_code x = 3``

val _ = test "existential replay is certified" (fn () =>
  refute (nar |> upd_size 2) exists_goal
    |> single_cex_where (certifies exists_goal) andalso
  refute (nar |> upd_size 2 |> upd_certify false) exists_goal
    |> single_cex_where (fn c => is_genuine c andalso uncertified c) andalso
  unknown_with "allow_existentials"
    (refute (nar |> upd_size 2 |> upd_allow_existentials false) exists_goal))

(* With no current theory, a tactic proof fails.  Given the hints [0] and
   [40], the model replay first splits on the existential's instance and
   cannot combine the split; it must go on to the witness [40] and certify
   the goal. *)
val _ = test "a failed case split goes on to the next candidate" (fn () =>
  let
    val goal = ``?n : num. (\k : num. k < 40 /\ n < 5) = (\k. T)``
    fun hint tm = {term = tm, source = Refute_Cert_Model.SkolemValue,
                   provenance = NONE}
    fun certify () =
      #1 (Refute_Cert_Model.certify_portfolio_detailed_rich
            {original = goal, env = [], holes = [],
             hints = [hint ``0 : num``, hint ``40 : num``],
             policy = Refute_Cert_Model.default_policy 10000,
             deadline = NONE})
    val saved = Context.snapshot ()
    val result =
      (Context.restore no_theory;
       Portable.finally (fn () => Context.restore saved) certify ())
  in
    case result of
        Refute_Cert_Model.Certified theorem =>
          Term.aconv (Thm.concl theorem) (boolSyntax.mk_neg goal) andalso
          null (Thm.hyp theorem)
      | _ => false
  end)

(* A universal witness keeps its unrefined positions as free variables, so
   the existential leaf below one holds [num]-typed holes.  The case split
   must follow the cover, not the leaf's first splittable free variable:
   the holes are recursive, and splitting them never terminates. *)
val hole_exists_goal =
  ``NULL (xs : num list) \/ ?x : rg_enum. rx_enum_code x = 3``

val _ = test "a witness hole does not divert the existential case split"
  (fn () =>
    refute (nar |> upd_size 2) hole_exists_goal
      |> single_cex_where (certifies hole_exists_goal))

val _ = test "mixed and incomplete prefixes are certified" (fn () =>
  let
    val mixed = ``(b : bool) /\ (?x : rg_enum. rx_enum_code x = 3)``
    val incomplete = ``?y : bool. (x : num) = 0 /\ (y \/ x = 1)``
  in
    refute (nar |> upd_size 2) mixed |> single_cex_where (certifies mixed)
    andalso
    refute (nar |> upd_size 2) incomplete
      |> single_cex_where (certifies incomplete)
  end)

(* Not [?n. n = 4], which normalization unwinds to [T]. *)
val _ = test "an exhausted narrowing search is Unknown" (fn () =>
  List.all (fn cfg => unknown_with "narrowing search exhausted"
                        (refute cfg ``?n : num. n + 1 = 5``))
    [nar |> upd_size 2, nar |> upd_size 2 |> upd_certify false] andalso
  unknown_with "narrowing search exhausted"
    (refute (nar |> upd_size 2) ``?xs : bool list. LENGTH xs = 3``))

(* A quantifier behind a connective in a case branch reaches narrowing's
   prefix: prenexing brings it to the branch's head and lifts it out of
   the case.  Before, it stayed in the branch, where narrowing gets stuck
   on a choice.  The second goal's case comes from unwinding; the third
   is a case over literals, one [literal_case] over a lambda. *)
local
  val false_goals =
    [``!xs. case oHD (xs : num list) of
              NONE => T | SOME x => x < 3 ==> ?z. z < x``,
     ``!f : bool -> num option.
         (!b x. f b = SOME x ==> x < 3 ==> ?z. z < x) ==> f T = NONE``,
     ``!n : num. case n of 0 => T | 1 => (n < 3 ==> ?z. z + n < 1) | _ => T``]
  val true_goals =
    [``!xs. case oHD (xs : num list) of
              NONE => T | SOME x => x < 3 ==> ?z. x < z``,
     ``!n : num. case n of 0 => T | 1 => (n < 3 ==> ?z. n < z) | _ => T``]
in
  val _ = test "narrowing refutes a quantifier behind a connective in a case"
    (fn () =>
      List.all (genuine_certified o
                refute (nar |> upd_size 10 |> upd_sequential true))
        false_goals andalso
      List.all (fn goal =>
          refute (nar |> upd_size 5) goal ==
            Unknown ["narrowing: narrowing search exhausted",
                     "narrowing: searched up to size 5"])
        true_goals)
end

val _ = test "true existential goals never yield Genuine" (fn () =>
  let
    fun sound size goal =
      List.all (fn certify =>
        not (genuine (refute (nar |> upd_size size |> upd_certify certify
                                |> upd_abort_potential true) goal)))
        [true, false]
  in
    sound 2 ``?f : (bool -> bool) -> bool. f (\x. x) /\ ~f (\x. ~x)`` andalso
    sound 2 ``?f : rg_enum -> bool. f RGRed /\ f RGGreen /\ ~f RGBlue`` andalso
    sound 3 ``?p : (rg_enum -> bool) # bool.
                FST p RGRed /\ FST p RGGreen /\ ~FST p RGBlue`` andalso
    (* binder sides that normalization cannot unwind *)
    sound 2 ``!x : num. ?y. PRE y = x`` andalso
    sound 2 ``!p : num # num. ?n. PRE n = FST p + SND p`` andalso
    sound 2 ``!xs : num list. ?ys. DROP 1 ys = xs``
  end)

val _ = test "datatype and custom enumerations" (fn () =>
  refute (nar |> upd_size 1) ``(x : rg_shallow) = RGDeep RGShallow``
    |> single_cex_where (fn c =>
         Option.isSome (#cert c) andalso
         binding_is c ``x : rg_shallow`` ``RGShallow``) andalso
  refute (nar |> upd_size 1) ``(x : rg_custom_matrix) = RGCustomA``
    |> single_cex_where (fn c =>
         Option.isSome (#cert c) andalso
         binding_is c ``x : rg_custom_matrix`` ``RGCustomB``) andalso
  refute (nar |> upd_size 2) ``(s : bool set) = UNIV``
    |> single_cex_where (fn c => is_genuine c andalso Option.isSome (#cert c)))

val _ = test "partial function and product witnesses" (fn () =>
  refute (nar |> upd_size 2) ``FST ((f : bool -> bool # bool) F)``
    |> single_cex_where (fn c =>
         Option.isSome (#cert c) andalso
         (case #bindings c of [(_, v)] => has_hole v | _ => false)) andalso
  refute (nar |> upd_size 1) ``FST (p : bool # bool)``
    |> single_cex_where (fn c =>
         Option.isSome (#cert c) andalso
         (case #bindings c of
              [(_, v)] => pairSyntax.is_pair v andalso has_hole v
            | _ => false)) andalso
  refute (nar |> upd_size 3 |> upd_abort_potential true)
         ``FST (p : (bool -> bool) # bool) F = FST p T``
    |> single_cex_where (fn c =>
         case #bindings c of
             [(_, v)] => not (null (#1 (combinSyntax.strip_update
                                          (pairSyntax.dest_pair v |> #1))))
           | _ => false))

(* A bounded universal whose body keeps a binder is not made a list
   search: [EVERY (\x. ?y. P x y) l] traps the existential where no
   prenexing reaches it, and its extraction met [@]; so does [?!y]. *)
val _ = test "an existential under a bounded implication is refuted"
  (fn () =>
    List.all (fn goal =>
      List.all (fn cfg =>
        refute cfg goal |> single_cex_where (fn c =>
          is_genuine c andalso certifies goal c))
        [narrowing, nar])
      [``!x : num. x < 5 ==> ?y. y + 1 = x``,
       ``!z : num. z = 3 ==> !x : num. x < 5 ==> ?y. y + 1 = x``,
       ``!x : num. x < 5 ==> ?!y. y + 1 = x``,
       ``!n : num. n < 5 ==> ?b : bool. if b then n = 0 else n = 1``,
       ``!x : num. x < 5 ==> ?y : word8. w2n y + 1 = x``] andalso
    List.all (fn goal =>
      List.all (fn cfg => narrowed_through cfg goal) [narrowing, nar])
      [``!x : num. 0 < x ==> ?y. y + 1 = x``,
       ``!z : num. z = 3 ==> !x : num. x < 5 ==> 0 < x ==> ?y. y + 1 = x``,
       ``!x : num. 0 < x ==> ?!y. y + 1 = x``,
       ``!n : num. n < 5 ==> ?b : bool. if b then n < 3 else 2 < n``]
    andalso
    (* nested where no prefix strips it, a bounded universal whose body
       has a binder over an enumerable type is a list search for
       exhaustive search *)
    let
      val goal = ``!p : bool. p =
        !n : num. n < 5 ==> ?b : bool. if b then n = 0 else n = 1``
    in
      refute exhaustive goal |> single_cex_where (fn c =>
        is_genuine c andalso certifies goal c)
    end)

(* A record holding a function is finitized as a product of its fields,
   so narrowing generates it, as a binder, as an existential, and as a
   function's range or domain.  A field the search never looked at is
   the irrelevant marker, a free variable named [_]. *)
val _ = Datatype.Datatype
  `rg_account = <| rg_nonce : num; rg_flag : bool;
                   rg_store : rg_enum -> num |>`

val _ = test "records with a function field are narrowed" (fn () =>
  let
    val nonce = ``!a : rg_account. a.rg_nonce = 0``
    val store = ``!a : rg_account. a.rg_store RGRed = 0``
    val ranged =
      ``!f : rg_enum -> rg_account. (f RGRed).rg_store RGBlue = 0``
    val exists = ``!x : num. x < 3 ==> ?a : rg_account. a.rg_nonce + 1 = x``
    val domain = ``!(g : rg_account -> bool) a. g a``
    val owner = ``!(own : rg_enum -> rg_account -> bool) a. own RGRed a``
    val true_goals =
      [``!a : rg_account. (a with rg_nonce := 1).rg_store = a.rg_store``,
       ``!x : num. 0 < x ==> ?a : rg_account. a.rg_nonce + 1 = x``,
       ``!(g : rg_account -> num) a b. a = b ==> g a = g b``]
    fun irrelevant tm =
      List.exists (fn v => #1 (Term.dest_var v) = "_") (Term.free_vars tm)
    fun refuted cfg goal =
      refute cfg goal |> single_cex_where (fn c =>
        is_genuine c andalso certifies goal c)
  in
    List.all (fn cfg =>
      (refute cfg nonce |> single_cex_where (fn c =>
         is_genuine c andalso certifies nonce c andalso
         (case #bindings c of [(_, v)] => irrelevant v | _ => false))) andalso
      refuted cfg store andalso refuted cfg ranged andalso
      refuted cfg exists andalso refuted cfg domain andalso
      refuted cfg owner andalso
      List.all (fn goal => narrowed_through cfg goal) true_goals)
      [narrowing, nar]
  end)

val _ = test "function witnesses are updates and lambdas" (fn () =>
  refute (nar |> upd_size 2) ``(f : bool -> bool) F = f T``
    |> single_cex_where (fn c =>
         Option.isSome (#cert c) andalso
         binding_is c ``f : bool -> bool`` ``(T =+ F) (\x. T)``) andalso
  refute (nar |> upd_size 1) ``(f : (bool -> bool) -> bool) (\x. T)``
    |> single_cex_where (fn c =>
         Option.isSome (#cert c) andalso
         binding_is c ``f : (bool -> bool) -> bool``
                      ``\g : bool -> bool. F``))

(* The lambda witness for [f] leaves a beta-redex in the existential's
   body; the replayed refutation of the existential must keep it. *)
val lambda_exists_goal = ``?x : bool. (f : bool -> bool) x``

val _ = test "an existential applying a lambda witness is certified"
  (fn () =>
    refute (nar |> upd_size 1) lambda_exists_goal
      |> single_cex_where (fn c =>
           certifies lambda_exists_goal c andalso
           binding_is c ``f : bool -> bool`` ``\x : bool. F``))

(* The search refines only [f]; the existential over [g] stays a variable,
   which the replay keeps at its function type.  The true variant has a
   witness, [\x. T]. *)
val unrefined_function_exists =
  ``?g : bool -> bool. (f : (bool -> bool) -> bool) g``

val _ = test "an unrefined function-typed existential is certified"
  (fn () =>
    refute (nar |> upd_size 1) unrefined_function_exists
      |> single_cex_where (fn c =>
           certifies unrefined_function_exists c andalso
           binding_is c ``f : (bool -> bool) -> bool``
                        ``\g : bool -> bool. F``) andalso
    not_refuted (refute (nar |> upd_size 1)
      ``?g : bool -> bool. (f : (bool -> bool) -> bool) g \/ ~f (\x. T)``))

val _ = test "finite_functions false refuses function domains" (fn () =>
  let val outcome = refute (nar |> upd_size 2 |> upd_finite_functions false)
                           ``(f : bool -> bool) F = f T``
  in unknown_with "function type" outcome andalso
     unknown_with "before finitization" outcome
  end)

val _ = test "narrowing reaches MEM" (fn () =>
  genuine (refute narrowing ``!l : num list. MEM 0 l``))

(* A pair list whose element datatype mentions the same pair list again.
   Lazily, the pair and the list are generated datatypes, and the element's
   registration meets them while their own is still under way; each must be
   registered once, or its equality and the element's constructor name two
   different ML types and the program does not compile. *)
val _ = test "narrowing compares a pair list nested in its element" (fn () =>
  genuine (refute nar
    ``!al : (num # rg_nest) list. ~MEM (1, RGNInt 0) al``))

(* An alternative id denotes the same character at every depth, so the
   generated program needs one reconstruction arm per character, not one
   per (depth, character).  Emitting the depth-indexed form instead makes
   a [char] carrier cost 256 arms and 256 shape entries at every depth of
   the window, and compiling that program alone outruns the budget. *)
val _ = test "narrowing refutes char and string goals" (fn () =>
  refute narrowing ``!c : char. c <> #"z"``
    |> single_cex_where (fn c => binding_is c ``c : char`` ``#"z"``)
  andalso
  refute narrowing ``!s : string. s <> "ab"``
    |> single_cex_where (fn c => binding_is c ``s : string`` ``"ab"``))

val _ = test "narrowing publishes an uncertified dependent interval"
  (fn () =>
    refute narrowing ``!i : num. lo <= i /\ i < LENGTH l ==> EL i l <= k``
    |> cex_where (fn c => is_genuine c andalso uncertified c))

(* A two-column case matrix with a wildcard, as a case expression and as
   equations, where [Define] expands the wildcard into one equation per
   remaining constructor pair.  Compiled as a flattened matrix, every row
   tests several constructors and falls through to the next row; with the
   rows chained through local closures, Poly/ML copied each closure into
   every test, and the program did not compile within the budget. *)
val _ = Datatype.Datatype
  `rg_cm_key = RGK1 num | RGK2 num | RGK3 | RGK4 | RGK5 num | RGK6`
val _ = Datatype.Datatype
  `rg_cm_val = RGV1 bool | RGV2 num | RGV3 num | RGV4 | RGV5 (num list) |
               RGV6 num | RGV7 | RGV8 num`

val rx_matrix_def = TotalDefn.Define
  `rx_matrix k v = case (k, v) of
       (RGK1 n, RGV2 m) => m <= n
     | (RGK2 n, RGV3 m) => m <= n
     | (RGK3, RGV1 b) => b
     | (RGK4, RGV4) => T
     | (RGK5 n, RGV5 l) => LENGTH l <= n
     | (RGK6, RGV6 m) => T
     | (RGK3, RGV8 m) => m = 0
     | (RGK6, RGV7) => T
     | _ => F`

val rx_matrix_eqn_def = TotalDefn.Define
  `(rx_matrix_eqn (RGK1 n) (RGV2 m) = (m <= n)) /\
   (rx_matrix_eqn (RGK2 n) (RGV3 m) = (m <= n)) /\
   (rx_matrix_eqn RGK3 (RGV1 b) = b) /\
   (rx_matrix_eqn RGK4 RGV4 = T) /\
   (rx_matrix_eqn (RGK5 n) (RGV5 l) = (LENGTH l <= n)) /\
   (rx_matrix_eqn RGK6 (RGV6 m) = T) /\
   (rx_matrix_eqn RGK3 (RGV8 m) = (m = 0)) /\
   (rx_matrix_eqn RGK6 RGV7 = T) /\
   (rx_matrix_eqn _ _ = F)`

val _ = test "narrowing compiles a two-column case matrix" (fn () =>
  genuine (refute (nar |> upd_timeout 5.0)
    ``rx_matrix RGK4 v ==> v <> RGV4``))

val _ = test "narrowing compiles a two-argument equation matrix" (fn () =>
  genuine (refute (nar |> upd_timeout 5.0)
    ``rx_matrix_eqn RGK4 v ==> v <> RGV4``))

val _ = test "narrowing declines by name what it cannot enumerate" (fn () =>
  unknown_with "no TypeBase information for :rat"
    (refute narrowing ``(x : rat) = rat_of_num 1``) andalso
  unknown_with "no TypeBase information for :real"
    (refute narrowing ``(x : real) = real_of_num 1``))

(* The certificate normalizes the goal's closure, whose prefix puts the
   free [opt] after [x]; the universal fixed through [SOME] must survive
   there just as it does in the goal narrowing searched. *)
val _ = test "a universal fixed through SOME certifies beside free variables"
  (fn () =>
    let
      val imp = ``!x : num. opt = SOME x ==> x < 3``
      val neg = ``!x : num. ~(opt = SOME x /\ 0 < x)``
    in
      refute (nar |> upd_size 4) imp |> single_cex_where (certifies imp)
      andalso
      refute (nar |> upd_size 4) neg |> single_cex_where (certifies neg)
    end)

(* ------------------------------------------------------------------- *)
(* Finite maps and finite sets                                         *)
(* ------------------------------------------------------------------- *)

val _ = section "finite maps"

val flookup_goal = ``FLOOKUP (fm : num |-> num) 0 = SOME 0``

(* A type with a TypeBase entry but no constructors and no generator. *)
val _ = new_type ("rf_opaque", 0)
val rf_opaque_ty =
  mk_thy_type {Thy = current_theory (), Tyop = "rf_opaque", Args = []}
val _ = TypeBase.write [TypeBasePure.mk_nondatatype_info (rf_opaque_ty,
          {nchotomy = NONE, induction = NONE, size = NONE, encode = NONE})]

val _ = test "a constructorless type asks for a generator" (fn () =>
  let
    fun clean outcome =
      is_unknown outcome andalso not (null (reasons_of outcome)) andalso
      List.all (fn r =>
        r <> "" andalso not (Char.isSpace (String.sub (r, 0))) andalso
        not (List.exists (fn bad => String.isSubstring bad r)
               ["Exception", "induction_of0", "Match"])) (reasons_of outcome)
    val member = mk_comb (mk_var ("p", rf_opaque_ty --> bool),
                          mk_var ("x", rf_opaque_ty))
  in
    List.all (fn outcome => clean outcome andalso
                            unknown_with "register a generator" outcome)
      [refute exhaustive member, refute narrowing member] andalso
    clean (refute exhaustive (mk_eq (mk_var ("x", rf_opaque_ty),
                                     mk_var ("y", rf_opaque_ty))))
  end)

val _ = test "FLOOKUP on an empty map is refuted and certified" (fn () =>
  refute exhaustive flookup_goal |> cex_where (fn c =>
    is_genuine c andalso
    (case #bindings c of [(_, v)] => finite_mapSyntax.is_fempty v
                       | _ => false)) andalso
  refute qc flookup_goal |> cex_where (fn c => is_genuine c andalso
                                                Option.isSome (#cert c)))

val _ = test "true finite-map properties are not refuted" (fn () =>
  refute qc ``FLOOKUP ((FEMPTY : num |-> num) |+ (0, 0)) 0 = SOME 0``
    == NoCounterexample andalso
  not_refuted (refute (qc |> upd_size 2) ``!fm : bool |-> bool.
                                             CARD (FDOM fm) <= 2``) andalso
  genuine (refute (qc |> upd_size 2) ``!fm : bool |-> bool.
                                         CARD (FDOM fm) <= 1``))

val _ = test "finite-map equality is decided during testing" (fn () =>
  let
    val compute = random |> upd_substrate Compute
  in
    refute compute ``FLOOKUP (fm : bool |-> bool) T =
                     FLOOKUP (fm' : bool |-> bool) T ==> fm = fm'``
    |> genuine_certified andalso
    not_refuted (refute (compute |> upd_abort_potential true)
                   ``(fm : bool |-> bool) |+ (F,F) |+ (T,T) =
                     fm |+ (T,T) |+ (F,F)``)
  end)

val _ = test "finite-map search is never exhausted" (fn () =>
  refute (exhaustive |> upd_substrate Compute |> upd_size 2)
         ``FDOM ((fm : num |-> num) |+ (k, v)) = k INSERT FDOM fm``
  == Unknown ["exhaustive: search space not exhausted",
              "exhaustive: searched up to size 2"])

val _ = test "function-update display drops shadowed points" (fn () =>
  case lookup_term_postprocessor ``:num -> num`` of
      NONE => false
    | SOME rewrite =>
        List.all (fn base =>
          let
            val upd = combinSyntax.mk_update
            val shadowed = Term.mk_comb (upd (``1 : num``, ``20 : num``),
                             Term.mk_comb (upd (``1 : num``, ``10 : num``),
                                           base))
            val direct = Term.mk_comb (upd (``1 : num``, ``20 : num``), base)
          in
            Term.aconv (rewrite shadowed) direct
          end)
          [combinSyntax.mk_K_1 (``0 : num``, ``:num``),
           Term.mk_abs (Term.mk_var ("x", ``:num``), ``0 : num``)])

(* ------------------------------------------------------------------- *)
(* Smart generators for inductive premises                             *)
(* ------------------------------------------------------------------- *)

val _ = section "smart generators"

val linear_goal = ``zoo_sg_linear (n : num) ==> n < 3``
val native = exhaustive |> upd_substrate NativeSML

val _ = test
  "sequential search reaches earlier backends before smart compilation"
  (fn () =>
    let
      val enabled = ref false
      val _ = register_backend (stub "selftest-before-smart" ~80 enabled
        (fn _ => fn _ => NoCounterexample))
      val (outcome, text) = with_enabled [enabled] (fn () =>
        capture 2 (fn () =>
          refute (default_config |> upd_sequential true |> upd_timeout 2.5
            |> only [RegisteredBackend "selftest-before-smart", Exhaustive])
            linear_goal))
    in
      outcome == NoCounterexample andalso
      not (String.isSubstring "Refute substrate selection:" text)
    end)

val _ = test "an inductive premise is enumerated at depth" (fn () =>
  with_compset [zoo_sg_linear_compute] (fn () =>
    let val cfg = native |> upd_size 1 |> upd_timeout 5.0 in
      is_unknown (refute (cfg |> upd_depth 3) linear_goal) andalso
      refute (cfg |> upd_depth 4) linear_goal |> cex_where (fn c =>
        #substrate c = "native" andalso is_genuine c andalso
        Option.isSome (#cert c) andalso binding_is c ``n : num`` ``3 : num``)
      andalso
      (case refute (cfg |> upd_depth 4 |> upd_smart_generators false)
                   linear_goal of
           Unknown (r :: _) => r = "exhaustive: search space not exhausted"
         | _ => false)
    end))

(* A smart enumerator's input that is stuck drops its sample on both
   substrates and the enumeration goes on to a later counterexample:
   [xs = []] comes first, in an enumerator's input (a number's and a
   finite map's) and in a smart Guard's. *)
local
  val _ = IndDefLib.Hol_reln
    `rf_enum_succ (0 : num) (0 : num) /\
     (!n m. rf_enum_succ n m ==> rf_enum_succ (SUC n) (SUC m))`
  val _ = IndDefLib.Hol_reln
    `!fm n. (FLOOKUP fm (0 : num) = SOME (n : num)) ==> rf_enum_lookup fm n`
  (* [rf_enum_succ] has no equations to certify by, so the samples
     decide: a counterexample from a sample that wasn't stuck is
     Genuine *)
  fun refuted_on substrate goal =
    case refute (exhaustive |> upd_substrate substrate |> upd_timeout 30.0)
                 goal of
      Counterexample (c :: _) => is_genuine c
    | _ => false
in
  val _ = test "a stuck enumerator input drops only its sample" (fn () =>
    List.all (fn substrate =>
        refuted_on substrate ``rf_enum_succ (HD xs) y ==> y < 1`` andalso
        refuted_on substrate ``rf_enum_lookup (HD ms) y ==> y < 1`` andalso
        with_compset [zoo_sg_linear_compute] (fn () =>
          refuted_on substrate ``zoo_sg_linear (HD xs) ==> xs = []``))
      [NativeSML, Compute])
end

val _ = test "smart_generators false reports the gate" (fn () =>
  let
    val (outcome, text) = capture 2 (fn () =>
      refute (exhaustive |> upd_smart_generators false |> upd_quiet false)
             linear_goal)
  in
    unknown_with "not executable: zoo_sg_linear" outcome andalso
    String.isSubstring "QC backends excluded: not executable" text
  end)

val _ = test "a Horn premise is enumerated" (fn () =>
  let
    val goal = ``ALL_DISTINCT (xs : bool list) ==> LENGTH xs < 1``
    val cfg = exhaustive |> upd_substrate Compute |> upd_size 1
      |> upd_depth 8 |> upd_timeout 5.0
  in
    refute cfg goal |> cex_where (fn c =>
      #substrate c = "compute" andalso is_genuine c andalso
      Option.isSome (#cert c) andalso
      (case binding c ``xs : bool list`` of
           SOME v => not (null (#1 (listSyntax.dest_list v)))
         | NONE => false)) andalso
    (case refute (cfg |> upd_smart_generators false) goal of
         Unknown (r :: _) => r = "exhaustive: search space not exhausted"
       | _ => false)
  end)

val _ = test "duplicate outputs, mutual, string and hygiene premises"
  (fn () =>
    with_compset [zoo_sg_duplicate_compute] (fn () =>
      refute (native |> upd_size 1 |> upd_depth 1)
             ``zoo_sg_duplicate (n : num) p ==> n = 0``
      |> cex_where (fn c => Option.isSome (#cert c) andalso
                            binding_is c ``p : num # num``
                                         ``(1, 1) : num # num``))
    andalso
    List.all (fn (depth, goal) =>
      genuine (refute (native |> upd_certify false |> upd_size 1
                         |> upd_depth depth) goal))
      [(4, ``zoo_sg_native_left (n : num) ==> n = 0``),
       (3, ``zoo_sg_string (s : char list) ==> LENGTH s < 2``),
       (2, ``zoo_sg_hygiene (x : num) y z ==> x = 0``),
       (1, ``(n : num) < 3 ==> zoo_sg_linear n ==> F``)])

val _ = test "static parameters are specialised" (fn () =>
  let
    val cfg = exhaustive |> upd_sequential true |> upd_certify false
    val headline =
      ``zoo_sg_listall (\n:num. n = 500) (xs:num list) ==> LENGTH xs <= 2``
    val twin = Thm.concl (fst (EQ_IMP_RULE (SPEC ``xs : num list``
                 (ISPEC ``\n:num. n = 500`` zoo_sg_listall_compute))))
    val sibling = ``zoo_sg_listall (\n:num. n = 500) (xs:num list) ==>
                    EVERY (\n:num. n = 499) xs``
  in
    refute (cfg |> upd_expect ExpectGenuine) headline |> cex_where (fn c =>
      binding_is c ``xs : num list`` ``[500; 500; 500] : num list``) andalso
    refute (exhaustive |> upd_depth 4 |> upd_size 1)
           ``zoo_sg_listall (\n:num. n = 7) (xs:num list) ==> LENGTH xs <= 2``
    |> cex_where (fn c => binding_is c ``xs : num list``
                                     ``[7; 7; 7] : num list``)
    andalso
    not_refuted (refute (cfg |> upd_size 3) twin) andalso
    refute (cfg |> upd_size 3 |> upd_expect ExpectGenuine) sibling
    |> cex_where (fn c => binding_is c ``xs : num list`` ``[500] : num list``)
  end)

val _ = test "a false listall goal is never NoCounterexample" (fn () =>
  refute exhaustive ``zoo_sg_listall (\n:num. n = 500) (xs:num list) ==> F``
  =/= NoCounterexample)

val _ = test "a negated inductive premise is complemented" (fn () =>
  let
    val goal = ``~zoo_sg_duplicate (n : num) (p : num # num) ==> p = (n, n)``
    val bool_goal =
      ``~zoo_sg_bool_duplicate (x : bool) (y, z) ==> (y, z) = (x, x)``
  in
    List.all (fn (s, name) =>
      refute (exhaustive |> upd_substrate s |> upd_certify false |> upd_size 2
                |> upd_depth 1) goal
      |> cex_where (fn c => #substrate c = name andalso is_genuine c))
      [(NativeSML, "native"), (Compute, "compute")] andalso
    unknown_with "not executable"
      (refute (exhaustive |> upd_sequential true |> upd_smart_generators false)
              ``~zoo_sg_bool_duplicate (x : bool) (y, z) ==> (y, z) <> (x, x)``)
    andalso
    genuine (refute (exhaustive |> upd_size 2 |> upd_sequential true
                       |> upd_certify false |> upd_expect ExpectGenuine)
                    bool_goal) andalso
    with_compset [zoo_sg_bool_duplicate_compute] (fn () =>
      genuine_certified (refute (exhaustive |> upd_size 2
                                   |> upd_substrate Compute
                                   |> upd_sequential true
                                   |> upd_expect ExpectGenuine) bool_goal))
    andalso
    refute (exhaustive |> upd_sequential true |> upd_certify false
              |> upd_expect ExpectNone)
           ``~zoo_sg_bool_duplicate (x : bool) (T, T) ==> x <> T``
    == NoCounterexample andalso
    unknown_with "search space not exhausted"
      (refute (exhaustive |> upd_sequential true |> upd_certify false)
              ``~zoo_sg_bool_stuck (x : bool) (T, T) ==> x <> T``)
  end)

val _ = test "premise reordering is sound both ways" (fn () =>
  List.all (fn (cfg, goal, pins) =>
    List.all (fn reorder =>
      refute (cfg |> upd_reorder_premises reorder |> upd_certify false) goal
      |> cex_where (fn c => is_genuine c andalso
                            List.all (fn (v, x) => binding_is c v x) pins))
      [true, false])
    [(exhaustive |> upd_size 2 |> upd_depth 1,
      ``~zoo_sg_duplicate (n : num) (p : num # num) ==> n = 0 ==> p = (n, n)``,
      [(``n : num``, ``0 : num``)]),
     (exhaustive |> upd_size 3 |> upd_depth 2 |> upd_substrate Compute,
      ``zoo_sg_listall (\n:num. n = 500) (xs:num list) ==> xs = [500] ==> F``,
      [(``xs : num list``, ``[500] : num list``)]),
     (exhaustive |> upd_allow_function_inversion true |> upd_timeout 3.0,
      ``(xs : num list) ++ ys = [1;2;3] ==> ys = [3] ==> F``,
      [(``ys : num list``, ``[3] : num list``),
       (``xs : num list``, ``[1;2] : num list``)])])

val _ = test "function inversion refutes and stays sound" (fn () =>
  genuine (refute (exhaustive |> upd_allow_function_inversion true)
                  ``(xs : num list) ++ ys = [1;2;3] ==> LENGTH xs <> 1``)
  andalso
  not_refuted (refute (exhaustive |> upd_allow_function_inversion true
                         |> upd_size 3 |> upd_sequential true)
                      ``(xs : num list) ++ ys = [1;2;3] ==> LENGTH xs <= 3``))

(* ------------------------------------------------------------------- *)
(* Native substrate                                                    *)
(* ------------------------------------------------------------------- *)

val _ = section "native substrate"

fun both_strategies cfg goal P =
  refute (cfg |> only [Exhaustive]) goal |> cex_where P andalso
  refute (cfg |> only [Random] |> upd_seed (SOME 1)) goal |> cex_where P

fun native_genuine (c : counterexample) =
  #substrate c = "native" andalso is_genuine c

(* Exhaustive's extraction starts only once random's has ended, and the
   wait is off its clock: random's extraction here outlasts random's 2 s
   limit and exhaustive's 1.5 s, and exhaustive still finds the
   counterexample. *)
val _ = test "exhaustive's extraction waits for random's, off its clock"
  (fn () =>
  let
    val random_done = Synchronized.var "random extraction done" false
    val waited = Synchronized.var "exhaustive waited" false
    fun hold (Refute_Eval.Random _) =
          Portable.finally (fn () => Synchronized.change random_done (K true))
            OS.Process.sleep (Time.fromReal 4.0)
      | hold Refute_Eval.Exhaustive =
          Synchronized.change waited (K (Synchronized.value random_done))
      | hold _ = ()
    val hook = Refute_EvalSML.Private.before_extract
    val _ = hook := hold
    val outcome =
      Portable.finally (fn () => hook := (fn _ => ()))
        (refute (default_config |> only [Exhaustive, Random] |> quiet
                   |> upd_substrate NativeSML |> upd_sequential false
                   |> upd_backend_timeout "random" 2.0
                   |> upd_backend_timeout "exhaustive" 1.5)) arith
  in
    Synchronized.value waited andalso
    cex_where (fn c => #backend c = "exhaustive" andalso native_genuine c
                       andalso certifies arith c) outcome
  end)

(* Random's extraction ending, not its backend, lets exhaustive's start:
   the compiler is held here until exhaustive's extraction starts (or
   30 s pass), so random's backend can't end before it. *)
val _ = test "exhaustive's extraction starts once random's ends"
  (fn () =>
  let
    val holding = Synchronized.var "selftest compiler held" false
    val held = Synchronized.var "selftest compiler taken" false
    val random_done = Synchronized.var "random extraction done" false
    val started = Synchronized.var "exhaustive started" (NONE : bool option)
    val _ = Thread.fork (fn () =>
      Refute_EvalSML.Private.with_compiler_lock (fn () =>
        let val deadline = Time.+ (Time.now (), Time.fromReal 30.0)
        in
          Synchronized.change holding (K true);
          Synchronized.change held (K true);
          ignore (Synchronized.timed_access started (K (SOME deadline))
            (fn NONE => NONE | some => SOME ((), some)));
          Synchronized.change holding (K false)
        end), [])
    val _ = Synchronized.guarded_access held
      (fn true => SOME ((), true) | false => NONE)
    fun hold (Refute_Eval.Random _) =
          Portable.finally (fn () => Synchronized.change random_done (K true))
            OS.Process.sleep (Time.fromReal 1.0)
      | hold Refute_Eval.Exhaustive =
          Synchronized.change started (K (SOME
            (Synchronized.value random_done andalso
             Synchronized.value holding)))
      | hold _ = ()
    val hook = Refute_EvalSML.Private.before_extract
    val _ = hook := hold
    val outcome =
      Portable.finally (fn () => hook := (fn _ => ()))
        (refute (default_config |> only [Exhaustive, Random] |> quiet
                   |> upd_substrate NativeSML |> upd_sequential false
                   |> upd_timeout 3.0)) arith
  in
    Synchronized.value started = SOME true andalso genuine_certified outcome
  end)

(* A backend never waits for itself: one awaiting its own name would wait
   off its clock until it ended. *)
val _ = test "a backend's await of its own name returns at once"
  (fn () =>
  let
    val enabled = ref false
    fun run _ _ =
      (Timeout.apply (Time.fromSeconds 30) Refute_Core.await_backend
         "selftest-self-await";
       Unknown ["the await returned"])
    val _ = register_backend (stub "selftest-self-await" ~73 enabled run)
  in
    with_enabled [enabled] (fn () =>
      unknown_with "the await returned"
        (refute (default_config |> quiet |> upd_timeout 2.0
                   |> only [RegisteredBackend "selftest-self-await"]) ``T``))
  end)

(* Another backend's compile is off a backend's clock: random waits here
   5 s for the compiler, past its 3 s limit, and still finds the
   counterexample. *)
val _ = test "a backend's wait for another's compile is off its clock"
  (fn () =>
  let
    val holding = Synchronized.var "selftest compiler held" false
    val _ = Thread.fork (fn () =>
      Refute_EvalSML.Private.with_compiler_lock (fn () =>
        (Synchronized.change holding (K true);
         OS.Process.sleep (Time.fromReal 5.0))), [])
    val _ = Synchronized.guarded_access holding
      (fn true => SOME ((), true) | false => NONE)
  in
    genuine_certified
      (refute (random |> upd_substrate NativeSML |> upd_timeout 3.0) arith)
  end)

val _ = test "native handles MEM, option maps and compound updates" (fn () =>
  both_strategies (native |> upd_size 4)
    ``nub (xs : num list ++ ys) = nub xs ++ nub ys`` native_genuine andalso
  both_strategies (native |> upd_size 4)
    ``(m : num -> num option) k = SOME (v : num) ==> m k = NONE``
    native_genuine andalso
  genuine (refute (exhaustive |> upd_size 4)
                  ``(m : num -> num option) k = SOME (v : num) ==> m k = NONE``)
  andalso
  both_strategies (native |> upd_size 3)
    ``((SOME 1 =+ T) (upd_f : num option -> bool)) NONE`` native_genuine)

(* Native exhaustive and random testing, and narrowing, all through
   extraction: a counterexample from each, certified. *)
val native_small = native |> upd_size 3

fun native_refuted goal =
  let
    fun certified c = native_genuine c andalso Option.isSome (#cert c)
  in
    both_strategies native_small goal certified andalso
    cex_where certified (refute nar goal)
  end

fun native_not_refuted goal =
  not_refuted (refute (native_small |> only [Exhaustive]) goal) andalso
  not_refuted (refute (native_small |> only [Random] |> upd_seed (SOME 1))
                      goal) andalso
  narrowed_through nar goal

(* Finite sets are fEMPTY/fINSERT chains: native code reads a set through
   its elements, and the compset through chain rules (Refute_EvalFset), so
   both substrates see the set and not the chain.  Narrowing refines a set
   through the same constructors. *)
val fset_cfg = exhaustive |> upd_size 3
val fset_substrates = [(NativeSML, "native"), (Compute, "compute")]

fun fset_refuted goal =
  List.all (fn (substrate, name) =>
    both_strategies (fset_cfg |> upd_substrate substrate) goal (fn c =>
      #substrate c = name andalso is_genuine c andalso
      Option.isSome (#cert c)))
    fset_substrates andalso
  refute nar goal |> cex_where (fn c =>
    native_genuine c andalso Option.isSome (#cert c))

(* A refusal or a timeout would leave a goal unrefuted too, so every back
   end must report the search run through its sizes.  The true goals run
   uncertified, as the finite-map equalities do: certification would
   discard a wrong native answer and the search would go on, where
   uncertified it surfaces as a counterexample.  A stuck Compute instance
   is skipped rather than reported, so [fset_evaluates] shows separately
   that the compset decides each operation on ground chains. *)
fun fset_not_refuted goal =
  let
    fun searched outcome =
      not_refuted outcome andalso unknown_with "searched up to size 2" outcome
    val cfg = default_config |> quiet |> upd_size 2 |> upd_certify false
  in
    List.all (fn (substrate, _) =>
      let val cfg = cfg |> upd_substrate substrate
      in
        searched (refute (cfg |> only [Exhaustive]) goal) andalso
        searched (refute (cfg |> only [Random] |> upd_seed (SOME 1)
                            |> upd_iterations 200) goal)
      end)
      fset_substrates andalso
    narrowing_ran_through 2
      (refute (cfg |> only [Narrowing] |> upd_substrate NativeSML) goal)
  end

fun fset_evaluates tm = aconv (rhs (concl (bossLib.EVAL tm))) T

val _ = Datatype.Datatype `fs_box = FsNone | FsSome (num fset)`
val _ = Datatype.Datatype `fs_rec = <| fs_tags : num fset; fs_count : num |>`

val _ = test "finite sets are generated and refuted" (fn () =>
  List.all fset_refuted
    [``fIN 1 (s : num fset) ==> fIN 2 s``,
     ``fIN 1w (s : word8 fset) ==> fIN 2w s``,
     ``fEMPTY = (s : num fset)``,
     ``fINSERT (x : num) s = s``,
     ``fUNION (s : num fset) t = s``,
     ``fDELETE (x : num) s = s``,
     ``fIMAGE SUC (s : num fset) = s``,
     ``fBIGUNION (ss : num fset fset) = fEMPTY``,
     ``fset_ABS (l : num list) = fEMPTY``,
     ``fset_ABS (l : string) = fEMPTY``,
     ``fCARD (fINSERT (1 : num) s) = fCARD s + 1``,
     ``(b = FsSome s) ==> fIN (1 : num) s``,
     ``fIN 1 r.fs_tags ==> r.fs_count = fCARD r.fs_tags``,
     (* fIMAGE, fUNION and fBIGUNION compare no elements of what they
        read, so a set of functions is no reason to refuse them; only
        SUC's image, 1, refutes this *)
     ``fIN (x : num) (fIMAGE (\f. f 0)
         (fBIGUNION (fINSERT (fUNION (fINSERT SUC fEMPTY)
                                     (fINSERT (\n. n) fEMPTY)) fEMPTY))) ==>
       x = 0``])

val _ = test "the compset decides finite-set operations on chains" (fn () =>
  List.all fset_evaluates
    [``fIN (2 : num) (fINSERT 2 (fINSERT 1 fEMPTY))``,
     ``~fIN (3 : num) (fINSERT 2 (fINSERT 1 fEMPTY))``,
     ``fIN (3 : num) (fUNION (fINSERT 1 fEMPTY) (fINSERT 3 fEMPTY))``,
     ``~fIN (1 : num) (fDELETE 1 (fINSERT 1 (fINSERT 2 (fINSERT 1 fEMPTY))))``,
     ``fIN (2 : num) (fIMAGE SUC (fINSERT 1 fEMPTY))``,
     ``fIN (2 : num) (fBIGUNION (fINSERT (fINSERT 1 fEMPTY)
                                   (fINSERT (fINSERT 2 fEMPTY) fEMPTY)))``,
     ``fIN (2 : num) (fset_ABS [1; 2])``,
     ``fCARD (fINSERT (1 : num) (fINSERT 2 (fINSERT 1 fEMPTY))) = 2``,
     ``fINSERT 1 (fINSERT 2 (fINSERT 1 fEMPTY)) =
       fINSERT 2 (fINSERT 1 (fEMPTY : num fset))``,
     ``fINSERT 1 (fINSERT 2 fEMPTY) <> fINSERT 1 (fEMPTY : num fset)``])

val _ = test "finite-set operations leave true properties alone" (fn () =>
  List.all fset_not_refuted
    [``fIN (x : num) (fINSERT x s)``,
     ``fIN (x : num) (fUNION s t) <=> fIN x s \/ fIN x t``,
     ``fIN (y : num) s /\ y <> x ==> fIN y (fDELETE x s)``,
     ``fIN (x : num) s ==> fIN (SUC x) (fIMAGE SUC s)``,
     ``fIN (x : num) s /\ fIN s ss ==> fIN x (fBIGUNION ss)``,
     ``fIN (x : num) (fset_ABS l) <=> MEM x l``,
     ``fCARD (fINSERT (x : num) s) <= fCARD s + 1``,
     ``fINSERT 1 (fINSERT 2 (s : num fset)) = fINSERT 2 (fINSERT 1 s)``,
     ``fINSERT 1 (fINSERT 1 (s : num fset)) = fINSERT 1 s``])

(* A let-bound local function reaches the extractor as the binding
   [f x y = e] whichever way it was written (pairSyntax's [dest_anylet]
   presents [let f = \x y. e] the same way). *)
val _ = test "let-bound local functions are extracted" (fn () =>
  List.all native_refuted
    [``let f x y = x + y : num in f a b = a``,
     ``let f = \x y. x + y : num in f a b = a``,
     ``let f (x, y) = x + y : num in f (a, b) = a``,
     ``let f x = x + 1 : num; g y = y * 2 : num in f (g a) = g (f a)``]
  andalso
  List.all native_not_refuted
    [``let f x y = x + y : num in f a b = f b a``,
     ``let f = \x y. x + y : num in f a b = f b a``])

val _ = test "bounded quantifiers inside definitions are extracted" (fn () =>
  with_compset [zoo_all_small_compute, zoo_sorted_compute,
                zoo_pairs_bounded_compute] (fn () =>
    List.all native_refuted
      [``zoo_all_small l ==> EVERY (\x. x < 2) l``,
       ``zoo_sorted l ==> ALL_DISTINCT l``,
       ``zoo_pairs_bounded l m ==> EVERY (\x. x < 2) l``]
    andalso
    List.all native_not_refuted
      [``zoo_all_small l ==> EVERY (\x. x < 3) l``,
       ``zoo_sorted (x :: l) ==> zoo_sorted l``,
       ``zoo_pairs_bounded l m ==> zoo_pairs_bounded m l``]))

(* Narrowing already matched word literals lazily; the strict pattern is
   what native exhaustive and random exercise. *)
val _ = test "a word literal is a strict case pattern" (fn () =>
  let
    fun certified c = native_genuine c andalso Option.isSome (#cert c)
  in
    both_strategies native_small
      ``(case (w : word8) of 0w => (1 : num) | _ => 2) = 1`` certified andalso
    (* random draws over all of word8 rarely hit one value *)
    (refute (native_small |> only [Exhaustive])
      ``(case (w : word8) of 0w => (1 : num) | 1w => 3 | _ => 2) <> 3``
     |> cex_where certified) andalso
    not_refuted (refute (native_small |> only [Exhaustive])
      ``(case (w : word8) of 0w => (0 : num) | _ => 1) < 2``) andalso
    not_refuted (refute (native_small |> only [Random] |> upd_seed (SOME 1))
      ``(case (w : word8) of 0w => (0 : num) | _ => 1) < 2``)
  end)

val _ = test "FUNPOW and COUNT_LIST are primitives in both modes" (fn () =>
  List.all native_refuted
    [``FUNPOW SUC n (m : num) = m``,
     ``FUNPOW (\xs : num list. 0 :: xs) n [] = []``,
     ``MEM (x : num) (COUNT_LIST n) ==> x < 2``]
  andalso
  List.all native_not_refuted
    [``FUNPOW SUC n (m : num) = n + m``,
     ``LENGTH (FUNPOW (\xs : num list. 0 :: xs) n []) = n``,
     ``MEM (x : num) (COUNT_LIST n) ==> x < n``])

local
  val bits = exhaustive |> upd_substrate NativeSML |> upd_timeout 60.0
    |> upd_sequential true |> upd_size 3
in
  (* Each goal is false at a word in 0 .. 3, the values exhaustive
     testing tries at size 3; a hit is certified only when HOL's own
     evaluation of the bit-field operator agrees with the native one, so
     the certificate checks the primitive's semantics, including an empty
     [h < l] field. *)
  val _ = test "bit-field operators run natively and certify" (fn () =>
    List.all (fn goal => genuine_certified (refute bits goal))
      [``!w : 256 word. ((255 >< 128) w : 128 word) = (127 >< 0) w``,
       ``!a : 128 word. !b : 128 word. ((a @@ b) : 256 word) = b @@ a``,
       ``!w : 64 word. (1 '' 1) w = (1 -- 1) w``,
       ``!w : 64 word. (63 -- 60) w = (3 -- 0) w``,
       ``!w : 64 word. ((1 >< 1) w : 8 word) = 0w``,
       ``!w : 64 word. (3 -- 5) w = w``,
       ``!w : 64 word. ((3 >< 5) w : 4 word) = w2w w``])

  (* Fixed inputs where a wrong primitive would differ: the field
     straddles the top bit, sits at the top bit, is empty ([h < l]) on a
     nonzero word, and the halves of a join carry different values.
     Each goal is false exactly when the native value is HOL's, since
     the certificate replays the evaluation in HOL. *)
  val _ = test "bit-field primitives agree with HOL on fixed inputs"
    (fn () =>
      List.all (fn goal => genuine_certified (refute bits goal))
        [``!b : bool. b \/ (70 -- 60) (0xF0000000F0000020w : 64 word) <> 15w``,
         ``!b : bool. b \/ (63 -- 60) (0xF0000000F0000020w : 64 word) <> 15w``,
         ``!b : bool. b \/ (63 -- 32) (0xF0000000F0000020w : 64 word)
                            <> 0xF0000000w``,
         ``!b : bool. b \/ (7 '' 4) (0xF0000000F0000020w : 64 word) <> 0x20w``,
         ``!b : bool. b \/ (3 -- 5) (0xF0000000F0000020w : 64 word) <> 0w``,
         ``!b : bool. b \/ (3 '' 5) (0xF0000000F0000020w : 64 word) <> 0w``,
         ``!b : bool. b \/ ((3 >< 5) (0xF0000000F0000020w : 64 word) : 4 word)
                            <> 0w``,
         ``!b : bool. b \/
                      ((70 >< 60) (0xF0000000F0000020w : 64 word) : 8 word)
                      <> 15w``,
         ``!b : bool. b \/ ((35 >< 4) (0xF0000000F0000020w : 64 word) : 8 word)
                            <> 2w``,
         ``!b : bool. b \/ (((0xABw : 8 word) @@ (0xCDw : 8 word)) : 16 word)
                            <> 0xABCDw``,
         ``!b : bool. b \/ (((0xABw : 8 word) @@ (0xCDw : 8 word)) : 12 word)
                            <> 0xBCDw``])

  val _ = test "bit-field witnesses agree with Compute" (fn () =>
    List.all (fn goal =>
      let
        val cfg = bits |> upd_size 2
        fun first s = first_cex (refute (cfg |> upd_substrate s) goal)
      in
        case (first NativeSML, first Compute) of
            (SOME a, SOME b) =>
              is_genuine a andalso is_genuine b andalso same_bindings a b
          | _ => false
      end)
      [``!w : 64 word. (1 '' 1) w = (1 -- 1) w``,
       ``!a : 32 word. !b : 32 word. ((a @@ b) : 64 word) = b @@ a``])
end

(* A specification is keyed by its left-hand side's head constant and hides
   that constant's own definition: [zoo_hidden_pick_spec] shadows
   [zoo_hidden_def] the way [pred_set]'s [GSPECIFICATION] shadows
   [bool$IN_DEF].  The presented specification is refused for its shape, and
   extraction recovers the real equations from the constant's home theory.
   [zoo_opaque] is the other side: a specification introduces it and it has
   no definition anywhere, so it never becomes executable at all.  That
   refusal is the executability gate's, not extraction's -- it is reached
   before a substrate is chosen -- and all this pins of it is that it names
   the constant rather than failing anonymously. *)
val _ = test "native recovers a definition hidden by a specification"
  (fn () =>
    both_strategies (native |> upd_size 3) ``!n : num. zoo_hidden n``
      native_genuine andalso
    unknown_with "zoo_opaque"
      (refute (native |> upd_size 3) ``!n : num. zoo_opaque n``))

val _ = test "native char-list primitives" (fn () =>
  List.all (fn goal =>
    refute (native |> upd_smart_generators false |> upd_iterations 100
              |> upd_size 3 |> upd_sequential true) goal
    |> cex_where (fn c => native_genuine c andalso Option.isSome (#cert c)))
    [``!s : string. SNOC #"a" s = s``,
     ``!s : string. s <> [] ==> LAST s = #"a"``,
     ``!s : string. s <> [] ==> FRONT s = s``,
     ``!s : string. ALL_DISTINCT s ==> LENGTH s < 2``])

(* Finite maps are FEMPTY/FUPDATE chains in the generated code, read
   through their entries, so an operation sees the map and not the chain.
   Narrowing refines a map through the same constructors. *)
val _ = test "native finite-map primitives refute false properties" (fn () =>
  List.all native_refuted
    [``FLOOKUP ((f : num |-> num) |+ (k, v)) k = FLOOKUP f k``,
     ``k IN FDOM (f : num |-> num) ==> k IN FDOM (f \\ k')``,
     ``((f : num |-> num) |+ (k, v)) ' k' = f ' k'``,
     ``FLOOKUP (FUNION (f : num |-> num) g) k = FLOOKUP g k``,
     ``FEVERY (\(k, v). v < 2) ((f : num |-> num) |+ (k, v))``,
     ``FCARD ((f : num |-> num) |+ (k, v)) = FCARD f + 1``,
     ``FLOOKUP ((f : bool |-> num) |+ (k, v)) k' = FLOOKUP f k'``,
     ``FEVERY (\(k, v). v = 0) (f : num |-> num) \/ FCARD f < 2``])

val _ = test "native finite-map primitives leave true properties alone"
  (fn () =>
    List.all native_not_refuted
      [``FLOOKUP ((f : num |-> num) |+ (k, v)) k = SOME v``,
       ``k IN FDOM ((f : num |-> num) \\ k') ==> k IN FDOM f``,
       ``FLOOKUP (FUNION (f : num |-> num) g) k =
         (case FLOOKUP f k of NONE => FLOOKUP g k | SOME v => SOME v)``,
       ``FEVERY (\(k, v). v < 2) (f : num |-> num) ==>
         FEVERY (\(k, v). v < 2) (f \\ k)``,
       ``FCARD ((f : num |-> num) \\ k) <= FCARD f``])

val _ = test "native SUBMAP" (fn () =>
  native_refuted ``(f : num |-> num) |+ (k, v) SUBMAP f`` andalso
  native_not_refuted ``((f : num |-> num) \\ k) SUBMAP f``)

(* Certification would discard a structural "counterexample" to a true
   equality (Compute decides the instance true) and the search would just
   go on, so the true goals run uncertified: a structural comparison then
   surfaces as a counterexample.  A refusal (an unextractable type, a
   substrate declining) would also leave the goals unrefuted, so the
   outcome must be a search that ran out, not a refusal. *)
fun fmap_searched goal =
  let
    fun searched outcome =
      not_refuted outcome andalso
      not (unknown_with "extract" outcome) andalso
      not (unknown_with "substrate" outcome) andalso
      not (unknown_with "executable" outcome) andalso
      not (unknown_with "HOL_ERR" outcome)
    val uncertified = native_small |> upd_certify false
  in
    searched (refute (uncertified |> only [Exhaustive]) goal) andalso
    searched (refute (uncertified |> only [Random] |> upd_seed (SOME 1))
                     goal) andalso
    narrowed_through (nar |> upd_certify false) goal
  end

val _ = test "native finite-map equality is extensional" (fn () =>
  fmap_searched
    ``(f : num |-> num) |+ (1, 2) |+ (3, 4) = f |+ (3, 4) |+ (1, 2)`` andalso
  fmap_searched ``(f : num |-> num) |+ (k, 1) |+ (k, 2) = f |+ (k, 2)``
  andalso
  native_refuted ``(f : num |-> num) |+ (k, 1) = f |+ (k, 2)`` andalso
  native_refuted ``FLOOKUP (f : bool |-> bool) T = FLOOKUP f' T ==> f = f'``)

(* Sets are membership predicates: [EMPTY], [INSERT] and a comprehension
   [{ x | P x }] compile to functions, and [DRESTRICT] keeps the entries
   whose key the function accepts.  A smart generator planned from a
   premise's definition is gated like a goal, so plain enumeration reaches
   the sets through their definitions. *)
val set_native = native |> upd_size 4 |> upd_smart_generators false

fun set_refuted goal =
  let
    fun certified c = native_genuine c andalso Option.isSome (#cert c)
  in
    both_strategies set_native goal certified andalso
    cex_where certified (refute nar goal)
  end

fun set_not_refuted goal =
  not_refuted (refute (set_native |> only [Exhaustive]) goal) andalso
  not_refuted (refute (set_native |> only [Random] |> upd_seed (SOME 1))
                      goal) andalso
  narrowed_through nar goal

val _ = test "sets and DRESTRICT are extracted" (fn () =>
  List.all set_refuted
    [``zoo_in_small x ==> x < 2``,
     ``zoo_in_either x a b ==> x = a``,
     ``zoo_in_empty x \/ x < 2``,
     ``FLOOKUP (zoo_restrict_small f) k = FLOOKUP f k``,
     ``FLOOKUP (zoo_restrict_to (f |+ (k, v)) k) k = NONE``] andalso
  List.all set_not_refuted
    [``zoo_in_small x ==> x < 3``,
     ``~zoo_in_empty x``,
     ``zoo_in_either x a a ==> x = a``,
     ``FLOOKUP (zoo_restrict_to f k) k = FLOOKUP f k``,
     ``k IN FDOM (zoo_restrict_small f) ==> k < 2``])

val _ = test "a comprehension that is not a membership predicate is refused"
  (fn () =>
    unknown_with "not a membership predicate"
      (refute (native_small |> only [Exhaustive])
         ``zoo_in_shifted x ==> x < 2``))

val _ = test "finite sets and SUBMAP pass the executable gate" (fn () =>
  let
    val cfg = qc |> upd_timeout 30.0 |> upd_sequential true
      |> upd_seed (SOME 42) |> only [Exhaustive] |> upd_size 8
  in
    genuine_certified (refute cfg ``!x : num. x IN {1; 2} ==> x = 1``)
    andalso
    (* [{}] is the constant the gate used to refuse *)
    genuine_certified (refute cfg ``!x : num. x NOTIN {} ==> x = 1``)
    andalso
    genuine_certified (refute cfg
      ``!f : num |-> num. f SUBMAP FEMPTY |+ (1, 2)``) andalso
    not_refuted (refute cfg ``!f : num |-> num. FEMPTY SUBMAP f``)
  end)

val _ = test "substrates agree on small goals" (fn () =>
  let
    val base = default_config |> quiet |> upd_iterations 100 |> upd_size 3
      |> upd_sequential true
    fun agree s1 s2 strategy goal =
      case (refute (base |> upd_substrate s1 |> strategy) goal,
            refute (base |> upd_substrate s2 |> strategy) goal) of
          (Counterexample (a :: _), Counterexample (b :: _)) =>
            same_bindings a b andalso #backend a = #backend b
        | (NoCounterexample, NoCounterexample) => true
        | (Unknown _, Unknown _) => true
        | _ => false
    val strategies =
      only [Exhaustive] :: map (fn s => fn c => c |> only [Random]
                                               |> upd_seed (SOME s)) [1, 2, 3]
    val goals = [reverse_goal, arith, ``(x : refute$rf3) = rf3_1``]
  in
    List.all (fn goal => List.all (fn strategy =>
      agree Compute NativeSML strategy goal) strategies) goals
  end)

(* A word64 random draw takes several draws of the 64-bit PRNG
   ([Refute_Eval.random_word]), and both substrates must consume them in
   the same order.  Almost every draw refutes this goal, so the witness is
   the draw itself and comparing witnesses really compares streams. *)
val _ = test "word64 random draws agree across substrates" (fn () =>
  let
    val goal = ``!w : word64. w = 0w``
    val cfg = random |> upd_seed (SOME 7) |> upd_iterations 10
      |> upd_sequential true
    fun draw s = first_cex (refute (cfg |> upd_substrate s) goal)
  in
    case (draw NativeSML, draw Compute) of
        (SOME a, SOME b) =>
          is_genuine a andalso is_genuine b andalso same_bindings a b
      | _ => false
  end)

(* A premise [n = 0] (or [n = SUC m]) is bound, not split on: every
   substrate computes a num as a numeral, never a constructor term, so a
   [Split] on [0] could not be compiled to native code ("unknown
   constructor num$0"). *)
val _ = test "native code refutes a zero premise" (fn () =>
  List.all (fn goal =>
    List.all (fn (substrate, name) =>
      List.all (fn cfg =>
        refute (cfg |> upd_substrate substrate) goal
        |> cex_where (fn c => #substrate c = name andalso is_genuine c
                              andalso certifies goal c))
        [exhaustive, random |> upd_seed (SOME 1)])
      [(NativeSML, "native"), (Compute, "compute")])
    [``(n : num) = 0 ==> F``, ``(n : num) = SUC m ==> F``,
     ``(n : num) <> 0``, ``(if b then 1 else 0) = (0 : num) ==> b``])

(* Native code compiles the word-width constants at a numeral index type as
   the numbers they denote, a field [word_slice_alt] and the rotations at
   any width, and a polymorphic record's constructor at the record's
   instance.  Before, [dimindex_def] reached [CARD univ] and was declined,
   the [FCP] definitions of [word_slice_alt], [word_ror] and [word_rol] had
   no TypeBase information, and the record's generic constructor declared a
   datatype over ['a]. *)
local
  fun native_certifies goal =
    refute native goal
    |> cex_where (fn c => native_genuine c andalso certifies goal c)
  val _ = Datatype.Datatype
    `rf_native_desc = <| rf_valid : 'a -> bool ; rf_width : num |>`
  val _ = TotalDefn.Define
    `rf_native_uint n = <| rf_valid := (\x : num. x < n) ; rf_width := n |>`
  val _ = Datatype.Datatype
    `rf_native_order = <| rf_a : num ; rf_b : num ; rf_c : bool |>`
  (* record literals written out of declaration order, and one whose
     outer update overrides an inner one *)
  val _ = TotalDefn.Define
    `rf_native_swap n = <| rf_b := 2 ; rf_a := n ; rf_c := T |>`
  val _ = TotalDefn.Define
    `rf_native_mixed n c = <| rf_c := c ; rf_b := 2 ; rf_a := n |>`
  val _ = TotalDefn.Define
    `rf_native_twice n = <| rf_a := n ; rf_b := 2 ; rf_c := T |> with rf_a := 3`
in
  val _ = test "native code evaluates word-width constants" (fn () =>
    List.all native_certifies
      [``x = fcp$dimindex (:256) ==> x <> 256``,
       ``x = words$dimword (:160) ==> x <> 2 ** 160``,
       ``x = words$INT_MIN (:8) ==> x <> 128``,
       ``x = words$INT_MAX (:256) ==> x <> 2 ** 255 - 1``,
       ``x = words$UINT_MAX (:8) ==> x <> 255``])
  (* [word_slice_alt]'s bounds inside, past and at the width, each
     counterexample the all-ones word, whose field an inclusive [h] would
     get wrong; rotations by less than, more than and exactly the width *)
  val _ = test "native code evaluates word_slice_alt and rotations" (fn () =>
    List.all native_certifies
      [``byte$word_slice_alt 7 2 (w : word12) <> 0x7Cw``,
       ``byte$word_slice_alt 20 9 (w : word12) <> 0xE00w``,
       ``byte$word_slice_alt 12 0 (w : word12) <> 0xFFFw``,
       ``byte$word_slice_alt 3 3 (w : word12) <> 0w``,
       ``w = 0xABCw ==> words$word_ror (w : word12) 4 <> 0xCABw``,
       ``w = 0xABCw ==> words$word_ror (w : word12) 16 <> 0xCABw``,
       ``w = 0xABCw ==> words$word_rol (w : word12) 4 <> 0xBCAw``,
       ``w = 0xABCw ==> words$word_rol (w : word12) 12 <> 0xABCw``,
       ``w = 0x0123456789ABCDEFw ==>
         words$word_rol (w : word64) 8 <> 0x23456789ABCDEF01w``])
  val _ = test "native code builds records at their instance and in order"
    (fn () => List.all native_certifies
      [``(rf_native_uint 256).rf_valid n ==> F``,
       ``(rf_native_swap n).rf_a <> 1``,
       ``(rf_native_mixed n c).rf_a <> 1``,
       ``n = 5 ==> (rf_native_twice n).rf_a <> 3``])
  (* A boolean primitive compiled to an infix comparison must stay one
     operand when it heads a list cons. *)
  val _ = test "native code conses a boolean comparison primitive"
    (fn () => List.all native_certifies
      [``HD (ODD n :: l) ==> F``,
       ``HD (EVEN n :: l) ==> F``,
       ``HD (word_lsb (w : word8) :: l) ==> F``,
       ``HD (word_msb (w : word8) :: l) ==> F``,
       ``HD (NULL (s : string) :: l) ==> F``])
end

(* Compute defines its enumerator programs inside the theory bracket, so
   the smart-generator goal is what actually drives the revert. *)
val _ = test "compute leaves the theory untouched" (fn () =>
  let
    val baseline = footprint ()
    val cfg = default_config |> quiet |> upd_substrate Compute
      |> upd_iterations 100 |> upd_size 2 |> upd_sequential true
  in
    ignore (refute (cfg |> only [Exhaustive]) reverse_goal);
    ignore (refute (cfg |> only [Random] |> upd_seed (SOME 1)) reverse_goal);
    ignore (refute (cfg |> only [Exhaustive] |> upd_depth 1)
              ``~zoo_sg_duplicate (n : num) (p : num # num) ==> p = (n, n)``);
    footprint () = baseline
  end)

(* Auto's chain is native then compute, and the trace test below pins the
   walk itself. *)
val _ = test "Auto picks a substrate per goal" (fn () =>
  let
    val cfg = default_config |> quiet |> upd_size 3 |> upd_iterations 30
    fun picks name goal strategy =
      refute (cfg |> strategy) goal |> cex_where (fn c => #substrate c = name)
    val ex = only [Exhaustive]
    fun rnd c = c |> only [Random] |> upd_seed (SOME 1)
  in
    picks "native" reverse_goal ex andalso picks "native" reverse_goal rnd
    andalso
    picks "compute" ``(r : rg_record) = s`` ex andalso
    picks "compute" ``(r : rg_record) = s`` rnd andalso
    picks "native" ``(w : word64) = 0w`` rnd andalso
    picks "compute" ``(f : rg_enum -> bool) RGRed`` ex andalso
    picks "compute" ``(f : rg_enum -> bool) RGRed`` rnd
  end)

val _ = test "an explicit substrate declines by name" (fn () =>
  let
    val goal = ``(r : rg_record) = s``
    fun declines s needle strategy =
      unknown_with needle (refute (default_config |> quiet |> upd_substrate s
                                     |> strategy) goal)
    val ex = only [Exhaustive]
    fun rnd c = c |> only [Random] |> upd_seed (SOME 1)
    val native = exhaustive |> upd_substrate NativeSML
  in
    declines NativeSML "custom generator registered" ex andalso
    declines NativeSML "custom generator registered" rnd andalso
    unknown_with "custom generator registered for :rg_custom_matrix"
      (refute native ``(x : rg_custom_matrix) = RGCustomA``)
  end)

(* The three message flags are process-global, and a compiled test's
   bracket outlives admission: a sibling backend of the same call runs on
   another worker while it is held.  So the quiet window is each piece of
   theory work, not the bracket's lifetime -- and it must be given back on
   the raising path too. *)
val _ = test "a theory bracket leaves the global message flags alone"
  (fn () =>
    let
      val saved_info = !Feedback.emit_INFO
      val saved_tyvar = HOLFlags.get_bflag Parse.notify_on_tyvar_guess
      fun restore () =
        (Feedback.emit_INFO := saved_info;
         HOLFlags.set_bflag (Parse.notify_on_tyvar_guess, saved_tyvar))
    in
      (* Compare against a baseline this test sets, never the ambient one.
         Every Refute call above has already used a quiet window, so a
         window that fails to give a flag back leaves it false here -- and
         a test that read the flag as its own baseline would then compare
         false against false and pass on the strength of the leak. *)
      Portable.finally restore (fn () =>
        let
          val _ = Feedback.emit_INFO := true
          val _ = HOLFlags.set_bflag (Parse.notify_on_tyvar_guess, true)
          val held = Refute_EvalEnum.held_bracket (fn () => ())
          val _ = Refute_EvalEnum.start_held_bracket held (fn () => ())
          val held_info = !Feedback.emit_INFO
          val held_tyvar = HOLFlags.get_bflag Parse.notify_on_tyvar_guess
          val _ = Refute_EvalEnum.close_held_bracket held
          val quiet =
            Refute_EvalEnum.quiet_theory_work (fn () => !Feedback.emit_INFO)
          val after_info = !Feedback.emit_INFO
          val after_tyvar = HOLFlags.get_bflag Parse.notify_on_tyvar_guess
          val restored_after_raise =
            (Refute_EvalEnum.quiet_theory_work
               (fn () => raise Fail "quiet_theory_work"); false)
            handle Fail _ => !Feedback.emit_INFO
        in
          held_info andalso held_tyvar andalso
          after_info andalso after_tyvar andalso
          not quiet andalso restored_after_raise
        end) ()
    end)

val _ = test "trace 2 reports selection and the race" (fn () =>
  let
    val (_, selection) = capture 2 (fn () =>
      refute (exhaustive |> upd_size 2 |> upd_quiet false)
             ``(r : rg_record) = s``)
    (* Slow forks: a back end is still unforked when the winner answers. *)
    val slow_fork = SOME (fn () => OS.Process.sleep (Time.fromMilliseconds 20))
    val (outcome, race) = capture 2 (fn () =>
      Lib.with_flag (ParList_Test.fork_hook, slow_fork)
        (refute (default_config |> upd_size 0 |> upd_timeout 10.0)) ``T``)
  in
    List.all (fn needle => String.isSubstring needle selection)
      ["native is inapplicable: custom generator registered",
       "selected compute"] andalso
    outcome == NoCounterexample andalso
    List.all (fn needle => String.isSubstring needle race)
      ["Refute backend started (weight 30): exhaustive",
       "Refute backend started (weight 20): random",
       "Refute backend started (weight 10): narrowing"] andalso
    (not kodkodi_configured orelse
     String.isSubstring "Refute backend started (weight 50): kodkod" race)
  end)

(* A constant native code has no equations for ([CHOICE], [@]) doesn't
   decline the problem: native code stubs it, a sample reaching the stub
   is stuck as on compute, the search is incomplete, and its reasons name
   the constant. *)
local
  val _ = TotalDefn.Define
    `rf_stub_wrap (G : 'a -> bool) f s = OWHILE G f s`
  val _ = TotalDefn.Define
    `rf_stub_unreached b (s : bool set) = if b then F else CHOICE s`
  val _ = TotalDefn.Define `rf_stub_pick (s : bool set) = CHOICE s`
  val _ = TotalDefn.Define `rf_stub_second (x : bool) (y : bool) = y`
  fun on substrate =
    exhaustive |> upd_substrate substrate |> upd_timeout 10.0
  fun stuck_on name =
    "exhaustive: native code has no equations for " ^ name ^
    "; samples reaching it were stuck"
  (* The outcome, the candidate counts and the trace at level 2.  The
     counts' "conclusions evaluated" leaves out samples stuck in the
     conclusion; a premise stuck or false counts alike. *)
  fun run_counted substrate goal =
    let
      val (outcome, text) = capture 2 (fn () =>
        refute (on substrate |> upd_quiet false) goal)
      val counts =
        List.filter (String.isSubstring "exhaustive: candidates generated")
          (String.tokens (fn c => c = #"\n") text)
    in
      (outcome, counts, text)
    end
  fun same_split goal =
    let val native_counts = #2 (run_counted NativeSML goal)
    in
      not (null native_counts) andalso
      native_counts = #2 (run_counted Compute goal)
    end
in
  val _ = test "a stub no sample reaches leaves native as compute" (fn () =>
    let
      val goal = ``rf_stub_unreached T s ==> F``
      val (native, native_counts, _) = run_counted NativeSML goal
      val (compute, compute_counts, _) = run_counted Compute goal
      val (auto, auto_counts, auto_text) = run_counted Auto goal
    in
      not (null native_counts) andalso
      native == compute andalso native_counts = compute_counts andalso
      auto == native andalso auto_counts = native_counts andalso
      String.isSubstring "Refute substrate selection: selected native\n"
        auto_text andalso
      not (String.isSubstring "handed over" auto_text)
    end)

  (* Native code evaluates the unused argument and reaches [CHOICE];
     compute leaves [CHOICE s] unreduced and decides the sample. *)
  val _ = test "under Auto a sample reaching a stub hands over to compute"
    (fn () =>
      let val goal = ``rf_stub_second (rf_stub_pick s) b ==> F``
      in
        (case run_counted Auto goal of
           (Counterexample (c :: _), _, text) =>
             certifies goal c andalso
             List.all (fn line => String.isSubstring line text)
               ["Refute substrate selection: selected native\n",
                "Refute substrate selection: native handed over at " ^
                "pred_set$CHOICE (no equations)\n",
                "Refute substrate selection: selected compute\n"]
         | _ => false) andalso
        unknown_with (stuck_on "pred_set$CHOICE")
          (refute (on NativeSML) goal)
      end)

  (* In the second goal, stuck in the conclusion, conclusions evaluated
     counts exactly the decided samples: [b = T] decides, [b = F] reaches
     [CHOICE]. *)
  val _ = test "samples reaching a stub are stuck as on compute" (fn () =>
    let
      val goal = ``b \/ rf_stub_pick s``
      val numbers =
        List.mapPartial Int.fromString o
        String.tokens (not o Char.isDigit)
    in
      List.all (fn goal =>
          case refute (on Compute) goal of
            Unknown reasons =>
              refute (on NativeSML) goal
                == Unknown (reasons @ [stuck_on "pred_set$CHOICE"]) andalso
              same_split goal
          | _ => false)
        [``b ==> rf_stub_pick s``, goal] andalso
      (case run_counted NativeSML goal of
         (Unknown _, [line], _) =>
           (case numbers line of
              [_, satisfied, evaluated] =>
                0 < evaluated andalso evaluated < satisfied
            | _ => false)
       | _ => false)
    end)

  (* [F /\ x = F], [T \/ x = T] and [x ==> T = T] on native code as on
     compute, whichever side is stuck *)
  val _ = test "a connective decided by its other side isn't stuck"
    (fn () =>
      List.all (fn goal =>
          List.all (fn substrate =>
              case refute (on substrate) goal of
                Counterexample (c :: _) => certifies goal c
              | _ => false)
            [NativeSML, Compute])
        [``rf_stub_pick s /\ b``, ``(rf_stub_pick s \/ b) ==> c``,
         ``(rf_stub_pick s ==> b) ==> c``])

  (* Narrowing has no substrate to hand over to: [b = T] is stuck. *)
  val _ = test "narrowing names the constant its samples were stuck on"
    (fn () =>
      let
        val outcome = refute (nar |> upd_size 2 |> upd_timeout 30.0)
                        ``b ==> rf_stub_pick s``
      in
        unknown_with "narrowing search exhausted" outcome andalso
        unknown_with "native code has no equations for pred_set$CHOICE"
          outcome
      end)
end

(* [OWHILE] runs by [OWHILE_THM] on both substrates, written in the goal
   or behind a definition, without a global compset rule, and a loop that
   doesn't end leaves its sample stuck within the substrate's bound; the
   limit is far above what reaching that bound takes. *)
local
  fun on substrate =
    exhaustive |> upd_substrate substrate |> upd_timeout 600.0
  fun refuted_on_both goal =
    List.all (fn substrate =>
        case refute (on substrate) goal of
          Counterexample (c :: _) => certifies goal c
        | _ => false)
      [NativeSML, Compute]
in
  val _ = test "a loop runs by its unfolding" (fn () =>
    refuted_on_both ``OWHILE (\n:num. n < 3) SUC 0 = SOME x ==> x = 2`` andalso
    refuted_on_both ``rf_stub_wrap (G : bool -> bool) f s = SOME t ==> G t``
    andalso
    not (List.exists (fn ((name, _), transforms) =>
                        name = "OWHILE" andalso not (null transforms))
           (computeLib.listItems (computeLib.the_compset ()))))

  (* [b = T] is stuck on both substrates.  Native code also decides it by
     its strict [/\] beside the stuck loop; certification and the display
     term then evaluate the same loop. *)
  val _ = test "a loop that doesn't end leaves its sample stuck" (fn () =>
    List.all (fn substrate =>
        case refute (on substrate)
               ``OWHILE (\n:num. b) SUC 0 = NONE ==> F`` of
          Unknown reasons =>
            List.exists (String.isSubstring "search space not exhausted")
              reasons andalso
            not (List.exists (String.isSubstring "timed out") reasons)
        | _ => false)
      [NativeSML, Compute] andalso
    let
      val goal = ``OWHILE (\n:num. b) SUC 0 <> NONE /\ ~b``
      val config = on NativeSML |> upd_evals [``OWHILE (\n:num. b) SUC 0``]
    in
      case refute config goal of
        Counterexample (c :: _) =>
          certifies goal c andalso length (#evals c) = 1
      | _ => false
    end)

  (* Native code ends this loop, and rebuilding [x] from it takes more
     unfoldings than one certification evaluation runs; the counterexample
     is found, certified or not. *)
  val _ = if selftest_level < 2 then () else
    test "a loop native code ends past the certification bound is found"
      (fn () =>
        is_cex (refute (on NativeSML)
          ``OWHILE (\n:num. n < 150000) SUC 0 = SOME x ==> x < 150000``))
end

(* ------------------------------------------------------------------- *)
(* Function-recursive datatypes                                        *)
(* ------------------------------------------------------------------- *)

val _ = section "function-recursive datatypes"

val itree_true =
  ``!(t : (num, bool, num) itree$itree).
      itree$itree_CASE t (\r:num. T) T
        (\e:bool f:num->(num,bool,num)itree$itree. T)``

val _ = test "exhaustive refuses, random searches" (fn () =>
  unknown_with "recursive under a function type"
    (refute exhaustive
       ``!(t : (num, bool, num) itree$itree). (t = itree$Ret 0) \/
                                              (t <> itree$Ret 0)``) andalso
  genuine (refute random ``!(t : (num, bool, num) itree$itree).
                             t = itree$Ret 0``) andalso
  unknown_with "before finitization"
    (refute (nar |> upd_size 2)
            ``(left : (num, bool, num) itree$itree) = right``))

val _ = test "random never claims NoCounterexample for itree" (fn () =>
  let
    val cfg = random |> upd_size 2 |> upd_iterations 20 |> upd_seed (SOME 1)
      |> upd_timeout 3.0
    val outcome = refute cfg itree_true
  in
    unknown_with "random search exhausted" outcome andalso
    not (unknown_with "timed out" outcome) andalso
    ((ignore (refute (cfg |> upd_expect ExpectNone) itree_true); false)
     handle e as Feedback.HOL_ERR _ =>
       String.isSubstring "random search exhausted"
         (Feedback.exn_to_string e))
  end)

(* A mutual family loaded from an ancestor theory has no [COPY] entry
   tying its members together: each member is [ORIG], with one shared
   induction theorem.  Generators must still see one family, or each
   member's generator asks for the other's forever and no backend
   starts. *)
val _ = test "a mutual family from an ancestor theory gets generators"
  (fn () =>
    let
      fun orig ty =
        case TypeBasePure.induction_of0 (valOf (TypeBase.fetch ty)) of
          TypeBasePure.ORIG _ => true
        | TypeBasePure.COPY _ => false
      val goal = ``!v : api_mval. v <> ApiMArr (ApiMDyn [])``
    in
      orig ``:api_mval`` andalso orig ``:api_marr`` andalso
      genuine (refute (exhaustive |> upd_timeout 5.0) goal) andalso
      genuine (refute (nar |> upd_timeout 5.0) goal)
    end)

(* ------------------------------------------------------------------- *)
(* Rationals and reals                                                 *)
(* ------------------------------------------------------------------- *)

val _ = section "rat and real"

val compute10 = exhaustive |> upd_size 10 |> upd_substrate Compute
val not_exhausted_10 =
  Unknown ["exhaustive: search space not exhausted",
           "exhaustive: searched up to size 10"]

fun compute_certified outcome =
  cex_where (fn c => #substrate c = "compute" andalso is_genuine c andalso
                     Option.isSome (#cert c)) outcome

fun numeral_display tm =
  let
    val text = Parse.term_to_string tm
    val body = if String.isPrefix "-" text orelse String.isPrefix "~" text
               then String.extract (text, 1, NONE) else text
  in
    List.all (fn c => Char.isDigit c orelse c = #"/" orelse c = #" ")
      (String.explode body) andalso
    not (String.isSubstring "abs_rat" text) andalso
    not (String.isSubstring "abs_frac" text)
  end

val _ = test "rat operations are decidable under Auto" (fn () =>
  List.all (fn goal => compute_certified (refute qc goal))
    [``(x : rat) = rat_of_num 0``, ``!x y : rat. x <= y``,
     ``!x y : rat. x >= y``, ``!x : rat. x > 0``, ``!x y : rat. x < y``,
     ``!x : rat. x + 1 = x``, ``!x : rat. x - 1 = x``, ``!x : rat. x * 2 = x``,
     ``!x : rat. x / 2 = x``, ``!x : rat. rat$rat_ainv x = x``,
     ``!x : rat. rat$rat_minv x = x``])

val _ = test "real operations are decidable under Auto" (fn () =>
  List.all (fn goal => compute_certified (refute qc goal))
    [``(x : real) = real_of_num 0``, ``!x y : real. x <= y``,
     ``!x y : real. x >= y``, ``!x : real. x > 0``, ``!x y : real. x < y``,
     ``!x : real. x + 1 = x``, ``!x : real. x - 1 = x``,
     ``!x : real. x * 2 = x``, ``!x : real. x / 2 = x``,
     ``!x : real. abs x = x``, ``!x : real. x pow 2 = x``])

val _ = test "rat and real searches are never exhausted" (fn () =>
  refute compute10 ``!x : rat. x < x + 1`` == not_exhausted_10 andalso
  refute compute10 ``!x : real. x < x + 1`` == not_exhausted_10 andalso
  refute compute10 ``!x : rat. x <= x`` == not_exhausted_10 andalso
  refute compute10 ``!x : real. x <= x`` == not_exhausted_10 andalso
  refute (compute10 |> only [Random]) ``!x : rat. x < x + 1``
    == Unknown ["random: random search exhausted",
               "random: searched up to size 10"] andalso
  refute (compute10 |> only [Random]) ``!x : real. x < x + 1``
    == Unknown ["random: random search exhausted",
               "random: searched up to size 10"])

val _ = test "rat and real witnesses display as numerals" (fn () =>
  List.all (fn goal =>
    refute qc goal |> cex_where (fn c =>
      case #bindings c of [(_, v)] => numeral_display v | _ => false))
    [``(x : rat) = rat_of_num 1``, ``(x : real) = real_of_num 1``] andalso
  List.all (fn goal =>
    refute qc goal |> cex_where (fn c =>
      is_genuine c andalso Option.isSome (#cert c) andalso
      length (#bindings c) = 4 andalso
      List.all (numeral_display o #2) (#bindings c) andalso
      List.exists (fn (_, v) =>
        let val t = Parse.term_to_string v in
          String.isPrefix "-" t orelse String.isPrefix "~" t
        end) (#bindings c)))
    [``!a b c d : rat. a <= b /\ c <= d ==> a * c <= b * d``,
     ``!a b c d : real. a <= b /\ c <= d ==> a * c <= b * d``])

val _ = test "closed rat and real goals are decided" (fn () =>
  List.all (fn goal =>
    refute compute10 goal == NoCounterexample andalso
    refute (compute10 |> only [Random]) goal == NoCounterexample andalso
    refute (default_config |> quiet) goal == NoCounterexample)
    [``rat_of_num 2 * rat_of_num 3 = rat_of_num 6``,
     ``inv (2 : real) * 2 = 1``])

(* ------------------------------------------------------------------- *)
(* Words, type-variable instantiation, subtype transport               *)
(* ------------------------------------------------------------------- *)

val _ = section "words and instantiation"

val word_goal = ``(w : 'a word) + 1w <> 0w``
val poly_goal = ``(!x y:'a. x = y) ==> (!x y:'b. x = y)``
val proxies_reason =
  "polymorphic search covered only configured monomorphic proxies"

fun witness_width outcome =
  case first_cex outcome of
      SOME {bindings = [(_, v)], ...} =>
        SOME (fcpSyntax.dest_int_numeric_type (wordsSyntax.dim_of v))
    | _ => NONE

local
  val wide = qc |> upd_timeout 60.0 |> upd_sequential true
    |> upd_seed (SOME 42) |> upd_size 3 |> upd_iterations 40
  fun substrates body = List.all body [NativeSML, Compute]
  fun top_word width =
    wordsSyntax.mk_wordi
      (Arbnum.- (Arbnum.pow (Arbnum.fromInt 2, Arbnum.fromInt width),
                 Arbnum.one), width)
  fun msb_word width =
    wordsSyntax.mk_wordi
      (Arbnum.pow (Arbnum.fromInt 2, Arbnum.fromInt (width - 1)), width)
  (* Only [2 ** 256 - 1] refutes the wrap, so a hit at all means the
     boundary values were generated; the certificate replays it in HOL. *)
  fun certified_at var value c =
    is_genuine c andalso Option.isSome (#cert c) andalso
    binding_is c var value
  val wrap_goal = ``!w : 256 word. w2n (w + 1w) = w2n w + 1``
in
  val _ = test "256-bit wrap is refuted at the top boundary, exhaustively"
    (fn () => substrates (fn s =>
      refute (wide |> upd_substrate s |> only [Exhaustive]) wrap_goal
      |> cex_where (certified_at ``w : 256 word`` (top_word 256))))

  val _ = test "256-bit wrap is refuted by random draws alone"
    (fn () => substrates (fn s =>
      refute (wide |> upd_substrate s |> only [Random]) wrap_goal
      |> cex_where (certified_at ``w : 256 word`` (top_word 256))))

  (* At the sign bit, [w + 1w] is a big negative odd number, which an
     arithmetic shift must round down.  Native code alone shifts with
     [IntInf]; Compute rewrites by HOL's theorems. *)
  val _ = test "256-bit arithmetic shift right rounds down" (fn () =>
    not (is_cex (refute (wide |> upd_timeout 10.0 |> upd_substrate NativeSML
                           |> only [Exhaustive] |> upd_certify false)
      ``!w : 256 word. EVEN (w2n w) ==> (w + 1w) >> 1 = w >> 1``)))

  (* [word_msb] unfolds through [dimindex], which only Compute runs, so
     the substrate is left to the default choice. *)
  val _ = test "160-bit sign bit is found" (fn () =>
    refute (wide |> only [Exhaustive]) ``!a : 160 word. ~word_msb a``
    |> cex_where (certified_at ``a : 160 word`` (msb_word 160)))
end

val _ = test "word widths are instantiated from the widths row" (fn () =>
  refute (qc |> upd_timeout 30.0) word_goal |> cex_where (fn c =>
    is_genuine c andalso
    (case #cert c of
         SOME thm => null (Term.type_vars_in_term (Thm.concl thm))
       | NONE => false)) andalso
  Lib.mem (witness_width (refute (qc |> upd_finite_types false
                                    |> upd_widths [2, 5, 7])
                                 word_goal)) [SOME 2, SOME 5, SOME 7] andalso
  unknown_with proxies_reason
    (refute (qc |> upd_timeout 30.0) ``w2n (w : 'a word) < 16``))

val _ = test "instantiate pins type variables" (fn () =>
  let val cfg = qc |> upd_timeout 30.0 in
    unknown_with proxies_reason (refute cfg poly_goal) andalso
    genuine (refute (cfg |> upd_instantiate [(SOME ``:'a``, ``:refute$rf1``),
                                             (SOME ``:'b``, ``:refute$rf2``)])
                    poly_goal) andalso
    unknown_with proxies_reason
      (refute (cfg |> upd_instantiate [(NONE, ``:refute$rf1``)]) poly_goal)
    andalso
    refute (cfg |> upd_instantiate [(SOME ``:'a``, ``:refute$rf1``)])
           ``(!x y:'a. x = y) ==> (!u v:'b. u = v)``
    |> cex_where (fn c =>
         is_genuine c andalso not (null (#bindings c)) andalso
         not (List.exists (fn (_, v) => Type.compare (Term.type_of v,
                                                       ``:refute$rf1``) = EQUAL)
                          (#bindings c)))
  end)

val _ = test "instantiate errors are reported" (fn () =>
  let
    val cfg = qc |> upd_timeout 30.0
    val absent =
      refute (cfg |> upd_instantiate [(SOME ``:'c``, ``:refute$rf1``)])
                        poly_goal
    val no_gen = refute (cfg |> upd_instantiate [(SOME ``:'a``, ``:ind``),
                                                 (SOME ``:'b``, ``:bool``)])
                        poly_goal
    fun message f = (ignore (f ()); "")
                    handle Feedback.HOL_ERR e => Feedback.message_of e
  in
    unknown_with "does not occur in the goal" absent andalso
    not (unknown_with "Exception raised" absent) andalso
    not (unknown_with "\n" absent) andalso
    unknown_with "no TypeBase information" no_gen andalso
    unknown_with (Parse.type_to_string ``:ind``) no_gen andalso
    message (fn () => upd_instantiate [(SOME ``:bool``, ``:num``)]
                                      default_config)
      = "instantiate row key must be a type variable; got: " ^
        Parse.type_to_string ``:bool`` andalso
    message (fn () => upd_instantiate [(SOME ``:'a``, ``:'b list``)]
                                      default_config)
      = "instantiate row value must be a ground type (no type variables); " ^
        "got: " ^ Parse.type_to_string ``:'b list``
  end)

val _ = test "word width variables need a width pin" (fn () =>
  unknown_with "must be pinned to a concrete word-width type"
    (refute (qc |> upd_instantiate [(SOME ``:'a``, ``:bool``)]) word_goal)
  andalso
  witness_width (refute (qc |> upd_instantiate
                                [(SOME ``:'a``,
                                  fcpSyntax.mk_int_numeric_type 5)])
                        word_goal) = SOME 5 andalso
  Lib.mem (witness_width (refute (qc |> upd_instantiate
                                         [(NONE, ``:refute$rf1``)])
                                 word_goal))
          [SOME 1, SOME 2, SOME 3, SOME 4])

(* The next test, and "unregistered typedefs are reported before
   solving" below, check messages the model finder gives once it has a
   solver; without kodkodi it answers "no configured backend" first. *)
val _ = mf_test "word types are classified before encoding" (fn () =>
  let
    val cfg = default_config |> quiet |> upd_timeout 2.0 |> only [ModelFinder]
    fun says goal message =
      Lib.mem ("kodkod: " ^ message) (reasons_of (refute cfg goal))
  in
    says ``(c : ('a, 'b) cart) = d``
      ("cart type " ^ Parse.type_to_string ``:('a, 'b) cart`` ^
       " is not encoded; only word types are") andalso
    says ``(w : 'a word) = v``
      ("word type " ^ Parse.type_to_string ``:'a word`` ^
       " has no concrete width")
  end)

val _ = section "use_subtype"

val small = qc |> upd_timeout 10.0 |> upd_size 5
val transport = small |> upd_use_subtype true
val three_goal = ``!x : zoo_three. zoo_three_rep x <> 2``

fun names_abs (c : counterexample) =
  case #bindings c of
      [(x, v)] => #1 (Term.dest_var x) = "x" andalso
                  Type.compare (Term.type_of x, ``:zoo_three``) = EQUAL andalso
                  Term.aconv v ``zoo_three_abs 2``
    | _ => false

val _ = test "transport reaches a typedef through its representation"
  (fn () =>
    unknown_with "no TypeBase information" (refute small three_goal) andalso
    refute transport three_goal |> cex_where (fn c => is_genuine c andalso
                                                       names_abs c) andalso
    refute (transport |> only [Narrowing]) three_goal
    |> cex_where (fn c => is_genuine c andalso uncertified c andalso
                          names_abs c))

val _ = test "transport is bounded and sound" (fn () =>
  let
    fun off_on goal =
      (refute small goal, refute transport goal)
    fun bounded (off, on) rep =
      is_unknown off andalso is_unknown on andalso
      unknown_with ("not executable: " ^ rep) off andalso
      unknown_with "no narrowing generator for" off andalso
      not (unknown_with "searched up to size" off) andalso
      unknown_with "searched up to size" on andalso
      not (unknown_with ("not executable: " ^ rep) on) andalso
      not (unknown_with "no narrowing generator for" on)
  in
    bounded (off_on ``!x : zoo_three. zoo_three_rep x <> 3``) "zoo_three_rep"
    andalso
    bounded (off_on ``!x : zoo_univ. EVEN (zoo_univ_rep x) \/
                                     ODD (zoo_univ_rep x)``) "zoo_univ_rep"
    andalso
    refute transport ``!x : zoo_three. zoo_three_rep x < 3`` == NoCounterexample
    andalso
    (case off_on ``!t : zoo_tree. t <> ZooLeaf 0`` of
         (Counterexample (a :: _), Counterexample (b :: _)) =>
           is_genuine a andalso same_bindings a b
       | _ => false) andalso
    (case off_on ``!x : zoo_unharvested. zoo_unharvested_rep x <> 2`` of
         (Unknown a, Unknown b) => a = b
       | _ => false) andalso
    (case (refute (qc |> upd_timeout 10.0)
                  ``!xs : zoo_three list. LENGTH (xs ++ xs) = 2 * LENGTH xs``,
           refute (qc |> upd_timeout 10.0 |> upd_use_subtype true)
                  ``!xs : zoo_three list. LENGTH (xs ++ xs) = 2 * LENGTH xs``)
       of (Unknown a, Unknown b) =>
            a = b andalso List.exists (String.isSubstring
                                         "no TypeBase information") a
        | _ => false)
  end)

val _ = test "a registered generator beats transport" (fn () =>
  (register_generator ``:zoo_univ``
     {enumerate = SOME (fn _ => [``zoo_univ_abs 7``]),
      random = SOME (fn _ => fn state => (``zoo_univ_abs 7``, state))};
   unknown_with "not executable: zoo_univ_rep"
     (refute transport ``!x : zoo_univ. zoo_univ_rep x <> 7``)))

(* ------------------------------------------------------------------- *)
(* Unused assumptions                                                  *)
(* ------------------------------------------------------------------- *)

val _ = section "unused assumptions"

val unused_cfg = default_config |> only [Exhaustive, Random]
  |> upd_substrate Compute |> upd_size 2 |> upd_iterations 20
  |> upd_timeout 2.0

val _ = test "find_unused_assms reports antichains of unused premises"
  (fn () =>
    find_unused_assms (SOME unused_cfg) "refuteUnused" =
      [("conjunctive_assumption", SOME []),
       ("incomparable_maximals", SOME [[0, 1], [2]]),
       ("needed_assumption", SOME []),
       ("no_assumptions", NONE),
       ("one_unused_assumption", SOME [[1]]),
       ("two_unused_assumptions", SOME [[0, 1]])] andalso
    check_unused_assms (SOME unused_cfg)
      ("one", refuteUnusedTheory.one_unused_assumption) = ("one", SOME [[1]]))

val _ = test "check_unused_assms NONE uses a quickcheck-only profile"
  (fn () =>
    let
      val enabled = ref false
      val seen = ref false
      val _ = register_backend (stub "selftest-unused-registry" ~89 enabled
        (fn _ => fn _ => (seen := true; Unknown ["registry"])))
      val theorem = ("selection", refuteUnusedTheory.needed_assumption)
    in
      with_enabled [enabled] (fn () =>
        with_config
          (default_config |> upd_search AllBackends |> upd_substrate Compute
            |> upd_size 2 |> upd_timeout 2.0)
          (fn () =>
            (seen := false;
             check_unused_assms NONE theorem = ("selection", SOME []) andalso
             not (!seen) andalso
             check_unused_assms (SOME (current_config [])) theorem
               = ("selection", SOME []) andalso
             !seen)) ())
    end)

val _ = test "probes are quiet, sequential and never expectant" (fn () =>
  let
    val enabled = ref false
    val profile = ref false
    val _ = register_backend (stub "selftest-unused-profile" ~88 enabled
      (fn config => fn _ =>
        (profile := (#sequential config andalso #quiet config andalso
                     #abort_potential config andalso
                     #expect config = NoExpectation);
         Feedback.HOL_MESG "profile output"; NoCounterexample)))
    val cfg = default_config
      |> only [RegisteredBackend "selftest-unused-profile"]
      |> upd_sequential false |> upd_abort_potential false
      |> upd_quiet false |> upd_expect ExpectNone
    val (result, text) = with_enabled [enabled] (fn () =>
      capture 4 (fn () =>
        check_unused_assms (SOME cfg)
          ("profile", refuteUnusedTheory.needed_assumption)))
  in
    result = ("profile", SOME [[0]]) andalso !profile andalso text = ""
  end)

val _ = test "print_unused_assms counts inconclusive probes" (fn () =>
  let
    val enabled = ref false
    val _ = register_backend (stub "selftest-unused-unknown" ~91 enabled
      (fn _ => fn _ => Unknown ["probe"]))
    val cfg = default_config
      |> only [RegisteredBackend "selftest-unused-unknown"]
      |> upd_timeout 1.0
    val (_, text) = with_enabled [enabled] (fn () =>
      capture 4 (fn () => print_unused_assms (SOME cfg) (SOME "refuteUnused")))
  in
    List.all (fn needle => String.isSubstring needle text)
      ["Found 0 theorems", "Checked 5 theorems with assumptions (6 total)",
       "Skipped 9 inconclusive probes."]
  end)

(* ------------------------------------------------------------------- *)
(* Model finder                                                        *)
(* ------------------------------------------------------------------- *)

val _ = section "model finder"

(* The model finder's own proofs (monotonicity, well-foundedness, the
   fixpoint lemma) run under [tac_timeout] of the calling thread's CPU
   time, so that a loaded machine doesn't change what they prove.  A call
   returns its work's value, or raises TIMEOUT once the calling thread has
   used the budget, to a tick, or [backstop_factor] times the budget of
   wall time has passed.  The checks assert that contract, which holds
   whatever the load: a thread kept from its CPU only moves a call from
   one side of it to the other. *)
(* reached only through the alias below (holdep) *)
local open Refute_ThreadClock in end
local
  val within = Refute_ModelFinder_Util.apply_within_budget
  val backstop_factor = Refute_ModelFinder_Util.backstop_factor
  structure Clock = Refute_ThreadClock
  fun seconds s = Time.fromReal s
  fun idle s () = (OS.Process.sleep (seconds s); true)
  fun spin n = spin (n + 1) : bool
  fun spin_for s =
    let
      val clock = Clock.start ()
      fun loop () = Clock.seconds clock >= s orelse loop ()
    in
      loop ()
    end
  fun times_out f =
    (ignore (f ()); false) handle Timeout.TIMEOUT _ => true
  (* waits on a condition nothing signals: only an interrupt ends it *)
  fun block () : bool =
    let
      val lock = Mutex.mutex ()
      val never = ConditionVar.conditionVar ()
      fun wait () = (ConditionVar.wait (never, lock); wait ())
    in
      Mutex.lock lock; wait ()
    end
  datatype 'a outcome =
      Returned of 'a
    | Stopped of {used : real, elapsed : real}
  (* [within] for [budget] seconds, with the CPU time the calling thread
     used and the wall time TIMEOUT reports *)
  fun run budget work x =
    let val clock = Clock.start () in
      Returned (within (seconds budget) work x)
      handle Timeout.TIMEOUT t =>
        Stopped {used = Clock.seconds clock, elapsed = Time.toReal t}
    end
  fun past_backstop budget elapsed = elapsed >= backstop_factor * budget
  fun in_contract budget {used, elapsed} =
    used >= budget - Clock.tick orelse past_backstop budget elapsed
in
(* Work that waits returns, unless the backstop stops it; work that
   computes forever is stopped, and not before its budget unless the
   backstop came first; and, on Linux, another thread computing twice the
   budget is not charged to the clock [within] reads.  That clock is
   started here and read from the other thread, as the watcher reads the
   caller's, while this thread blocks rather than polls. *)
val _ = test "an inner proof's budget is its thread's CPU time" (fn () =>
  let
    fun other_thread () =
      let
        val clock = Clock.start ()
        val lock = Mutex.mutex ()
        val spun = ConditionVar.conditionVar ()
        val charged = ref NONE
        fun spinner () =
          (ignore (spin_for 0.1);
           Mutex.lock lock;
           charged := SOME (Clock.seconds clock);
           ConditionVar.signal spun;
           Mutex.unlock lock)
        fun wait () =
          case !charged of
              SOME s => s
            | NONE => (ConditionVar.wait (spun, lock); wait ())
        val _ = Mutex.lock lock
        val _ = Thread.fork (spinner, [])
        val s = wait ()
        val _ = Mutex.unlock lock
      in
        s < 0.05
      end
  in
    (case run 0.05 (idle 0.3) () of
         Returned b => b
       | Stopped s => in_contract 0.05 s) andalso
    (case run 0.2 spin 0 of
         Returned _ => false
       | Stopped s => in_contract 0.2 s) andalso
    (not (OS.FileSys.access ("/proc/thread-self", [])) orelse
     other_thread ())
  end)

(* Work that never ends by itself stops at the wall backstop (under a
   budget of several ticks, which the CPU time the call uses before the
   work blocks can't reach), and the largest budget [upd_tac_timeout]
   accepts (the largest number of seconds Time can hold; its backstop, 20
   times that, is past it) still runs its work. *)
val _ = test "an inner proof that waits stops at the wall backstop" (fn () =>
  let
    fun representable s = (ignore (seconds s); true) handle Time.Time => false
    (* until no real lies between [lo], representable, and [hi], not *)
    fun narrow lo hi =
      let val mid = (lo + hi) / 2.0 in
        if mid <= lo orelse mid >= hi then lo
        else if representable mid then narrow mid hi
        else narrow lo mid
      end
    fun widen s =
      if representable (2.0 * s) then widen (2.0 * s) else narrow s (2.0 * s)
  in
    (case run 0.05 block () of
         Returned _ => false
       | Stopped {elapsed, ...} => past_backstop 0.05 elapsed) andalso
    within (seconds (widen 1.0)) (fn () => true) ()
  end)

(* An outer deadline that falls first stops the call and stays the outer
   call's own, and no watcher interrupts after its call has returned:
   interruptible work after many calls, some stopped, runs undisturbed. *)
val _ = test "an inner proof's interrupts stay its own" (fn () =>
  let
    val finished = ref false
    val outer_first =
      times_out (fn () =>
        Timeout.apply (seconds 0.2)
          (fn () =>
             (within (seconds 100.0) spin 0
              handle Timeout.TIMEOUT _ => (finished := true; true))) ())
    fun calls 0 = ()
      | calls n =
          (ignore (run 0.01 (fn () => true) ());
           if n mod 10 = 0 then ignore (run 0.01 spin 0) else ();
           calls (n - 1))
  in
    outer_first andalso not (!finished) andalso
    ((calls 200; idle 0.2 () andalso spin_for 0.05)
     handle Interrupt => false)
  end)
end

val hand_gfp_and_def = TotalDefn.Define
  `hand_gfp_and = fixedPoint$gfp (\X (b:bool). b /\ X b)`
val hand_lfp_or_def = TotalDefn.Define
  `hand_lfp_or = fixedPoint$lfp (\X (b:bool). b \/ X b)`
val poly_lfp_top_def = TotalDefn.Define
  `poly_lfp_top = fixedPoint$lfp (\X (x:'a). (?y. y = x) \/ X x)`
val hand_lfp_noise_def = TotalDefn.Define
  `hand_lfp_noise = fixedPoint$lfp (\X (x:bool). ~ X x)`

fun kodkod_genuine (c : counterexample) =
  #backend c = "kodkod" andalso is_genuine c
fun model_genuine c =
  kodkod_genuine c andalso uncertified c andalso Option.isSome (#model c)

fun is_iterator_type ty =
  (Type.is_vartype ty andalso
   (String.isPrefix "'refute$lfpit" (Type.dest_vartype ty) orelse
    String.isPrefix "'refute$gfpit" (Type.dest_vartype ty))) orelse
  (case Lib.total Type.dest_thy_type ty of
       SOME {Thy = "refute", Tyop = "bisim_iterator", ...} => true
     | _ => false)

fun iterator_card (c : counterexample) =
  case #scope c of
      SOME rows => Option.map #2 (List.find (is_iterator_type o #1) rows)
    | NONE => NONE

val mf_num2 = mf |> upd_card [(SOME ``:num``, [2]), (NONE, [1])]
val mf_num3 = mf |> upd_card [(SOME ``:num``, [3]), (NONE, [1])]

(* True statements that once came back Genuine.  The search only has to
   stay short of Genuine, so a short budget keeps the true goals, which run
   to it, cheap. *)
fun never_genuine (Counterexample cexs) = not (List.exists is_genuine cexs)
  | never_genuine _ = true

(* A true goal's [never_genuine] holds vacuously if preprocessing gives up
   or only the liberal problems give models, so the soundness tests also
   need a model from a sound problem, or the solver to have finished a
   problem and the search to have used its result.  A deadline can land
   while a later model is replayed ("certification"); one cutting the
   first replay leaves no result used. *)
fun count_after label text =
  let val (_, rest) = Substring.position label (Substring.full text)
  in
    if Substring.isEmpty rest then NONE
    else Int.fromString (Substring.string
           (Substring.takel Char.isDigit
              (Substring.triml (String.size label) rest)))
  end

fun from_liberal (c : counterexample) =
  case #certainty c of
      Potential reasons =>
        List.exists (String.isSubstring "liberal, unsound-by-design") reasons
    | _ => false

fun solver_ran (Counterexample cexs) = not (List.all from_liberal cexs)
  | solver_ran NoCounterexample = true
  | solver_ran outcome =
      List.exists (fn reason =>
        (String.isSubstring "phase reached: solving;" reason orelse
         String.isSubstring "phase reached: certification;" reason) andalso
        (case (count_after ", finished " reason,
               count_after "finished but unused " reason) of
             (SOME finished, SOME unused) => finished > unused
           | _ => false)) (reasons_of outcome)

fun sound_and_solved outcome = never_genuine outcome andalso solver_ran outcome
(* The sound problem alone, with replay and without. *)
fun sound_and_solved_both config goal =
  List.all (fn config => sound_and_solved (refute config goal))
    [upd_genuine_only true config,
     config |> upd_genuine_only true |> upd_certify false]
(* A search that finished with no model, Potential ones discarded: replay
   dropping a sound model it contradicts, or a timeout, ends otherwise. *)
fun no_sound_model config goal =
  case refute (upd_genuine_only true config) goal of
      NoCounterexample => true
    | outcome => bounds_clean outcome
val mf_short = mf |> upd_timeout 10.0

(* A model value holding an atom of a type the scope left abstract reaches
   replay with the atom free: the witnesses below are [[[a1]]] and
   [(2, [a1])], deeper than replay's blind search finds. *)
val _ = mf_test "witnesses holding abstract atoms are certified" (fn () =>
  List.all (fn goal => refute mf goal |> cex_where (certifies goal))
    [``!(l:string list list list). ~(l <> [] /\ HD l <> [] /\
                                      HD (HD l) <> [])``,
     ``!(p:(num # string list) list).
         ~(p <> [] /\ FST (HD p) = 2 /\ SND (HD p) <> [])``] andalso
  List.all (sound_and_solved o refute mf_short)
    [``!(l:string list list list). l <> [] /\ HD l <> [] /\
         HD (HD l) <> [] ==> ?s. MEM s (HD (HD l))``,
     ``!(p:(num # string list) list).
         p <> [] /\ FST (HD p) = 2 /\ SND (HD p) <> [] ==>
         0 < LENGTH (SND (HD p))``])

(* Two abstract atoms that must differ: free, they don't refute the goal,
   so the model stays Genuine without a certificate. *)
val _ = mf_test "abstract atoms that must differ stay uncertified" (fn () =>
  refute mf ``!(s:string) t. s = t`` |> cex_where model_genuine andalso
  sound_and_solved (refute mf_short ``!(s:string) t. s = t ==> t = s``))

(* The schematic attempt, with [h] free, spends all four candidates on
   witnesses it can't decide; the completion [h := T] still gets four of
   its own and refutes at [x = 1]. *)
val _ = test "hole completions get search caps of their own" (fn () =>
  let
    val p = Refute_Cert_Model.default_policy 10000
    val policy =
      {total_fuel = #total_fuel p, max_generated_candidates = 4,
       max_attempted_candidates = 4,
       max_completion_candidates = #max_completion_candidates p,
       max_completion_vectors = #max_completion_vectors p,
       max_function_states = #max_function_states p,
       max_constructor_depth = #max_constructor_depth p,
       max_constructor_width = #max_constructor_width p,
       max_constructor_size = #max_constructor_size p,
       max_split_depth = #max_split_depth p,
       max_case_branches = #max_case_branches p,
       max_inductions = #max_inductions p,
       max_leaf_rounds = #max_leaf_rounds p}
    val goal = ``!f:num -> bool. !x. ~f x``
  in
    case #1 (Refute_Cert_Model.certify_portfolio_detailed_rich
               {original = goal,
                env = [(``f:num -> bool``, ``\n:num. n = 1 /\ h``)],
                hints = [], holes = [``h:bool``], policy = policy,
                deadline = SOME (Time.+ (Time.now (), Time.fromSeconds 60))})
    of
        Refute_Cert_Model.Certified th => aconv (concl th) (mk_neg goal)
      | _ => false
  end)

(* Six of the seven witnesses are 0.  Merged into one hint, five
   quantifiers lost theirs and tried the model's 1 first, and replay
   gave up without a certificate. *)
val _ = mf_test "equal witnesses keep a hint per quantifier" (fn () =>
  let
    val goal =
      ``!a b c d e f g : num. ~(a = 1 /\ a + b + c + d + e + f + g = 1)``
  in
    refute mf goal |> cex_where (certifies goal)
  end)

val _ = mf_test "circular presentations are not definitions" (fn () =>
  refute mf_short
    ``!x y z. zoo_circ_lt x y /\ zoo_circ_lt y z ==> zoo_circ_lt x z``
  |> cex_where (fn c =>
       case #certainty c of
           Potential reasons =>
             List.exists (String.isSubstring
               "recursion of zoo_circ_lt has no evidence") reasons
         | _ => false) andalso
  (* Such a model may be spurious, so it spends the potential budget. *)
  not (isSome (first_cex (refute (mf_short |> upd_max_potential 0)
    ``!x y z. zoo_circ_lt x y /\ zoo_circ_lt y z ==>
              zoo_circ_lt x z``))) andalso
  genuine_certified (refute mf ``!x y. zoo_circ_lt x y``))

(* Unreplayed, a model that leans on a circular presentation says so,
   whether the presentation names the constant itself or goes through
   another.  Only what the model finder sends closes a cycle:
   zoo_cyc_ind is sent as its cases theorem, not the presentation that
   mentions zoo_cyc_alias. *)
fun circular_reason name (c : counterexample) =
  case #certainty c of
      Potential reasons =>
        List.exists (String.isSubstring
          ("recursion of " ^ name ^ " has no evidence")) reasons
    | _ => false
val mf_unreplayed = mf_short |> upd_certify false
val _ = mf_test "only sent equations close a definition cycle" (fn () =>
  cex_where (circular_reason "zoo_self")
    (refute mf_unreplayed ``!b. zoo_self b``) andalso
  not (isSome (first_cex (refute (mf_unreplayed |> upd_max_potential 0)
    ``!b. zoo_self b``))) andalso
  (case refute mf_unreplayed ``!n. zoo_cyc_alias n`` of
       Counterexample cexs =>
         not (List.exists (circular_reason "zoo_cyc_alias") cexs)
     | _ => false))

(* [upd_certify false] switches off the model finder's replay too: a model
   keeps the certainty its encoding gives, with no certificate. *)
val _ = mf_test "certify false leaves model-finder results unreplayed"
  (fn () =>
    genuine_certified (refute mf ``!n. n < 2``) andalso
    genuine_uncertified (refute (mf |> upd_certify false) ``!n. n < 2``)
    andalso
    cex_where (fn c => is_potential c andalso uncertified c)
      (refute mf_unreplayed ``!b. zoo_self b``))

(* A pair binder of a quantifier, a lambda or a definition stays flat with
   each function in it boxed: at card 5, flat with [num -> num] and
   [num -> num -> num] unboxed, it has 31 columns.  [UNCURRY]'s definition
   binds the pair of the first goal, [MAP]'s the second's; a universal
   under an implication's premise is not Skolemized.  The true goals over a
   pair holding a function of capped domain have no sound model. *)
local
  val c5 = mf |> upd_card [(NONE, [5])]
  val c2 = mf_short |> upd_card [(NONE, [2])]
in
val _ = mf_test "a pair binder holding functions keeps them boxed" (fn () =>
  genuine_certified (refute c5
    ``!(f : num -> num) (h : num -> num -> num) (n : num).
        UNCURRY (\a (b, c). a c = b c c) (f, h, n)``) andalso
  genuine_certified (refute c5
    ``MAP (\p : (num -> bool) # num. FST p (SND p)) l = MAP (\p. T) l``)
  andalso
  genuine_certified (refute c5
    ``!(p : (num -> num) # (num -> num -> num) # num).
        FST p (SND (SND p)) = 0``) andalso
  genuine_certified
    (refute mf ``(\p : (num -> bool) # num. FST p 0) = (\p. T)``) andalso
  genuine_certified (refute c5
    ``(!(p : (num -> num) # (num -> num -> num) # num).
         FST p (SND (SND p)) = FST p (SND (SND p))) ==> F``) andalso
  List.all (no_sound_model c2)
    [``(!(p : (num -> bool) # num). FST p (SND p)) ==> F``,
     ``(((\n. n = 0 \/ n = 1), 0n) : (num -> bool) # num) <> ((\n. T), 0)``,
     ``UNCURRY (\(f : num -> bool) n. f n) ((\n. n = 0 \/ n = 1), 2) = F``,
     ``MAP (\p : (num -> bool) # num. FST p 0)
          [((\n. n = 0 \/ n = 1), 0); ((\n. T), 1)] <>
       MAP (\p. T) [((\n. n = 0 \/ n = 1), 0); ((\n. T), 1)]``])
end

(* With the curried function and its pair unboxed by [upd_box], a
   definition's pair variable, boxed as a constructor argument, held the
   function's range boxed while the defined constant's argument kept it
   raw: the variable missed argument values, where the definition said
   nothing.  Now the assignment's parameter takes the argument's own type,
   so a true goal has no sound model, nor a Genuine one through a lazy
   list, where no replay runs; a false goal is certified.  The setting
   leaves function binders unboxed on purpose, so the binder check is off
   for these calls. *)
local
  val _ = TotalDefn.Define
    `rf_cur_pair (p : (bool -> bool -> bool) # num) =
       if SND p = 0 then FST p T T else rf_cur_pair (FST p, SND p - 1)`
  val partial =
    mf_short
    |> upd_box [(SOME ``:bool -> bool -> bool``, SOME false),
                (SOME ``:(bool -> bool -> bool) # num``, SOME false),
                (NONE, NONE)]
    |> upd_card [(NONE, [2])]
  fun unchecked f =
    let val strict = !Refute_ModelFinder_HOL.strict_binder_check
    in
      Portable.finally
        (fn () => Refute_ModelFinder_HOL.strict_binder_check := strict)
        (fn () => (Refute_ModelFinder_HOL.strict_binder_check := false;
                   f ())) ()
    end
  fun certified_among (Counterexample cexs) =
        List.exists (fn c => is_genuine c andalso Option.isSome (#cert c)) cexs
    | certified_among _ = false
in
val _ = mf_test "a definition's pair parameter covers its argument's values"
  (fn () => unchecked (fn () =>
    no_sound_model partial
      ``!(g : bool -> bool -> bool). rf_cur_pair (g, 0) = g T T`` andalso
    never_genuine (refute partial
      ``!(g : bool -> bool -> bool) (l : num llist).
          rf_cur_pair (g, 0) = g T T \/ LHD l = SOME 0``) andalso
    certified_among (refute partial
      ``!(g : bool -> bool -> bool). rf_cur_pair (g, 0) = g F T``)))
end

(* A circular user clause such as [zz_circ_f n = zz_circ_f (n - 1)] gives
   no evidence that its recursion is well-founded, though [zz_circ_f]'s
   Define registers an induction theorem: it fixes nothing.  LENGTH, TAKE
   and DROP, whose clauses refuteTheory ships in pattern form, stay
   Genuine, and so does a user clause that is no cycle.  The true goals go
   through an [fset], so no replay can drop a model. *)
local
  val zz_circ_f_def = TotalDefn.Define
    `zz_circ_f (n : num) = if n = 0 then 0n else zz_circ_f (n - 1)`
  val zz_circ_g_def = TotalDefn.Define
    `zz_circ_g 0 = 0n /\ zz_circ_g (SUC 0) = zz_circ_g 0 /\
     zz_circ_g (SUC (SUC n)) = zz_circ_g n`
  val zz_circ_k_def = TotalDefn.Define
    `zz_circ_k 0 = 1n /\ zz_circ_k (SUC n) = SUC (zz_circ_k n)`
  val zz_circ_f_zero = prove (``!n. zz_circ_f n = 0``,
    Induct >> ONCE_REWRITE_TAC [zz_circ_f_def] >> simp [])
  val simps =
    [prove (``!n. zz_circ_f n = zz_circ_f (n - 1)``, simp [zz_circ_f_zero]),
     prove (``!n. zz_circ_g n = zz_circ_g 0``,
            recInduct (#1 (valOf (DefnBase.lookup_indn ``zz_circ_g``))) >>
            rw [zz_circ_g_def]),
     prove (``!n. zz_circ_k n = n + 1``,
            Induct >> simp [zz_circ_k_def])]
  fun with_simps run =
    let val saved = #getDB Refute_Core.refute_simp ()
    in
      Portable.finally
        (fn () => #temp_setDB Refute_Core.refute_simp saved)
        (fn () => (#temp_setDB Refute_Core.refute_simp (simps @ saved);
                   run ()))
        ()
    end
  val unreplayed = mf |> upd_timeout 20.0 |> upd_certify false
  fun genuine goal = cex_where is_genuine (refute unreplayed goal)
in
  val _ = mf_test "a circular user clause is no definition" (fn () =>
    genuine ``zz_circ_f 0 = 1`` andalso
    with_simps (fn () =>
      List.all (fn goal =>
        let val outcome = refute unreplayed goal
        in never_genuine outcome andalso solver_ran outcome end)
        [``!s : num fset. zz_circ_f (fCARD s) = 0``,
         ``!s : num fset. zz_circ_g (fCARD s) = 0``] andalso
      List.all genuine
        [``zz_circ_k 1 = 3``, ``LENGTH [1n; 2] = 3``,
         ``TAKE 1 [1n; 2] = []``, ``DROP 1 [1n; 2] = []``]))
end

(* A user clause set that replaces a definition
   and leaves an argument uncovered reads it unknown, never free: with only
   [~zz_zsn (SUC n)] sent, [zz_zsn 0] has no value to pick, so neither true
   goal below has a model, with the lazy list (which turns replay off) or
   without.  Before definitions were read as assignments, the disjunction
   was Genuine. *)
local
  val zsn_def = TotalDefn.Define `zz_zsn (n : num) = (n = 0)`
  val zsn_suc = prove (``!n. ~zz_zsn (SUC n)``, rw [zsn_def])
  fun with_suc_clause run =
    let val saved = #getDB Refute_Core.refute_simp ()
    in
      Portable.finally
        (fn () => #temp_setDB Refute_Core.refute_simp saved)
        (fn () => (#temp_setDB Refute_Core.refute_simp (zsn_suc :: saved);
                   run ()))
        ()
    end
  val card2 = mf |> upd_card [(NONE, [2])]
in
  val _ = mf_test "an uncovered argument of a user clause set is unknown"
    (fn () =>
      with_suc_clause (fn () =>
        List.all (fn (config, goal) =>
          let
            val refuted = refuted_models ()
            val outcome = refute config goal
          in
            sound_and_solved outcome andalso refuted_models () = refuted
          end)
          [(card2, ``zz_zsn 0``),
           (card2 |> upd_certify false, ``zz_zsn 0``),
           (card2, ``zz_zsn 0 \/ LHD (l : num llist) = SOME 0``)]))
end

(* Definitions as assignments
   (Refute_ModelFinder_Assign): a clause set fixes its constant only where
   its recursion has evidence that it is well-founded, and reads unknown
   where no clause applies.  Each true goal below could come back Genuine
   from clauses that fix nothing: a cycle, a premise that never holds, a
   choice, a fixpoint, a nested call, a schematic variable. *)
local
  val zt_c = new_constant ("zz_as_t", ``:num -> num``)
  val zpb_spec = new_specification ("zz_as_pb_spec", ["zz_as_pb"],
    prove (``?p : bool -> bool. (p T <=> p F) /\ (p F <=> p T)``,
           qexists_tac `\b. T` >> simp []))
  val zco_def = TotalDefn.Define `zz_as_co (l : num llist) = 0n`
  val zht_def = TotalDefn.Define `zz_as_ht (l : num list) (y : num list) = 0n`
  val zatc_def = TotalDefn.Define
    `zz_as_atc (g : num list -> num) l = g (0 :: l)`
  val zah_def = TotalDefn.Define `zz_as_ah (l : num list) = 0n`
  val ztl_def = TotalDefn.Define `zz_as_tl (l : num list) = 0n`
  val zcf_def = TotalDefn.Define `zz_as_cf (h : num -> num) (x : num) = h x`
  val zcg_def = TotalDefn.Define `zz_as_cg (h : num -> num) (x : num) = h x`
  val zcyf_def = TotalDefn.Define
    `zz_as_cyf [] = 0n /\ zz_as_cyf ((h : num) :: t) = zz_as_cyf t`
  val zcyg_def = TotalDefn.Define
    `zz_as_cyg [] = 0n /\ zz_as_cyg ((h : num) :: t) = zz_as_cyg t`
  val zcyf0 = prove (``!l. zz_as_cyf l = 0``, Induct >> simp [zcyf_def])
  val zcyg0 = prove (``!l. zz_as_cyg l = 0``, Induct >> simp [zcyg_def])
  val zif_def = TotalDefn.Define `zz_as_if (n : num) = F`
  val (zip_rules, _, zip_cases) =
    IndDefLib.Hol_reln `!n. zz_as_if n ==> zz_as_ip (n : num)`
  val z3a_def = TotalDefn.Define `zz_as_3a (n : num) = 0n`
  val z3b_def = TotalDefn.Define `zz_as_3b (n : num) = T`
  val z3c_def = TotalDefn.Define `zz_as_3c (n : num) = 0n`
  val z3d_def = TotalDefn.Define `zz_as_3d (n : num) = T`
  val z3p_def = TotalDefn.Define
    `zz_as_3p = fixedPoint$lfp (\q (n : num). zz_as_3d n \/ q (n + 1))`
  val (_, z6_ind, _) =
    IndDefLib.Hol_reln `!n. zz_as_6p (n + 1) ==> zz_as_6p (n : num)`
  val z6p_empty = prove (``!n. zz_as_6p n ==> F``,
    ho_match_mp_tac z6_ind >> simp [])
  val z6f_def = TotalDefn.Define `zz_as_6f (n : num) = 0n`
  val za2_def = TotalDefn.Define
    `zz_as_a2 (g : num list -> num) [] l = g (0 :: l) /\
     zz_as_a2 g ((u : num) :: us) l = zz_as_a2 (\xs. 0) us l`
  val zh_def = TotalDefn.Define
    `zz_as_h [] = 0n /\ zz_as_h ((x : num) :: xs) = zz_as_h xs`
  val zh0 = prove (``!l. zz_as_h l = 0``, Induct >> simp [zh_def])
  val zh2_def = TotalDefn.Define
    `zz_as_h2 (y : num) [] = 0n /\ zz_as_h2 y ((x : num) :: xs) = zz_as_h2 y xs`
  val zh20 = prove (``!y l. zz_as_h2 y l = 0``,
    Induct_on `l` >> simp [zh2_def])
  val z4c_def = TotalDefn.Define `zz_as_4c (n : num) = 0n`
  val _ = DefnBase.register_indn
    (prove (``!P. (!n. (zz_as_4c n <> 0 ==> P n) ==> P n) ==> !v. P v``,
            simp [z4c_def]),
     [{Thy = current_theory (), Name = "zz_as_4c"}])
  val _ = TotalDefn.Define `zz_as_tu (n : num) = n + 1`
  val ztu_clause = prove (``!n. zz_as_tu n = (\x. x) (zz_as_tu n)``, simp [])
  val _ = TotalDefn.Define `zz_as_vi (n : num) = n + 1`
  val _ = DefnBase.register_indn
    (prove (``!P : num -> bool. (!n. P n ==> P n) ==> T``, simp []),
     [{Thy = current_theory (), Name = "zz_as_vi"}])
  val z4d_def = TotalDefn.Define `zz_as_4d (g : num -> num) (n : num) = T`
  val z4p_def = TotalDefn.Define
    `zz_as_4p = fixedPoint$lfp (\q (n : num). zz_as_4d SUC n \/ q n)`
  val z4e_def = TotalDefn.Define `zz_as_4e 0 = 0n /\ zz_as_4e (SUC n) = zz_as_4e n`
  val z4e0 = prove (``!n. zz_as_4e n = 0``, Induct >> simp [z4e_def])
  val zgb_def = TotalDefn.Define `zz_as_gb (n : num) = [] : 'b list`
  fun guarded ty =
    prove (inst [alpha |-> ty]
      ``!n. zz_as_gb n : 'a list =
              if (!u v : 'a. u = v) then
                (if n = 0 then zz_as_gb (SUC 0) else [])
              else (if n = 1 then zz_as_gb 0 else [])``, simp [zgb_def])
  val (zbad_def, zbad_ind) = Defn.tprove (Defn.Hol_defn "zz_as_bad"
    `zz_as_bad (n : num) = if n = k () then 0n else zz_as_bad (k ())`,
    WF_REL_TAC `measure (\n. if n = k () then 0 else 1)` >> rw [])
  val _ = DefnBase.register_indn
    (zbad_ind, [{Thy = current_theory (), Name = "zz_as_bad"}])
  val (znest_def, znest_ind) =
    let
      val defn = Defn.Hol_defn "zz_as_nest"
        `zz_as_nest x = if x = 0 then 0n
                        else zz_as_nest (x - 1) + zz_as_nest (zz_as_nest (x - 1))`
      val (aux_ind, aux_def) =
        case Defn.instantiate_aux defn ``(<)`` (SIMP_RULE bool_ss
               [prim_recTheory.WF_LESS, DECIDE ``(x:num) <> 0 ==> x - 1 < x``]) of
            [ind, def] => (ind, def)
          | _ => raise Fail "zz_as_nest_aux"
      val zero = prove (``!n. zz_as_nest_aux (<) n = 0``,
        recInduct aux_ind >> rw [] >> simp [Once aux_def])
    in
      Defn.tprove (defn, WF_REL_TAC `$<` >> rw [zero])
    end
  val _ = DefnBase.register_indn
    (znest_ind, [{Thy = current_theory (), Name = "zz_as_nest"}])
  val _ = TotalDefn.Define
    `zz_as_ncond n = if n = 0 then 0n
                     else if zz_as_ncond (n - 1) = 0 then zz_as_ncond (n - 2)
                     else 0`
  val _ = TotalDefn.Define
    `zz_as_nclean n = if n = 0 then 0n
                      else if zz_as_nclean (n - 1) = 0 then zz_as_nclean (n - 1)
                      else 0`
  val zucp_def = TotalDefn.Define `zz_as_ucp (n : num) = n + 1`
  val _ = TotalDefn.Define `zz_as_odp (SOME (n : num)) = F`
  val zord_def = TotalDefn.Define `zz_as_ord (x : num option) = 1n`
  val zcp_def = TotalDefn.Define
    `zz_as_cp (x : word8 list) (y : word8 list) = y`
  val _ = TotalDefn.Define `zz_as_cpw x = zz_as_cp x (REPLICATE 32 0w)`
  val _ = TotalDefn.Define `zz_as_cpk b x = if b then zz_as_cpw x else []`
  val zsh_def = TotalDefn.Define
    `zz_as_sh n = if n <> 0 then zz_as_sh (n - 1) else 0n`
  val zsl_def = TotalDefn.Define
    `zz_as_sl [] = 0n /\ zz_as_sl (h :: t) = zz_as_sl (t : num list)`
  val _ = TotalDefn.Define
    `zz_as_lit (0 : num) = 5n /\ zz_as_lit 1 = 7 /\ zz_as_lit n = 9`
  val _ = TotalDefn.Define
    `zz_as_capture f n =
       if n = 0 then 0n else f n (zz_as_capture f (n - 1))`
  val _ = Theory.new_type ("zz_as_co", 0)
  val _ = Theory.new_constant ("zz_as_Next", ``:bool -> zz_as_co -> zz_as_co``)
  val _ = Theory.new_constant
    ("zz_as_co_CASE", ``:zz_as_co -> (bool -> zz_as_co -> 'a) -> 'a``)
  val _ = register_codatatype
    {tyop = {Thy = current_theory (), Tyop = "zz_as_co"},
     case_const = ``zz_as_co_CASE``, constructors = [``zz_as_Next``],
     witness = NONE}
  val zcw_def = TotalDefn.Define `zz_as_cw (w : zz_as_co) = T`
  val zcv_def = TotalDefn.Define `zz_as_cv (w : zz_as_co) = T`
  val _ = Datatype.Datatype
    `zz_as_term = ZZVar num | ZZApp zz_as_term zz_as_term | ZZLam num zz_as_term`
  val _ = TotalDefn.Define
    `(zz_as_fv (ZZVar n) = {n}) /\
     (zz_as_fv (ZZApp a b) = zz_as_fv a UNION zz_as_fv b) /\
     (zz_as_fv (ZZLam n t) = zz_as_fv t DELETE n)`
  val _ = TotalDefn.Define `zz_mc_f (t : zz_as_term) = 0n`
  val _ = TotalDefn.Define `zz_mc_g (x : zz_as_term) (y : zz_as_term) = 0n`
  val _ = TotalDefn.Define `zz_mc_e (t : zz_as_term) (e : num list) = 0n`
  val zsw_def = TotalDefn.Define `zz_mc_sw (x : num list) (y : num list) = 0n`
  val zsl_mc_def =
    TotalDefn.Define `zz_mc_sl (x : num list) (y : num list) = 0n`
  val znd_def = TotalDefn.Define `zz_mc_nd (x : num list) (l : num list) = 0n`
  val zp_def = TotalDefn.Define `zz_mc_p (x : num list) (y : num list) = 0n`
  val zq_def = TotalDefn.Define `zz_mc_q (x : num list) (y : num list) = 0n`
  val zspin_def = TotalDefn.Define
    `zz_co_spin = itreeTau$itree_unfold (\u : unit. itreeTau$Tau' u) ()
                  : (num, num, num) itreeTau$itree`
  val zspin = prove (``zz_co_spin = itreeTau$Tau zz_co_spin``,
    rw [zspin_def] >>
    CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [itreeTauTheory.itree_unfold])) >>
    simp [])
  val zcs_def = TotalDefn.Define `zz_co_s (x : num) = LNIL : num llist`
  val zcg_co_def = TotalDefn.Define `zz_co_g (x : num) = LNIL : num llist`
  val zcd_def = TotalDefn.Define `zz_co_d (x : num) = LCONS x LNIL`
  val zcc_def = TotalDefn.Define `zz_co_c (x : num) = LNIL : num llist`
  val _ = TotalDefn.Define `zz_co_t (b : num) = Lf : num lbtree`
  val zcC_def = TotalDefn.Define `zz_co_C (t : 'a lbtree) = t`
  val _ = TotalDefn.Define
    `zz_co_case (t : 'a lbtree) (f : 'a lbtree -> 'b) = f t`
  val _ = TotalDefn.Define
    `(zz_as_even 0 = T) /\ (zz_as_even (SUC n) = zz_as_odd n) /\
     (zz_as_odd 0 = F) /\ (zz_as_odd (SUC n) = zz_as_even n)`
  val _ = Datatype.Datatype `zz_as_rose = ZZRose (zz_as_rose list)`
  val zfl_def = TotalDefn.Define `zz_as_fl (d : num list) = 0n`
  val zgl_def = TotalDefn.Define `zz_as_gl (d : num list) = 0n`
  val zr1_def = TotalDefn.Define `zz_as_r1 (l : num list) = 0n`
  val zr2_def = TotalDefn.Define `zz_as_r2 (l : num list) = 0n`
  val zmc_def = TotalDefn.Define `zz_as_mc (n : num) = 0n`
  val _ = TotalDefn.Define
    `(zz_as_pa [] = (I : num -> num)) /\
     (zz_as_pa (h :: t) = \x. if zz_as_pa t = I then h else x)`
  val ztd_ty = boolSyntax.new_type_definition ("zz_as_td",
    prove (``?l : num list. (\x. T) l``, simp []))
  val _ = Drule.define_new_type_bijections
    {name = "zz_as_td_bij", ABS = "zz_as_td_abs", REP = "zz_as_td_rep",
     tyax = ztd_ty}
  val ztf_def = TotalDefn.Define `zz_as_tf (x : zz_as_td) = 0n`
  fun lfp_tac definitions =
    rw (definitions @ [fixedPointTheory.lfp_def, pred_setTheory.BIGINTER,
                       pred_setTheory.SUBSET_DEF]) >>
    fs [pred_setTheory.SPECIFICATION, boolTheory.IN_DEF]
  val cases =
    [([prove (``!h t. zz_as_co (LCONS h t) = zz_as_co t``, simp [zco_def])],
      ``zz_as_co (LCONS 1 LNIL) = 0``),
     ([prove (``!h t y. zz_as_ht (h :: t) y = zz_as_ht (h :: t) t``,
              simp [zht_def])], ``zz_as_ht [1] [2] = 0``),
     ([prove (``!x xs. zz_as_ah (x :: xs) = zz_as_atc zz_as_ah xs``,
              simp [zatc_def, zah_def])], ``zz_as_ah [0] = 0``),
     ([prove (``!l. zz_as_tl l = zz_as_tl (TL l)``, simp [ztl_def])],
      ``zz_as_tl [1] = 0``),
     ([prove (``!h x. zz_as_cf h x = zz_as_cg h x``, simp [zcf_def, zcg_def]),
       prove (``!h x. zz_as_cg h x = zz_as_cf h x``, simp [zcf_def, zcg_def])],
      ``zz_as_cf SUC 0 = 1``),
     ([prove (``zz_as_cyg [] = zz_as_cyf [0] /\
                !h t. zz_as_cyg (h :: t) = zz_as_cyg t``, simp [zcyf0, zcyg0]),
       prove (``zz_as_cyf [] = 0 /\ !h t. zz_as_cyf (h :: t) = zz_as_cyg t``,
              simp [zcyf0, zcyg0])], ``zz_as_cyg [] = 0``),
     ([prove (``!n. zz_as_3a n <> 0 ==> zz_as_3a n = 3``, simp [z3a_def])],
      ``zz_as_3a 0 = 0``),
     ([prove (``!n. ~zz_as_3b n ==> (zz_as_3b n = F)``, simp [z3b_def])],
      ``zz_as_3b 0 = T``),
     ([prove (``!n. zz_as_3c n = $@ (\x. x = zz_as_3c n)``, simp [])],
      ``zz_as_3c 0 = 0``),
     ([prove (``!n. zz_as_3d n = zz_as_3p n``, lfp_tac [z3d_def, z3p_def])],
      ``zz_as_3d 0 = T``),
     ([prove (``!n. zz_as_6p n ==> zz_as_6f n = 1``, metis_tac [z6p_empty])],
      ``zz_as_6f 0 = 0``),
     ([prove (``zz_as_h [] = 0 /\ !x xs. zz_as_h (x :: xs) = zz_as_a2 zz_as_h [] xs``,
              simp [za2_def, zh0])], ``zz_as_h [0] = 0``),
     ([prove (``(!y. zz_as_h2 y [] = 0) /\
                !y x xs. zz_as_h2 y (x :: xs) = zz_as_a2 (zz_as_h2 y) [] xs``,
              simp [za2_def, zh20])], ``zz_as_h2 1 [0] = 0``),
     ([prove (``!n. zz_as_4c n <> 0 ==> zz_as_4c n = 3``, simp [z4c_def])],
      ``zz_as_4c 0 = 0``),
     ([prove (``!g n. zz_as_4d g n <=> zz_as_4p n``, lfp_tac [z4d_def, z4p_def])],
      ``!n. zz_as_4d SUC n``),
     ([prove (``zz_as_4e 0 = 0 /\ !n. zz_as_4e (SUC n) = zz_as_4e (SUC n)``,
              simp [z4e0])], ``zz_as_4e (SUC 0) = 0``),
     ([guarded ``:unit``, guarded bool], ``zz_as_gb 0 = [] : unit list``),
     ([zbad_def], ``zz_as_bad k 5 = 0 /\ zz_as_bad j 7 = 0``),
     ([ztu_clause], ``zz_as_tu 0 = 1``),
     ([prove (``!n. zz_as_vi n = zz_as_vi n + 0``, simp [])],
      ``zz_as_vi 0 = 1``)]
  fun registered name theorem =
    DefnBase.register_indn (theorem, [{Thy = current_theory (), Name = name}])
  val zic_def = TotalDefn.Define `zz_as_ic (b : bool) = T`
  val _ = registered "zz_as_ic"
    (prove (``!P. (!b. P (~b) ==> P b) /\ (!b. P b) ==> !b. P b``, simp []))
  val zpin_def = TotalDefn.Define `zz_as_pin (n : num) = 0n`
  val _ = registered "zz_as_pin"
    (prove (``!P. P (zz_as_pin 0) /\ (!n. P 0 ==> P (SUC n)) ==> !v. P v``,
            gen_tac >> strip_tac >> Cases >> fs [zpin_def]))
  val zshp_def = TotalDefn.Define `zz_as_shp (b : bool) = T`
  val _ = registered "zz_as_shp"
    (prove (``!P. (!P b. P (~b) ==> P b) ==> !v : bool. P v``,
            gen_tac >> disch_then (mp_tac o Q.SPECL [`\b. b`, `F`]) >>
            simp []))
  val zcap_def = TotalDefn.Define `zz_as_cap (b : bool) = T`
  val _ = registered "zz_as_cap"
    (prove (``!P. (!x. (!y : bool. x = T ==> P F) ==> P x) ==> !v. P v``,
            gen_tac >> strip_tac >>
            `P F` by (first_x_assum (qspec_then `F` mp_tac) >> simp []) >>
            Cases >> simp [] >>
            first_x_assum (qspec_then `T` mp_tac) >> simp []))
  val zcap2_def = TotalDefn.Define `zz_as_cap2 (a : bool) (b : bool) = T`
  val _ = registered "zz_as_cap2"
    (prove (``!P. (!x1 x2. (!x2 : bool. x1 = T ==> P F F) ==> P x1 x2) ==>
                  !v1 v2. P v1 v2``,
            gen_tac >> strip_tac >>
            `P F F` by (first_x_assum (qspecl_then [`F`, `F`] mp_tac) >>
                        simp []) >>
            rpt gen_tac >> first_x_assum (qspecl_then [`v1`, `v2`] mp_tac) >>
            simp []))
  val zdiag_def = TotalDefn.Define `zz_as_diag (a : bool) (b : bool) = T`
  val _ = registered "zz_as_diag"
    (prove (``!P. (!a b : bool. (a <> b ==> P a b) ==> P a b) ==> !v. P v v``,
            rpt strip_tac >> first_x_assum (qspecl_then [`v`, `v`] mp_tac) >>
            simp []))
  val zsp_def = TotalDefn.Define `zz_as_sp (a : num) (b : num) = T`
  val _ = registered "zz_as_sp"
    (prove (``!P. (!(x : num) (y : num). P x y) ==> !x y. P x y``, simp []))
  val zqf_def = TotalDefn.Define `zz_as_qf (x : zoo_one) = T`
  val _ = registered "zz_as_qf" zoo_one_ind
  val zrk1_def = TotalDefn.Define `zz_as_rk1 (b : bool) = T`
  val zrk2_def = TotalDefn.Define `zz_as_rk2 (b : bool) = T`
  val _ = DefnBase.register_indn
    (prove (``!(P1 : bool -> bool) (P2 : bool -> bool).
                (!x. P1 x) /\ (!x. P2 x) ==> (!x. P1 x) /\ (!x. P2 x)``,
            simp []),
     [{Thy = current_theory (), Name = "zz_as_rk2"},
      {Thy = current_theory (), Name = "zz_as_rk2"}])
  val zg5_def = TotalDefn.Define
    `zz_as_g5 (5 : num) = 1n /\ zz_as_g5 7 = 2 /\
     zz_as_g5 n = if n = 0 then 0 else zz_as_g5 (n - 1)`
  val zor_def = TotalDefn.Define `zz_as_or (n : num) (l : num list) = 0n`
  val _ = registered "zz_as_or"
    (prove (``!P : num -> num list -> bool.
                  (!n. P n []) /\ (!h t. P 0 (h::t)) /\
                  (!n h t. P (SUC (SUC n)) (REVERSE t) ==>
                           P (SUC n) (h::t)) ==>
                  !v l. P v l``,
            gen_tac >> strip_tac >>
            `!k v l. LENGTH l = k ==> P v l` suffices_by metis_tac [] >>
            completeInduct_on `k` >> rpt strip_tac >> Cases_on `l` >>
            Cases_on `v` >> gvs [] >> qpat_x_assum `!n h t. _ ==> _` irule >>
            qpat_x_assum `!m. m < _ ==> _` (qspec_then `LENGTH t` mp_tac) >>
            simp []))
  (* Clauses of [zz_as_or] whose first argument [3] stays undecided
     against the third step's [SUC n], and whose second clashes with it
     or not. *)
  fun order_clauses row =
    [mk_eq (list_mk_comb (``zz_as_or``, [``3n``, row]), ``0n``),
     ``!n h t. zz_as_or (SUC n) (h::t) =
               zz_as_or (SUC (SUC n)) (REVERSE t)``]
  (* An atom of [zz_as_box] stands for every function on num that agrees
     with it on num's atoms; an atom of num is one number. *)
  val _ = Datatype.Datatype `zz_as_box = ZZAsBox (num -> bool)`
  val zsb_def = TotalDefn.Define `zz_as_same (a : zz_as_box) b = (a = b)`
  val zsn_def = TotalDefn.Define `zz_as_samen (m : num) n = (m = n)`
  (* Each has a registered induction theorem whose steps a clause would
     follow one at a time: a redundant step; a member in a step's
     pattern; an inner binder named like the predicate; a hypothesis's
     own variable that a binding could capture, at one argument and at
     two; a conclusion at a repeated variable; a free goal variable in a
     specialized copy's clause; a quotient's abstraction function; a
     theorem registered for one member twice, which leaves the other
     unchecked. *)
  (* Per case: its clauses grouped by constant, and a true goal. *)
  val loose_ties =
    map (fn (groups, definitions, goal) =>
        (map (map (fn clause => prove (clause, simp definitions))) groups,
         goal))
      [([[``!b. zz_as_ic b = zz_as_ic (~b)``]], [zic_def], ``!b. zz_as_ic b``),
       ([[``!n. n <> zz_as_pin 0 ==> zz_as_pin n = zz_as_pin 0``]],
        [zpin_def], ``zz_as_pin 0 = 0``),
       ([[``!b. zz_as_shp b = zz_as_shp (~b)``]], [zshp_def],
        ``!b. zz_as_shp b``),
       ([[``!y. zz_as_cap y = if T = T then zz_as_cap F else T``]],
        [zcap_def], ``zz_as_cap F``),
       ([[``!a. zz_as_cap2 a a = if T = T then zz_as_cap2 F F else T``,
          ``zz_as_cap2 T F = T``, ``zz_as_cap2 F T = T``]], [zcap2_def],
        ``zz_as_cap2 F F``),
       ([[``!a b. zz_as_diag a b = if a <> b then zz_as_diag a b else T``]],
        [zdiag_def], ``zz_as_diag T F``),
       ([[``!a b. zz_as_sp a b =
                  if a = b then T else zz_as_sp (if a = 1 then 2 else 1) b``]],
        [zsp_def], ``!x. zz_as_sp 1 x``),
       ([[``zz_as_qf (zoo_one_abs F) = zz_as_qf (zoo_one_abs F)``]],
        [zqf_def], ``zz_as_qf (zoo_one_abs T)``),
       ([[``!x. zz_as_rk1 x <=> ~~zz_as_rk2 (~x)``],
         [``!x. zz_as_rk2 x <=> zz_as_rk1 (~x)``]], [zrk1_def, zrk2_def],
        ``!x. zz_as_rk1 x``)]
  fun under simps run =
    let val saved = #getDB Refute_Core.refute_simp ()
    in
      Portable.finally
        (fn () => #temp_setDB Refute_Core.refute_simp saved)
        (fn () => (#temp_setDB Refute_Core.refute_simp (simps @ saved);
                   run ()))
        ()
    end
  val replayed = mf |> upd_timeout 20.0
  val unreplayed = replayed |> upd_certify false
  fun refuted simps goal = under simps (fn () => refute unreplayed goal)
  (* Whether clause sets, read directly so that nothing is specialized or
     dropped, have evidence that their recursion is well-founded. *)
  fun has_evidence groups =
    let
      val context = Refute_ModelFinder_HOL.make_context (#mf mf) []
      fun group clauses =
        let
          val arity = Refute_ModelFinder_Assign.clause_arity (hd clauses)
          val head = #1 (strip_comb (lhs (#2 (strip_imp_only
                       (#2 (strip_forall (hd clauses)))))))
        in
          (head, map (valOf o Refute_ModelFinder_Assign.clause_of
                                 context (K false) arity) clauses)
        end
    in
      null (Refute_ModelFinder_Assign.recursion_evidence context
        {assigned = map group groups, specifications = [], copies = []})
    end
  (* Recursion under a case over another function's result, each with
     the induction theorem its definition registers. *)
  val zpg_def = TotalDefn.Define
    `zz_as_pg (SUC n) = SOME (n, 0n) /\ zz_as_pg 0 = NONE`
  val zpz_def = TotalDefn.Define `zz_as_pz (x : num) = SOME x`
  val _ = tDefine "zz_as_fc"
    `zz_as_fc x = case zz_as_pg x of NONE => F | SOME (y, z) => zz_as_fc y`
    (WF_REL_TAC `measure I` >> Cases >> rw [zpg_def])
  val zll_def = TotalDefn.Define `zz_as_ll (SUC n) = [n] /\ zz_as_ll 0 = []`
  val _ = tDefine "zz_as_nl"
    `zz_as_nl x = case zz_as_ll x of [] => 0n | h :: t => zz_as_nl h + 1`
    (WF_REL_TAC `measure I` >> Cases >> rw [zll_def])
  val zhn_def = TotalDefn.Define `zz_as_hn (SUC n) = n /\ zz_as_hn 0 = 0`
  val znn_def = tDefine "zz_as_nn"
    `zz_as_nn x = case zz_as_hn x of 0 => 0n | SUC m => zz_as_nn m + 1`
    (WF_REL_TAC `measure I` >> Cases >> rw [zhn_def] >> Cases_on `n` >>
     gvs [zhn_def])
  val _ = tDefine "zz_as_spc"
    `zz_as_spc (p : num # num) (n : num) =
       if n = 0 then 0n else zz_as_spc p (case p of (a, b) => n - 1 + a * 0)`
    (WF_REL_TAC `measure SND` >> Cases_on `p` >> rw [])
  val _ = tDefine "zz_as_sg"
    `zz_as_sg (p : num # num) (n : num) =
       if n = 0 then 0n
       else if (case p of (a, b) => a < n) then zz_as_sg p (n - 1) else 1`
    (WF_REL_TAC `measure SND` >> rw [])
  val zpk_def = TotalDefn.Define
    `zz_as_pk (k : num) (p : num # num) = case p of (a, b) => a + b + k`
  (* Constants with an induction theorem registered by hand, each with
     one hypothesis whose argument or guards hold a pair case. *)
  val _ = TotalDefn.Define `zz_as_dz (x : num) (u : num) (v : num) = 0n`
  val _ = registered "zz_as_dz"
    (prove (``!P. (!(x : num) (u : num) (v : num).
                     (!z. z = 1 /\ z = 2 ==>
                          P (case (x, z) of (a, b) => a) u v) ==>
                     P x u v) ==> !x u v. P x u v``,
            rpt strip_tac >> first_x_assum irule >> simp []))
  fun descending_induction name hypothesis =
    let
      val _ = TotalDefn.Define [ANTIQUOTE (mk_eq (
                mk_comb (mk_var (name, ``:num -> num``), ``x : num``),
                ``0n``))]
    in
      registered name
        (prove (hypothesis,
                gen_tac >> strip_tac >> completeInduct_on `x` >>
                last_x_assum irule >> rw [] >> first_x_assum irule >>
                simp []))
    end
  val _ = descending_induction "zz_as_dc"
    ``!P. (!x : num. (!z : num. (case (x, z) of (a, b) => a <> 0) ==>
                    P (case (x - 1, z) of (a, b) => a)) ==> P x) ==>
          !x. P x``
  val _ = descending_induction "zz_as_dn"
    ``!P. (!x : num. (x <> 0 ==>
                P (case (case (x - 1, x) of (a, b) => (b, a)) of
                     (c, d) => d)) ==> P x) ==>
          !x. P x``
  val _ = descending_induction "zz_as_df"
    ``!P. (!x : num. (x <> 0 ==> P (FST (x - 1, x))) ==> P x) ==> !x. P x``
  (* Constants [F] everywhere, each with an induction theorem registered
     by hand that descends through [zz_as_pg] or [SUC]. *)
  fun descending_on name hypothesis =
    let
      val _ = TotalDefn.Define [ANTIQUOTE (mk_eq (
                mk_comb (mk_var (name, ``:num -> bool``), ``x : num``), F))]
    in
      registered name
        (prove (hypothesis,
                gen_tac >> strip_tac >> completeInduct_on `x` >>
                last_x_assum irule >> rw [] >> first_x_assum irule >>
                Cases_on `x` >> gvs [zpg_def]))
    end
  val _ = descending_on "zz_as_zn"
    ``!P. (!x. (!m. x = SUC m ==> P m) ==> P x) ==> !x. P x``
  val _ = descending_on "zz_as_wc"
    ``!P. (!x. (!v. zz_as_pg x = SOME v ==> P (x - 1)) ==> P x) ==>
          !x. P x``
  val _ = descending_on "zz_as_tz"
    ``!P. (!x. (!y z. zz_as_pg x = SOME (y, z) /\ zz_as_pz x = SOME z ==>
                      P y) ==> P x) ==> !x. P x``
  val _ = descending_on "zz_as_tw"
    ``!P. (!x. (!y z w. zz_as_pg x = SOME (y, z) /\ zz_as_pz x = SOME w ==>
                        P y) ==> P x) ==> !x. P x``
  val _ = descending_on "zz_as_fk"
    ``!P. (!x. (!y z w. zz_as_pg z = SOME (y, w) /\ y < x ==> P y) ==> P x) ==>
          !x. P x``
  val _ = descending_on "zz_as_fh"
    ``!P. (!x. (!y z u. zz_as_pg x = SOME (y, z) /\ u = (y, z) /\
                       (case u of (a, b) => a < x) ==> P y) ==> P x) ==>
          !x. P x``
  (* A clause [!x. c x <=> body] on one of the constants above, [f] in
     [body] standing for [c]. *)
  fun descending_clause name body =
    let val c = mk_const (name, ``:num -> bool``)
    in
      prove (mk_forall (``x : num``, mk_eq (mk_comb (c, ``x : num``),
               subst [``f : num -> bool`` |-> c] body)),
             rw [DB.fetch "-" (name ^ "_def")] >>
             BasicProvers.EVERY_CASE_TAC >> simp [])
    end
  (* [zz_as_fxf (zz_as_fxh k)] makes a copy of [zz_as_fxf] at a copy of
     [zz_as_fxh] at the goal's [k], and a clause of [zz_as_fxf] binds a [k]
     of its own; through [zz_as_fxg], that [k] meets the goal's only once
     the wrapper's copy is read too. *)
  val _ = TotalDefn.Define
    `(zz_as_fxh (p : bool) 0 = p) /\ (zz_as_fxh p (SUC m) = zz_as_fxh p m)`
  val _ = TotalDefn.Define `zz_as_fxg (q : num -> bool) (x : num) = q x`
  val zfxf_def = tDefine "zz_as_fxf"
    `zz_as_fxf (q : num -> bool) (b : bool) = if b then T else zz_as_fxf q T`
    (WF_REL_TAC `measure (\(q, b). if b then 0 else 1)`)
  val _ = registered "zz_as_fxf"
    (prove (``!P. (!q : num -> bool. P q T) /\ (!q : num -> bool. P q F) ==>
                  !q b. P q b``, rpt strip_tac >> Cases_on `b` >> simp []))
  val zfxf = prove (``!q b. zz_as_fxf q b``,
    rw [Once zfxf_def] >> rw [Once zfxf_def])
  val zfxf_clause =
    prove (``!q b. zz_as_fxf q b =
                   !k : bool. zz_as_fxh k 0 <> q 0 ==> zz_as_fxf q (~b)``,
           simp [zfxf])
  val zfxg_clause =
    prove (``!q b. zz_as_fxf q b =
                   !k : bool. zz_as_fxg (zz_as_fxh k) 0 <> q 0 ==>
                              zz_as_fxf q (~b)``,
           simp [zfxf])
  (* A model that leans on clauses without evidence says so. *)
  val no_evidence = cex_where (fn (c : counterexample) =>
    case #certainty c of
        Potential reasons =>
          List.exists (String.isSubstring
            "has no evidence that it is well-founded") reasons
      | _ => false)
in
  val _ = mf_test "a clause set that fixes nothing is Potential" (fn () =>
    cex_where (circular_reason "zz_as_t")
      (refuted [prove (``!x. zz_as_t x = zz_as_t x``, simp [])]
         ``zz_as_t 0 = 0``) andalso
    cex_where (circular_reason "zz_as_pb")
      (refuted [zpb_spec] ``zz_as_pb T``))
  (* The sound problem of [zz_as_3d 0 = T] has no model, even at cards 1
     and 2, so only the liberal problem's show that the solver ran. *)
  val _ = mf_test "clauses without evidence leave true goals short of Genuine"
    (fn () =>
      List.all (fn (simps, goal) =>
          let val outcome = refuted simps goal
          in
            never_genuine outcome andalso
            (solver_ran outcome orelse liberal outcome)
          end) cases andalso
      never_genuine
        (refuted [prove (``!n. zz_as_if n = zz_as_ip n``,
                         simp [zip_cases, zif_def])] ``~zz_as_if 0``))
  val _ = mf_test "a schematic definition's induction theorem is no evidence"
    (fn () =>
      never_genuine (refuted [zbad_def] ``zz_as_bad k 5 = 0``) andalso
      cex_where (circular_reason "zz_as_bad")
        (refuted [zbad_def] ``zz_as_bad k 5 = 1``))
  val _ = mf_test "a nested call gets evidence only as a clean hypothesis"
    (fn () =>
      never_genuine (refuted [znest_def] ``zz_as_nest n = 0``) andalso
      cex_where (circular_reason "zz_as_nest")
        (refuted [znest_def] ``zz_as_nest 1 = 1``) andalso
      never_genuine (refuted [] ``zz_as_ncond n = 0``) andalso
      cex_where (circular_reason "zz_as_ncond")
        (refuted [] ``zz_as_ncond 1 = 1``) andalso
      cex_where is_genuine (refuted [] ``zz_as_nclean 1 = 1``))
  val _ = mf_test "induction evidence ties each clause to every step"
    (fn () =>
      List.all (fn (groups, goal) =>
          let val simps = List.concat groups
          in
            not (has_evidence (map (map concl) groups)) andalso
            under simps (fn () =>
              never_genuine (refute replayed goal) andalso
              never_genuine (refute unreplayed goal))
          end)
        loose_ties)
  (* Neither descends structurally: their evidence is the tie to every
     step, through a clash, a variable and a refuted guard. *)
  val _ = mf_test "literal and overlapping patterns tie to every step"
    (fn () =>
      has_evidence [map concl (CONJUNCTS listTheory.ZIP_def)] andalso
      has_evidence [map concl (CONJUNCTS zg5_def)] andalso
      cex_where is_genuine (refuted [] ``zz_as_g5 9 = 3``))
  val _ = mf_test "a clash at any position leaves a step nothing to ask"
    (fn () =>
      has_evidence [order_clauses ``[] : num list``] andalso
      not (has_evidence [order_clauses ``[x : num]``]))
  (* An assignment's parameters stand for every value of their atoms, so
     a repeated variable fixes the diagonal over num, where an atom is one
     number, and not at an atom of [zz_as_box], which stands for many
     functions.  The false goals show which. *)
  val _ = mf_test "a repeated variable fixes a diagonal only of single values"
    (fn () =>
      never_genuine (refuted [prove (``!a. zz_as_same a a = T``,
                                     simp [zsb_def])] ``~zz_as_same a a``)
      andalso
      cex_where is_genuine (refuted [prove (``!n. zz_as_samen n n = T``,
                                            simp [zsn_def])]
                                    ``~zz_as_samen n n``))
  (* The copy of [zz_as_capture] at its function argument must not take
     the call at another function inside that argument. *)
  val _ = mf_test "a copy capturing its constant's call is never Genuine"
    (fn () =>
      let
        (* A liberal model can end the search before the sound problem
           has one; a second Potential lets the sound one show. *)
        val outcome = refute (unreplayed |> upd_max_potential 2
            |> upd_binary_ints (SOME false) |> upd_timeout 60.0
            |> upd_card [(NONE, [1, 2, 3, 4])])
          ``zz_as_capture
              (\n m. if (!g. zz_as_capture g (n - 1) = 0) then 0 else 1) 2
            <> 0``
      in never_genuine outcome andalso solver_ran outcome end)
  (* [zz_as_Next b d] is a codatatype's constructor, so [d] is no
     descent: on a cyclic [d = zz_as_Next F d] the clause holds for either
     value of [zz_as_cw d]. *)
  val _ = mf_test "a codatatype's constructor is no descent"
    (fn () =>
      let
        val simps =
          [prove (``!b d. zz_as_cw (zz_as_Next b d) = zz_as_cw d``,
                  simp [zcw_def])]
        val outcome = refuted simps ``zz_as_cw w``
      in
        never_genuine outcome andalso solver_ran outcome andalso
        cex_where (circular_reason "zz_as_cw") (refuted simps ``~zz_as_cw w``)
      end)
  (* No assignment can test the pattern [n * 2], so the set is rejected
     and the definition kept, rather than [zz_as_ucp] reading unknown
     everywhere. *)
  val _ = mf_test "a user clause set with an untestable pattern keeps the definition"
    (fn () =>
      cex_where is_genuine
        (refuted [prove (``!n. zz_as_ucp (n * 2) = n * 2 + 1``,
                         simp [zucp_def])] ``zz_as_ucp 0 = 0``))
  (* The clauses keep their order: the second one's premise reads unknown
     at [NONE], but the first already fixes [zz_as_ord NONE]. *)
  val _ = mf_test "a clause before a conditional one fixes its value"
    (fn () =>
      cex_where is_genuine
        (refuted [prove (``(!x. zz_as_ord x = 1) /\
                           !x. zz_as_odp x /\ ~zz_as_odp x ==>
                               zz_as_ord x = 2``,
                         simp [zord_def])] ``zz_as_ord NONE = 2``))
  (* The copy of [zz_as_cp] at [REPLICATE 32 0w], which no small scope
     holds, was tied to [zz_as_cp] at every list, so no scope had a model. *)
  val _ = mf_test "a copy at a term with no atom leaves the goal its model"
    (fn () =>
      cex_where (not o is_genuine)
        (refuted [prove (``!x y. zz_as_cp x y =
                                 zz_as_cp (REVERSE (REVERSE x)) y``,
                         simp [zcp_def])]
           ``zz_as_cp a c = c ==>
             zz_as_cp a [] = zz_as_cp a [0w] \/ zz_as_cpk b l = [0w]``))
  (* A member call under a binder named like a clause variable is not
     that variable's call. *)
  (* The evidence walks, given clauses directly: preprocessing renames an
     inner binder apart, so only here does one shadow a clause variable. *)
  val _ = mf_test "a binder that shadows a clause variable is not that variable"
    (fn () =>
      let
        fun evidence clauses = has_evidence [clauses]
      in
        List.all (fn (definition, shadowed, renamed) =>
            evidence (map concl (CONJUNCTS definition)) andalso
            not (evidence shadowed) andalso not (evidence renamed))
          [(zsh_def,
            [``!n. zz_as_sh n = if n <> 0 then zz_as_sh (n - 1) +
                 (if ?n. zz_as_sh (n - 1) = 3 then 1 else 0) else 0``],
            [``!n. zz_as_sh n = if n <> 0 then zz_as_sh (n - 1) +
                 (if ?m. zz_as_sh (m - 1) = 3 then 1 else 0) else 0``]),
           (zsl_def,
            [``zz_as_sl [] = 0``,
             ``!h t. zz_as_sl (h :: t) =
                 zz_as_sl t + (if ?t. zz_as_sl t = 3 then 1 else 0)``],
            [``zz_as_sl [] = 0``,
             ``!h t. zz_as_sl (h :: t) =
                 zz_as_sl t + (if ?u. zz_as_sl u = 3 then 1 else 0)``])]
      end)
  val _ = mf_test "a cycle of copies and originals descending together has evidence"
    (fn () =>
      List.all (fn (goal, rated) =>
          let val outcome = refuted [] goal
          in rated outcome andalso not (no_evidence outcome) end)
        [(``set [1n] = {2n}``, cex_where is_genuine),
         (``zz_as_even 3``, cex_where is_genuine),
         (* [zz_as_pa]'s clause compares a function with [I], which no finite
            scope decides. *)
         (``zz_as_pa [5n] 1 = 1``, liberal)])
  (* Each [UNION] copy of [zz_as_fv] calls it at two of its parameters. *)
  val _ = mf_test "a copy calling its original at two parameters has evidence"
    (fn () =>
      List.all (fn config =>
          let
            val outcome =
              refute config ``zz_as_fv (ZZApp (ZZVar 1) (ZZVar 2)) = {1}``
            val truth =
              refute config ``zz_as_fv (ZZApp (ZZVar 1) (ZZVar 2)) = {1; 2}``
          in
            cex_where is_genuine outcome andalso
            not (no_evidence outcome) andalso
            never_genuine truth andalso solver_ran truth
          end)
        [unreplayed, replayed])
  (* [zz_mc_e] passes its list unchanged, a flat self-loop that only
     dropping that column cuts, and [zz_mc_nd]'s first column is passed
     unchanged and never descends.  Descent on one column in one call and
     on the other in the next, though lexicographic, is no evidence: a
     call is strict only when every chosen column descends. *)
  val _ = mf_test
    "clauses on several parameters have evidence only where they descend"
    (fn () =>
      let
        val f = [``!n. zz_mc_f (ZZVar n) = n``,
                 ``!a b. zz_mc_f (ZZApp a b) = zz_mc_g a b``,
                 ``!n t. zz_mc_f (ZZLam n t) = zz_mc_f t``]
      in
        has_evidence [f, [``!x y. zz_mc_g x y = zz_mc_f x + zz_mc_f y``]]
        andalso
        not (has_evidence [f, [``!x y. zz_mc_g x y =
                                     zz_mc_f x + zz_mc_f (ZZApp x y)``]])
        andalso
        has_evidence [[``!n e. zz_mc_e (ZZVar n) e = n``,
                       ``!a b e. zz_mc_e (ZZApp a b) e =
                                 zz_mc_e a e + zz_mc_e b e``,
                       ``!n t e. zz_mc_e (ZZLam n t) e = zz_mc_e t e``]]
        andalso
        not (has_evidence [[``!x. zz_mc_nd x [] = zz_mc_nd x []``,
                            ``!x h t. zz_mc_nd x (h :: t) = zz_mc_nd x t``]])
        andalso
        not (has_evidence [[``!l. zz_mc_nd [] l = 0``,
                            ``!h t. zz_mc_nd (h :: t) [] = 0``,
                            ``!x xs y ys. zz_mc_nd (x :: xs) (y :: ys) =
                                zz_mc_nd xs (y :: ys) +
                                zz_mc_nd (x :: xs) ys``]])
      end)
  (* Clause sets with more than one solution, each of whose true goals a
     wrong solution refutes. *)
  val _ = mf_test
    "recursion on several parameters that does not descend is no evidence"
    (fn () =>
      List.all (fn (simps, goal) =>
          let
            val outcome = refuted simps goal
            val replay = under simps (fn () => refute replayed goal)
          in
            never_genuine outcome andalso solver_ran outcome andalso
            no_evidence outcome andalso
            never_genuine replay andalso solver_ran replay
          end)
        [([prove (``!x y. zz_mc_sw x y = zz_mc_sw y x``, simp [zsw_def])],
          ``zz_mc_sw [1] [2] = 0``),
         ([prove (``(!y. zz_mc_sl [] y = zz_mc_sl y []) /\
                    !h t y. zz_mc_sl (h :: t) y = zz_mc_sl y t``,
                  simp [zsl_mc_def])], ``zz_mc_sl [] [] = 0``),
         ([prove (``(!x. zz_mc_nd x [] = zz_mc_nd x [0]) /\
                    !x h t. zz_mc_nd x (h :: t) = zz_mc_nd x t``,
                  simp [znd_def])], ``zz_mc_nd [1] [] = 0``),
         ([prove (``!x y. zz_mc_p x y = zz_mc_q y x``, simp [zp_def, zq_def]),
           prove (``!x y. zz_mc_q x y = zz_mc_p y x``, simp [zp_def, zq_def])],
          ``zz_mc_p [] [] = 0``)])
  (* Each false goal's counterexample is a finite or cyclic value a small
     scope holds, Genuine without replay only through the evidence;
     [zz_co_spin] is an assignment with no parameters. *)
  val _ = mf_test "guarded corecursion has evidence"
    (fn () =>
      List.all (fn (config, (simps, false_goal, true_goal)) =>
          let
            val falsity = under simps (fn () => refute config false_goal)
            val truth = under simps (fn () => refute config true_goal)
          in
            cex_where is_genuine falsity andalso
            never_genuine truth andalso solver_ran truth
          end)
        (List.concat (map (fn config => map (pair config)
           [([], ``LUNFOLD (\n. if n = 0 then NONE else SOME (n - 1, n)) 1 =
                   LNIL``,
             ``LUNFOLD (\n. if n = 0 then NONE else SOME (n - 1, n)) 0 =
               LNIL``),
            ([], ``(xs = LCONS (a : num) xs /\ ys = LUNFOLD (\x. SOME (a, x)) b)
                   ==> xs = ys``,
             ``(xs = LCONS (a : num) xs /\ ys = LUNFOLD (\x. SOME (a, x)) a)
               ==> xs = ys``),
            ([], ``LMAP SUC (l : num llist) = l``, ``LMAP I (l : num llist) = l``),
            ([], ``LAPPEND (LCONS (1 : num) LNIL) l = l``,
             ``LAPPEND LNIL (l : num llist) = l``),
            ([], ``LZIP (l1 : num llist, l2 : num llist) = LNIL``,
             ``LZIP (LNIL, l : num llist) = LNIL``),
            ([], ``LGENLIST (\n : num. n) (SOME 1) = LNIL``,
             ``LGENLIST (\n : num. n) (SOME 0) = LNIL``),
            ([], ``ltree$ltree_map SUC (t : num ltree$ltree) = t``,
             ``ltree$ltree_map I (t : num ltree$ltree) = t``),
            ([zspin], ``zz_co_spin = itreeTau$Ret 0``,
             ``zz_co_spin <> itreeTau$Ret 0``)] @
           [(config |> upd_card [(NONE, [1, 2, 3])] |> upd_timeout 30.0,
             ([], ``LREPEAT ([] : num list) = LCONS 0 LNIL``,
              ``LREPEAT ([] : num list) = LNIL``))])
           [unreplayed, replayed])) andalso
      (* fromSeq's counterexample needs [f o SUC = f], which no scope
         decides, so its evidence is read directly. *)
      has_evidence [[concl (GEN_ALL llistTheory.fromSeq_LCONS)]])
  (* Clause sets with more than one solution, each of whose true goals a
     wrong solution refutes: a cycle of whole-branch calls, a call under a
     destructor, a member in a condition.  Preprocessing drops the trivial
     [zz_co_s x = zz_co_s x], so it is read directly. *)
  val _ = mf_test "unguarded corecursion is no evidence"
    (fn () =>
      not (has_evidence [[``!x. zz_co_s x = zz_co_s x``]]) andalso
      not (has_evidence [[``!x. zz_co_s x = zz_co_g x``],
                         [``!x. zz_co_g x = zz_co_s x``]]) andalso
      List.all (fn (config, (simps, goal)) =>
          let val outcome = under simps (fn () => refute config goal)
          in never_genuine outcome andalso solver_ran outcome end)
        (List.concat (map (fn config => map (pair config)
           [([prove (``!x. zz_co_s x = zz_co_g x``,
                     simp [zcs_def, zcg_co_def]),
              prove (``!x. zz_co_g x = zz_co_s x``,
                     simp [zcs_def, zcg_co_def])],
             ``zz_co_s 0 = LNIL``),
            ([prove (``!x. zz_co_d x = LCONS x (THE (LTL (zz_co_d x)))``,
                     simp [zcd_def])], ``zz_co_d 0 = LCONS 0 LNIL``),
            ([prove (``!x. zz_co_c x =
                           if zz_co_c x = LNIL then LNIL else LCONS x LNIL``,
                     simp [zcc_def])], ``zz_co_c 0 = LNIL``)])
           [unreplayed, replayed])))
  (* [zz_co_C t = t] makes [lbtree] cyclic with one constructor, as a
     caller's description with a witness: under it, a call guarded by
     [zz_co_C], or by [Nd], which is no longer a constructor, fixes
     nothing.  Nor does a call guarded by [Nd] under a caller's
     description that names the built-in constructors. *)
  val _ = mf_test "guarded corecursion counts only the finder's own description"
    (fn () =>
      let
        val cyclic = [``!b. zz_co_t b = Nd b (zz_co_t b) Lf``]
        val outside = [``!b. zz_co_t b = zz_co_C (zz_co_t b)``]
      in
        has_evidence [cyclic] andalso not (has_evidence [outside]) andalso
        registration_context (fn () =>
          (register_codatatype
             {tyop = {Thy = "lbtree", Tyop = "lbtree"},
              case_const = ``zz_co_case``, constructors = [``zz_co_C``],
              witness = SOME (prove (``?t : 'a lbtree. t = zz_co_C t``,
                                     simp [zcC_def]))};
           not (has_evidence [cyclic]) andalso
           not (has_evidence [outside]))) andalso
        registration_context (fn () =>
          (register_codatatype
             {tyop = {Thy = "lbtree", Tyop = "lbtree"},
              case_const = ``lbtree_case``, constructors = [``Lf``, ``Nd``],
              witness = NONE};
           not (has_evidence [cyclic])))
      end)
  val _ = mf_test "cycles that do not descend leave true goals short of Genuine"
    (fn () =>
      let
        val cases =
          [([prove (``!d. zz_as_fl d = zz_as_gl d``, simp [zfl_def, zgl_def]),
             prove (``!d. zz_as_gl d = zz_as_fl d``, simp [zfl_def, zgl_def])],
            ``zz_as_fl [] = 0``, ``zz_as_fl [] = 1``),
           ([prove (``!b d. zz_as_cw (zz_as_Next b d) = zz_as_cv d``,
                    simp [zcw_def, zcv_def]),
             prove (``!d. zz_as_cv d = zz_as_cw d``, simp [zcw_def, zcv_def])],
            ``zz_as_cw w``, ``~zz_as_cw w``),
           ([prove (``zz_as_r1 [] = 0 /\
                      !h t. zz_as_r1 (h :: t) = zz_as_r2 (h :: t)``,
                    simp [zr1_def, zr2_def]),
             prove (``!l. zz_as_r2 l = zz_as_r1 l``, simp [zr1_def, zr2_def])],
            ``zz_as_r1 [1] = 0``, ``zz_as_r1 [1] = 1``),
           ([prove (``zz_as_mc 0 = 0 /\
                      !n. zz_as_mc (SUC n) = zz_as_mc (zz_as_mc n)``,
                    simp [zmc_def])], ``zz_as_mc 1 = 0``, ``zz_as_mc 1 = 1``),
           ([prove (``zz_as_tf (zz_as_td_abs []) = 0 /\
                      !h t. zz_as_tf (zz_as_td_abs (h :: t)) =
                            zz_as_tf (zz_as_td_abs t)``, simp [ztf_def])],
            ``zz_as_tf y = 0``, ``zz_as_tf y = 1``)]
      in
        List.all (fn (simps, truth, falsity) =>
          let val outcome = refuted simps truth
          in
            never_genuine outcome andalso solver_ran outcome andalso
            no_evidence (refuted simps falsity)
          end) cases
      end)
  (* [zz_as_rose_size]'s [list_size] copy has the bare [zz_as_rose_size] as
     its fixed term, a call short of any column. *)
  val _ = mf_test "a copy with its original unapplied has no evidence"
    (fn () =>
      let
        val outcome = refuted [] ``zz_as_rose_size (ZZRose [ZZRose []]) = 1``
      in solver_ran outcome andalso no_evidence outcome end)
  (* [f ()] with [name]'s registered induction theorem replaced by one
     whose step has no hypothesis, which no recursion follows. *)
  fun without_induction name f =
    let
      val original as (theorem, keys) = valOf (DefnBase.lookup_indn
        (prim_mk_const {Thy = current_theory (), Name = name}))
      val P = #1 (dest_forall (concl theorem))
      val xs = Lib.mapi (fn i => fn ty => mk_var ("x" ^ Int.toString i, ty))
                 (#1 (strip_fun (type_of P)))
      val all = list_mk_forall (xs, list_mk_comb (P, xs))
      val _ = DefnBase.register_indn
                (prove (mk_forall (P, mk_imp (all, all)), simp []), keys)
      val result = f () handle e => (DefnBase.register_indn original; raise e)
    in
      DefnBase.register_indn original; result
    end
  (* Without replay a false goal is Genuine only through evidence, here
     [name]'s induction theorem: without it the model says so. *)
  fun told_apart (name, clauses, false_goal, true_goal) =
    cex_where (circular_reason name) (without_induction name (fn () =>
      refuted clauses false_goal)) andalso
    List.all (fn config =>
        let
          val falsity = under clauses (fn () => refute config false_goal)
          val truth = under clauses (fn () => refute config true_goal)
        in
          cex_where is_genuine falsity andalso
          never_genuine truth andalso solver_ran truth
        end)
      [unreplayed, replayed]
  (* Pair cases compile like other datatype cases, and an induction
     hypothesis holding one is compared in its compiled form, proved equal
     by the kernel. *)
  val _ = mf_test "a recursion through a pair case keeps its induction evidence"
    (fn () =>
      List.all told_apart
        [("zz_as_spc", [], ``zz_as_spc (1, 2) 3 = 5``,
          ``zz_as_spc (1, 2) 3 = 0``),
         ("zz_as_spc", [], ``zz_as_spc p 3 = 5``, ``zz_as_spc p 3 = 0``),
         ("zz_as_sg", [], ``zz_as_sg (1, 2) 3 = 5``, ``zz_as_sg (1, 2) 3 = 1``),
         ("zz_as_sg", [], ``zz_as_sg p 3 = 5``, ``zz_as_sg p 3 <= 1``)])
  val _ = mf_test "a hypothesis is compared only in its kernel-proved pair form"
    (fn () =>
      has_evidence
        [[``!x. zz_as_dc x = if x <> 0 then zz_as_dc (x - 1) else 0``]] andalso
      has_evidence
        [[``!x. zz_as_dn x = if x <> 0 then zz_as_dn (x - 1) else 0``]] andalso
      not (has_evidence
        [[``!x. zz_as_df x = if x <> 0 then zz_as_df (x - 1) else 0``]]))
  (* Matched guard by guard, [z = 1] and [z = 2] would meet the call's
     guards [u = 1] and [v = 2]; one substitution for the hypothesis
     cannot. *)
  val _ = mf_test "a bound variable the compiled argument drops stays unmatched"
    (fn () =>
      not (has_evidence [[``!x u v. zz_as_dz x u v =
                               if u = 1 then if v = 2 then zz_as_dz x u v
                                             else 0
                               else 0``]]))
  val _ = mf_test "a theorem with a pair_CASE clause is admitted"
    (fn () =>
      let
        val theorem = CONJ pairTheory.pair_case_thm
          (prove (``!k a b. zz_as_pk k (a, b) = a + b + k``, simp [zpk_def]))
        val (outcome, text) =
          capture 1 (fn () => under [theorem] (fn () =>
            refute (unreplayed |> upd_quiet false) ``zz_as_pk 1 (2, 3) = 7``))
      in
        cex_where is_genuine outcome andalso
        not (String.isSubstring "is not used" text)
      end)
  (* Rule (3) reads a compiled case: an implication's antecedent guards its
     consequent, a tester (or every other constructor's tester negated, or
     [~(e = 0)] for [SUC]) holds [e = C] of the selectors, and a guard
     instantiated to [t = t] holds.  [zz_as_nn]'s first clause is
     [num_case_unfold]'s rewrite of its [case], the second the same with
     [0 <> e].  [zz_as_fk]'s [z] is fixed only by the tester's equation;
     [zz_as_fh]'s pair case is read once [u] is instantiated. *)
  val _ = mf_test "a call under a compiled case has induction evidence"
    (fn () =>
      let
        val nn_clauses =
          [BETA_RULE (ONCE_REWRITE_RULE [refuteTheory.num_case_unfold]
                        znn_def),
           prove (``!x. zz_as_nn x =
                        if 0 <> zz_as_hn x then zz_as_nn (zz_as_hn x - 1) + 1
                        else 0``,
                  gen_tac >>
                  CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [znn_def])) >>
                  Cases_on `zz_as_hn x` >> simp [])]
        fun under_tester name =
          let val goal = mk_comb (mk_const (name, ``:num -> bool``), ``2n``)
          in
            (name, [descending_clause name
                ``case zz_as_pg x of
                    NONE => F
                  | SOME (y, z) => if y < x then f y else F``],
             goal, mk_neg goal)
          end
      in
        List.all told_apart
          ([("zz_as_fc", [], ``zz_as_fc 2``, ``~zz_as_fc 2``),
            ("zz_as_nl", [], ``zz_as_nl 2 = 5``, ``zz_as_nl 2 = 2``)] @
           map (fn clause => ("zz_as_nn", [clause], ``zz_as_nn 4 = 7``,
                              ``zz_as_nn 4 = 2``)) nn_clauses @
           map under_tester ["zz_as_fk", "zz_as_fh"])
      end)
  (* No evidence: [zz_as_zn]'s call is under no guard, so [x = SUC m]
     can't be read at [x - 1]; [zz_as_wc]'s call is under [zz_as_pg]'s
     [NONE] tester, where reading its [SOME] equation would cover it;
     [zz_as_tz]'s [z] would have to be both of [zz_as_pg]'s
     second selector and [zz_as_pz]'s, which [zz_as_tw]'s separate [w]
     allows.  Each clause holds of the constant [F], so the false goal's
     model says it has no evidence and the true goal is never Genuine. *)
  val _ = mf_test "a compiled case gives no evidence the theorem lacks"
    (fn () =>
      let
        val zn = descending_clause "zz_as_zn" ``f (x - 1 : num) : bool``
        val wc = descending_clause "zz_as_wc"
          ``case zz_as_pg x of NONE => f (x - 1) | SOME (y, z) => F``
        fun nested name =
          descending_clause name
            ``case zz_as_pg x of
                NONE => F
              | SOME (y, z) => case zz_as_pz x of NONE => F | SOME w => f y``
      in
        List.all (fn (name, clauses, falsity) =>
            cex_where (circular_reason name) (refuted clauses falsity) andalso
            List.all (fn config =>
                let
                  val outcome =
                    under clauses (fn () => refute config (mk_neg falsity))
                in never_genuine outcome andalso solver_ran outcome end)
              [unreplayed, replayed])
          [("zz_as_zn", [zn], ``zz_as_zn 3``),
           ("zz_as_wc", [wc], ``zz_as_wc 0``),
           ("zz_as_tz", [nested "zz_as_tz"], ``zz_as_tz 2``)] andalso
        cex_where is_genuine (refuted [nested "zz_as_tw"] ``zz_as_tw 2``)
      end)
  (* Read back through its original, a copy's fixed argument keeps the
     goal's [k] free under the clause's binder [k]. *)
  fun stays_short clause goal =
    List.all (fn config =>
        sound_and_solved (under [clause] (fn () => refute config goal)))
      [unreplayed, replayed]
  val _ = mf_test "a copy's fixed argument stays free under a clause's binder"
    (fn () => stays_short zfxf_clause ``zz_as_fxf (zz_as_fxh k) F``)
  val _ = mf_test "a fixed argument read only through another copy stays free"
    (fn () =>
      stays_short zfxg_clause ``zz_as_fxf (zz_as_fxg (zz_as_fxh k)) F``)
  val _ = mf_test "the false twin of a captured goal stays Genuine" (fn () =>
    List.all (fn clauses =>
        cex_where is_genuine (under clauses (fn () =>
          refute replayed ``~zz_as_fxf (zz_as_fxh k) F``)))
      [[], [zfxf_clause]])
  val _ = mf_test "false goals over well-founded recursion stay Genuine"
    (fn () =>
      List.all (fn goal => cex_where is_genuine (refuted [] goal))
        [``ZIP ([1n; 2], [T; F]) = [(1, T)]``, ``zz_as_lit 3 = 7``,
         ``list_size (\x : num. x) [1; 2] = 2``,
         ``option_size (\x : num. x) (SOME 3) = 3``,
         ``BIT 0 1 = F``])
end

(* A constant sent with no definition, specification or axiom is free, yet
   HOL may constrain it: a typedef's bijections, and the codatatype
   destructors defined through them, made these true goals Genuine.  A bare
   [new_constant] is capped too; a constant whose axiom is sent is not
   reported unsent. *)
local
  val unreplayed = mf |> upd_timeout 20.0 |> upd_certify false
  fun unsent name (c : counterexample) =
    case #certainty c of
        Potential reasons => List.exists (String.isSubstring
          ("no definition or specification of " ^ name ^ " is sent"))
          reasons
      | _ => false
  fun clean goal = sound_and_solved (refute unreplayed goal)
  fun genuine goal = cex_where is_genuine (refute unreplayed goal)
  fun at_level2 goals = if selftest_level >= 2 then goals else []
in
  val _ = mf_test "a constant sent with nothing is not Genuine" (fn () =>
    List.all clean
      [``!l : num llist. llist_abs (llist_rep l) = l``,
       ``!t : num lbtree. lbtree_abs (lbtree_rep t) = t``,
       ``!s : num + bool. ABS_sum (REP_sum s) = s``,
       ``!n. ABS_num (REP_num n) = n``,
       ``!f : num |-> bool. fmap_ABS (fmap_REP f) = f``] andalso
    cex_where (unsent "REP_num")
      (refute unreplayed ``!n. ABS_num (REP_num n) = n``) andalso
    let
      val _ = Theory.new_constant ("zz_unsent_bare", ``:num``)
      val _ = Theory.new_constant ("zz_unsent_ax", ``:num``)
      fun constant name =
        prim_mk_const {Thy = current_theory (), Name = name}
      val bare = constant "zz_unsent_bare"
      val ax = constant "zz_unsent_ax"
      val zero = numSyntax.zero_tm
      fun take_out () = Theory.delete_binding "zz_unsent_axiom"
      val _ = Theory.new_axiom ("zz_unsent_axiom",
                numSyntax.mk_less (ax, numSyntax.term_of_int 2))
      val with_axiom =
        refute (unreplayed |> upd_user_axioms (SOME true)) (mk_eq (ax, zero))
        handle e => (take_out (); raise e)
      val _ = take_out ()
    in
      cex_where (unsent "zz_unsent_bare")
        (refute unreplayed (mk_eq (bare, zero))) andalso
      is_cex with_axiom andalso
      not (cex_where (unsent "zz_unsent_ax") with_axiom)
    end)

  val _ = mf_test "codatatype destructors are read through constructors"
    (fn () =>
      List.all clean
        [``!l : num llist. l <> LNIL ==> LHD l <> NONE``,
         ``!l : num llist.
             l <> LNIL ==> LCONS (THE (LHD l)) (THE (LTL l)) = l``,
         ``!l : bool llist.
             l <> LNIL ==> LCONS (THE (LHD l)) (THE (LTL l)) = l``,
         ``!l : (num -> bool) llist.
             l <> LNIL ==> LCONS (THE (LHD l)) (THE (LTL l)) = l``,
         ``!l : (bool -> bool) llist.
             l <> LNIL ==> LCONS (THE (LHD l)) (THE (LTL l)) = l``,
         ``!h : num t. LTL_HD (LCONS h t) = SOME (t, h)``,
         ``!x : num r : bool p. first (pcons x r p) = x``] andalso
      List.all clean (at_level2
        [``!l : ((num -> bool) # bool) llist.
             l <> LNIL ==> LCONS (THE (LHD l)) (THE (LTL l)) = l``]) andalso
      List.all genuine
        [``!l : num llist. LHD l <> NONE``,
         ``!l : num llist. l <> LNIL ==> LHD l = SOME 0``,
         ``!l : num llist. l <> LNIL ==> LTL l = SOME LNIL``,
         ``!l : num llist. LTL_HD l <> NONE``,
         ``!l : bool llist. l <> LNIL ==> LCONS (THE (LHD l)) LNIL = l``,
         ``!p : (num, bool) path. first p = 0``])
end

(* MOD reached OT_DIVISION, a specification over num that the sound
   problem cannot send, and int_mod, int_quot and int_rem are
   specifications over int: without replay their false goals were only
   liberal Potential.  At a zero divisor int_mod is unspecified, so neither
   side of [int_mod 5 0 = 5] may be Genuine or NoCounterexample. *)
local
  val unreplayed = mf |> upd_timeout 20.0 |> upd_certify false
  val replayed = mf |> upd_timeout 20.0
  fun outcomes goal = [refute unreplayed goal, refute replayed goal]
in
  val _ = mf_test "MOD and the int divisions are Genuine without replay"
    (fn () =>
      List.all (genuine o refute unreplayed)
        [``1 MOD 2 = 0``, ``MOD_2EXP 1 1 = 0``, ``BITS 0 0 1 = 0``,
         ``BIT 0 1 = F``, ``int_mod 5 2 = 0``,
         ``int_quot (int_neg 5) 2 = int_neg 3``,
         ``int_rem (int_neg 1) 2 = 1``])

  val _ = mf_test "MOD and the int divisions keep true goals from Genuine"
    (fn () =>
      List.all (List.all sound_and_solved o outcomes)
        [``1 MOD 2 = 1``, ``n MOD 0 = n``, ``!n. n MOD 2 < 2``,
         ``int_mod 5 2 = 1``, ``int_quot (int_neg 5) 2 = int_neg 2``,
         ``int_rem (int_neg 5) 2 = int_neg 1``,
         ``int_mod i 0 = int_mod i 0``,
         ``!i j. j <> 0 ==> int_mod i j = i - i / j * j``] andalso
      List.all (List.all (fn outcome =>
                  sound_and_solved outcome andalso
                  outcome =/= NoCounterexample) o outcomes)
        [``int_mod 5 0 = 5``, ``int_mod 5 0 <> 5``])
end

(* FINITE, TC and O range over every value of a type, so over a type the
   scope represents in part a set or the absence of a path among the atoms
   says nothing definite: the paths below go through 6, outside small
   scopes of num.  A path found among the atoms, or a complete type, stays
   definite. *)
local
  val unreplayed = mf |> upd_timeout 20.0 |> upd_certify false
  val replayed = mf |> upd_timeout 20.0
  fun outcomes goal = [refute unreplayed goal, refute replayed goal]
  (* Each true goal's sound problem asserts an unknown value, so it has
     no model, and a liberal one could end the search first. *)
  fun sound_outcomes goal =
    map (fn config => refute (upd_genuine_only true config) goal)
      [unreplayed, replayed]
  val _ = TotalDefn.Define
    `(zz_isfin 0 = FINITE {n : num | 0 <= n}) /\
     (zz_isfin (SUC k) = zz_isfin k)`
  val zz_three_absrep = define_new_type_bijections
    {name = "zz_three_absrep", ABS = "zz_three_abs", REP = "zz_three_rep",
     tyax = new_type_definition ("zz_three",
       prove (``?n : num. (\n. n < 3) n``, qexists_tac `0` >> simp []))}
  val _ = register_typedef
    {ty = ``:zz_three``, abs = ``zz_three_abs``, rep = ``zz_three_rep``,
     absrep_thms = [zz_three_absrep]}
  val zz_pair_three_absrep = define_new_type_bijections
    {name = "zz_pair_three_absrep", ABS = "zz_pair_three_abs",
     REP = "zz_pair_three_rep",
     tyax = new_type_definition ("zz_pair_three",
       prove (``?p : bool # bool. (\p. ~(FST p /\ SND p)) p``,
              qexists_tac `(F, F)` >> simp []))}
  val _ = register_typedef
    {ty = ``:zz_pair_three``, abs = ``zz_pair_three_abs``,
     rep = ``zz_pair_three_rep``, absrep_thms = [zz_pair_three_absrep]}
  val zz_one_absrep = define_new_type_bijections
    {name = "zz_one_absrep", ABS = "zz_one_abs", REP = "zz_one_rep",
     tyax = new_type_definition ("zz_one",
       prove (``?b : bool. (\b. b) b``, qexists_tac `T` >> simp []))}
  val _ = register_typedef
    {ty = ``:zz_one``, abs = ``zz_one_abs``, rep = ``zz_one_rep``,
     absrep_thms = [zz_one_absrep]}
  val _ = define_new_type_bijections
    {name = "zz_unreg_three_absrep", ABS = "zz_unreg_three_abs",
     REP = "zz_unreg_three_rep",
     tyax = new_type_definition ("zz_unreg_three",
       prove (``?n : num. (\n. n < 3) n``, qexists_tac `0` >> simp []))}
  val _ = new_type ("zz_at_most_three", 0)
  val _ = Datatype.Datatype `zz_atid = ZZAtidZ | ZZAtidN (num -> zz_atid)`
  val _ = Datatype.Datatype `zz_bt = ZZLeaf | ZZBranch (bool -> zz_bt)`
  fun no_four ty =
    ``!a b c d : ^(ty_antiq ty).
        a = b \/ a = c \/ a = d \/ b = c \/ b = d \/ c = d``
  fun no_model_without_6 goal =
    List.all (fn config =>
        case refute (config |> upd_binary_ints (SOME false)
                            |> upd_card [(SOME ``:num``, [3])]) goal of
            Counterexample _ => false
          | outcome => solver_ran outcome)
      [unreplayed, replayed]
in
  val _ = mf_test "FINITE, TC and O over a partial type are not definite"
    (fn () =>
      List.all (List.all sound_and_solved o sound_outcomes)
        [``~zz_isfin 0``, ``(if FINITE {n : num | T} then 1 else 0) = 0n``,
         ``~FINITE {f : num -> bool | f 0}``,
         ``TC (\x y : num. x = 0 /\ 5 < y \/ 5 < x /\ y = 1) 0 1``,
         ``((\x y : num. 5 < x /\ y = 1) O (\x y : num. x = 0 /\ 5 < y))
             0 1``,
         ``TC (\p q : bool # num. p = (F, 0) /\ 5 < SND q \/
                               5 < SND p /\ q = (T, 1)) (F, 0) (T, 1)``,
         ``((\p q : num # bool. 5 < FST p /\ q = (1, T)) O
            (\p q : num # bool. p = (0, F) /\ 5 < FST q)) (0, F) (1, T)``])

  (* A choice's guard reads its operand as the sound problem in the
     liberal problem too, where a TC or O whose only path leaves the atoms
     would otherwise read as false: the guard would find no witness. *)
  val _ = mf_test "a choice guard reads TC and O soundly in either problem"
    (fn () =>
      List.all no_model_without_6
        [``(@x:bool. TC (\x y:num. x = 0 /\ 5 < y \/ 5 < x /\ y = 1) 0
                       (if x then 1 else 2)) = T``,
         ``(@x:bool. ((\x y:num. 5 < x /\ y = 1) O
                      (\x y:num. x = 0 /\ 5 < y)) 0 (if x then 1 else 2)) = T``])

  (* The bare free variables may also take the free-choice read; the
     lambdas take only the complete-carrier one, and FINITE over a type
     variable is folded to true before translation. *)
  val _ = mf_test
    "FINITE, TC and O are definite over a complete type or a found path"
    (fn () =>
      List.all (List.all genuine o outcomes)
        [``(if FINITE (s : 'a set) then 1 else 0) = 0n``,
         ``TC (r : 'a -> 'a -> bool) x y``,
         ``(r1 O (r2 : 'a -> 'a -> bool)) x y``,
         ``~FINITE {x : 'a | x <> y}``,
         ``TC (\x y : bool. ~x /\ y) T F``,
         ``((\x y : bool. ~x /\ y) O (\x y : bool. ~x /\ y)) F T``,
         ``~TC (\x y : num. x = 0 /\ y = 1 \/ x = 1 /\ y = 2) 0 2``,
         ``~((\x y : num. x = 1 /\ y = 2) O (\x y : num. x = 0 /\ y = 1))
             0 2``])
  (* [$= x] holds of the values equal to x, which two functions sharing
     an atom need not be.  FINITE folds before translation only over a
     type finite or infinite in every model: ind is infinite, a typedef
     of num can be finite, and one of bool # bool is finite.  A function
     from num is infinite only into a type with two values, which a
     one-element typedef of bool is not.  A typedef is harvested
     unregistered, and real is read as fractions. *)
  val _ = mf_test "a singleton, ind and typedefs keep their true goals"
    (fn () =>
      List.all (List.all sound_and_solved o sound_outcomes)
        [``~((\n : num. n < 200) IN ($= (\n : num. n < 100)))``,
         ``~FINITE (UNIV : ind set)``, ``~FINITE (\x : ind. T)``,
         ``~FINITE (UNIV : (ind -> bool) set)``,
         ``~FINITE (UNIV : (ind # bool) set)``,
         ``FINITE (UNIV : zz_three set)``, no_four ``:zz_unreg_three``,
         ``FINITE (UNIV : (num -> one) set)``,
         ``FINITE (UNIV : (num -> zz_one) set)``,
         ``~FINITE (UNIV : (num -> bool option) set)``,
         ``~FINITE {f : num -> bool option | f 0 = NONE}``,
         ``~FINITE {f : num -> bool # bool | FST (f 0)}``,
         ``~FINITE {f : num -> char | f 0 = #"a"}``,
         ``?x y : real. x <> y``])
  (* An abstraction applied outside its carrier is some value of the
     type, HOL leaves which: unlike a free constructor's value outside the
     scope, it may be any atom. *)
  val _ = mf_test "an abstraction outside its carrier is no definite value"
    (fn () =>
      List.all (List.all sound_and_solved o sound_outcomes)
        [``!x y z : zz_three.
              zz_three_rep x = 0 /\ zz_three_rep y = 1 /\
              zz_three_rep z = 2 ==>
              zz_three_abs 3 = x \/ zz_three_abs 3 = y \/
              zz_three_abs 3 = z``,
         ``!z : zz_one. zz_one_abs F = z``] andalso
      List.all (List.all genuine o outcomes)
        [``!x : zz_three. x <> zz_three_abs 1``])
  (* The folds size num and int as HOL has them, not as their binary
     encoding, which has finitely many values. *)
  val _ = mf_test "FINITE folds read num and int, not their encoding"
    (fn () =>
      List.all (fn config =>
          List.all (sound_and_solved o refute (upd_genuine_only true config))
            [``~FINITE {n : num | 5 < n}``, ``~FINITE {i : int | 5 < i}``,
             ``~FINITE {p : num # bool | 5 < FST p}``])
        (List.concat (map (fn config =>
           [config, config |> upd_binary_ints (SOME true)])
           [unreplayed, replayed])))
  (* An array is refused before the solver unless it is a word. *)
  val _ = mf_test "an array of an infinite type is never refuted as finite"
    (fn () =>
      List.all (List.all never_genuine o outcomes)
        [``~FINITE (UNIV : num[3] set)``, ``~FINITE (UNIV : num['n] set)``])
  (* A numeral type too large for an int has more values than any
     bound, so it is never folded as finite. *)
  val _ = mf_test "a numeral type beyond an int is never refuted as finite"
    (fn () =>
      List.all never_genuine
        (outcomes ``~FINITE {p : num # 9223372036854775808 | T}``))
  (* An axiom outside the problem caps every model below Genuine. *)
  val _ = mf_test "a type an axiom bounds keeps its true goal" (fn () =>
    let
      val goal = no_four ``:zz_at_most_three``
      fun take_out () = Theory.delete_binding "zz_at_most_three_axiom"
      val _ = Theory.new_axiom ("zz_at_most_three_axiom", goal)
      val result = sound_outcomes goal handle e => (take_out (); raise e)
      val _ = take_out ()
    in
      List.all sound_and_solved result
    end)
  val _ = mf_test "a singleton, num and typedefs refute their false goals"
    (fn () =>
      List.all (List.all genuine o outcomes)
        [``~((\b : bool. b) IN ($= (\b : bool. b)))``,
         ``FINITE (UNIV : num set)``, ``~FINITE (UNIV : (num -> one) set)``,
         ``FINITE (UNIV : (num -> bool) set)``,
         ``FINITE (UNIV : (num # bool) set)``,
         ``FINITE (UNIV : (bool # num) set)``,
         ``~FINITE (UNIV : zz_pair_three set)``,
         ``FINITE (UNIV : zz_atid set)``, ``FINITE (UNIV : zz_bt set)``])
  (* A free relation or set, or a nullary skolem such as the [r] of the
     last goal, is the counterexample's to choose: false wherever an
     argument has no atom, so a path, middle value or element outside the
     atoms doesn't exist. *)
  val _ = mf_test "TC, O and FINITE over a free variable are definite"
    (fn () =>
      List.all (List.all genuine o outcomes)
        [``RTC (r : num -> num -> bool) x y``,
         ``TC (r : num -> num -> bool) x y``,
         ``(r1 O (r2 : num -> num -> bool)) x y``,
         ``TC (r : bool # num -> bool # num -> bool) x y``,
         ``((r1 : num # bool -> num # bool -> bool) O r2) x y``,
         ``~FINITE (s : num set)``,
         ``~?(r : num -> num -> bool). ~TC r 0 1``])
  val _ = TotalDefn.Define `zz_tc q (x : num) y = TC q x y`
  (* A parameter, a lambda or an applied skolem is no free choice; 6 has
     no atom at cards up to 6. *)
  val _ = mf_test "TC through a parameter or a fixed relation is not definite"
    (fn () =>
      List.all (List.all sound_and_solved o sound_outcomes)
        [``(r : num -> num -> bool) 0 6 /\ r 6 1 ==> TC r 0 1``,
         ``zz_tc (\x y. x = 0 /\ 5 < y \/ 5 < x /\ y = 1) 0 1``,
         ``?k : num. !r : num -> num -> bool.
             (!x y. r x y = (x = k /\ 5 < y \/ 5 < x /\ y = k + 1)) ==>
             TC r k (k + 1)``])
  (* A curried relation over pairs keeps every successor of a node, a
     lambda's too, and a set of pairs reads as before. *)
  val _ = mf_test "a curried relation over pairs keeps every edge"
    (fn () =>
      List.all (List.all sound_and_solved o outcomes)
        [``r (F, F) (F, T) /\ r (F, F) (T, F) ==>
           TC (r : bool # bool -> bool # bool -> bool) (F, F) (F, T)``,
         ``r (F, 0) (F, 1) /\ r (F, 0) (T, 0) ==>
           TC (r : bool # num -> bool # num -> bool) (F, 0) (F, 1)``,
         ``r1 (0, F) (0, T) /\ r1 (0, F) (1, F) /\ r2 (0, T) (1, T) ==>
           ((r2 : num # bool -> num # bool -> bool) O r1) (0, F) (1, T)``,
         ``r (F, F, F) (F, F, T) /\ r (F, F, F) (T, F, F) ==>
           TC (r : bool # bool # bool -> bool # bool # bool -> bool)
             (F, F, F) (F, F, T)``,
         ``r (F, F) (F, T) /\ r (F, F) (T, F) /\ r (F, F) (T, T) ==>
           TC (r : bool # bool -> bool # bool -> bool) (F, F) (T, T)``,
         ``TC (\p q : bool # bool. p = (F, F) /\ (q = (F, T) \/ q = (T, F)) \/
                                 p = (T, F) /\ q = (T, T)) (F, F) (T, T)``,
         ``((\p q : bool # bool. p = (T, F) /\ q = (T, T)) O
            (\p q : bool # bool. p = (F, F) /\ (q = (F, T) \/ q = (T, F))))
             (F, F) (T, T)``,
         ``(!p. p IN (s : (num # num) set) ==> FST p < SND p) ==>
           ~s (1, 0)``] andalso
      List.all genuine
        (outcomes ``(s : (num # num) set) (0, 1) ==> s (1, 0)``))
  (* A finite map's atom is a function on the represented keys, and where
     each key atom is one key any such function is a finite map's
     restriction: no FINITE is read.  Where a key atom stands for many
     keys, only the liberal problem has models, which replay alone may
     promote. *)
  val _ = mf_test "a finite map is definite where each key atom is one key"
    (fn () =>
      List.all (List.all genuine o outcomes)
        [``!f : num |-> bool. FLOOKUP f 0 = NONE``,
         ``!f : num |-> bool. FDOM f = {}``,
         ``!f : (bool -> bool) |-> bool. FLOOKUP f (\b. b) = NONE``,
         ``FEMPTY |+ (0n, T) = FEMPTY``] andalso
      List.all sound_and_solved
        (sound_outcomes ``FLOOKUP (FEMPTY |+ (0n, T)) 0 = SOME T``) andalso
      List.all (fn goal =>
          let val outcome = refute unreplayed goal
          in never_genuine outcome andalso liberal outcome end)
        [``!f : (num -> bool) |-> bool. FLOOKUP f (\n. T) = NONE``,
         ``!f : (num -> bool) |-> bool. FDOM f = {}``])
end

(* A user clause set acts only if all its theorems' clauses are pattern
   equations, conditional or not, over the variables of their left sides;
   otherwise the definitions stand.  A conditional set is its constant's
   assignment, so [zz_side 1], which no clause covers, reads unknown. *)
local
  val zz_neg_premise_def = TotalDefn.Define
    `zz_neg_premise (g : num -> num) = g 1`
  fun side name = TotalDefn.Define [QUOTE (name ^
    " (n : num) = if n = 0 then 5 else if ?z : num. 1 < z then 7 else 8")]
  val zz_side_def = side "zz_side"
  val zz_mixed_def = side "zz_mixed"
  val zz_shifted_def = side "zz_shifted"
  val zz_raw_psimp_side_def = new_definition ("zz_raw_psimp_side_def",
    ``zz_raw_psimp_side (n : num) =
        if n = 0 then 5 else if ?z : num. 1 < z then 7 else 8``)
  val zz_split_def = TotalDefn.Define
    `(zz_split 0 = 1n) /\ (zz_split (SUC n) = 2n)`
  val zz_cnd_def = side "zz_cnd"
  val zz_or_def = side "zz_or"
  val zz_drop_def = side "zz_drop"
  val zz_lit_def = side "zz_lit"
  val zz_wlit_def = TotalDefn.Define
    `zz_wlit (w : 'a word) = if w = 1w then 5n else 7`
  val zz_eps_bad_def = side "zz_eps_bad"
  val zz_across_def = side "zz_across"
  val simps =
    [prove (``!n. n = 0 ==> zz_side n = 5``, simp [zz_side_def]),
     prove (``zz_mixed 0 = 5``, simp [zz_mixed_def]),
     prove (``!n. ~(n = 0) ==> zz_mixed n = 7``,
            rw [zz_mixed_def] >> metis_tac [DECIDE ``1 < 2n``]),
     prove (``!n. zz_shifted (n + 1) = if ?z : num. 1 < z then 7 else 8``,
            simp [zz_shifted_def]),
     prove (``zz_split 0 = 1``, simp [zz_split_def]),
     prove (``!n. zz_split (SUC n) = 2 /\ zz_split (SUC (SUC n)) = 2``,
            simp [zz_split_def]),
     prove (``zz_cnd 0 = 5 /\
              !n. if n = 0 then zz_cnd n = 5 else zz_cnd n = 7``,
            rw [zz_cnd_def] >> metis_tac [DECIDE ``1 < 2n``]),
     prove (``zz_or 0 = 5``, simp [zz_or_def]),
     prove (``!n. n = 0 \/ zz_or n = 7``,
            rpt strip_tac >> Cases_on `n = 0` >> rw [zz_or_def] >>
            metis_tac [DECIDE ``1 < 2n``]),
     prove (``zz_drop 0 = 5 /\ !x : num. x = x``, simp [zz_drop_def]),
     prove (``zz_lit 0 = 5 /\ zz_lit 1 = 7 /\
              !n. zz_lit (SUC (SUC n)) = 7``,
            rw [zz_lit_def] >> metis_tac [DECIDE ``1 < 2n``]),
     prove (``zz_wlit (1w : 'a word) = 5``, simp [zz_wlit_def]),
     prove (``zz_across 0 = 5``, simp [zz_across_def])]
  val psimps =
    [prove (``!n. n = 0 ==> zz_raw_psimp_side n = 5``,
            simp [zz_raw_psimp_side_def]),
     prove (``(!x : num. (@y. y = x) = x) /\
              !n. n = 0 ==> zz_eps_bad n = 5``,
            simp [zz_eps_bad_def]),
     prove (``!n. ~(n = 0) ==>
                  zz_across n = if ?z : num. 1 < z then 7 else 8``,
            simp [zz_across_def])]
  fun with_clauses run =
    let
      val saved_simps = #getDB Refute_Core.refute_simp ()
      val saved_psimps = #getDB Refute_Core.refute_psimp ()
    in
      Portable.finally
        (fn () => (#temp_setDB Refute_Core.refute_simp saved_simps;
                   #temp_setDB Refute_Core.refute_psimp saved_psimps))
        (fn () =>
           (#temp_setDB Refute_Core.refute_simp (simps @ saved_simps);
            #temp_setDB Refute_Core.refute_psimp (psimps @ saved_psimps);
            run ()))
        ()
    end
  val true_goals =
    [``zz_side 1 = 7``,
     ``zz_raw_psimp_side 1 = 7``,
     ``zz_mixed 1 = 7``,
     ``zz_shifted 0 = 5``,
     ``zz_split 1 = 2``,
     ``zz_cnd 1 = 7``,
     ``zz_or 1 = 7``,
     ``zz_drop 1 = 7``,
     ``(@b : bool. b) = T``,
     ``zz_across 1 = 7``]
in
  val _ = mf_test "true goals under user clause sets are never Genuine" (fn () =>
    with_clauses (fn () =>
      List.all (fn config =>
        List.all (sound_and_solved o refute config) true_goals)
        ((mf |> upd_certify false |> upd_timeout 20.0) ::
         (if selftest_level >= 2 then
            [mf |> upd_timeout 20.0, mf_num2 |> upd_timeout 20.0,
             mf_num2 |> upd_certify false |> upd_timeout 20.0]
          else []))))
  (* [zz_split]'s clauses are split and used; literals are patterns, so
     [zz_lit] and [zz_wlit] are not reported either. *)
  val _ = mf_test
    "each clause a rejected set leaves out is reported once, and no other"
    (fn () => with_clauses (fn () =>
      let
        val goal = ``zz_cnd 1 = 7``
        val loud = mf |> upd_quiet false |> upd_timeout 5.0
        val _ = refute (mf |> upd_timeout 5.0) goal
        val (_, first) = capture 1 (fn () => refute loud goal)
        val (_, second) = capture 1 (fn () => refute loud goal)
        fun says text reason = String.isSubstring
          ("refute_simp clause of zz_cnd is not used: " ^ reason) text
      in
        says first "another clause of its theorem" andalso
        String.isSubstring ("refute_simp clause of COND is not used: not an " ^
          "equation for a definable constant") first andalso
        not (String.isSubstring "zz_cnd is not used" second) andalso
        not (String.isSubstring "zz_mixed is not used" first)
        andalso not (String.isSubstring "zz_split is not used" first)
        andalso not (String.isSubstring "zz_lit is not used" first)
        andalso length (List.filter (String.isSubstring
                  "refute_simp clause is not used: no constant to key it on")
                  (String.tokens (fn c => c = #"\n") first)) = 1
        andalso not (String.isSubstring "zz_wlit is not used" first)
      end))
  (* A premise over a variable the left side does not bind keeps the clause
     out of the assignment, under the specialization of [zz_neg_premise] at
     [\n. n] too. *)
  val _ = mf_test "preprocessing keeps a premised clause as a premised axiom"
    (fn () =>
      let
        val premised = ``!g x. ~(x = 0n) ==> zz_neg_premise g = g 1``
        val result = ref (NONE : (term list * term list) option)
        val saved = !Refute_ModelFinder_Preproc.preprocess_check
        fun hook fresh _ negated _ =
          if isSome (!result) then ()
          else
            let
              val context = fresh ()
              val table = #simp_table context
              val _ = table := KNametab.update
                (Refute_ModelFinder_HOL.const_key ``zz_neg_premise``,
                 [premised]) (!table)
              val (nondefs, defs, _, _, _, _) =
                Refute_ModelFinder_Preproc.preprocess_formulas context
                  negated
            in
              result := SOME (nondefs, defs)
            end
        val _ = Refute_ModelFinder_Preproc.preprocess_check := hook
        val _ = Portable.finally
          (fn () => Refute_ModelFinder_Preproc.preprocess_check := saved)
          (fn () => refute (mf_num2 |> upd_timeout 10.0)
                      ``zz_neg_premise (\n. n) = 1``) ()
        fun body term = #2 (boolSyntax.strip_forall term)
        fun negated_premise term =
          boolSyntax.is_imp_only (body term) andalso
          boolSyntax.is_neg (#1 (boolSyntax.dest_imp_only (body term))) andalso
          boolSyntax.is_eq
            (boolSyntax.dest_neg (#1 (boolSyntax.dest_imp_only (body term))))
      in
        case !result of
            SOME (nondefs, defs) =>
              not (List.exists (boolSyntax.is_imp_only o body) defs) andalso
              List.exists negated_premise nondefs
          | NONE => false
      end)
  val _ = mf_test "false goals about conditional clauses are refuted"
    (fn () => with_clauses (fn () =>
      genuine (refute mf_num3 ``zz_side 0 = 6``)))
end

(* Taking [$@ P = SOME n] apart left the constructor test with an unguarded
   [$@ P], free at a scope with no atom for [SOME n]. *)
val _ = mf_test "a choice of a constructed value keeps its guard" (fn () =>
  List.all (fn cfg => List.all (never_genuine o refute cfg)
    [``!n. ($@ (\x. x = SOME (n:num))) = SOME n``,
     ``!n:num. ($@ (\l. l = [n; n])) = [n; n]``,
     ``!n t. ($@ (\l. l = (n:num) :: t)) = n :: t``,
     ``($@ (\l. l = [1n; 2])) = [1; 2]``])
    [mf_wide |> upd_timeout 10.0, mf_short |> upd_card [(NONE, [1, 2, 3, 4])],
     mf_num2 |> upd_timeout 10.0, mf_num3 |> upd_timeout 10.0] andalso
  genuine_certified (refute mf ``!n. ($@ (\x. x = SOME (n:num))) = SOME 0``))

(* A typedef's membership axiom [!a. P (rep a)] omits the guard of [a]
   alone: as a definition it omitted those of [P]'s quantifiers too, and
   read an equality of [P] as a definitional one, and true goals came back
   Genuine, or a false one only Potential.  Per type: its predicate, true
   goals and false goals.  The spurious models needed two nums, and two
   elements for [!a b. a = b]: [card2] searches that scope to the end. *)
local
  val membership
        : (string * term * term quotation list * term quotation list) list =
    [("zz_td_or", ``\x:num. x = 0 \/ !n:num. n < 2``,
      [`!a. zz_td_or_rep a = 0`, `!a b : zz_td_or. a = b`],
      [`!a. zz_td_or_rep a = 1`]),
     ("zz_td_imp", ``\x:num. x = 0 ==> !n:num. n < 2``,
      [`!a. ~(zz_td_imp_rep a = 0)`], [`!a. zz_td_imp_rep a = 1`]),
     ("zz_td_opt", ``\x:num. (x + 1) + 0 = 1``,
      [`!a. zz_td_opt_rep a = 0`], [`!a. zz_td_opt_rep a = 1`])]
  val _ = List.app (fn (name, predicate, _, _) =>
    ignore (define_new_type_bijections
      {name = name ^ "_bij", ABS = name ^ "_abs", REP = name ^ "_rep",
       tyax = new_type_definition (name,
         prove (mk_exists (``x : num``, mk_comb (predicate, ``x : num``)),
                BETA_TAC >>
                FIRST (map (fn w => EXISTS_TAC w >> DECIDE_TAC)
                                    [``0n``, ``1n``])))})) membership
in
  val _ = mf_test "a typedef's predicate keeps its quantifiers' guards"
    (fn () =>
      let
        val config = mf_short
        val card2 = mf |> upd_card [(SOME ``:num``, [2]), (NONE, [2])]
                       |> upd_timeout 20.0
        fun sound goal =
          never_genuine (refute config (Term goal)) andalso
          no_sound_model card2 (Term goal)
      in
        List.all (fn (_, _, true_goals, false_goals) =>
          List.all sound true_goals andalso
          List.all (not o never_genuine o refute config o Term)
            false_goals) membership
      end)
end

(* Every occurrence of [$@ P], bare ones eta-expanded, is guarded by
   [definite (P c) \/ sound_definite (~?x.  P x)], whose emptiness half is
   read soundly in both problems; the guard reads its argument as an
   ordinary formula, also where a definition reads [$@]. *)
local
  val _ = new_definition ("zz_eps_c_def", ``zz_eps_c = @n:num. 5 < n``)
  val _ = new_definition ("zz_eps_h_def",
    ``zz_eps_h (n : num) <=> n < @m. n < m``)
  val _ = TotalDefn.Define
    `(zz_eps_g [] = T) /\
     (zz_eps_g ((n : num) :: ns) = (n < (@m. n < m) /\ zz_eps_g ns))`
in
  val _ = mf_test "a choice is guarded wherever it occurs" (fn () =>
    List.all (never_genuine o refute mf_short)
      [``(@n. n < 2) = (@n : num. n <= 1)``,
       ``!P : num -> bool. P 0 ==> P ($@ P)``, ``5 < zz_eps_c``,
       ``@b : bool. b /\ ?n : num. 0 < n``,
       ``EVERY (\n : num. 5 < n)
           (MAP ($@ : (num -> bool) -> num) [\n. 5 < n])``,
       ``!n : num. n < @m. n < m``, ``!n. zz_eps_h n``, ``!l. zz_eps_g l``]
      andalso
    List.all (genuine o refute mf)
      [``zz_eps_c < 5``, ``~(@b : bool. b /\ ?n : num. 0 < n)``,
       ``!n : num. n < @m. m < 2``])

  (* No witness among the atoms is no empty predicate, in either problem:
     no model below the card that holds the witness. *)
  val _ = mf_test "a choice without a witness atom is unknown" (fn () =>
    let val unary = mf |> upd_binary_ints (SOME false)
                       |> upd_max_potential 1
    in
      bounds_clean (refute (unary |> upd_card [(NONE, [1, 2, 3, 4, 5])])
                      ``(@j : num. j = 5) <> 5``) andalso
      genuine (refute unary ``(@j : num. j = 5) <> 5``) andalso
      bounds_clean (refute mf_short
        ``(@n : num. n < 0) = x /\ (@n : num. n < 0) = y ==> x = y``)
    end)
end

(* A predicate boxed as a function atom, here a list element, is a table
   over its domain's atoms only: applied to a value with no atom it is
   unknown, not false.  Read as false, the guard of [?x.  P x] made [\n. 5 <
   n] empty at two nums. *)
val _ = mf_test "a function box is unknown off its atoms" (fn () =>
  List.all (never_genuine o refute mf_short)
    [``EVERY (\P : num -> bool. ?x. P x) [\n. 5 < n]``,
     ``EVERY I (MAP (\P : num -> bool. ?x. P x) [\n. 5 < n])``,
     ``EVERY (\P : num -> bool. ~!x. ~P x) [\n. 5 < n]``] andalso
  genuine
    (refute mf ``~EVERY I (MAP (\P : num -> bool. ?x. P x) [\n. 5 < n])``))

(* A user goal cannot mark a quantifier as one over atoms: a binder with
   an atom variable's name is refused. *)
val _ = mf_test "a goal binding an atom variable is refused" (fn () =>
  let val n = mk_var ("refute$atom0$", ``:num``)
  in
    List.all (fn goal =>
      unknown_with "reserved name in user goal" (refute mf_short goal))
      [mk_exists (n, ``5 < ^n``), mk_forall (n, ``^n < 5``)]
  end)

(* [f] with [clause] among the user's clauses *)
fun with_clause clause f =
  let val saved = #getDB Refute_Core.refute_simp ()
  in
    Portable.finally (fn () => #temp_setDB Refute_Core.refute_simp saved)
      (fn () => (#temp_setDB Refute_Core.refute_simp (clause :: saved);
                 f ())) ()
  end

(* The constants and types of the finder's own theories are read by what
   the finder does with them, not by their HOL meaning: a goal naming one,
   at any depth or in a type, is refused, as are a needed value or an
   evaluated term naming one, and a fact naming one is a refused fact
   unless it is one of the finder's own statements.  The finder reads
   [unsigned_bit bitword] as num, so the true bitword goals had Genuine
   models; so did the true [abs_fmap'] goal, the finite-map abstraction
   being real only at a function of finite support. *)
local
  val _ = new_definition ("zz_mk_u_def",
    ``zz_mk_u (x : num) = refute$is_unknown (x + 1 - 1)``)
  val _ = new_definition ("zz_mk_u2_def",
    ``zz_mk_u2 (x : num) = refute$is_unknown x``)
  val _ = new_definition ("zz_mk_d_def",
    ``zz_mk_d (x : num) = refute$definite (x < x + 1)``)
  val _ = new_definition ("zz_mk_d2_def",
    ``zz_mk_d2 (x : num) = refute$definite T``)
  val _ = new_definition ("zz_allT_def",
    ``zz_allT = refute$abs_fmap' (\n : num. SOME T)``)
  val _ = new_definition ("zz_allF_def",
    ``zz_allF = refute$abs_fmap' (\n : num. SOME F)``)
  (* tied to the finder's theory by a type only *)
  val _ = new_definition ("zz_ty_def",
    ``zz_ty (x : num) <=> !i : refute$bisim_iterator. i = i``)
  val fupdate_clause = prove
    (``!(fm : num |-> bool) kv. refute$fupdate' fm kv =
         refute$abs_fmap'
           (\k. if FST kv = k then SOME (SND kv) else FLOOKUP fm k)``,
     rw [DB.fetch "refute" "fupdate'_def", FUN_EQ_THM,
         combinTheory.UPDATE_def])
  (* an instance of the shipped equation at a map built by [abs_fmap'] *)
  val fupdate_instance =
    GEN_ALL (ISPEC ``refute$abs_fmap' (g : num -> bool option)``
      (DB.fetch "refute" "fupdate'_def"))
  val replays = [mf_short, mf_short |> upd_certify false]
  fun refused_in_goal goal =
    List.all (fn config =>
      unknown_with "refute name in user goal" (refute config goal)) replays
  fun refused_fact goal =
    List.all (fn config =>
      unknown_with "refused fact (refute name" (refute config goal)) replays
in
  val _ = mf_test "a goal naming the finder's own constant or type is refused"
    (fn () =>
      List.all refused_in_goal
        [``FINITE (UNIV : refute$unsigned_bit set) ==>
           FINITE (UNIV : refute$unsigned_bit refute$bitword set)``,
         ``FINITE (UNIV : refute$signed_bit set) ==>
           FINITE (UNIV : refute$signed_bit refute$bitword set)``,
         ``!f : (num, bool) refute$funbox. f = f``,
         ``!p : (num, bool) refute$pairbox. p = p``,
         ``!i : refute$bisim_iterator. i = i``,
         ``?x y : bool. x <> y /\ (refute$Quot x : one) = refute$Quot y``,
         ``refute$is_unknown (0 : num) = refute$is_unknown (SUC 0 - 1)``,
         ``refute$definite T = refute$definite (!n : num. n < n + 1)``,
         ``refute$safe_The (\b : bool. b) = refute$safe_The (\b. b /\ T)``,
         ``refute$abs_fmap' (\n : num. SOME T) =
           refute$abs_fmap' (\n. SOME F)``,
         ``!q. refuteRat$of_frac q = refuteRat$of_frac q``]
      andalso
      List.all (fn config =>
          unknown_with "refute name in user goal"
            (refute config ``FEMPTY |+ (0n, T) = FEMPTY``))
        [mf_short |> upd_need
           (SOME [``refute$abs_fmap' (\n : num. SOME T)``]),
         mf_short |> upd_evals [``refute$abs_fmap' (\n : num. SOME T)``]])
  val _ = mf_test "a user fact naming the finder's own name is refused"
    (fn () =>
      List.all refused_fact
        [``!x. zz_mk_u x = zz_mk_u2 x``, ``!x. zz_mk_d x = zz_mk_d2 x``,
         ``zz_allT = zz_allF``, ``!x. zz_ty x``]
      andalso
      List.all (fn clause => with_clause clause (fn () =>
          unknown_with "refused fact (refute name"
            (refute mf_short ``FEMPTY |+ (0n, T) = FEMPTY``)))
        [fupdate_clause, fupdate_instance])
end

(* The finder's own statement binding a reserved name is user input: an
   atom variable's quantifier ranges over the atoms only.  The tables
   built for the renamed statement are not those of the statement, in
   either order. *)
local
  val fupdate_def = DB.fetch "refute" "fupdate'_def"
  val atom = mk_var ("refute$atom0$", ``:'a |-> 'b``)
  val renamed = GEN atom (SPEC atom fupdate_def)
  fun outcome config clause =
    with_clause clause (fn () =>
      refute config ``FEMPTY |+ (0n, T) = FEMPTY``)
  val refused = unknown_with "refused fact (reserved name refute$atom0$"
in
  val _ = mf_test "an own statement binding a reserved name is refused"
    (fn () =>
      List.all (fn config =>
          genuine (outcome config fupdate_def) andalso
          refused (outcome config renamed) andalso
          genuine (outcome config fupdate_def))
        [mf_short, mf_short |> upd_certify false])
end

(* A clause split from a user theorem keeps a binder it drops that names
   the finder's own type: one at the top, one under an inner quantifier,
   one under a hypothesis and one free.  Each such binder is the
   theorem's only tie to that type. *)
local
  fun mod_def name =
    new_definition (name ^ "_def",
      mk_eq (mk_comb (mk_var (name, ``:num -> num``), ``n : num``),
             ``n MOD 1``))
  val zz_vb_def = mod_def "zz_vb"
  val zz_vc_def = mod_def "zz_vc"
  val zz_vd_def = mod_def "zz_vd"
  val zz_ve_def = mod_def "zz_ve"
  val zz_vf_def = mod_def "zz_vf"
  val zz_vg_def = mod_def "zz_vg"
  val zz_vh_def = mod_def "zz_vh"
  val zz_vl_def = mod_def "zz_vl"
  val zz_vk_def = new_definition ("zz_vk_def",
    ``zz_vk (i : refute$bisim_iterator) = 0n``)
  val top = prove
    (``!(i : refute$bisim_iterator) (n : num). zz_vd n = 0 /\ zz_vb n = 0``,
     simp [zz_vb_def, zz_vd_def])
  val nested = prove
    (``!n : num. zz_ve 0 = 0 /\
         !(i : refute$bisim_iterator) (m : num).
           zz_ve (SUC m) = 0 /\ zz_vc n = 0``,
     simp [zz_vc_def, zz_ve_def])
  val hypothesis = ADD_ASSUM ``0n = 0``
    (prove (``!(i : refute$bisim_iterator) (n : num).
                zz_vf n = 0 /\ zz_vg n = 0``,
            simp [zz_vf_def, zz_vg_def]))
  val free = prove
    (``zz_vk (i : refute$bisim_iterator) = 0 /\ zz_vh (n : num) = 0``,
     simp [zz_vk_def, zz_vh_def])
  val zz_vm_def = new_definition ("zz_vm_def",
    ``zz_vm (i : refute$bisim_iterator) = 0n``)
  val local_free = prove
    (``zz_vm (i : refute$bisim_iterator) = 0 /\ zz_vl (n : num) = 0``,
     simp [zz_vm_def, zz_vl_def])
  val _ = new_specification ("zz_vs_def[notuserdef]", ["zz_vs1", "zz_vs2"],
    prove (``?f g. (!i : refute$bisim_iterator. f i = 0n) /\
                   !n : num. g n = 0n``,
           qexists_tac `\i. 0` >> qexists_tac `\n. 0` >> simp []))
  fun refused_goal goal =
    List.all (fn config =>
        unknown_with "refused fact (refute name bisim_iterator"
          (refute config goal))
      [mf_short, mf_short |> upd_certify false]
  fun refused clause goal = with_clause clause (fn () => refused_goal goal)
in
  val _ = mf_test "a split clause keeps a binder it drops" (fn () =>
    refused top ``zz_vb 3 = 1`` andalso
    refused nested ``zz_vc 3 = 1`` andalso
    refused hypothesis ``zz_vg 3 = 1`` andalso
    refused free ``zz_vh 3 = 1``)
  (* DefnBase keeps only zz_vh's clause of [free], without [i], stored or
     not, also once zz_vk is registered again; zz_vs2 is defined by the
     second clause of a definition DefnBase does not hold *)
  val _ = mf_test "a registered definition keeps a binder it drops" (fn () =>
    (save_thm ("zz_vh_free", free);
     DefnBase.register_defn {tag = "user", thmname = "zz_vh_free"};
     DefnBase.register_defn {tag = "user", thmname = "zz_vk_def"};
     ThmAttribute.local_attribute
       {name = "zz_vl_free", attrname = "userdef", args = [],
        thm = local_free};
     refused_goal ``zz_vh 3 = 1`` andalso refused_goal ``zz_vl 3 = 1`` andalso
     refused_goal ``zz_vs2 3 = 1``))
end

(* A user datatype wrapping the finder's own type, even under another, is
   a refused fact: the finder reads [unsigned_bit bitword] as num, so the
   true goals had Genuine models. *)
local
  val _ = Datatype.Datatype `zz_wu = ZzWu refute$unsigned_bit`
  val _ = Datatype.Datatype `zz_wuw = ZzWuw zz_wu`
  val _ = Datatype.Datatype `zz_wb = ZzWb (refute$unsigned_bit refute$bitword)`
  val _ = Datatype.Datatype `zz_wbw = ZzWbw zz_wb`
  (* a codatatype whose constructors have no definitions to refuse *)
  val _ = new_type ("zz_wc", 0)
  val _ = new_constant ("ZzWc",
    ``:refute$unsigned_bit refute$bitword -> zz_wc``)
  val _ = new_constant ("zz_wc_case",
    ``:zz_wc -> (refute$unsigned_bit refute$bitword -> 'a) -> 'a``)
  val zz_wc_codata =
    {tyop = {Thy = current_theory (), Tyop = "zz_wc"},
     case_const = ``zz_wc_case``, constructors = [``ZzWc``],
     witness = (NONE : thm option)}
in
  val _ = mf_test "a user datatype wrapping the finder's own type is refused"
    (fn () =>
      List.all (fn goal =>
          List.all (fn config =>
              unknown_with "refused fact (refute name" (refute config goal))
            [mf_short, mf_short |> upd_certify false])
        [``(?u : zz_wu. !v. v = u) ==>
           !a b c : zz_wb. a = b \/ a = c \/ b = c``,
         ``(?u : zz_wuw. !v. v = u) ==>
           !a b c : zz_wbw. a = b \/ a = c \/ b = c``])
  val _ = mf_test "a codata registration naming the finder's type is refused"
    (fn () => registration_context (fn () =>
      (register_codatatype zz_wc_codata;
       List.all (fn config =>
           unknown_with "refused fact (refute name"
             (refute config ``!a b c : zz_wc. a = b \/ a = c \/ b = c``))
         [mf_short, mf_short |> upd_certify false])))
end

(* A type reached only through a constructor field passes the checks a
   type of the goal passes: an unregistered typedef there is harvested or
   refused, never sized freely.  Each [zz_tf*] type has three elements. *)
local
  fun three name =
    new_type_definition (name,
      prove (``?n : num. (\n. n < 3) n``, qexists_tac `0` >> simp []))
  fun bijections name =
    define_new_type_bijections
      {name = name ^ "_absrep", ABS = name ^ "_abs", REP = name ^ "_rep",
       tyax = three name}
  val _ = three "zz_tf"
  val _ = Datatype.Datatype `zz_tfw = ZzTfw zz_tf`
  val _ = Datatype.Datatype `zz_tfww = ZzTfww zz_tfw`
  val _ = bijections "zz_tfh"
  val _ = Datatype.Datatype `zz_tfhw = ZzTfhw zz_tfh`
  val registered = bijections "zz_tfr"
  val _ = register_typedef
    {ty = ``:zz_tfr``, abs = ``zz_tfr_abs``, rep = ``zz_tfr_rep``,
     absrep_thms = [registered]}
  val _ = Datatype.Datatype `zz_tfrw = ZzTfrw zz_tfr`
  val replays = [mf_short, mf_short |> upd_certify false]
  fun outcomes goal = map (fn config => refute config goal) replays
in
  val _ = mf_test "an unregistered typedef in a constructor field is refused"
    (fn () =>
      List.all (unknown_with "unregistered typedef zz_tf")
        (outcomes ``?a b c : zz_tfw. a <> b /\ a <> c /\ b <> c`` @
         outcomes ``?a b c : zz_tfww. a <> b /\ a <> c /\ b <> c``) andalso
      List.all (fn outcome =>
          never_genuine outcome andalso cex_where (K true) outcome)
        (outcomes ``?a b c : zz_tfhw. a <> b /\ a <> c /\ b <> c``))
  val _ = mf_test "a registered typedef in a constructor field keeps its model"
    (fn () =>
      List.all (cex_where (K true))
        (outcomes ``?a b c d : zz_tfrw. ALL_DISTINCT [a; b; c; d]``))
end

(* The monotonicity check follows constructor fields: a type over
   [bool list] with no type arguments escaped it, so [bool list] was
   finitized, true goals over its wrappers came back Genuine and the false
   [zz_flx] goal NoCounterexample.  The pair, function field and binarized
   constructor goals guard the check's other paths. *)
local
  val _ = Datatype.Datatype `zz_flw = ZzFlw (bool list)`
  val _ = Datatype.Datatype `zz_flo = ZzFlo (bool list option)`
  val _ = Datatype.Datatype `zz_flr = <| zz_flr_f : bool list |>`
  val _ = Datatype.Datatype `zz_fln = ZzFln zz_flw`
  val _ = Datatype.Datatype `zz_flf = ZzFlf (bool list -> bool)`
  val _ = Datatype.Datatype `zz_flb = ZzFlb num (bool list)`
  val _ = Datatype.Datatype `zz_flp = ZzFlp (bool list # num)`
  val flt_bij = define_new_type_bijections
    {name = "zz_flt_bij", ABS = "zz_flt_abs", REP = "zz_flt_rep",
     tyax = new_type_definition ("zz_flt",
       prove (``?x : bool list. (\y. T) x``, simp []))}
  val _ = register_typedef
    {ty = ``:zz_flt``, abs = ``zz_flt_abs``, rep = ``zz_flt_rep``,
     absrep_thms = [flt_bij]}
  val _ = new_type ("zz_flu", 0)
  val _ = new_type ("zz_flv", 0)
  val _ = Datatype.Datatype `zz_flx = ZzFlx zz_flu`
  val replay_configs = [mf_short, mf_unreplayed]
  val encoding_configs =
    [mf_unreplayed, mf_unreplayed |> upd_binary_ints (SOME true)]
  fun check_goals expected configs goals =
    List.all (fn goal =>
      List.all (fn config => expected (refute config goal)) configs) goals
in
  val _ = mf_test "a type over a field type keeps the field from finitizing"
    (fn () =>
      List.all (sound_and_solved_both mf_short)
        [``?a b c : zz_flw. a <> b /\ a <> c /\ b <> c``,
         ``?a b c : zz_flo. a <> b /\ a <> c /\ b <> c``,
         ``?a b c : zz_flr. a <> b /\ a <> c /\ b <> c``,
         ``?a b c : zz_fln. a <> b /\ a <> c /\ b <> c``,
         ``?a b c : zz_flt. a <> b /\ a <> c /\ b <> c``,
         ``?a b c : zz_flp. a <> b /\ a <> c /\ b <> c``,
         ``!a : bool list. !p : zz_flf -> bool.
             p (ZzFlf (\x. x = a)) ==>
             ?b. p b /\ ?x. ~(case b of ZzFlf g => g x)``] andalso
      check_goals genuine replay_configs
        [``!a b c : zz_flw. a = b \/ a = c \/ b = c``,
         ``!a b c : zz_flo. a = b \/ a = c \/ b = c``] andalso
      check_goals genuine encoding_configs
        [``!P : zz_flf -> bool. !f. P (ZzFlf f) ==> ?x. f x``,
         ``!P : zz_flb -> bool. !n y (Q : bool list -> bool).
             P (ZzFlb n y) ==> ?x. Q x``])
  val _ = mf_test "a type over a field type keeps its scopes apart"
    (fn () =>
      genuine (refute (mf_short |> upd_card [(NONE, [1, 2])])
        ``(!x y : zz_flx. x = y) ==> !p q : zz_flv. p = q``))
end

(* A theorem the finder did not build is user input, as a goal is: one
   that binds a variable with the finder's reserved prefix (an atom
   variable's quantifier ranges over the atoms only), or names one of
   the finder's own constants, is a refused fact.  One per way a user
   statement enters: a typedef predicate, a definition, an inductive rule,
   a quotient relation, a user clause replacing a definition and a
   definition reached through a frac carrier (a definition alone: "a user
   fact naming the finder's own name is refused"). *)
local
  val atom = mk_var ("refute$atom0$", ``:num``)
  val forged = mk_forall (atom, ``^atom < 2``)
  val no_forged =
    prove (mk_eq (forged, F), simp [] >> qexists_tac `2` >> simp [])
  val marked = ``refute$is_unknown (x + 1 - 1 : num) <> refute$is_unknown x``
  fun typedef name body =
    define_new_type_bijections
      {name = name ^ "_bij", ABS = name ^ "_abs", REP = name ^ "_rep",
       tyax = new_type_definition (name,
         prove (mk_exists (``x : num``, mk_comb (mk_abs (``x : num``,
                  mk_disj (``x = 0n``, body)), ``x : num``)),
                qexists_tac `0` >> simp []))}
  val _ = typedef "zz_fa" forged
  val _ = typedef "zz_fu" marked
  val _ = new_definition ("zz_fd_def",
    mk_eq (``zz_fd (x : num) : bool``, mk_disj (``x = 0n``, forged)))
  val _ = IndDefLib.Hol_reln `!x : num. (x = 0 \/ ^forged) ==> zz_ir x`
  val _ = IndDefLib.Hol_reln `!x : num. (x = 0 \/ ^marked) ==> zz_im x`
  (* the relation inline, so the registration's own theorem carries it *)
  fun quotient name body extra =
    let
      val relation = list_mk_abs ([``x : num``, ``y : num``],
        mk_disj (``x = y : num``, mk_conj (``x <= 1 /\ y <= 1``, body)))
      fun constant suffix =
        prim_mk_const {Thy = current_theory (), Name = name ^ suffix}
      val equivalence = prove
        (``!x y. ^relation x y = (^relation x = ^relation y)``,
         simp (FUN_EQ_THM :: extra) >> rpt gen_tac >> eq_tac >> simp [] >>
         disch_then (qspec_then `x` mp_tac) >> simp [])
    in
      quotient.define_quotient_type name (name ^ "_abs") (name ^ "_rep")
        equivalence;
      register_quotient
        {qty = mk_type (name, []), rty = ``:num``, abs = constant "_abs",
         rep = constant "_rep", equiv_thm = equivalence}
    end
  val _ = quotient "zz_qf" forged [no_forged]
  val _ = quotient "zz_qm" marked []
  (* reached only retyped to a caller's frac carrier *)
  val _ = new_type ("zz_fq", 0)
  val _ = new_constant ("zz_fq_add", ``:zz_fq -> zz_fq -> zz_fq``)
  val _ = new_definition ("zz_fg_def",
    mk_eq (``zz_fg (x : frac) : bool``, forged))
  val _ = new_definition ("zz_fplus_def",
    ``zz_fplus (x : frac) (y : frac) = if zz_fg x then x else y``)
  fun with_frac_carrier f =
    registration_context (fn () =>
      (register_frac_type
         {tyop = {Thy = current_theory (), Tyop = "zz_fq"},
          ersatz =
            [{original = {Thy = current_theory (), Name = "zz_fq_add"},
              replacement = {Thy = current_theory (), Name = "zz_fplus"}}]};
       f ()))
  val zz_us_def = new_definition ("zz_us_def", ``zz_us (x : num) <=> x = 0``)
  fun clause body =
    prove (``!x. zz_us x <=> x = 0 \/ ^body``, rw [zz_us_def, no_forged])
  fun with_clause body f =
    let val saved = #getDB Refute_Core.refute_simp ()
    in
      Portable.finally (fn () => #temp_setDB Refute_Core.refute_simp saved)
        (fn () => (#temp_setDB Refute_Core.refute_simp
                     (clause body :: saved); f ())) ()
    end
in
  val _ = mf_test "a forged reserved name or marker in user input is refused"
    (fn () =>
      let
        val card2 = mf |> upd_card [(SOME ``:num``, [2]), (NONE, [2])]
                       |> upd_timeout 20.0
        fun refusal reason =
          String.isSubstring "refused fact (" reason
        fun marker_refused (Unknown reasons) = List.exists refusal reasons
          | marker_refused _ = false
        fun mentions_refusal (Counterexample cs) =
              List.exists (fn (c : counterexample) =>
                case #certainty c of
                    Potential reasons => List.exists refusal reasons
                  | _ => false) cs
          | mentions_refusal outcome = marker_refused outcome
        fun refused config goal = marker_refused (refute config goal)
        fun sound goal = refused mf_short goal andalso refused card2 goal
        val specialized =
          refute mf_short ``?l. EVERY (\x. x < (n : num)) l /\ LENGTH l > 1``
      in
        List.all sound
          [``!a. zz_fa_rep a = 0``, ``!a. zz_fu_rep a = 0``,
           ``!x. zz_fd x ==> x = 0``, ``!x. zz_ir x ==> x = 0``,
           ``!x. zz_im x ==> x = 0``, ``zz_qf_abs 0 <> zz_qf_abs 1``,
           ``zz_qm_abs 0 <> zz_qm_abs 1``] andalso
        List.all (fn body =>
          with_clause body (fn () => sound ``!x. zz_us x ==> x = 0``))
          [forged, marked] andalso
        with_frac_carrier (fn () => sound ``!a b. zz_fq_add a b = b``) andalso
        genuine (refute mf_short ``!a. zz_td_or_rep a = 1``) andalso
        (* the finder's own names in an equation it specialized; only the
           liberal problem has a model of this goal *)
        cex_where (K true) specialized andalso
        not (mentions_refusal specialized)
      end)
end

(* The typedef membership, quotient and bisimulation axioms quantify over
   atoms only (README, "Encodings"); a quantifier or an equality of the
   predicate or relation they mention keeps its ordinary reading.  Per kind, a true goal
   and a false one, whose genuine model may follow a liberal one. *)
local
  val _ = define_new_type_bijections
    {name = "zz_ti_bij", ABS = "zz_ti_abs", REP = "zz_ti_rep",
     tyax = new_type_definition ("zz_ti",
       prove (``?x : num. (\x. x = 0 \/ !n : num. n < 2) x``,
              qexists_tac `0` >> simp []))}
  val zz_q_rel_def = new_definition ("zz_q_rel_def",
    ``zz_q_rel (x : num) y <=>
        x = y \/ (?k : num. 5 < k) /\ x <= 1 /\ y <= 1``)
  val zz_q_equiv = prove
    (``!x y. zz_q_rel x y = (zz_q_rel x = zz_q_rel y)``,
     rw [zz_q_rel_def, FUN_EQ_THM] >>
     `?k : num. 5 < k` by (qexists_tac `6` >> simp []) >>
     simp [] >> eq_tac >> rw [] >> fs [] >>
     metis_tac [DECIDE ``x : num <= x``])
  val _ = quotient.define_quotient_type "zz_q" "zz_q_abs" "zz_q_rep"
    zz_q_equiv
  val _ = register_quotient
    {qty = ``:zz_q``, rty = ``:num``, abs = ``zz_q_abs``,
     rep = ``zz_q_rep``, equiv_thm = zz_q_equiv}
  (* a representation type that is not concrete, and a relation the
     scope can't settle *)
  val zz_qn_rel_def = new_definition ("zz_qn_rel_def",
    ``zz_qn_rel (f : num -> bool) (g : num -> bool) <=> !n. f n <=> g n``)
  val zz_qn_eq = prove
    (``zz_qn_rel = $=``, simp [FUN_EQ_THM, zz_qn_rel_def])
  val zz_qn_equiv = prove
    (``!x y : num -> bool. zz_qn_rel x y = (zz_qn_rel x = zz_qn_rel y)``,
     simp [zz_qn_eq] >> rpt gen_tac >> eq_tac >> rw [] >>
     pop_assum (mp_tac o C AP_THM ``x : num -> bool``) >> simp [])
  val _ = quotient.define_quotient_type "zz_qn" "zz_qn_abs" "zz_qn_rep"
    zz_qn_equiv
  val _ = register_quotient
    {qty = ``:zz_qn``, rty = ``:num -> bool``, abs = ``zz_qn_abs``,
     rep = ``zz_qn_rep``, equiv_thm = zz_qn_equiv}
  val kinds =
    [(``zz_ti_rep (zz_ti_abs 0) = 0``, ``zz_ti_rep (zz_ti_abs 0) = 1``),
     (``zz_q_abs 0 = zz_q_abs 1``, ``zz_q_abs 2 = zz_q_abs 3``),
     (``zz_qn_abs (\n. n = 0 \/ n <> 0) = zz_qn_abs (\n. T)``,
      ``zz_qn_abs (\n. T) = zz_qn_abs (\n. F)``),
     (``(xs = llist$LCONS (a : num) xs /\ ys = llist$LCONS a ys) ==>
        xs = ys``,
      ``(xs = llist$LCONS (0 : num) xs /\ ys = llist$LCONS 1 ys) ==>
        xs = ys``)]
in
  val _ = mf_test "encoding axioms quantify over atoms only" (fn () =>
    List.all (fn (true_goal, false_goal) =>
      never_genuine (refute mf_short true_goal) andalso
      not (never_genuine (refute mf false_goal))) kinds)
end

(* A value built from an atom's own selectors is that atom, and a
   quotient's classes stay apart, over representation types that are
   functions.  Each true goal reaches the solver, is never Genuine, and
   leaves no finished model unused at the deadline. *)
local
  fun quotient name rty relation =
    let
      val definition = new_definition (name ^ "_rel_def", relation)
      val rel = #1 (strip_comb (lhs (#2 (strip_forall (concl definition)))))
      val equiv = prove (``!x y. ^rel x y = (^rel x = ^rel y)``,
        simp [FUN_EQ_THM, definition] >> rpt gen_tac >> eq_tac >> rw [] >>
        TRY (first_x_assum (qspec_then `y` mp_tac) >> simp [] >> NO_TAC) >>
        metis_tac [])
      val _ = quotient.define_quotient_type name (name ^ "_abs")
        (name ^ "_rep") equiv
    in
      register_quotient
        {qty = mk_type (name, []), rty = rty,
         abs = prim_mk_const {Thy = current_theory (), Name = name ^ "_abs"},
         rep = prim_mk_const {Thy = current_theory (), Name = name ^ "_rep"},
         equiv_thm = equiv}
    end
  val _ = quotient "zz_qf0" ``:num -> bool``
    ``zz_qf0_rel (f : num -> bool) (g : num -> bool) <=> (f 0 <=> g 0)``
  val _ = quotient "zz_qev" ``:num``
    ``zz_qev_rel (m : num) (n : num) <=> (EVEN m <=> EVEN n)``
  val _ = Datatype.Datatype `zz_rtn = ZzRtN (num -> bool)`
  val _ = Define `zz_rtn_sel (ZzRtN f) = f`
  val _ = Datatype.Datatype `zz_rp = ZzRp ((num -> bool) # num)`
  val _ = Define `zz_rp_sel (ZzRp p) = p`
  val _ = Datatype.Datatype
    `zz_rrn = <| zz_rrn_f : num -> bool; zz_rrn_b : bool |>`
  val _ = define_new_type_bijections
    {name = "zz_rtdn_bij", ABS = "zz_rtdn_abs", REP = "zz_rtdn_rep",
     tyax = new_type_definition ("zz_rtdn",
       prove (``?x : num -> bool. (\x. T) x``, simp []))}
  fun never_wrong goal =
    let val outcome = refute mf_short goal
    in
      never_genuine outcome andalso solver_ran outcome andalso
      (not (is_unknown outcome) orelse
       unknown_with "finished but unused 0;" outcome)
    end
  fun at_level2 goals = if selftest_level >= 2 then goals else []
in
  val _ = mf_test "a quotient over functions keeps its classes apart" (fn () =>
    List.all (genuine o refute mf)
      (``!a b : zz_qf0. a = b`` ::
       at_level2
         [``zz_qf0_rep (zz_qf0_abs (\n. T)) 0 <=> F``,
          ``!a b : zz_qn. a = b``]) andalso
    List.all never_wrong
      (``!a b c : zz_qf0. a = b \/ b = c \/ a = c`` ::
       at_level2
         [``!f g. (f 0 <=> g 0) ==> zz_qf0_abs f = zz_qf0_abs g``,
          ``!f g. zz_qf0_abs f = zz_qf0_abs g ==> (f 0 <=> g 0)``,
          ``!a b : zz_qn. (!n. zz_qn_rep a n <=> zz_qn_rep b n) ==> a = b``]))
  val _ = mf_test "a constructor of an atom's selectors is that atom" (fn () =>
    List.all (fn (true_goal, false_goal) =>
      never_wrong true_goal andalso genuine (refute mf false_goal))
      ((``!t. ZzRtN (zz_rtn_sel t) = t``,
        ``!t. ZzRtN (zz_rtn_sel t) = ZzRtN (\n. T)``) ::
       at_level2
         [(``!t. ZzRp (zz_rp_sel t) = t``,
           ``!t. ZzRp (zz_rp_sel t) = ZzRp ((\n. T), 0)``),
          (``!r. <| zz_rrn_f := r.zz_rrn_f; zz_rrn_b := r.zz_rrn_b |> = r``,
           ``!r. <| zz_rrn_f := r.zz_rrn_f; zz_rrn_b := T |> = r``),
          (``!a. zz_rtdn_abs (zz_rtdn_rep a) = a``,
           ``!a. zz_rtdn_abs (zz_rtdn_rep a) = zz_rtdn_abs (\n. T)``),
          (``!a. zz_qf0_abs (zz_qf0_rep a) = a``,
           ``!a. zz_qf0_abs (zz_qf0_rep a) = zz_qf0_abs (\n. T)``),
          (``!a. zz_qn_abs (zz_qn_rep a) = a``,
           ``!a. zz_qn_abs (zz_qn_rep a) = zz_qn_abs (\n. T)``),
          (``!a. zz_qev_abs (zz_qev_rep a) = a``,
           ``!a. zz_qev_abs (zz_qev_rep a) = zz_qev_abs 0``)]))
  val _ = mf_test "a function field the goal doesn't read is no model hole"
    (fn () => genuine_certified (refute mf ``!r. r.zz_rrn_b``))
  val _ = mf_test "with boxing off, constructor fields are not boxed" (fn () =>
    let val unboxed = mf |> upd_box [(SOME ``:bool -> bool``, SOME false)]
    in
      genuine (refute unboxed ``!t. ZzRtN (zz_rtn_sel t) = ZzRtN (\n. T)``)
      andalso genuine_certified (refute unboxed ``!r. r.zz_rrn_f 0``)
    end)
end

(* Two values whose functions over [num] agree on the scope's numbers but
   not beyond are different, however deeply the function sits in the
   value: their disequality is never Genuine, at the default scopes and at
   card 2, with [num] unary or binary.  So are two functions over a pair
   holding [num], boxed or not: a box of [num # bool] at its exact card is
   not complete.  A [num -> bool] box with one atom per function on the
   scope's numbers is, and the equation over it has a Genuine model.  Over
   [bool -> bool] the same shape is concrete, and its equation has a
   Genuine model. *)
local
  val _ = Datatype.Datatype `zz_ncd = ZzNcD (('a -> bool) option) | ZzNcE`
  val _ = Datatype.Datatype `zz_ncp = ZzNcP ((('a -> bool) # num) option)`
  val _ = Datatype.Datatype `zz_ncr = ZzNcR (bool -> ('a -> bool) option)`
  val _ = define_new_type_bijections
    {name = "zz_nct_bij", ABS = "zz_nct_abs", REP = "zz_nct_rep",
     tyax = new_type_definition ("zz_nct",
       prove (``?x : ('a -> bool) option. (\x. T) x``, simp []))}
  val zz_ncq_rel = new_definition ("zz_ncq_rel_def",
    ``zz_ncq_rel (x : ('a -> bool) option) y <=> (x = y)``)
  val zz_ncq_equiv =
    prove (``!x y. zz_ncq_rel x y = (zz_ncq_rel x = zz_ncq_rel y)``,
           rw [FUN_EQ_THM, zz_ncq_rel] >> eq_tac >> rw [])
  val _ = quotient.define_quotient_type "zz_ncq" "zz_ncq_abs" "zz_ncq_rep"
    zz_ncq_equiv
  val _ = register_quotient
    {qty = ``:'a zz_ncq``, rty = ``:('a -> bool) option``,
     abs = ``zz_ncq_abs``, rep = ``zz_ncq_rep``, equiv_thm = zz_ncq_equiv}
  (* [name 0 <> name 1], with [name 0 = mk lo] and [name 1 = mk hi]. *)
  fun differ name mk (lo, hi) =
    let
      val c = mk_var (name, numSyntax.num --> type_of (mk lo))
      val th = Define `^c n = if n = 0 then ^(mk lo) else ^(mk hi)`
      val k = rator (lhs (concl (SPEC_ALL th)))
    in
      mk_neg (mk_eq (mk_comb (k, numSyntax.zero_tm),
                     mk_comb (k, numSyntax.term_of_int 1)))
    end
  fun bool_ret t =
    Term.inst (map (fn v => v |-> bool) (type_vars_in_term t)) t
  val binaries = [upd_binary_ints (SOME true), upd_binary_ints (SOME false)]
  val box_card_4 = upd_card [(SOME ``:num``, [2]), (NONE, [4])]
  fun llist_of f = ``LCONS (SOME (SOME ^f)) LNIL``
  fun one_value_with name mk extra inexact exact =
    let
      val true_goal = differ ("zz_ncn_" ^ name) mk inexact
      val same = dest_neg (differ ("zz_ncb_" ^ name) mk exact)
    in
      List.all (fn binary =>
        List.all (fn update =>
          let val outcome = refute (binary (update mf_short)) true_goal
          in
            never_genuine outcome andalso
            (potential outcome orelse solver_ran outcome)
          end)
          (I :: upd_card [(NONE, [2])] :: extra) andalso
        (case refute (binary mf |> upd_falsify false) same of
             Model models => List.exists is_genuine models
           | _ => false)) binaries
    end
  fun one_value (name, mk) =
    one_value_with name mk []
      (``\a:num. a < 9``, ``\a:num. T``)
      (``\a:bool. a \/ ~a``, ``\a:bool. T``)
  val shapes =
    [("datatype", fn f => ``ZzNcD (SOME ^f)``),
     ("llist", llist_of)] @
    (if selftest_level >= 2 then
       [("pair", fn f => ``ZzNcP (SOME (^f, 0))``),
        ("field_range", fn f => ``ZzNcR (\b. SOME ^f)``),
        ("list", fn f => ``[SOME (SOME ^f)]``),
        ("itree", fn f => bool_ret ``itreeTau$Ret (SOME (SOME ^f))``),
        ("typedef", fn f => ``zz_nct_abs (SOME ^f)``),
        ("quotient", fn f => ``zz_ncq_abs (SOME ^f)``)]
     else [])
in
  val _ = mf_test "one atom never stands for two nested functions" (fn () =>
    List.all one_value shapes)
  val _ = mf_test "one atom never stands for two functions over a box"
    (fn () =>
      one_value_with "pair_domain" llist_of
        [box_card_4 o upd_box [(SOME ``:num # bool``, SOME true)]]
        (``\(a:num, b:bool). a < 9``, ``\(a:num, b:bool). T``)
        (``\(a:bool, b:bool). a \/ ~a``, ``\(a:bool, b:bool). T``) andalso
      (case refute (mf |> upd_binary_ints (SOME true) |> box_card_4
                       |> upd_falsify false)
              (dest_neg (differ "zz_ncc_function_domain" llist_of
                 (``\g:num -> bool. g 0 \/ ~g 0``, ``\g:num -> bool. T``))) of
           Model models => List.exists is_genuine models
         | _ => false))
end

(* A [Vis] continuation over [num] makes [itreeTau] inconcrete: a [Vis]
   atom stands for every continuation agreeing on the scope's numbers.
   Positive [=] on it reads as one atom whose unfolding meets no such
   constructor, so a [Tau] loop has a Genuine model and a [Vis] loop over
   [num] answers does not.  Each true goal puts two values that differ only
   past the scope's numbers (9) on one atom, at a [Ret] payload or behind
   two [Tau]s. *)
local
  val _ = Define `
    (zz_exact_closure 0 = itreeTau$Tau (itreeTau$Tau (itreeTau$Vis F
       (\a:num. if a < 9 then itreeTau$Ret 0 else itreeTau$Ret 1)))
       : (num, bool, num) itreeTau$itree) /\
    (zz_exact_closure (SUC n) =
       itreeTau$Tau (itreeTau$Tau (itreeTau$Vis F (\a. itreeTau$Ret 0))))`
  val _ = Define `
    (zz_exact_box 0 = itreeTau$Ret (\a:num. a < 9)
       : (num, bool, num -> bool) itreeTau$itree) /\
    (zz_exact_box (SUC n) = itreeTau$Ret (\a. T))`
  val at_card_2 = upd_card [(NONE, [2])] mf
  val wide = mf_wide |> upd_timeout 20.0
  fun sound outcome =
    never_genuine outcome andalso (potential outcome orelse solver_ran outcome)
  val some_genuine = not o never_genuine
in
  val _ = mf_test "an exact atom of an inconcrete codatatype is one value"
    (fn () =>
      some_genuine (refute wide
        ``!t : (num, bool, num) itreeTau$itree. t <> itreeTau$Tau t``) andalso
      List.all (sound o refute wide)
        [``zz_exact_closure 0 <> zz_exact_closure 1``,
         ``zz_exact_box 0 <> zz_exact_box 1``] andalso
      (selftest_level < 2 orelse
       List.all (fn config => some_genuine (refute config
           ``!t : (num, bool, num) itreeTau$itree. t <> itreeTau$Tau t``))
         [upd_card [(NONE, [1])] mf, at_card_2] andalso
       List.all (some_genuine o refute wide)
         [``!t : (num, bool, num) itreeTau$itree.
              t <> itreeTau$Tau (itreeTau$Tau t)``,
          ``!r (t : (num, bool, num) itreeTau$itree) u.
              t = itreeTau$Tau t /\ u = itreeTau$Ret r ==> t = u``,
          ``!e (t : (bool, bool, num) itreeTau$itree).
              t <> itreeTau$Vis e (\a. t)``] andalso
       List.all (sound o refute at_card_2)
         [``zz_exact_closure 0 <> zz_exact_closure 1``,
          ``zz_exact_box 0 <> zz_exact_box 1``] andalso
       sound (refute (wide |> upd_box [(NONE, SOME false)])
         ``zz_exact_box 0 <> zz_exact_box 1``)))
end

(* [abs] is a typedef's constructor and [rep] its selector, so the
   membership axiom alone makes each atom a value of the type; the inverse
   axioms are not sent (README, "Encodings").  Over an exact and an inexact
   representation type. *)
local
  val _ = define_new_type_bijections
    {name = "zz_t3_bij", ABS = "zz_t3_abs", REP = "zz_t3_rep",
     tyax = new_type_definition ("zz_t3",
       prove (``?x : bool # bool. (\p. p <> (T, T)) x``,
              qexists_tac `(F, F)` >> simp []))}
  val _ = define_new_type_bijections
    {name = "zz_te_bij", ABS = "zz_te_abs", REP = "zz_te_rep",
     tyax = new_type_definition ("zz_te",
       prove (``?x : num. EVEN x``, qexists_tac `0` >> simp []))}
in
  val _ = mf_test "a typedef needs no inverse axioms" (fn () =>
    List.all (never_genuine o refute mf_short)
      [``!a. zz_t3_abs (zz_t3_rep a) = a``,
       ``!r. r <> (T, T) ==> zz_t3_rep (zz_t3_abs r) = r``,
       ``?a b c : zz_t3. a <> b /\ b <> c /\ a <> c``,
       ``!a. zz_te_abs (zz_te_rep a) = a``,
       ``!r. EVEN r ==> zz_te_rep (zz_te_abs r) = r``] andalso
    List.all (genuine o refute mf)
      [``!f : num |-> num. FLOOKUP f 1 = NONE``,
       ``!f : num |-> num. FLOOKUP (f |+ (1, 2)) 1 = SOME 3``])
end

(* Two atoms bisimilar to the iterator's depth are one atom.  With a finite
   answer type the itree is concrete, so [t = u] reads as identity of
   atoms; a continuation is compared pointwise, which forces two loops
   through distinct atoms together. *)
val _ = mf_test "bisimilar atoms are one value" (fn () =>
  let
    fun loops ty = ``!e (t : (^(ty_antiq ty), num, num) itree$itree) u.
      t = itree$Vis e (\b. t) /\ u = itree$Vis e (\b. u) ==> t = u``
  in
    List.all (never_genuine o refute mf_short)
      [loops ``:bool``, loops ``:unit``,
       ``!e (t : (bool, num, num) itree$itree) u.
           t = itree$Vis e (\b. u) /\ u = itree$Vis e (\b. t) ==> t = u``,
       ``!e (t : (bool, num, num) itree$itree) u.
           t = itree$Vis e (\b. if b then t else itree$Ret 0) /\
           u = itree$Vis e (\b. if b then u else itree$Ret 0) ==> t = u``,
       ``!e (k1 : num -> (num, num, num) itree$itree) k2.
           (!n. k1 n = k2 n) ==> itree$Vis e k1 = itree$Vis e k2``,
       ``!a (t : bool ltree$ltree) u.
           t = ltree$Branch a [|t|] /\ u = ltree$Branch a [|u|] ==>
           t = u``] andalso
    List.all (genuine o refute mf)
      [``!e (t : (bool, num, num) itree$itree) u.
           t = itree$Vis e (\b. if b then t else itree$Ret 0) /\
           u = itree$Vis e (\b. if b then u else itree$Ret 1) ==> t = u``,
       ``!t : (num, num, num) itree$itree. ?r. t = itree$Ret r``,
       ``!l : num llist. LFINITE l``,
       ``!l : (bool, num, num) itree$itree option llist. LFINITE l``,
       ``!t : bool ltree$ltree. ?a. t = ltree$Branch a LNIL``]
  end)

(* The bisimulation compares a field by [=] unless its type is a
   codatatype or a function into one.  [=] is exact unless the type being
   axiomatized is reachable from the field's type (through type arguments,
   constructor fields and typedef representations): then two atoms with
   the same unfolding stay apart.  No built-in codatatype has such a field
   (README, "Encodings"). *)
val _ = test "no field a bisimulation compares by = reaches its own type"
  (fn () =>
    let
      val context = Refute_ModelFinder_HOL.make_context (#mf mf) []
      fun accepted ty =
        (Refute_ModelFinder_HOL.codatatype_bisim_axioms context ty; true)
        handle Refute_ModelFinder_Util.NOT_SUPPORTED _ => false
    in
      List.all accepted
        [``:bool ltree$ltree``, ``:bool ltree$ltree llist``,
         ``:(bool, num, num) itree$itree option llist``,
         ``:(bool, num, num) itree$itree``,
         ``:(bool, num, num) itreeTau$itree``, ``:num lbtree$lbtree``,
         ``:(num, bool) path``, ``:num llist llist``]
    end)

val _ = Datatype.Datatype `zz_cyc = zz_cyc_c (zz_cyc option) | zz_cyc_n`
val _ = mf_test "a field compared by = that reaches its own type declines"
  (fn () => registration_context (fn () =>
    (register_codatatype
       {tyop = {Thy = current_theory (), Tyop = "zz_cyc"},
        case_const = ``zz_cyc_CASE``,
        constructors = [``zz_cyc_c``, ``zz_cyc_n``], witness = NONE};
     case refute mf_short ``!x : zz_cyc. x = zz_cyc_n`` of
         Unknown reasons => List.exists (String.isSubstring
           "reaches it other than as a codatatype") reasons
       | _ => false)))

(* A specialization congruence put the other specialization's fixed
   [zz_cong_partial NONE] on a definition's left side, where an argument
   with no value makes it hold vacuously. *)
local
  val _ = TotalDefn.Define `zz_cong_partial (SOME (n : num)) = T`
  val _ = TotalDefn.Define
    `zz_cong (x : bool) (y : bool) (SOME (k : num)) = 0n`
  val _ = TotalDefn.Define
    `zz_cong_w (x : word8 list) (y : bool) (SOME (k : num)) = 0n`
in
  val _ = mf_test "a congruence relates a fixed term that has no value"
    (fn () =>
      List.all (never_genuine o refute mf_short)
        [``?u : num. ?v : num. (v = 0) /\
             zz_cong (zz_cong_partial NONE) (v = 0) NONE =
             zz_cong (u = 0) T NONE``,
         ``?u : num. ?v : num. (v = 0) /\
             zz_cong (v = 0) (zz_cong_partial NONE) NONE =
             zz_cong T (u = 0) NONE``])
  (* Both sides read unknown, as [zz_cong_w] has no clause for [NONE]. *)
  val _ = mf_test
    "a congruence over an argument with no clause is never Genuine"
    (fn () =>
      List.all (fn config =>
        List.all (sound_and_solved o refute config)
          [``zz_cong_w (REPLICATE 32 0w) T NONE =
             zz_cong_w (REPLICATE 16 0w ++ REPLICATE 16 0w) T NONE``,
           ``zz_cong_w (REPLICATE 32 0w) T NONE =
             zz_cong_w (REPLICATE 32 0w ++ []) T NONE``])
        [mf_short, mf_short |> upd_certify false])
end

(* [FST] of a pair whose Boolean part may be unknown, under a disjunction
   read at neutral polarity: the disjunction's sides are translated at each
   polarity, where the projection must be a formula.  It used to stop the
   translation with an internal error.  The projection is true at positive
   polarity only where it is the true atom, and false at negative polarity
   only where it is the false atom: at [5], which has no atom, it is
   neither. *)
val _ = mf_test "a projected optional Boolean is a formula at a polarity"
  (fn () =>
    let val config = mf |> upd_card [(NONE, [3])]
    in
      genuine (refute config
        ``(f : bool -> num) (FST (if c then ((b : bool), 1) else (d, 5)) \/
          z) = 0``) andalso
      List.all (sound_and_solved_both (config |> upd_timeout 20.0))
        [``b /\ d ==> FST (if c then ((b : bool), 1n) else (d, 5n))``,
         ``~b /\ ~d ==> ~FST (if c then ((b : bool), 1n) else (d, 5n))``]
    end)

(* A Boolean read as a value is the true atom where it is definitely true,
   the false atom where it is definitely false, and unknown otherwise:
   with [4] and [5] outside [num]'s carrier, neither quantifier below is
   definite. *)
val _ = mf_test "a Boolean read as a value is unknown where it is unknown"
  (fn () =>
    let val config = mf_num3 |> upd_timeout 20.0
    in
      List.all (sound_and_solved_both config)
        [``(f : bool -> num) (?n : num. 4 < n) = f T``,
         ``(f : bool -> num) (!n : num. n < 5) = f F``] andalso
      List.all (genuine o refute config)
        [``(f : bool -> num) (?n : num. n < 1) = f F``,
         ``(f : bool -> num) (!n : num. 4 < n) = f T``]
    end)

(* The signed word order at an exact carrier ([word4] at its 16 values)
   and at one below its size ([word8]), across the sign boundary. *)
val _ = mf_test "the signed word order is signed at every carrier"
  (fn () =>
    sound_and_solved_both
      (mf |> upd_card [(SOME ``:word4``, [16]), (NONE, [1])]
          |> upd_timeout 20.0)
      ``word_lt (15w : word4) 0w /\ word_le (8w : word4) 7w /\
        ~word_lt (7w : word4) 8w`` andalso
    sound_and_solved_both (mf |> upd_timeout 20.0)
      ``word_lt (255w : word8) 0w /\ ~word_lt (127w : word8) 128w`` andalso
    List.all (genuine o refute mf)
      [``word_lt (x : word4) 7w ==> ~word_msb x``,
       ``~word_lt (255w : word8) 0w``])

(* [gcd] and [lcm] read HOL's values, [0] at the zero arguments; [lcm 2 3]
   has no atom at [num] size 4, so it is unknown there: any atom there
   would make [3 < lcm 2 3] false. *)
val _ = mf_test "gcd and lcm read their HOL values"
  (fn () =>
    sound_and_solved_both (mf_num3 |> upd_timeout 20.0)
      ``gcd 0 0 = 0 /\ lcm 0 0 = 0 /\ lcm 0 2 = 0 /\ gcd 0 2 = 2 /\
        gcd 2 0 = 2 /\ gcd 2 2 = 2`` andalso
    sound_and_solved_both
      (mf |> upd_card [(SOME ``:num``, [4]), (NONE, [1])] |> upd_timeout 20.0)
      ``3 < lcm 2 3 /\ 3 < lcm 3 2 /\ lcm 3 3 = 3`` andalso
    List.all (genuine o refute mf_num3) [``gcd 2 2 = 1``, ``lcm 1 2 = 1``])

(* [norm_frac] and [Frac], which [rat] is read through, are HOL's values
   on the integer atoms, at a carrier that holds the numbers named.  The
   goals reach them through [rat_cons] and the order.  A [norm_frac]
   that skips the division makes the scaled goals Genuine, one that skips
   the sign move the negated ones, and either takes the model of its
   false goal; a [Frac] of every pair breaks the trichotomy, and one of
   none leaves [rat] no value. *)
val _ = mf_test "the fraction tables read HOL's normal forms"
  (fn () =>
    let
      val config =
        mf |> upd_card [(SOME ``:int``, [9]), (NONE, [3])]
           |> upd_timeout 20.0
    in
      List.all (sound_and_solved_both config)
        [``rat$rat_cons 1 2 = rat$rat_cons 2 4``,
         ``!a b : int. b <> 0 ==>
             rat$rat_cons (2 * a) (2 * b) = rat$rat_cons a b``,
         ``rat$rat_cons 1 (-2) = rat$rat_cons (-1) 2``,
         ``!a b : int. b <> 0 ==>
             rat$rat_cons a (-b) = rat$rat_cons (-a) b``,
         ``!x y : rat. rat$rat_les x y \/ x = y \/ rat$rat_les y x``]
      andalso
      List.all (genuine o refute config)
        [``!a b : int. 0 < b /\ a <> 1 ==>
             rat$rat_cons a b <> rat$rat_cons 1 2``,
         ``!a b : int. b < 0 ==> rat$rat_cons a b <> rat$rat_cons 1 2``,
         ``!x : rat. x = rat$rat_0``]
    end)

(* Each replacement row at its edge.  [sum'] is ARB past FINITE, as
   SUM_IMAGE is.  The rat rows reaching [abs_frac (0, 0)], outside
   [frac]'s carrier, hold where it is [abs_frac (0, 1)]; the finder reads
   it as neither that nor anything else, so the first goal, that
   hypothesis, is no more refuted than the three that hold whatever it
   is.  [inv] and [/] are total on [real]. *)
val _ = mf_test "the replacement rows hold at their edges"
  (fn () =>
    let val config = mf |> upd_timeout 20.0
    in
      List.all (sound_and_solved_both config)
        [``!f. SUM_IMAGE f univ(:num) = ARB``,
         ``!z : frac. frac$rep_frac z = (0, 1) ==>
              frac$abs_frac (0, 0) = z``,
         ``rat$rat_minv 0 <> 0 \/ frac$frac_nmr (frac$abs_frac (0, 0)) = 0``,
         ``!x. rat$rat_cons x 0 <> 0 \/
              frac$frac_nmr (frac$abs_frac (0, 0)) = 0``,
         ``rat$rat_div 1 0 <> 0 \/ frac$frac_nmr (frac$abs_frac (0, 0)) = 0``,
         ``inv (0 : real) = 0``,
         ``!x : real. x / 0 = 0``]
      andalso
      List.all (genuine o refute config)
        [``SUM_IMAGE I {1; 2} = 4``, ``rat$rat_minv 0 = 1``,
         ``!x : real. x / 1 = 0``]
    end)

(* A value with no atom, an unknown or one outside the carrier, is never
   read as a definite one: not through a set applied to it, at either
   polarity, nor through an equality with a represented value. *)
val _ = mf_test "a value with no atom is never a definite one"
  (fn () =>
    let val num3 = mf_num3 |> upd_binary_ints (SOME false) |> upd_timeout 20.0
    in
      sound_and_solved_both
        (mf |> upd_card [(SOME ``:num``, [4]), (NONE, [1])]
            |> upd_timeout 20.0)
        ``(!n. ~(P : num -> bool) n) ==> ~P (lcm 2 3)`` andalso
      List.all (sound_and_solved_both num3)
        [``(P : bool -> bool) T /\ P F ==> P (?n : num. 4 < n)``,
         ``(x : num) = 5 ==> x <> 2``,
         ``(x : num option) = SOME 5 ==> x <> SOME 2``] andalso
      genuine (refute num3 ``(x : num) = 2 ==> x <> 2``)
    end)

(* A Boolean [if] on an unknown condition is definite only where its
   branches agree, at either polarity. *)
val _ = mf_test "an if on an unknown condition commits to no branch"
  (fn () =>
    let val num3 = mf_num3 |> upd_binary_ints (SOME false) |> upd_timeout 20.0
    in
      List.all (sound_and_solved_both num3)
        [``b ==> (if (?n : num. 4 < n) then b else F)``,
         ``(if (?n : num. 4 < n) then b else T) ==> b``] andalso
      genuine (refute num3 ``(if (?n : num. n < 2) then T else b) ==> b``)
    end)

(* A case reads a constructor's selectors only under its test. *)
val _ = mf_test "a case reads its selectors under their constructor"
  (fn () =>
    let val config = mf |> upd_card [(NONE, [3])] |> upd_timeout 20.0
    in
      sound_and_solved_both config
        ``!x : num + num.
            ISR x ==> (case x of INL a => 0 | INR b => b + 1) <> 0`` andalso
      genuine (refute config
        ``!x : num + num.
            ISL x ==> (case x of INL a => a | INR b => b + 1) <> 0``)
    end)

(* A specialization congruence held two copies strictly equal, so a copy
   with no assignment ([$@], or a constant whose clauses all drop) was
   pinned to the other copy's value and the false goals below lost their
   models.  Every two copies are now related, the original among them, and
   only by values they both have.  The true goals then stay short of
   Genuine: the first one came back Genuine when the seen original was
   related to the copies only through a third one. *)
local
  val _ = TotalDefn.Define `zz_cw_part (SOME (n : num)) = ([] : word8 list)`
  val _ = TotalDefn.Define `zz_cw_triv (x : word8 list) (y : word8 list) = y`
  val _ = TotalDefn.Define
    `zz_cw_tk b x = if b then zz_cw_triv x (REPLICATE (6 * 6) 0w) else []`
  val triv = prove (``!x y. zz_cw_triv x y = zz_cw_triv x y``, simp [])
  val unreplayed = mf_short |> upd_certify false
  val genuine = cex_where is_genuine
  (* Each copy has a value at one argument only and is related to both
     copies of the other pair, which differ there: no copy can be contained
     in the other on every edge, so only a comparison argument by argument
     keeps the model. *)
  fun choice at value other =
    ``@f : bool -> word8 list.
        f ^at = ^value \/
        (f ^at = REPLICATE 100 0w /\ (f ^other = [] \/ f ^other = [0w]))``
  val four_copies =
    ``^(choice ``T`` ``[] : word8 list`` ``F``) T =
      ^(choice ``T`` ``[0w] : word8 list`` ``F``) T \/
      ^(choice ``F`` ``[] : word8 list`` ``T``) F =
      ^(choice ``F`` ``[0w] : word8 list`` ``T``) F``
in
  val _ = mf_test "a congruence from a copy with no assignment keeps the model"
    (fn () =>
      List.all (genuine o refute mf)
        [``(@x : word8 list. x = [0w]) = (@x. x = []) \/
           (if b then (@x : word8 list. x = REPLICATE 100 0w) else []) =
           [0w]``,
         ``(@x : word8 list. x = [0w]) = (@x. x = []) \/
           (if b then (@x : word8 list. x = zz_cw_part NONE) else []) =
           [0w]``,
         ``(!x : bool. x = T ==>
              $@ (\p : bool # bool. FST p = x) = (T, T)) ==>
           $@ (\p : bool # bool. FST p = T) = (T, F)``,
         four_copies] andalso
      (* Under the universal over [word8 list] only the liberal problem
         has a model, which the congruence must leave satisfiable. *)
      let val saved = #getDB Refute_Core.refute_simp ()
      in
        Portable.finally
          (fn () => #temp_setDB Refute_Core.refute_simp saved)
          (fn () =>
             (#temp_setDB Refute_Core.refute_simp (triv :: saved);
              cex_where (K true) (refute mf
                ``(!x y. zz_cw_triv x y = y) ==>
                  zz_cw_triv a [] = zz_cw_triv a [0w] \/
                  zz_cw_tk b (l : word8 list) = [0w]``))) ()
      end)
  val taut =
    ``(if b then (!p : word8 list -> bool. $@ p = []) else T) ==>
      $@ (\x : word8 list. x = [0w] \/ x = []) =
      $@ (\x : word8 list. x = [] \/ x = [0w])``
  fun with_and_without_replay goals =
    List.concat (map (fn goal => [(mf_short, goal), (unreplayed, goal)]) goals)
  (* The scopes where the tautology came back Genuine. *)
  val taut_scopes = upd_card [(NONE, [3, 4])]
  (* A liberal model could end a search before the sound problems ran. *)
  val _ = mf_test
    "a congruence between copies with no assignment is never Genuine"
    (fn () =>
      List.all (fn (config, goal) =>
          sound_and_solved (refute (upd_genuine_only true config) goal))
        ((taut_scopes mf_short, taut) :: (taut_scopes unreplayed, taut) ::
         with_and_without_replay
           [``(HD (MAP ($@) [\f : bool -> bool -> bool. f T T \/ f T F]) =
               (\x y. T)) ==>
              $@ (\f : bool -> bool -> bool. f T T \/ f T F) T T = T``,
            ``(@x : word8 list. x = REPLICATE 32 0w) =
              (@x : word8 list. x = REPLICATE 16 0w ++ REPLICATE 16 0w)``,
            ``(@x : word8 list. x = [0w]) =
              (@x : word8 list. x = [0w] ++ [])``,
            ``(@b : bool. b \/ ~b) = (@b : bool. ~b \/ b)``,
            ``(!x : bool. x = T ==>
                 $@ (\p : bool # bool. FST p = x) = (T, T)) ==>
              $@ (\p : bool # bool. FST p = T) = (T, T)``,
            ``HD (MAP ($@) [\f : bool -> bool. T]) T =
              $@ (\f : bool -> bool. T) T``,
            ``(@f : (bool -> bool) -> bool. f I) =
              (@f : (bool -> bool) -> bool. f (\x. x))``,
            ``(@p : (bool -> bool -> bool) # bool. SND p) =
              (@p : (bool -> bool -> bool) # bool. SND p /\ T)``]))
end

(* A copy is related to itself at two values of each of its parameters,
   and to another copy at values of its own: the rows at [y = 0] and
   [y = 2] have equal predicates, and true goals comparing them came out
   Genuine when copies were related only at one shared value.  The
   parameter is a binder under [MAP] (a bound stand-in), a parameter of a
   specialized clause that a nested [@] copy captures (a value variable),
   and a binder of a set comprehension or of a universal premise, which
   no skolem replaces.  Each row fails without the copy's congruence with
   itself: the first two kinds as Genuine, the binders as a liberal
   model. *)
local
  val _ = TotalDefn.Define
    `zz_ap (f : num -> num) (y : num) = @x : num. f x = f y`
  val configs = [mf |> upd_timeout 20.0, mf |> upd_timeout 20.0
                                           |> upd_certify false]
  fun row y = ``HD (MAP (\y. @x : num. x MOD 2 = y MOD 2) [^y])``
  fun nested y = ``HD (MAP (\y. zz_ap (\n. n MOD 2) y) [^y])``
in
  val _ = mf_test "a copy at two parameter values is related to itself"
    (fn () =>
      List.all (fn goal =>
          List.all (fn config =>
              sound_and_solved (refute (upd_genuine_only true config) goal))
            configs)
        [``^(row ``0n``) = ^(row ``2n``)``,
         ``EL 0 (MAP (\y. @x : num. x MOD 2 = y MOD 2) [0; 2]) =
           EL 1 (MAP (\y. @x : num. x MOD 2 = y MOD 2) [0; 2])``,
         ``^(nested ``0n``) = ^(nested ``2n``)``] andalso
      List.all (fn goal =>
          List.all (fn config =>
              let val outcome = refute config goal
              in not (is_cex outcome) andalso solver_ran outcome end)
            configs)
        [``{@x : num. x MOD 2 = y MOD 2 | y < 4} =
           {@x : num. x MOD 2 = y MOD 2 | y < 2}``,
         ``(!y : num. y < 4 ==> h y = (@x : num. x MOD 2 = y MOD 2)) ==>
           h 0 = h 2``] andalso
      List.all (fn goal =>
          List.all (fn config => genuine (refute config goal)) configs)
        [``^(row ``0n``) = ^(row ``1n``)``,
         ``^(nested ``0n``) = ^(nested ``1n``)``])
end

(* A specialized copy took every call of its constant in its clause for
   its own, also one that came in through the fixed argument with another
   argument there, and a bare one short of the fixed position stopped
   preprocessing. *)
local
  val _ = TotalDefn.Define
    `zz_cap_it2 f (n : num) =
       if n = 0 then 0n else f n (zz_cap_it2 f (n - 1))`
  val unreplayed = mf |> upd_certify false |> upd_binary_ints (SOME false)
    |> upd_card [(NONE, [1, 2, 3, 4])] |> upd_timeout 30.0
  fun capture value =
    ``WFREC (\a b : bool. F)
        (\k x. if (!r h. WFREC r h x = 0n) then 0n else 1) T <> ^value``
in
  val _ = mf_test "a specialized copy keeps calls with other fixed arguments"
    (fn () =>
      sound_and_solved (refute unreplayed (capture ``0n``)) andalso
      cex_where (circular_reason "wf_wfrec'")
        (refute unreplayed (capture ``1n``)) andalso
      let
        val outcome = refute unreplayed
          ``zz_cap_it2 (\n m. if EVERY (\h. h (\a b. 0) (n - 1) = 0)
              [zz_cap_it2] then 0 else 1) 2 = 0``
      in
        if is_unknown outcome then
          unknown_with "phase reached: " outcome andalso
          not (unknown_with "phase reached: preprocessing" outcome)
        else never_genuine outcome
      end)
end

(* [set] is read like any other constant, unknown where its clause can't
   decide it.  Forced total, its clause for [h :: t] through the
   specialized [INSERT] was false wherever the box of [(h, x)] had no atom,
   so a list of two elements had no model in any scope. *)
local
  val unreplayed = mf |> upd_certify false
in
  val _ = mf_test "set of a list is not forced total" (fn () =>
    List.all (genuine o refute mf)
      [``set [1n; 2] = {2n}``, ``1n IN set [1n; 2] ==> F``] andalso
    List.all (sound_and_solved o refute unreplayed)
      [``set [1n; 2] = {1; 2}``, ``1n IN set [1n; 2]``,
       ``~(3n IN set [1n; 2])``, ``!x : num l. MEM x l ==> x IN set l``])
end

(* A definition's own pattern variable over a pair type stays unboxed: boxed,
   it ranged over the box atoms only, and with none in scope [MAP f (h::t)]
   or [EVERY P (h::t)] matched no list of flat tuples. *)
val _ = mf_test "pair patterns in definitions cover unboxed tuples" (fn () =>
  List.all (never_genuine o refute mf_short)
    [``MAP (\p : 'a # num # num. SND (SND p)) [(x, 0, 0)] = [0]``,
     ``!l : ('a # 'b # num) list.
          LENGTH l = 1 ==> MAP (\(a, b, n). n) l = [SND (SND (HD l))]``,
     ``SUM (MAP (\(a : 'a, b : num, n : num, c : bool). n)
               (TAKE k (REPLICATE m (x, 0n, 0n, F)))) = 0``,
     ``EVERY (\kv : 'a # num # num.
               1 <= FST (SND kv) /\ 1 <= SND (SND kv)) l /\
       MEM x l ==> 1 <= FST (SND x)``,
     ``EVERY (\kv : 'a # num # num.
               1 <= FST (SND kv) /\ 1 <= SND (SND kv)) l ==>
       1 <= FST (case ALOOKUP l k of NONE => (1, 1) | SOME p => p)``] andalso
  List.all (genuine_certified o refute mf)
    [``MAP (\p : 'a # num # num. SND (SND p)) (REPLICATE m (x, 0, 1)) =
       REPLICATE m 0``,
     ``SUM (MAP (\(a : 'a, b : num, n : num, c : bool). n)
               (TAKE k (REPLICATE m (x, 0n, 1n, F)))) = 0``,
     ``!l : ('a # 'b # num) list.
          LENGTH l = 1 ==> MAP (\(a, b, n). n) l = [0]``,
     ``EVERY (\kv : 'a # num # num. 1 <= SND (SND kv)) l ==>
       1 <= FST (case ALOOKUP l k of NONE => (1, 1) | SOME p => p)``])

(* MAP's clause reads a list element of function type, which the scope may
   represent by no box atom, through the coercion to the box: unknown there,
   never a clause that constrains nothing. *)
val _ = mf_test "MAP over functions no box atom represents" (fn () =>
  let
    val small = mf |> upd_certify false
      |> upd_card [(SOME ``:num``, [2]), (NONE, [2])]
  in
    List.all (sound_and_solved o refute small)
      [``!(f : (num -> bool) -> num) g. MAP f [g] <> []``,
       ``!(f : (num -> bool) -> num) g. MAP f [g] = [f g]``] andalso
    List.all (genuine o refute small)
      [``!(f : (num -> bool) -> num) g. MAP f [g] <> [f g]``,
       ``!(f : (num -> bool) -> num) g. MAP f [g] = []``]
  end)

val _ = mf_test "unregistered typedefs are reported before solving" (fn () =>
  List.all (fn goal =>
    case refute (mf |> upd_timeout 2.0) goal of
        Unknown reasons =>
          List.exists (String.isSuffix
            "unregistered typedef zoo_unharvested: register with \
            \Refute.register_typedef") reasons
      | _ => false)
    [``zoo_unharvested_abs 0 = (x : zoo_unharvested)``,
     ``zoo_unharvested_wrapper T 0 = (x : zoo_unharvested)``])

val _ = mf_test "kodkod refutes and certifies a numeric goal" (fn () =>
  refute mf_num2 ``(x : num) = 0`` |> cex_where (fn c =>
    kodkod_genuine c andalso #substrate c = "kodkod" andalso
    Option.isSome (#cert c)))

(* A four-column relation cannot fit a 256-atom universe. The scope is
   rejected once, before either its sound or its liberal problem is
   assembled. *)
val arity_goal = ``(r : 'a -> 'a -> 'a -> 'a -> bool) a b c d``
val arity_config = mf |> upd_mono [(NONE, SOME false)]

val _ = mf_test "exhausted arity rejections retain one counted reason"
  (fn () =>
    case refute (arity_config |> upd_card [(NONE, [256])]) arity_goal of
        Unknown reasons =>
          (case List.filter (String.isSubstring "problem rejected:") reasons of
               [reason] => String.isSubstring "1 problem rejected:" reason
                 andalso String.isSubstring "arity 4" reason
                 andalso String.isSubstring "universe of size 256" reason
             | _ => false)
      | _ => false)

(* A removed working directory makes overlord-mode solver setup fail
   after problem assembly, independently of directory permissions. *)
val _ = mf_test "assembly rejections survive solver setup exceptions"
  (fn () =>
    let
      val original = OS.FileSys.getDir ()
      val directory = OS.FileSys.tmpName ()
      val _ = OS.FileSys.remove directory
      val _ = OS.FileSys.mkDir directory
      val cfg = arity_config |> upd_card [(NONE, [2, 256])]
        |> upd_overlord true
      fun run () =
        let
          val _ = OS.FileSys.chDir directory
          val _ = OS.FileSys.rmDir directory
          val result = refute cfg arity_goal
        in
          unknown_with "SysErr" result andalso
          unknown_with "1 problem rejected:" result andalso
          unknown_with "arity 4" result
        end
    in
      Portable.finally (fn () => OS.FileSys.chDir original) run ()
    end)

(* The first adaptive batch includes scopes too large to assemble. Block
   its first model display so the body cannot race its deadline. *)
val _ = mf_test "adaptive arity rejections survive interrupted display"
  (fn () => registration_context (fn () =>
    let
      val entered = ref false
      val never = Synchronized.var "rejection deadline test" ()
      fun display tm =
        (entered := true;
         Synchronized.guarded_access never (fn _ => NONE);
         tm)
      val _ = register_term_postprocessor ``:'a`` display
      val result = refute
        (arity_config |> upd_iterative_card [(NONE, [1])]
          |> upd_batch_size 256 |> upd_timeout 30.0)
        arity_goal
    in
      !entered andalso unknown_with "timed out" result andalso
      unknown_with "1 problem rejected: arity 4" result andalso
      unknown_with "problems rejected: cardinalities no smaller than \
        \those of a scope that was rejected: arity 4" result andalso
      unknown_with "too large for a universe of size" result
    end))

(* Every [Unknown] of the model finder names the phase it reached and its
   counts, first among its reasons. *)
fun progress_reason_of outcome =
  List.find (String.isSubstring "phase reached: ") (reasons_of outcome)

fun progress_has needles outcome =
  case progress_reason_of outcome of
      SOME reason => List.all (fn needle =>
        String.isSubstring needle reason) needles
    | NONE => false

(* A scope that cannot fit is rejected, once,
   before either of its problems is assembled. *)
local
  structure MFK = Refute_ModelFinder_Kodkod
  fun assembled cfg =
    let
      val previous = !MFK.assembly_calls
      val result = refute cfg arity_goal
    in
      (result, !MFK.assembly_calls - previous)
    end
  fun rejected_count n outcome =
    outcome |> cex_where (fn c =>
      List.exists (fn (key, value) =>
        key = "problems_rejected" andalso value = n) (#stats c))
in
  val _ = mf_test "a scope that cannot fit is rejected before it is assembled"
    (fn () =>
      let
        val (_, fitting) = assembled (arity_config |> upd_card [(NONE, [2])])
        val (both, calls) =
          assembled (arity_config |> upd_card [(NONE, [2, 256])])
      in
        fitting > 0 andalso calls = fitting andalso rejected_count 1 both
      end)

  val bound_goal =
    ``(!(g : 'a -> 'a -> 'a -> bool). g x y z) ==>
      (h : 'a -> 'a -> 'a -> bool) x y z``

  (* A bound variable of function type that comes
     from the goal is a box atom, whatever its quantifier or polarity: the
     goal's three-argument binders, 64 columns at card 4, reach the solver
     instead of being rejected. *)
  fun level2_test name pred =
    if selftest_level >= 2 then mf_test name pred else ()
  fun reaches_solver outcome =
    cex_where (fn c =>
      List.exists (fn (key, value) =>
        key = "kodkod_calls" andalso value > 0) (#stats c) andalso
      List.exists (fn (key, value) =>
        key = "problems_rejected" andalso value = 0) (#stats c)) outcome
  val _ = level2_test
    "a universal over a function-typed binder reaches the solver"
    (fn () =>
      reaches_solver
        (refute (arity_config |> upd_card [(NONE, [4])]) bound_goal))

  (* A bound variable of a tuple type with more
     leaves than a relation has columns (31 booleans: arity 31, past the 30
     of a universe of 2) is boxed, whatever its quantifier or polarity, and
     the goals reach the solver instead of being rejected as "arity 31 of
     source bound variable". *)
  local
    val wide_ty = pairSyntax.list_mk_prod
      (List.tabulate (31, fn _ => Type.bool))
    val wide_p = Term.mk_var ("p", wide_ty)
    val wide_q = Term.mk_var ("q", wide_ty)
    val wide_f = Term.mk_var ("f", Type.-->(wide_ty, Type.bool))
    val wide_fp = Term.mk_comb (wide_f, wide_p)
    val wide_fq = Term.mk_comb (wide_f, wide_q)
  in
    val u_wide_goal =
      boolSyntax.mk_imp (boolSyntax.mk_forall (wide_p, wide_fp), wide_fq)
  end
  fun wide_binder_test name goal =
    level2_test name (fn () =>
      let val outcome = refute (arity_config |> upd_card [(NONE, [2])]) goal
      in
        reaches_solver outcome andalso
        not (unknown_with "source bound variable" outcome)
      end)
  val _ = wide_binder_test
    "a universal over a wide tuple-typed binder reaches the solver"
    u_wide_goal

  (* A successor relation is keyed by its atom
     sequence, whatever its offset: [suc_tree] sits after the 50 atoms of
     [suc_chain], at offset 50, where the arithmetic key of upstream refused
     the problem ("too large cardinality (50)").  The scope is assembled and
     solved. *)
  val _ = Datatype.Datatype `suc_chain = SucEnd | SucLink suc_chain`
  val _ = Datatype.Datatype `suc_tree = SucLeaf | SucNode suc_tree suc_tree`
  val high_offset_goal =
    ``(!t : suc_chain. t = SucEnd) /\ (!t : suc_tree. t = SucLeaf)``
  val _ = mf_test
    "a successor relation at an atom offset above 49 is assembled and solved"
    (fn () =>
      let
        val result = refute (arity_config
          |> upd_card [(SOME ``:suc_chain``, [50]), (SOME ``:suc_tree``, [8])])
          high_offset_goal
      in
        reaches_solver result andalso
        not (unknown_with "squeeze" result)
      end)

  (* A universal over a box below its exact card (the four functions of
     bool, so card 4) keeps the incomplete-type guard: the one function
     of a box of card 1 may equal the identity, but that is no genuine
     counterexample to the goal, which holds; only the exact card concludes
     that there is none. *)
  val box_guard_goal = ``(!(g : bool -> bool). g = I) ==> F``
  val _ = level2_test
    "a universal over a box below its exact card\
    \ keeps the incomplete-type guard"
    (fn () =>
      let
        val box_ty = ``:(bool, bool) refute$funbox``
        fun run n = refute (arity_config
          |> upd_card [(SOME box_ty, [n]), (NONE, [2])]) box_guard_goal
      in
        potential (run 1) andalso
        List.all (fn n => not (genuine (run n)) andalso
                          not (run n == NoCounterexample)) [1, 2, 3] andalso
        run 4 == NoCounterexample
      end)

  (* The binders that preprocessing makes get the
     rule the goal's binders get: after preprocessing no bound variable has
     an unboxed function type.  [preprocessed] is what a goal's terms are
     after it, the invariant being asserted off so that a violation can be
     read instead of ending the call. *)
  val _ = Datatype.Datatype `bx_fun = BxFun (num -> num) | BxOther`
  structure MFHb = Refute_ModelFinder_HOL
  fun preprocessed goal =
    let
      val captured = ref ([] : term list)
      val saved = !Refute_ModelFinder_Preproc.preprocess_check
      val strict = !MFHb.strict_binder_check
      val _ = Refute_ModelFinder_Preproc.preprocess_check :=
        (fn fresh => fn context => fn negated => fn result =>
          ((case result of
                (nondefs, defs, needs, _, _, _) =>
                  captured := nondefs @ defs @ needs);
           saved fresh context negated result))
      val _ = MFHb.strict_binder_check := false
    in
      Portable.finally
        (fn () => (Refute_ModelFinder_Preproc.preprocess_check := saved;
                   MFHb.strict_binder_check := strict))
        (fn () => (refute (arity_config |> upd_card [(NONE, [2])]) goal;
                   !captured)) ()
    end
  fun unboxed_in terms = List.concat (map MFHb.unboxed_binders terms)

  val _ = level2_test
    "the box invariant check fires on a hand-built term with an unboxed binder"
    (fn () =>
      let
        val unboxed = ``\(f : num -> num). f 0 = 0``
        val boxed = Term.mk_abs
          (Term.mk_var ("f", ``:(num, num) refute$funbox``),
           boolSyntax.T)
        val strict = !MFHb.strict_binder_check
        val raises = (MFHb.strict_binder_check := true;
                      (MFHb.check_boxed_binders [unboxed]; false)
                      handle HOL_ERR _ => true)
        val _ = MFHb.strict_binder_check := strict
      in
        raises andalso length (MFHb.unboxed_binders unboxed) = 1 andalso
        null (MFHb.unboxed_binders boxed) andalso
        (MFHb.check_boxed_binders [boxed]; true) andalso
        length (MFHb.unboxed_binders ``\(p : (num -> num) # num). T``) = 1
        andalso null (MFHb.unboxed_binders ``\(l : (num -> num) list). T``)
      end)

  (* [WFREC]'s clause closes over a variable of function type whose
     coercion from the box is an abstraction over the unboxed domain; each
     full application of it is reduced. *)
  val _ = level2_test
    "a closed function variable applied in full leaves no unboxed binder"
    (fn () =>
      List.all (fn goal =>
        let val terms = preprocessed goal
        in not (null terms) andalso null (unboxed_in terms) end)
        [``?r h. WFREC (r : bool -> bool -> bool) h T = 1n``,
         ``WFREC (\a b : bool. F)
             (\k x. if (!h. WFREC (\a b. F) h x = 0n) then 0n else 1) T
           <> 0``])

  (* Over a function-typed domain the goal's own variables reach the
     definitions, through specialization and an equation's eval terms, and
     the coercion of a closed variable composes through a nested box. *)
  val _ = level2_test
    "goal variables in definitions and nested coercions leave no unboxed\
    \ binder"
    (fn () =>
      List.all (fn goal =>
        let val terms = preprocessed goal
        in not (null terms) andalso null (unboxed_in terms) end)
        [``WFREC (r : (num -> bool) -> (num -> bool) -> bool) h (\n. T)
           = 1n``,
         ``!r h. WFREC (r : (num -> bool) -> (num -> bool) -> bool) h
                   (\n. T) = 1n``,
         ``?r h. WFREC (r : (num -> bool) -> (num -> bool) -> bool) h
                   (\n. T) = 1n``,
         ``WFREC (\(a : num -> bool) b. F)
             (\k x. if (!h. WFREC (\a b. F) h x = 0n) then 0n else 1)
             (\n. T) <> 0``,
         ``?r h. WFREC (r : ((bool -> bool) -> bool) ->
                          ((bool -> bool) -> bool) -> bool) h (\f. T)
                 = 1n``])

  (* A closed stand-in over a pair with a function component: its coercion
     projects the pair, and late closure reduces the projections with the
     redexes.  [RESTRICT]'s own pair variables keep their higher-order
     functions boxed, so nothing coerces them. *)
  val rf_pair_call_def = TotalDefn.Define
    `rf_pair_call (v : num -> (((num -> bool) -> bool) # num)) l =
       EVERY (\x. FST (v x) (\n. n = 0)) l`
  val rf_order3_pair_call_def = TotalDefn.Define
    `rf_order3_pair_call (v : ((((bool -> bool) -> bool) -> bool) # num) ->
                              bool) l =
       EVERY (\n. v ((\k. k (\b. T)), n)) l`
  val rf_pairfnpair_call_def = TotalDefn.Define
    `rf_pairfnpair_call
       (v : (((((num -> bool) -> bool) # num) -> bool) # num) -> bool) l =
       EVERY (\n. v ((\q. FST q (\x. T)), n)) l`
  val _ = level2_test
    "pair-typed stand-ins leave no unboxed binder after late closure"
    (fn () =>
      List.all (fn goal =>
        let val terms = preprocessed goal
        in not (null terms) andalso null (unboxed_in terms) end)
        [``?r h. WFREC (r : (((num -> bool) -> bool) # num) ->
                          (((num -> bool) -> bool) # num) -> bool) h
                 ((\g. g 0), 0n) = 1n``,
         ``?r h. WFREC (r : (((num -> bool) -> bool) # (num # num)) ->
                          (((num -> bool) -> bool) # (num # num)) -> bool) h
                 ((\g. g 0), (0n, 0n)) = 1n``,
         ``?r h. WFREC (r : ((((bool -> bool) -> bool) -> bool) # num) ->
                          ((((bool -> bool) -> bool) -> bool) # num) -> bool)
                   h ((\k. k (\b. T)), 0n) = 1n``,
         ``?r h. WFREC
                   (r : (((((num -> bool) -> bool) # num) -> bool) # num) ->
                        (((((num -> bool) -> bool) # num) -> bool) # num) ->
                        bool)
                   h ((\q. FST q (\n. T)), 0n) = 1n``,
         ``?v. rf_order3_pair_call v [0n]``,
         ``?v. rf_pairfnpair_call v [0n]``,
         ``?v. rf_pair_call v [0n]``])

  (* A definition's own function variable compared with [=] rather than
     applied: [TYPE_DEFINITION]'s injectivity premise over a [WFREC] result,
     a congruence premise between a specialization and the function itself,
     also where the function's argument is a pair holding a function.  The
     equation is compared at the box type, so late closure leaves no binder
     over an unboxed function in it. *)
  val rf_cong_def = TotalDefn.Define
    `rf_cong (g : (num -> bool) -> bool) (SUC n) = g (\x. x = n)`
  val rf_cong2_def = TotalDefn.Define
    `rf_cong2 (g : ((((bool -> bool) -> bool) -> bool) # num) -> bool)
       (SUC n) = g ((\k. k (\b. T)), n)`
  val rf_cong3_def = TotalDefn.Define
    `rf_cong3 (g : ((num -> bool) # num) -> bool) (SUC n) =
       g ((\x. x = n), n)`
  val _ = level2_test
    "an equation on a definition's own function variable leaves no unboxed\
    \ binder"
    (fn () =>
      List.all (fn goal =>
        let val terms = preprocessed goal
        in not (null terms) andalso null (unboxed_in terms) end)
        [``?r h. WFREC (r : num -> num -> bool)
                 (h : (num -> ((num -> bool) -> bool)) -> num ->
                      ((num -> bool) -> bool)) 0 (\n. n = 0)``,
         ``?r h. FST (WFREC (r : num -> num -> bool)
                 (h : (num -> (((num -> bool) -> bool) # num)) -> num ->
                      (((num -> bool) -> bool) # num)) 0) (\n. n = 0)``,
         ``?r h. WFREC (r : num -> num -> bool)
                 (h : (num -> (((((bool -> bool) -> bool) -> bool) # num) ->
                               bool)) -> num ->
                      (((((bool -> bool) -> bool) -> bool) # num) -> bool))
                 0 ((\k. k (\b. T)), 0n)``,
         ``?g. rf_cong g 1 <> rf_cong (\k. k 0) 1``,
         ``?g. rf_cong2 g 1 <> rf_cong2 (\p. SND p = 0) 1``,
         ``?g. rf_cong3 g 1 <> rf_cong3 (\p. FST p 0) 1``])
  val _ = level2_test
    "an equation on a definition's own function variable keeps its ratings"
    (fn () =>
      let val small = mf_short |> upd_card [(NONE, [2])] in
        List.all (sound_and_solved o refute small)
          [``!r h. WF r ==>
                   (WFREC (r : num -> num -> bool)
                      (h : (num -> ((num -> bool) -> bool)) -> num ->
                           ((num -> bool) -> bool)) 0 (\n. n = 0) <=>
                    h (RESTRICT (WFREC r h) r 0) 0 (\n. n = 0))``,
           ``!h. EVERY (\g. rf_cong g 1) h ==> rf_cong (\k. k 0) 1``,
           ``!h. EVERY (\g. rf_cong2 g 1) h ==>
                 rf_cong2 (\p. SND p = 0) 1``] andalso
        List.all (no_sound_model small)
          [``?g. rf_cong g 1 <> rf_cong (\k. k 0) 1``,
           ``?g. rf_cong2 g 1 <> rf_cong2 (\p. SND p = 0) 1``] andalso
        List.all (genuine o refute small)
          [``!h. EVERY (\g. rf_cong g 1) h ==> rf_cong (\k. k 1) 1``,
           ``!h. EVERY (\g. rf_cong2 g 1) h ==>
                 rf_cong2 (\p. SND p = 1) 1``]
      end)

  (* Generated selectors number the flattened components of a constructor's
     pair arguments, so their projection skips such constructors; FST and
     SND number the pair's own two. *)
  val _ = test "FST and SND reduce on a pair with a pair component"
    (fn () =>
      let
        val simplify = Refute_ModelFinder_Preproc.after_boxing
          (Refute_ModelFinder_HOL.make_context (#mf mf) [])
      in
        aconv (simplify ``FST ((f : num -> num), ((a : num), (b : num))) 1``)
              ``(f : num -> num) 1`` andalso
        aconv (simplify ``SND ((f : num -> num), ((a : num), (b : num)))``)
              ``((a : num), (b : num))``
      end)

  (* A constructor or built-in taking a function, with no argument: the
     encoder would expand it over a binder of the signature's own, unboxed
     type.  Preprocessing expands it first, so that its binder is boxed. *)
  fun bare_in name terms =
    let
      fun walk candidate =
        if Term.is_comb candidate then
          let val (head, arguments) = HolKernel.strip_comb candidate
          in (if Term.is_const head then false else walk head) orelse
             List.exists walk arguments
          end
        else if Term.is_abs candidate then
          walk (#2 (Term.dest_abs candidate))
        else Term.is_const candidate andalso
             #Name (Term.dest_thy_const candidate) = name
    in List.exists walk terms end
  val _ = level2_test
    "a built-in taking a relation, with no argument, is eta-expanded\
    \ over a boxed binder"
    (fn () =>
      let
        val terms = preprocessed
          ``(COND b (TC : (num -> num -> bool) -> num -> num -> bool) (K R))
              P s t = R s t``
      in
        not (null terms) andalso null (unboxed_in terms) andalso
        not (bare_in "TC" terms)
      end)

end

(* Kodkod refuses a matrix past the tuple limit,
   whatever the relations of the problem; the expressions of the formula
   are held to the limit too.  72 atoms and 6 columns is the capacity
   139314069504 Kodkodi reported. *)
local
  structure MFK = Refute_ModelFinder_Kodkod
  structure F = Refute_Forl
  val names = [((3, 0), "a"), ((3, 1), "b")]
  val a = F.Rel (3, 0)
  val b = F.Rel (3, 1)
  fun message_for universe formula =
    (MFK.check_expression_arities names universe formula; NONE)
    handle Refute_ModelFinder_Util.TOO_LARGE (_, message) => SOME message
in
  val _ = test
    "an expression past the tuple limit is rejected naming its relations"
    (fn () =>
      case message_for 72 (F.No (F.Product (a, b))) of
          SOME message =>
            List.all (fn needle => String.isSubstring needle message)
              ["arity 6 of a Kodkod expression over \"a\", \"b\"",
               "universe of size 72", "(limit: arity 5)"]
        | NONE => false)

end

(* Kodkod translates a conjunction in the order sent and stops only after a
   false conjunct, so a cheap false one sent after an expensive definition
   still pays for the definition's whole circuit. *)
local
  structure MFK = Refute_ModelFinder_Kodkod
  structure F = Refute_Forl
  fun conjuncts (F.And (left, right)) = conjuncts left @ conjuncts right
    | conjuncts formula = [formula]
  fun increasing (first :: (rest as second :: _)) =
        IntInf.<= (first, second) andalso increasing rest
    | increasing _ = true
in
  val _ = mf_test "a problem's conjuncts are sent cheapest first"
    (fn () =>
      let
        val sent = ref []
        fun capture (request : F.request) =
          (sent := !sent @ #problems request; F.kodkodi_session request)
        val _ = F.with_backend capture (fn () =>
          refute (mf |> upd_card [(NONE, [4])] |> upd_timeout 60.0)
            ``!(xs : (num # num) list) (a : num). MEM (a, a) xs``)
        val sizes = map (fn ({univ_card, formula, ...} : F.problem) =>
          map (MFK.ground_size univ_card) (conjuncts formula)) (!sent)
      in
        not (null sizes) andalso List.all increasing sizes
      end)
  val _ = test "ground size counts each node once per grounding" (fn () =>
    map (MFK.ground_size 4)
      [F.All ([F.DeclOne ((1, 0), F.AtomSeq (1, 0))],
              F.RelEq (F.Rel (1, 0), F.Rel (1, 1))),
       F.All ([F.DeclOne ((1, 0), F.AtomSeq (3, 0)),
               F.DeclOne ((1, 1), F.Rel (1, 2))],
              F.Subset (F.Var (1, 0), F.Var (1, 1))),
       F.FormulaLet ([F.AssignFormulaReg (0, F.Not F.True)], F.FormulaReg 0)]
    = map IntInf.fromInt [5, 41, 4])
end

(* The work of assembly that does not depend on the
   scope is done once per instance, what the sound and the liberal problem of
   a scope share once per scope, and only the choice of representations and
   the formula once per variant. *)
local
  structure MFK = Refute_ModelFinder_Kodkod
  structure Util = Refute_ModelFinder_Util
  fun counts names = map (fn name => !(Util.stage_count name)) names
  val instance_stages = ["expected constructors", "selector names"]
  val scope_stages = ["representations", "renaming", "plain relations",
                      "datatype axioms"]
  val variant_stages = ["variant representations", "variant formula"]
  val goal = ``!(xs : bool list) (n : num).
                 LENGTH (APPEND xs [T]) = SUC (LENGTH xs) /\ ~(SUC n = 0)``
  fun staged binary cards =
    let
      val before = counts (instance_stages @ scope_stages @ variant_stages)
      val calls = !MFK.assembly_calls
      val result = refute (mf |> upd_card [(NONE, cards)]
                              |> upd_binary_ints (if binary then SOME true
                                                  else NONE)
                              |> upd_timeout 120.0) goal
      val after = counts (instance_stages @ scope_stages @ variant_stages)
      val delta = ListPair.map op- (after, before)
      val n = length instance_stages
      val m = length scope_stages
    in
      (result, !MFK.assembly_calls - calls, List.take (delta, n),
       List.take (List.drop (delta, n), m), List.drop (delta, n + m))
    end
in
  (* Two scopes with a sound and a liberal problem each: four problems, two
     scope stages, and the scope-independent stages as for one scope. *)
  val _ = mf_test "assembly does each stage once per instance, scope or variant"
    (fn () =>
      let
        val (_, one_calls, one_instance, _, _) = staged false [2]
        val (_, calls, instance, scope, variant) = staged false [2, 3]
      in
        one_calls = 2 andalso calls = 4 andalso instance = one_instance andalso
        List.exists (fn n => n > 0) instance andalso
        List.all (fn n => n = 2) scope andalso
        List.all (fn n => n = calls) variant
      end)

end

(* The representation pass works on a DAG of
   canonical nuts, so that the guard of a quantifier and the triad of an
   optional formula, which each use their operand twice, cost what the
   distinct work costs; [share_nut] puts the DAG into a tree with let
   bindings, which Kodkodi's registers carry to the problem. *)
local
  structure MFNT = Refute_ModelFinder_Nut
  structure MFR = Refute_ModelFinder_Rep
  structure Util = Refute_ModelFinder_Util
  val bool_ty = ``:bool``
  val neut = MFR.Formula Util.Neut
  val truth = MFNT.Cst (MFNT.True, bool_ty, neut)
  fun not_ nut = MFNT.Op1 (MFNT.Not, bool_ty, neut, nut)
  fun and_ left right = MFNT.Op2 (MFNT.And, bool_ty, neut, left, right)
  (* A chain whose every level holds the level below twice: a tree of
     3 * 2^n - 2 nodes over 2n + 1 distinct ones. *)
  fun chain 0 = truth
    | chain n = let val below = chain (n - 1) in and_ below (not_ below) end
  val big = chain 60
  val small_chain = chain 8
  fun lets nut =
    case nut of
        MFNT.Op3 (MFNT.Let, _, _, _, value, body) => 1 + lets value + lets body
      | MFNT.Op1 (_, _, _, first) => lets first
      | MFNT.Op2 (_, _, _, first, second) => lets first + lets second
      | MFNT.Op3 (_, _, _, first, second, third) =>
          lets first + lets second + lets third
      | _ => 0
  fun size nut =
    case nut of
        MFNT.Op1 (_, _, _, first) => 1 + size first
      | MFNT.Op2 (_, _, _, first, second) => 1 + size first + size second
      | MFNT.Op3 (_, _, _, first, second, third) =>
          1 + size first + size second + size third
      | _ => 1
in
  val _ = test "a DAG of repeated operands is shared as let bindings"
    (fn () =>
      let
        val cache = MFNT.new_cache ()
        val (distinct, tree) = MFNT.dag_size cache big
        val shared = MFNT.share_nut cache big
        val small = MFNT.share_nut (MFNT.new_cache ()) small_chain
      in
        distinct = 121 andalso tree = 3 * IntInf.pow (2, 60) - 2 andalso
        lets shared = 59 andalso size shared < 1000 andalso
        lets small = 7 andalso MFNT.expand_shared small = small_chain
      end)

  (* Kodkod reads a choice guard's operand as the sound problem, so no
     binding of it may be placed outside the guard, where the enclosing
     problem would read it. *)
  val _ = test "a choice guard shares nothing with its context"
    (fn () =>
      let
        val q = not_ truth
        val guard = MFNT.Op1 (MFNT.SoundDefinite, bool_ty, neut,
                              and_ q (not_ q))
        val alone = and_ guard truth
        val beside = and_ guard (and_ q (not_ q))
        val shared = MFNT.share_nut (MFNT.new_cache ()) beside
      in
        MFNT.share_nut (MFNT.new_cache ()) alone = alone andalso
        lets shared = 1 andalso MFNT.expand_shared shared = beside andalso
        (case shared of
             MFNT.Op3 (MFNT.Let, _, _, _, _, MFNT.Op2 (_, _, _, kept, _)) =>
               kept = guard
           | _ => false)
      end)

  (* Every caller passes a curried relation, so no goal reaches the paired
     reading of a set of pairs: it is checked here. *)
  val _ = test "a relation's carriers are read curried before paired"
    (fn () =>
      MFR.binary_rel_types ``:bool # num -> bool # num -> bool`` =
        (``:bool # num``, ``:bool # num``) andalso
      MFR.binary_rel_types ``:bool # num -> bool`` = (``:bool``, ``:num``))

end

local
  structure MFNT = Refute_ModelFinder_Nut
  structure MFR = Refute_ModelFinder_Rep
  val bool_ty = ``:bool``
  fun leaf constant = MFNT.Cst (constant, bool_ty, MFR.Any)
  fun unknown_value nut =
    case nut of
        MFNT.Cst (MFNT.Unknown, _, MFR.Formula _) => false
      | MFNT.Cst (MFNT.Unknown, _, _) => true
      | _ => false
  (* The leaves the scan looked at, with the answer. *)
  fun scan nut =
    let
      val visited = ref 0
      val found = MFNT.exists_leaf
        (fn item => (visited := !visited + 1; unknown_value item)) nut
    in (found, !visited) end
  fun conjunction [] = leaf MFNT.True
    | conjunction (first :: rest) =
        MFNT.Op2 (MFNT.And, bool_ty, MFR.Formula Refute_ModelFinder_Util.Neut,
                  first, conjunction rest)
  val unknown = leaf MFNT.Unknown
  val others = List.tabulate (50, fn _ => leaf MFNT.False)
in
  val _ = test "the unknown-value scan stops at the first unknown"
    (fn () =>
      scan (conjunction (unknown :: others)) = (true, 1) andalso
      scan (conjunction (others @ [unknown])) = (true, 51) andalso
      scan (conjunction others) = (false, 51))

end

(* The postprocessor blocks while a model is displayed, so the deadline
   arrives in the certification phase. *)
local
  fun refute_with_blocked_display config goal =
    registration_context (fn () =>
      let
        val never = Synchronized.var "progress deadline test" ()
        fun display tm =
          (Synchronized.guarded_access never (fn _ => NONE); tm)
        val _ = register_term_postprocessor ``:'a`` display
      in
        refute config goal
      end)
in
  val _ = mf_test "a goal stopped by its deadline names the phase and counts"
    (fn () =>
      let
        val result = refute_with_blocked_display
          (arity_config |> upd_card [(NONE, [2])] |> upd_timeout 10.0)
          arity_goal
      in
        unknown_with "timed out" result andalso
        progress_has ["phase reached: certification",
                      "problems offered 1, finished 1"] result andalso
        not (solver_ran result)
      end)

  (* Equality holds at card 1; at card 2 the solver's model blocks. *)
  val _ = mf_test "a deadline in a later replay keeps the earlier scope"
    (fn () =>
      let
        val result = refute_with_blocked_display
          (arity_config |> upd_card [(NONE, [1, 2])] |> upd_batch_size 1
                        |> upd_timeout 10.0)
          ``(a : 'a) = b``
      in
        unknown_with "timed out" result andalso
        progress_has ["phase reached: certification",
                      "scopes completed 1 of 2 emitted"] result andalso
        sound_and_solved result
      end)
end

val _ = mf_test "rejected scopes do not hide a genuine counterexample"
  (fn () =>
    let
      val (result, text) = capture 2 (fn () =>
        refute (arity_config |> upd_card [(NONE, [2, 256])]
          |> upd_quiet false) arity_goal)
    in
      result |> cex_where (fn c => kodkod_genuine c andalso
        List.exists (fn (key, value) =>
          key = "problems_rejected" andalso value = 1) (#stats c))
      andalso String.isSubstring "1 problem rejected:" text
      andalso String.isSubstring "arity 4" text
    end)

val _ = mf_test "published counterexamples retain rejection stats on timeout"
  (fn () => registration_context (fn () =>
    let
      val calls = ref 0
      val block_at = ref (NONE : int option)
      val blocked = ref false
      val never = Synchronized.var "published counterexample timeout" ()
      fun display term =
        (calls := !calls + 1;
         if SOME (!calls) = !block_at then
           (blocked := true;
            Synchronized.guarded_access never (fn _ => NONE))
         else ();
         term)
      val _ = register_term_postprocessor ``:refute$rf3`` display
      val cfg = arity_config |> upd_timeout 10.0
        |> upd_card [(SOME ``:refute$rf3``, [3]), (NONE, [1, 256])]
        |> upd_max_genuine 2 |> upd_max_potential 0
      val goal = ``(x : refute$rf3) = rf3_1 \/
        (r : 'a -> 'a -> 'a -> 'a -> bool) a b c d``
      fun witnesses (Counterexample cs) = cs | witnesses _ = []
      fun counted (c : counterexample) =
        List.exists (fn (key, value) =>
          key = "problems_rejected" andalso value = 1) (#stats c)
      val first = witnesses (refute (cfg |> upd_max_genuine 1) goal)
      val first_calls = !calls
      val _ = calls := 0
      val normal = witnesses (refute cfg goal)
      (* Block initial reconstruction of the second model. *)
      val _ = block_at := SOME (first_calls + 1)
      val _ = calls := 0
      val recovered = witnesses (refute cfg goal)
    in
      length first = 1 andalso length normal = 2 andalso
      !blocked andalso length recovered = 1 andalso
      List.all counted (first @ normal @ recovered)
    end))


(* [zoo_simp_neg]'s negated [refute_simp] clause restates it, replacing the
   DefnBase equations, so [zoo_simp_neg 0] reads unknown: the clause covers
   only [SUC n], and this true goal has no model, also with a lazy list in
   scope, where nothing is replayed.  Keyed on [bool$~] instead the
   restatement goes unrecognised, the definition survives, and the goal
   reduces to [0 = 0] -- [NoCounterexample], which is what this pin
   excludes.  One card keeps the search under a second, so the answer here
   is never a timeout. *)
val _ = mf_test "a negated refute_simp clause keys on its head constant"
  (fn () =>
    let val card2 = mf |> upd_card [(NONE, [2])]
    in
      bounds_clean (refute card2 ``zoo_simp_neg 0``) andalso
      sound_and_solved
        (refute card2 ``zoo_simp_neg 0 \/ LHD (l : num llist) = SOME 0``)
    end)

(* [f ()] with [clauses] added to the theorem set [set]. *)
fun with_set (set : Refute_Core.theorem_set) clauses f =
  let val saved = #getDB set ()
  in
    Portable.finally (fn () => #temp_setDB set saved)
      (fn () => (#temp_setDB set (clauses @ saved); f ())) ()
  end

(* A user clause set that misses arguments leaves them unknown, also where
   the constant is reached retyped to a frac carrier, so these true goals
   have no Genuine model.  Only the clauses sent for the constant at its
   type count: a catch-all clause at [bool] leaves [zz_uc_p] unknown at
   [one], and a user [refute_psimp] restating a shipped [refute_simp]
   clause of [LHD], or a user clause for [LHD] at another type, leaves a
   false goal Genuine.  A circular clause, [zz_uc_m n = zz_uc_m n] or
   [zz_uc_f n = zz_uc_g n] beside [zz_uc_g]'s clauses, fixes nothing, and
   a [refute_psimp] set standing in for a specification is read as a
   [refute_simp] set is. *)
local
  val _ = new_type ("zz_uc_q", 0)
  val _ = new_constant ("zz_uc_add", ``:zz_uc_q -> zz_uc_q -> zz_uc_q``)
  val zz_uc_h_def = new_definition ("zz_uc_h_def",
    ``zz_uc_h (n : num) (x : frac) = (n = 0)``)
  val _ = new_definition ("zz_uc_plus_def",
    ``zz_uc_plus (x : frac) (y : frac) = if zz_uc_h 0 x then x else y``)
  val step = prove (``!n x. ~zz_uc_h (SUC n) x``, simp [zz_uc_h_def])
  val h_refl = prove (``!n x. zz_uc_h n x = zz_uc_h n x``, simp [])
  val zz_uc_p_def = new_definition ("zz_uc_p_def",
    ``zz_uc_p (n : num) (x : 'a) = (n = 0)``)
  val at_bool = prove (``!n (x : bool). zz_uc_p n x = (n = 0)``,
                       simp [zz_uc_p_def])
  val at_one = prove (``!n (x : one). ~zz_uc_p (SUC n) x``,
                      simp [zz_uc_p_def])
  val lhd_bool = prove (``!h t. LHD (LCONS h t : bool llist) = SOME h``,
                        simp [])
  val zz_uc_m_def = new_definition ("zz_uc_m_def",
    ``zz_uc_m (n : num) = (n = 0)``)
  val m_refl = prove (``!n. zz_uc_m n = zz_uc_m n``, simp [])
  val m_step = prove (``!n. ~zz_uc_m (SUC n)``, simp [zz_uc_m_def])
  val zz_uc_f_def = new_definition ("zz_uc_f_def",
    ``zz_uc_f (n : num) = (n = 0)``)
  val zz_uc_g_def = new_definition ("zz_uc_g_def",
    ``zz_uc_g (n : num) = (n = 0)``)
  val cycle =
    [prove (``!n. zz_uc_f n = zz_uc_g n``, simp [zz_uc_f_def, zz_uc_g_def]),
     prove (``!n. ~zz_uc_f (SUC n)``, simp [zz_uc_f_def]),
     prove (``!n. zz_uc_g n = zz_uc_f n``, simp [zz_uc_f_def, zz_uc_g_def]),
     prove (``!n. ~zz_uc_g (SUC n)``, simp [zz_uc_g_def])]
  val r_spec = new_specification ("zz_uc_r_spec", ["zz_uc_r"],
    prove (``?f. !n. ~f (SUC n : num)``, qexists_tac `\n. F` >> simp []))
  val lhd_goal = ``LHD (l : num llist) = SOME 0``
  val card2 = mf |> upd_card [(NONE, [2])]
  fun short_of_genuine goal =
    let
      val refuted = refuted_models ()
      val outcome = refute card2 goal
    in
      sound_and_solved outcome andalso refuted_models () = refuted
    end
in
  val _ = mf_test "user clauses that miss arguments leave them unknown"
    (fn () =>
      registration_context (fn () =>
        (register_frac_type
           {tyop = {Thy = current_theory (), Tyop = "zz_uc_q"},
            ersatz =
              [{original = {Thy = current_theory (), Name = "zz_uc_add"},
                replacement =
                  {Thy = current_theory (), Name = "zz_uc_plus"}}]};
         List.all (fn clauses =>
           with_set Refute_Core.refute_simp clauses (fn () =>
             short_of_genuine ``!a b : zz_uc_q. zz_uc_add a b = a``))
           [[step], [h_refl]])) andalso
      with_set Refute_Core.refute_simp [at_bool, at_one] (fn () =>
        short_of_genuine ``zz_uc_p 0 () \/ ^lhd_goal``) andalso
      with_set Refute_Core.refute_simp [m_refl, m_step] (fn () =>
        short_of_genuine ``zz_uc_m 0 \/ ^lhd_goal``) andalso
      with_set Refute_Core.refute_simp cycle (fn () =>
        short_of_genuine ``zz_uc_f 0 \/ ^lhd_goal``) andalso
      with_set Refute_Core.refute_psimp [r_spec] (fn () =>
        short_of_genuine ``zz_uc_r 0 \/ ^lhd_goal``) andalso
      with_set Refute_Core.refute_psimp [CONJUNCT1 llistTheory.LHD_THM]
        (fn () => refute card2 lhd_goal |> genuine) andalso
      with_set Refute_Core.refute_simp [lhd_bool]
        (fn () => refute card2 lhd_goal |> genuine))
end

(* A clause read from a theorem the kernel did not prove (cheated, an axiom)
   is refused where a problem uses it: the backend's models without a
   certificate are Potential, and its "no counterexample" or "no model"
   is Unknown, naming the fact.  Each source of clauses is tried: the
   three user sets, an acyclic DefnBase presentation and a definition
   whose termination is cheated.  A proved twin keeps its verdicts, a
   cached table refuses as a fresh one does, and a certified model stays
   Genuine. *)
local
  val witness = prove (``?f : bool -> bool. !x. ~f x = ~x``,
                       qexists_tac `I` >> simp [])
  (* A constant whose specification is no equation, so that the user sets
     and DefnBase speak for it, with that specification. *)
  fun specified name =
    let val spec = new_specification (name ^ "_spec", [name], witness)
    in (prim_mk_const {Thy = current_theory (), Name = name}, spec) end
  val x = ``x : bool``
  fun negating k = mk_forall (x, mk_eq (mk_comb (k, x), mk_neg x))
  fun identity k = mk_forall (x, mk_eq (mk_comb (k, x), x))
  fun is_refusal reason = String.isSubstring "refused fact (" reason
  val refused_potential = cex_where (fn (c : counterexample) =>
    case #certainty c of
        Potential reasons => List.exists is_refusal reasons
      | _ => false)
  fun refused_unknown resting outcome =
    unknown_with resting outcome andalso
    List.exists is_refusal (reasons_of outcome)
  val no_counterexample = "no counterexample, resting on the above"
  val replays = [mf, mf |> upd_certify false]
  (* the true goal [identity k] is Potential and the false goal
     [negating k] Unknown, replay on and off *)
  fun refused k =
    List.all (fn config =>
        let val outcome = refute config (identity k)
        in refused_potential outcome andalso never_genuine outcome end
        andalso
        refused_unknown no_counterexample (refute config (negating k)))
      replays
  fun kept k =
    List.all (fn config =>
        refute config (identity k) == NoCounterexample andalso
        genuine (refute config (negating k)))
      replays
  fun cheated k = prove (negating k, cheat)
  fun proved (k, spec) = prove (identity k, metis_tac [spec])
  fun user_set set name =
    let val (k, spec) = specified name
    in
      with_set set [cheated k] (fn () => refused k) andalso
      with_set set [proved (k, spec)] (fn () => kept k)
    end
in
  val _ = mf_test "a cheated clause in a user set is refused" (fn () =>
    user_set Refute_Core.refute_simp "zz_rf_simp" andalso
    user_set Refute_Core.refute_psimp "zz_rf_psimp" andalso
    user_set Refute_Core.refute_unfold "zz_rf_unfold")

  val _ = mf_test "a cheated definition is refused" (fn () =>
    let
      val (k, _) = specified "zz_rf_defn"
      val _ = save_thm ("zz_rf_defn_cheat", cheated k)
      val _ = DefnBase.register_defn
                {tag = "user", thmname = "zz_rf_defn_cheat"}
      val _ = tDefine "zz_rf_loop" `zz_rf_loop (b : bool) = ~zz_rf_loop b`
                cheat
    in
      refused k andalso
      List.all (fn config =>
          refused_unknown no_counterexample
            (refute config ``!b. zz_rf_loop b /\ ~zz_rf_loop b``))
        replays
    end)

  val _ = mf_test "an axiom used as a clause is refused" (fn () =>
    let
      val (k, _) = specified "zz_rf_axiom"
      fun take_out () = Theory.delete_binding "zz_rf_axiom_ax"
      val axiom = new_axiom ("zz_rf_axiom_ax", negating k)
      val outcome =
        with_set Refute_Core.refute_simp [axiom] (fn () =>
          refute mf (negating k))
        handle e => (take_out (); raise e)
      val _ = take_out ()
    in
      refused_unknown no_counterexample outcome andalso
      List.exists (String.isSubstring "axiom") (reasons_of outcome)
    end)

  val _ = mf_test "a cached table refuses as a fresh one does" (fn () =>
    let
      val (k, spec) = specified "zz_rf_cache"
      val same_statement = prove (identity k, cheat)
    in
      with_set Refute_Core.refute_simp [proved (k, spec)] (fn () =>
        refute mf (identity k) == NoCounterexample) andalso
      with_set Refute_Core.refute_simp [same_statement] (fn () =>
        refused_unknown no_counterexample (refute mf (identity k)))
    end)

  val _ = mf_test "a refused clause leaves no model Unknown" (fn () =>
    let val (k, _) = specified "zz_rf_model"
    in
      with_set Refute_Core.refute_simp [cheated k] (fn () =>
        List.all (fn config =>
            refused_unknown "no model, resting on the above"
              (refute (upd_falsify false config) (mk_comb (k, T))))
          replays)
    end)

  val _ = mf_test "a certified model stays Genuine beside a refused clause"
    (fn () =>
      let
        val zz_rf_cert_def = new_definition ("zz_rf_cert_def",
          ``zz_rf_cert (n : num) = n``)
        val bad = prove (``!n. zz_rf_cert n = n + 1``, cheat)
        val goal = ``zz_rf_cert 0 = 2``
      in
        with_set Refute_Core.refute_simp [bad] (fn () =>
          genuine_certified (refute mf goal) andalso
          refused_potential (refute (upd_certify false mf) goal))
      end)
end

(* Kodkodi writes an external SAT solver's CNF file itself and never
   deletes it, so nothing may be left where the user started HOL. *)
val external_sat_solvers =
  [("MiniSat", "MINISAT_HOME", "minisat"),
   ("CryptoMiniSat", "CRYPTOMINISAT_HOME", "cryptominisat"),
   ("zChaff", "ZCHAFF_HOME", "zchaff"),
   ("RSat", "RSAT_HOME", "rsat"),
   ("Riss3g", "RISS3G_HOME", "riss3g")]

fun external_sat_ready (_, home, executable) =
  case OS.Process.getEnv home of
      NONE => false
    | SOME directory =>
        (OS.FileSys.access (OS.Path.concat (directory, executable),
           [OS.FileSys.A_READ, OS.FileSys.A_EXEC])
         handle OS.SysErr _ => false)

fun cnf_files_here () =
  let
    val stream = OS.FileSys.openDir (OS.FileSys.getDir ())
    fun collect names =
      case OS.FileSys.readDir stream of
          NONE => names
        | SOME name =>
            collect (if String.isSuffix ".cnf" name then name :: names
                     else names)
  in
    Portable.finally (fn () => OS.FileSys.closeDir stream)
      (fn () => collect []) ()
  end

val cnf_hygiene = "an external SAT solver leaves no CNF file in the cwd"

val _ =
  case List.find external_sat_ready external_sat_solvers of
      NONE => skip cnf_hygiene "no external SAT solver configured"
    | SOME (solver, _, _) =>
        if not kodkodi_configured then
          skip cnf_hygiene "kodkodi not configured"
        else
          test cnf_hygiene (fn () =>
            let
              val existing = cnf_files_here ()
              val result =
                refute (mf_num2 |> upd_sat_solver solver) ``(x : num) = 0``
            in
              (* The verdict pins that Kodkodi really ran: a skipped or
                 failed search would pass the file check vacuously. *)
              cex_where kodkod_genuine result andalso
              Portable.set_diff (cnf_files_here ()) existing = []
            end)

val _ = mf_test "whack keeps a certified counterexample" (fn () =>
  refute (mf_num2 |> upd_whack [``I : 'a -> 'a``])
         ``(n : num) = 0 /\ (I T \/ ~(I T))``
  |> cex_where (fn c => kodkod_genuine c andalso Option.isSome (#cert c)))

val _ = mf_test "inductive predicates: direct, unrolled, star-linear"
  (fn () =>
    refute mf_num3 ``zoo_wf_lfp n ==> n = 0`` |> cex_where model_genuine
    andalso
    refute (mf_num3 |> upd_star_linear_preds false
              |> upd_iter [(SOME ``zoo_unroll_lfp : num -> bool``, [2]),
                           (NONE, [0])])
           ``~zoo_unroll_lfp 2``
    |> cex_where (fn c => model_genuine c andalso iterator_card c = SOME 3)
    andalso
    refute (mf_num3 |> upd_wf [(SOME ``zoo_wf_lfp : num -> bool``, SOME false)]
              |> upd_star_linear_preds true |> upd_binary_ints (SOME false))
           ``zoo_wf_lfp 2 ==> (2 : num) = 0``
    |> cex_where (fn c => model_genuine c andalso iterator_card c = NONE))

val _ = mf_test "coinductive predicates are unrolled" (fn () =>
  refute (mf |> upd_iter [(SOME ``zoo_guarded_gfp : bool -> bool``, [2]),
                          (NONE, [0])])
         ``zoo_guarded_gfp F``
  |> cex_where (fn c => model_genuine c andalso iterator_card c = SOME 2)
  andalso
  refute (mf |> upd_iter [(SOME ``zoo_mutual_gfp : bool -> bool``, [2]),
                          (NONE, [0])])
         ``zoo_mutual_gfp F \/ zoo_mutual_other_gfp F``
  |> cex_where model_genuine)

(* A theory may rebind a predicate's theorems: a name only proposes the
   theorems an encoding rests on. *)
val _ = mf_test "a rebound p <=> p cases theorem: the true goal"
  (fn () => not (refute mf_num3 ``zoo_rb_yes 1`` |> cex_where is_genuine))

val _ = mf_test "a rebound cases theorem recursing in an argument equation"
  (fn () => not (refute mf_num3 ``zoo_rb_sub T`` |> cex_where is_genuine))

val _ = mf_test "a rebound cases theorem recursing in a call's argument"
  (fn () => not (refute mf_num3 ``zoo_rb_nest 2`` |> cex_where is_genuine))

val _ = mf_test "a rebound well-founded cases theorem is the definition"
  (fn () =>
    refute mf_num3 ``zoo_rb_down 1`` |> cex_where is_genuine andalso
    not (refute mf_num3 ``~zoo_rb_down 1`` |> cex_where is_genuine))

val _ = mf_test "a rebound rules theorem is not trusted"
  (fn () =>
    refute mf_num3 ``zoo_rb_ev 1`` |> cex_where is_genuine andalso
    not (refute mf_num3 ``zoo_rb_ev 0`` |> cex_where is_genuine))

(* An honest predicate that is not well-founded: its leastness
   (greatestness) is proved, so a counterexample through its bound, its
   starred form or its coinductive bound stays Genuine. *)
val _ = mf_test "a bound of a proved least fixpoint keeps Genuine"
  (fn () => refute (mf_num3 |> upd_star_linear_preds false)
              ``zoo_nonwf_lfp n`` |> cex_where model_genuine)

(* The starred form encodes only an occurrence the model needs true; no
   iterator shows that it, not the unrolling, was used. *)
val _ = mf_test "a starred proved least fixpoint keeps Genuine"
  (fn () => refute (mf_num3 |> upd_star_linear_preds true
                      |> upd_binary_ints (SOME false))
              ``~zoo_unroll_lfp 2``
            |> cex_where (fn c => model_genuine c andalso
                                  iterator_card c = NONE))

val _ = mf_test "a bound of a proved greatest fixpoint keeps Genuine"
  (fn () => refute mf_num3 ``~zoo_guarded_gfp b`` |> cex_where model_genuine
            andalso
            refute mf_num3 ``~zoo_manual_nats n`` |> cex_where model_genuine)

(* A cases theorem rebound to reach its predicate through a later
   definition hides recursion: the predicate has no cases theorem. *)
val _ = mf_test "a cases theorem hiding recursion behind a definition"
  (fn () => List.all (fn tm => not (refute mf_num3 tm |> cex_where is_genuine))
              [``zoo_hid 0``, ``zoo_hid2 0``, ``~zoo_hidnw 0``])

(* A user clause sent as a definition hides the recursion of a predicate
   whose rule names the clause's constant: the predicate is declined where
   the clause unrolls it, as everywhere else. *)
local
  val zz_ufp_f_def = TotalDefn.Define `zz_ufp_f (n : num) = F`
  val (_, _, zz_ufp_p_cases) =
    IndDefLib.Hol_reln `!n. zz_ufp_f n ==> zz_ufp_p (n : num)`
  val clause = prove (``!n. zz_ufp_f n = zz_ufp_p n``,
                      simp [zz_ufp_p_cases, zz_ufp_f_def])
  fun declined goal =
    let
      val saved = #getDB Refute_Core.refute_simp ()
      val outcome = Portable.finally
        (fn () => #temp_setDB Refute_Core.refute_simp saved)
        (fn () =>
           (#temp_setDB Refute_Core.refute_simp (clause :: saved);
            refute mf_unreplayed goal)) ()
    in
      unknown_with "zz_ufp_p has no usable registered" outcome andalso
      not (unknown_with "Exception raised" outcome)
    end
in
  val _ = mf_test "a user clause hiding recursion declines the predicate"
    (fn () => declined ``~zz_ufp_f 0`` andalso declined ``zz_ufp_f 0``)
end

val _ = mf_test "an unrolling of non-monotone cases is not Genuine"
  (fn () =>
    refute mf_num3 ``~zoo_rb_nm 1``
    |> cex_where (fn c => is_quasi c andalso uncertified c))

val _ = mf_test "relation operators are encoded" (fn () =>
  let val cfg = mf_num2 |> upd_binary_ints (SOME false) in
    refute cfg ``~RTC (\x : num. \y : num. x = 0 /\ y = 1) 0 1``
      |> cex_where model_genuine andalso
    refute cfg ``~(inv (\n : num. \b : bool. n = 0 /\ b) T 0 /\
                   (((\b : bool. \n : num. b /\ n = 1) O
                     (\n : num. \b : bool. n = 0 /\ b)) 0 1))``
      |> cex_where model_genuine
  end)

val _ = mf_test "hand-rolled fixed points are recognised" (fn () =>
  let
    val cfg = mf |> upd_timeout 60.0
    fun refuted goal = genuine (refute cfg goal)
    fun holds goal = refute cfg goal == NoCounterexample
    (* A fixed point's predicate argument is a box
       whose card is searched: it is exact, so that "no counterexample" can
       be concluded, only where it is given as the 2^2 functions of bool. *)
    val noise_cfg = cfg |> upd_card
      [(SOME ``:(bool, bool) refute$funbox``, [4]),
       (NONE, List.tabulate (10, fn i => i + 1))]
    fun noise_holds goal = refute noise_cfg goal == NoCounterexample
    (* A box below its exact card first gives an unconfirmed candidate; the
       genuine model follows it. *)
    fun some_genuine (Counterexample cs) = List.exists is_genuine cs
      | some_genuine _ = false
    val (_, text) = capture 2 (fn () => refute (cfg |> upd_quiet false)
                                               ``~ hand_lfp_noise F``)
  in
    refuted ``hand_gfp_and F`` andalso holds ``~hand_gfp_and F`` andalso
    refuted ``hand_lfp_or F`` andalso holds ``~hand_lfp_or F`` andalso
    holds ``hand_lfp_or T`` andalso
    holds ``poly_lfp_top T`` andalso
    holds ``poly_lfp_top ((T, F) : bool # bool)`` andalso
    refuted ``poly_lfp_top T ==> ~ poly_lfp_top ((T, F) : bool # bool)``
    andalso
    noise_holds ``hand_lfp_noise F`` andalso
    noise_holds ``!x. hand_lfp_noise x`` andalso
    some_genuine (refute cfg ``~ hand_lfp_noise F``) andalso
    String.isSubstring "monoton" text andalso
    String.isSubstring "hand_lfp_noise" text
  end)

val _ = mf_test "the model finder leaves the theory untouched" (fn () =>
  let val baseline = footprint () in
    List.all (fn goal => (ignore (refute mf goal); footprint () = baseline))
      [``zoo_wf_lfp n``, ``zoo_nonwf_lfp n``, ``zoo_mutual_lfp n``,
       ``zoo_mutual_nonwf_lfp n``]
  end)

val word_cfg = mf |> upd_timeout 60.0
  |> upd_card [(SOME ``:num``, [8]), (NONE, [1])]

val _ = mf_test "word carriers are exact" (fn () =>
  genuine (refute word_cfg ``!w : 3 word. w = 0w``) andalso
  refute word_cfg ``(w : 2 word) = 0w \/ w = 1w \/ w = 2w \/ w = 3w``
    == NoCounterexample)

val _ = mf_test "word operations are encoded" (fn () =>
  List.all (fn goal => refute word_cfg goal |> cex_where kodkod_genuine)
    [``(w : 3 word) + 1w = w``, ``(w : 3 word) * 2w <> w + w``,
     ``-(w : 3 word) <> 0w - w``, ``(w : 3 word) <+ 0w``,
     ``(4w : 3 word) < 0w ==> F``, ``(w : 3 word) && 0w <> 0w``,
     ``(w : 3 word) << 5 <> 0w``, ``w2n (7w : 3 word) <> 7``])

val carrier = default_config |> quiet |> only [ModelFinder]
  |> upd_timeout 60.0 |> upd_max_threads 1

val _ = mf_test "chars are refuted, and proved on the exact carrier" (fn () =>
  refute carrier ``(c : char) = c'`` |> cex_where (fn c =>
    (case scope_of c ``:char`` of SOME k => k < 256 | NONE => false) andalso
    not (null (#bindings c)) andalso
    List.all (fn (_, v) => String.isPrefix "#\"" (Parse.term_to_string v))
      (#bindings c)) andalso
  refute carrier ``STRCAT s "a" = s`` |> cex_where kodkod_genuine andalso
  List.all (fn goal => refute carrier goal |> cex_where kodkod_genuine)
    [``CHR 1 = CHR 2``, ``ORD (CHR 1) <> 1``, ``char_lt (CHR 2) (CHR 1)``,
     ``char_ge (CHR 1) (CHR 2)``] andalso
  List.all (fn goal => refute carrier goal == NoCounterexample)
    [``char_lt (CHR 1) (CHR 2)``, ``char_le (c : char) c``])

val _ = mf_test "typedefs over num are refuted" (fn () =>
  refute carrier ``(a : zoo_four) = b`` |> cex_where kodkod_genuine andalso
  refute (carrier |> upd_binary_ints (SOME true)
            |> upd_card [(SOME ``:num``, [4]), (NONE, [3])])
         ``(a : zoo_three) = b``
  |> cex_where (fn c =>
       not (null (#bindings c)) andalso
       List.all (fn (_, v) =>
         let val text = Parse.term_to_string v in
           String.isSubstring "zoo_three_abs" text andalso
           not (String.isSubstring "refute$" text)
         end) (#bindings c)) andalso
  (* The bound 3 is above the three-valued
     carrier, so it compares above every value there and the typedef's
     membership holds of them: a model, not an unknown. *)
  refute (carrier |> upd_binary_ints (SOME true)
            |> upd_card [(SOME ``:num``, [3]), (NONE, [3])])
         ``(a : zoo_three) = b``
  |> cex_where (fn c =>
       kodkod_genuine c andalso not (null (#bindings c)) andalso
       List.all (fn (_, v) =>
         String.isSubstring "zoo_three_abs" (Parse.term_to_string v))
         (#bindings c)))

val _ = mf_test "a typedef stated as two halves is harvested" (fn () =>
  refute carrier ``(a : refute_harvest_split) = b`` |> cex_where kodkod_genuine
  andalso
  let
    val outcome =
      refute (carrier |> upd_card [(SOME ``:refute_harvest_split``, [2]),
                                   (NONE, [1, 2, 3, 4])])
             ``refute_harvest_split_home_abs
                 (refute_harvest_split_home_rep a) = a``
  in
    not (genuine outcome) andalso
    (not (is_unknown outcome) orelse
     (bounds_clean outcome andalso
      unknown_with "card refute_harvest_split = 2" outcome))
  end)

val _ = mf_test "a partial card row keeps the other defaults" (fn () =>
  refute (carrier |> upd_card [(SOME ``:num``, [4])])
         ``(n : num) = 0 /\ (b : bool)``
  |> cex_where (fn c => scope_of c ``:num`` = SOME 4) andalso
  is_cex (refute (carrier |> upd_card [(SOME ``:char``, [2])])
                 ``(c : char) = c'``))

val _ = mf_test "genuine_only keeps a certified model" (fn () =>
  refute (mf |> upd_genuine_only true |> upd_card [(NONE, [1])])
         ``!b : bool. b``
  |> cex_where (fn c => is_genuine c andalso certifies ``!b : bool. b`` c))

val _ = mf_test "proper-subset typedefs have countermodels" (fn () =>
  (register_typedef {ty = ``:zoo_three``, abs = ``zoo_three_abs``,
                     rep = ``zoo_three_rep``, absrep_thms = [zoo_three_absrep]};
   is_cex (refute mf ``zoo_three_abs (zoo_three_rep x) = (y : zoo_three)``)))

val _ = mf_test "a quasi-genuine model survives max_potential 0" (fn () =>
  refute (mf |> upd_wf [(NONE, SOME true)] |> upd_max_potential 0)
         ``zoo_wf_lfp n ==> n = 0`` |> cex_where is_quasi)

val _ = mf_test "NoCounterexample is a whole-space claim" (fn () =>
  let val cfg = mf |> upd_timeout 20.0 in
    (let val outcome = refute (cfg |> upd_card [(NONE, [1])]) ``(x : 'a) = y``
     in bounds_clean outcome andalso unknown_with "searched up to size" outcome
     end) andalso
    is_cex (refute cfg ``(x : 'a) = y``) andalso
    refute cfg ``(SND (SND p, FST p), FST (SND p, FST p)) = (p : num # bool)``
      == NoCounterexample andalso
    refute (cfg |> upd_card [(NONE, [3])])
           ``(x : rg_enum) = RGRed \/ x = RGGreen \/ x = RGBlue``
      == NoCounterexample andalso
    is_unknown (refute (cfg |> upd_card [(SOME ``:rg_enum``, [3, 1]),
                                         (SOME ``:rg_triad``, [1, 3]),
                                         (NONE, [1, 1])]
                          |> upd_mono [(SOME ``:rg_enum``, SOME true),
                                       (SOME ``:rg_triad``, SOME true),
                                       (NONE, NONE)])
                       ``(a1 : rg_enum) = a2 \/ a1 = a3 \/ a2 = a3 \/
                         (b1 : rg_triad) = b2 \/ b1 = b3 \/ b2 = b3``)
    andalso
    (case refute (cfg |> upd_falsify false) ``T`` of
         Model (_ :: _) => true
       | _ => false) andalso
    refute (cfg |> upd_falsify false) ``F`` == NoModel andalso
    bounds_clean (refute (cfg |> upd_card [(NONE, [3])])
      ``($@ (\x : rg_enum. x = RGRed) = RGRed) \/
        ($@ (\x : rg_enum. x = RGRed) = RGGreen) \/
        ($@ (\x : rg_enum. x = RGRed) = RGBlue)``)
  end)

val _ = mf_test "NoCounterexample preempts an auxiliary model search"
  (fn () =>
    refute (mf |> only [Exhaustive, ModelFinder] |> upd_falsify false) ``T``
    == NoCounterexample)

val _ = mf_test "well-foundedness over infinite types is only Potential"
  (fn () =>
    refute (mf |> upd_timeout 20.0 |> upd_card [(SOME ``:num``, [3]),
                                                 (NONE, [1, 2, 3])]
              |> upd_max_potential 1)
           ``WF (R : num -> num -> bool) ==> transitive R``
    |> single_cex_where is_potential)

(* Kodkodi's built-in SAT4J does not find this witness within the budget,
   so the check needs an external solver. *)
val long_sorted = "a long sorted list has a certified witness"

val _ =
  case List.find external_sat_ready external_sat_solvers of
      NONE => skip long_sorted "no external SAT solver configured"
    | SOME (solver, _, _) =>
        mf_test long_sorted (fn () =>
          refute (mf_wide |> upd_timeout 60.0 |> upd_sat_solver solver)
            ``mf_wf_sortedp (xs : num list) ==> LENGTH xs <= 8``
          |> single_cex_where
               (fn c => is_genuine c andalso Option.isSome (#cert c)))

val _ = mf_test "true set and recursion facts are bounds-clean" (fn () =>
  let val cfg = mf |> upd_timeout 30.0 in
    List.all (fn goal =>
      let val outcome = refute cfg goal in
        bounds_clean outcome andalso unknown_with "card num list" outcome
      end)
      [``SUM_IMAGE (\e:num. e) ({0; 1; 2} : num set) = 3``,
       ``SUM_SET ({0; 1; 2} : num set) = 3``] andalso
    bounds_clean (refute cfg ``x <> y ==> CARD {x; y} = 2``) andalso
    bounds_clean (refute (cfg |> upd_user_axioms (SOME false)
                            |> upd_timeout 90.0 |> upd_card [(NONE, [1, 2, 3])])
      ``WFREC ($< : num -> num -> bool)
          (\f n. if n = 0 then [] else (n - 1) :: f (n - 1)) 1 = [0]``)
  end)

(* A cycle through a [wf_wfrec'] copy has no
   recursion evidence: a copy can capture a call of [wf_wfrec'] at other
   arguments, so its equation need not have one solution. *)
local
  val cfg = mf |> upd_binary_ints (SOME false) |> upd_timeout 60.0
    |> upd_card [(NONE, [1, 2, 3, 4])]
  fun capture k = ``refute$wf_wfrec' (\a b : bool. F)
      (\k x. if (!r h. refute$wf_wfrec' r h x = 0n) then 0n else 1n) T
      <> ^k``
  fun no_evidence outcome =
    cex_where (circular_reason "wf_wfrec'") outcome andalso
    solver_ran outcome
in
  val _ = mf_test "WFREC over a decided relation has no evidence" (fn () =>
    let
      fun wfrec k = ``!x:bool. WFREC (\x y. (x = F) /\ (y = T))
                        (\f (b:bool). if b then (1:num) + f F else 0) x <> ^k``
    in
      no_evidence (refute cfg (wfrec ``1 : num``)) andalso
      is_unknown (refute cfg (wfrec ``2 : num``))
    end)
  (* "a specialized copy keeps calls with other fixed arguments" runs this
     capture through [WFREC] *)
  val _ = mf_test "a goal calling wf_wfrec' itself is refused" (fn () =>
    unknown_with "refute name in user goal: wf_wfrec'"
      (refute (cfg |> upd_certify false) (capture ``0n``)))
end

val _ = mf_test "a proposition and its negation are never both certified"
  (fn () =>
    let
      val cfg = mf |> upd_binary_ints (SOME false) |> upd_timeout 90.0
        |> upd_card [(NONE, [1, 2, 3])]
      val goal = ``WFREC (\x y:bool. T) (\f (b:bool). ~ f b) T``
      fun finished outcome =
        not (is_unknown outcome) orelse
        (bounds_clean outcome andalso unknown_with "card bool itself" outcome)
      val pos = refute cfg goal
      val neg = refute cfg (boolSyntax.mk_neg goal)
    in
      finished pos andalso finished neg andalso
      not (pos == NoCounterexample andalso neg == NoCounterexample) andalso
      refute cfg ``~WF (\(x:bool) y. T)`` == NoCounterexample
    end)

val _ = mf_test "Hilbert choice is guarded by scope" (fn () =>
  let
    val cfg = mf |> upd_timeout 30.0
    val choice = cfg
      |> upd_card [(SOME ``:num``, [2]), (NONE, [1, 2, 3, 4, 5, 6])]
      |> upd_max_potential 1 |> upd_binary_ints (SOME false)
  in
    refute cfg ``CARD ({} : 'a set) = 1`` |> single_cex_where is_genuine
    andalso
    refute choice ``($@ (\j : num. j < 3 /\ j > 3)) <> 0``
      |> single_cex_where is_genuine andalso
    bounds_clean (refute choice ``($@ (\j : num. j = 2 \/ j = 3)) <> 0``)
    andalso
    not (genuine (refute (cfg |> upd_card [(NONE, [3])])
                         ``!z. ((\g. g (\x. x > z /\ x <= SUC z)) $@) <> 0``))
  end)

(* A Boolean [if] is read as a conditional, not through [COND_DEF]'s
   choice term, which let the true [bif_pick] goal come back Potential
   within 20 seconds.  Agreeing branches decide an unknown condition's
   [if], and a Boolean [if] or [$@] works at every polarity. *)
local
  val _ = Datatype.Datatype `bif_opc = BifA | BifB | BifC | BifD | BifE | BifF
                                     | BifG`
  val _ = TotalDefn.Define
    `bif_pick c (i : num) =
       if (c = BifA \/ c = BifB) /\ i = 0 then F else i = 1`
  val _ = TotalDefn.Define
    `bif_apply3 (f : bool -> bool -> bool -> bool) a b c = f a b c`
  val _ = TotalDefn.Define
    `bif_agree (l : num list) n = if LENGTH l > n then F else F`
  val _ = TotalDefn.Define
    `bif_and n = ((if n + 1 < 2 then T else F) /\ n = 0)`
in
val _ = mf_test "a Boolean if is read directly" (fn () =>
  (fn outcome => not (potential outcome) andalso sound_and_solved outcome)
    (refute (mf |> upd_timeout 20.0) ``c = BifB ==> ~bif_pick c 0``) andalso
  List.all (genuine o refute mf_short)
    [``c = BifC ==> ~bif_pick c 1``,
     ``bif_apply3 COND F x y = x``,
     ``!l1 l2. LENGTH l1 = LENGTH l2 ==> MAP2 (COND F) l1 l2 = l1``,
     ``bif_agree l 7``,
     ``bif_and n ==> n = 1``,
     ``($@ (\b:bool. T)) /\ ~($@ (\b:bool. T))``] andalso
  List.all (fn goal => refute mf_short goal == NoCounterexample)
    [``bif_apply3 COND T x y = x``,
     ``($@ (\b:bool. T)) \/ ~($@ (\b:bool. T))``] andalso
  List.all (sound_and_solved o refute (mf_short |> upd_max_potential 0))
    [``!l1 l2. LENGTH l1 = LENGTH l2 ==> MAP2 (COND T) l1 l2 = l1``,
     ``!n. (@b. if n + 1 < 2 then b else ~b) ==> n < 5``,
     ``bif_and n ==> n = 0``])
end

val _ = mf_test "finite maps have models" (fn () =>
  refute mf flookup_goal |> genuine_certified andalso
  refute mf_wide ``FLOOKUP (fm : bool |-> bool) x = SOME v ==> x IN FDOM fm``
    == NoCounterexample andalso
  refute mf ``FLOOKUP (fm : bool # bool |-> num) (T,T) = SOME 5``
  |> cex_where (fn c =>
       is_genuine c andalso
       (case #bindings c of
            [(_, value)] =>
              finite_mapSyntax.is_fempty
                (#1 (finite_mapSyntax.strip_fupdate value)) andalso
              List.exists (fn (lhs, recorded) =>
                finite_mapSyntax.is_flookup lhs andalso
                let
                  val key = #2 (finite_mapSyntax.dest_flookup lhs)
                  val thm = computeLib.EVAL_CONV
                              (finite_mapSyntax.mk_flookup (value, key))
                in
                  Term.aconv (boolSyntax.rhs (Thm.concl thm)) recorded
                end) (#evals c)
          | _ => false)))

(* A finite map inside another value, or inside a finite map, replays as
   a literal too. *)
val _ = mf_test "finite maps reach replay" (fn () =>
  List.all (fn goal => refute mf goal |> cex_where (certifies goal))
    [``!(l : (num |-> num) list). l <> [] ==> FDOM (HD l) = {}``,
     ``!(fm : num |-> (num |-> num)). FDOM fm = {}``] andalso
  List.all (sound_and_solved o refute (mf_short |> upd_card [(NONE, [3])]))
    [``!(fm : num |-> num) k v. FLOOKUP (fm |+ (k, v)) k = SOME v``,
     ``!(fm : num |-> (num |-> num)) k.
         k IN FDOM fm ==> ?m. FLOOKUP fm k = SOME m``])

(* Replay empties a map's unspecified base, a choice of its own when the
   scope leaves keys out; over [bool] every key has a row, so it is not. *)
val _ = mf_test "only a map with keys outside the scope is completed by replay"
  (fn () =>
    let
      fun completions goal =
        let
          val (_, text) = capture 2 (fn () =>
            refute (mf |> upd_quiet false) goal)
        in
          List.mapPartial (fn line =>
            if String.isSubstring "Refute model replay attempts: " line
            then SOME (String.isSubstring "completed=true" line)
            else NONE) (String.tokens (fn c => c = #"\n") text)
        end
      fun all_are value goal =
        case completions goal of
            [] => false
          | flags => List.all (fn flag => flag = value) flags
    in
      all_are false ``FLOOKUP (fm : bool |-> num) T = SOME 5`` andalso
      all_are true flookup_goal
    end)

(* ['a] occurs in no type the scope sizes, ['b] only inside the map's
   range: both are certified at as many values as the model has atoms. *)
val _ = mf_test "type variables the scope leaves out are certified" (fn () =>
  refute mf ``!(m : num |-> 'b list) (e : 'a). K (FLOOKUP m 0 = NONE) e``
  |> genuine_certified)

(* Before every variable of the closure has its value, evaluating the whole
   formula meets the recursion on a variable and spends replay's deadline;
   skipping it leaves the time to the per-variable search that certifies. *)
val rf_two_def = TotalDefn.Define
  `rf_two (f : bool -> bool -> bool) (n : num) =
     if n = 0 then f T T else rf_two f (n - 1)`
val _ = mf_test "a variable without a value skips whole-formula replay"
  (fn () =>
    refute mf ``!p. rf_two (FST p) (SND p) = FST p F T``
    |> genuine_certified)

(* The certification view completes an unspecified map with [FEMPTY]; if
   that choice makes the goal true, the model stays, uncertified.  Without
   a completion the same replay refutes the model, which is counted only
   if the encoding rated it Genuine. *)
val _ = test "a map completed by replay that evaluates true keeps the model"
  (fn () =>
    let
      val m = ``m : num |-> num``
      val cex =
        {backend = "kodkod", substrate = "kodkod", certainty = Genuine,
         bindings = [], evals = [], cert = NONE, scope = SOME [],
         model = NONE, stats = []}
      val model =
        {bindings = [(m, ``FEMPTY : num |-> num``)], evals = [],
         skolems = [], consts = [], types = [], codatatypes_ok = true}
      fun certify_rated sound genuine completed =
        Refute_ModelFinder_Model.certify
          {executable = true, original = ``FLOOKUP ^m 0 = NONE``,
           eval_terms = [], reconstruction = model, certification = model,
           replay_sidecar = {holes = [], completed = completed},
           replay_hints = [], cex = cex, sound = sound,
           genuine_means_genuine = genuine, reasons = [], deadline = NONE}
      fun dropped (sound, genuine) =
        case certify_rated sound genuine false of
            Refute_ModelFinder_Model.Drop => true
          | Refute_ModelFinder_Model.Keep _ => false
      val refuted = refuted_models ()
    in
      (case certify_rated true true true of
           Refute_ModelFinder_Model.Keep c => is_genuine c andalso
                                              uncertified c
         | Refute_ModelFinder_Model.Drop => false) andalso
      List.all dropped [(false, true), (true, false)] andalso
      refuted_models () = refuted andalso
      dropped (true, true) andalso
      refuted_models () = refuted + 1
    end)

val _ = mf_test "finite-map application off the domain is unspecified"
  (fn () =>
    List.all (fn goal => refute mf goal =/= NoCounterexample)
      [``(FEMPTY : bool |-> bool) ' T = ARB``,
       ``((FEMPTY : bool |-> bool) |+ (F,T)) ' T = ARB``,
       ``!k. k NOTIN FDOM (fm : bool |-> bool) ==> fm ' k = ARB``] andalso
    List.all (fn goal => refute mf_wide goal == NoCounterexample)
      [``!x. x NOTIN FDOM (fm : bool |-> bool) ==>
             fm ' x = (FEMPTY : bool |-> bool) ' x``,
       ``FLOOKUP (fm1 : bool |-> bool) = FLOOKUP fm2 ==> fm1 = fm2``,
       ``FDOM (FEMPTY : bool |-> bool) = {}``,
       ``FDOM ((fm : bool |-> bool) |+ (T,F)) = T INSERT FDOM fm``,
       ``FLOOKUP (fm : bool |-> bool) x = SOME v ==> fm ' x = v``])

val _ = mf_test "function composition is not refuted" (fn () =>
  not_refuted (refute (mf |> upd_user_axioms (SOME false) |> upd_timeout 90.0
                         |> upd_card [(NONE, [1, 2])])
                      ``((Fn : (bool -> num) -> num) o
                         (g : bool -> bool -> num)) x = Fn (g x)``))

val _ = mf_test "rat facts are bounds-relative without a decision" (fn () =>
  bounds_clean (refute (mf |> upd_binary_ints (SOME true) |> upd_bits [4]
                          |> upd_card [(NONE, [1, 2, 3])])
                       ``rat$rat_add x y = rat$rat_add y (x : rat$rat)``))

(* [zoo_shadow]'s restatement calls itself under a lambda binding its own
   formal name.  Reading that argument as static drops it from the call
   under the lambda, leaving [sp1 <=> sp1] and a free specialized constant
   that falsifies this true goal, so models of it are found where there
   should be none.  The goal quantifies nothing and the type is infinite, so
   a clean search is bounds-relative, never [NoCounterexample]; what the
   defect changes is that models exist at all.  Fixed cards keep this under
   a tenth of a second -- the adaptive default never finishes. *)
val _ = mf_test "a shadowed binder is not a static argument" (fn () =>
  bounds_clean (refute (mf |> upd_card [(NONE, [1, 2, 3])])
                       ``zoo_shadow 3``))

(* ------------------------------------------------------------------- *)
(* Registration APIs                                                   *)
(* ------------------------------------------------------------------- *)

val _ = section "registrations"

(* A registration from inside a running call publishes to the call's own
   view as well as the live context; validation there reads other state. *)
val _ = test "a registration made during a Refute call completes" (fn () =>
  let
    fun reregister () =
      register_typedef {ty = ``:zoo_three``, abs = ``zoo_three_abs``,
                        rep = ``zoo_three_rep``,
                        absrep_thms = [zoo_three_absrep]}
    val _ = register_generator ``:rg_reentrant``
      {enumerate = SOME (fn _ => (reregister (); [``RGR0``, ``RGR1``])),
       random = NONE}
  in
    is_cex (refute exhaustive ``(r : rg_reentrant) = RGR0``)
  end)

(* In a registration context: a caller's description of a built-in
   codatatype, even one naming its own constructors, would take guarded
   corecursion away from every later test. *)
val _ = test "codatatype registrations are validated" (fn () =>
  registration_context (fn () =>
  let
    fun llist constructors = register_codatatype
      {tyop = {Thy = "llist", Tyop = "llist"},
       case_const = ``llist$llist_CASE``, constructors = constructors,
       witness = NONE}
    val ret = ``itree$Ret``
    val result_args = #Args (Type.dest_thy_type
      (#2 (boolSyntax.strip_fun (Term.type_of ret))))
    val duplicate_ret = Term.inst
      [{redex = List.nth (result_args, 1), residue = hd result_args}] ret
    fun itree constructors = register_codatatype
      {tyop = {Thy = "itree", Tyop = "itree"},
       case_const = ``itree$itree_CASE``, constructors = constructors,
       witness = NONE}
  in
    accepted (fn () => llist [``llist$LNIL``, ``llist$LCONS``]) andalso
    accepted (fn () => register_codatatype
      {tyop = {Thy = "lbtree", Tyop = "lbtree"},
       case_const = ``lbtree$lbtree_case``,
       constructors = [``lbtree$Lf``, ``lbtree$Nd``], witness = NONE}) andalso
    rejected (fn () => llist []) andalso
    rejected (fn () => llist [``llist$LNIL``, ``llist$LNIL``]) andalso
    rejected (fn () => llist [``llist$LNIL``, ``list$NIL``]) andalso
    rejected (fn () => llist [``llist$LNIL``,
                              Term.mk_var ("fake_cons",
                                           Term.type_of ``llist$LCONS``)])
    andalso
    rejected (fn () => register_codatatype
      {tyop = {Thy = "num", Tyop = "num"}, case_const = ``llist$llist_CASE``,
       constructors = [``llist$LNIL``, ``llist$LCONS``], witness = NONE})
    andalso
    rejected (fn () => register_codatatype
      {tyop = {Thy = "min", Tyop = "bool"}, case_const = ``COND``,
       constructors = [``T``, ``F``], witness = NONE}) andalso
    rejected (fn () => register_codatatype
      {tyop = {Thy = "llist", Tyop = "llist"}, case_const = ``list$list_CASE``,
       constructors = [``llist$LNIL``, ``llist$LCONS``], witness = NONE})
    andalso
    rejected (fn () => register_codatatype
      {tyop = {Thy = "lbtree", Tyop = "lbtree"},
       case_const = ``lbtree$lbtree_case``,
       constructors = [``lbtree$Nd``, ``lbtree$Lf``], witness = NONE})
    andalso
    rejected (fn () => itree [duplicate_ret, ``itree$Div``, ``itree$Vis``])
    andalso
    rejected_with "constructor result has the wrong type operator" (fn () =>
      register_codatatype
        {tyop = {Thy = "refuteTableZoo", Tyop = "zoo_nat0"},
         case_const = ``zoo_nat0_CASE``,
         constructors = [``ZooZero``, ``combin$I : zoo_nat0 -> zoo_nat0``],
         witness = NONE}) andalso
    rejected_with
      "constructor is not one of the type's known datatype constructors"
      (fn () => register_codatatype
        {tyop = {Thy = "refuteTableZoo", Tyop = "zoo_nat0"},
         case_const = ``zoo_nat0_CASE``,
         constructors = [``ZooZero``, ``zoo_id``], witness = NONE})
  end))

val _ = test "codatatype witnesses are validated" (fn () =>
  let
    fun stream witness = register_codatatype
      {tyop = {Thy = "refuteTableZoo", Tyop = "zoo_stream"},
       case_const = ``zoo_stream_CASE``, constructors = [``zoo_scons``],
       witness = witness}
    fun nat0 witness = register_codatatype
      {tyop = {Thy = "refuteTableZoo", Tyop = "zoo_nat0"},
       case_const = ``zoo_nat0_CASE``,
       constructors = [``ZooZero``, ``ZooSucc``], witness = witness}
    val non_equation = Thm.EXISTS (``?x:bool. x``, ``T``) boolTheory.TRUTH
    val neither_side = Thm.EXISTS (``?x:'a. (x = x) = T``, ``ARB : 'a``)
      (Drule.EQT_INTRO (Thm.REFL ``ARB : 'a``))
    val abstraction = Thm.EXISTS (``?x:'a. x = (\y:'a. y) x``, ``ARB : 'a``)
      (Thm.SYM (Thm.BETA_CONV ``(\y:'a. y) (ARB : 'a)``))
  in
    accepted (fn () => stream NONE) andalso
    accepted (fn () => stream (SOME zoo_stream_witness)) andalso
    accepted (fn () => stream (SOME zoo_stream_instance_witness)) andalso
    accepted (fn () => stream (SOME zoo_stream_nested_witness)) andalso
    rejected_with "witness theorem has hypotheses" (fn () =>
      stream (SOME (Drule.ADD_ASSUM boolSyntax.T zoo_stream_witness)))
    andalso
    rejected_with "witness head is not one of the registration's constructors"
      (fn () => stream (SOME zoo_stream_non_constructor_witness)) andalso
    rejected_with "witness head is not one of the registration's constructors"
      (fn () => nat0 (SOME zoo_stream_witness)) andalso
    rejected_with "witness must be ?x. <equation>"
      (fn () => stream (SOME boolTheory.TRUTH)) andalso
    rejected_with "witness body must be an equation"
      (fn () => stream (SOME non_equation)) andalso
    rejected_with "witness equation must equate the bound variable with a \
                  \constructor application"
      (fn () => stream (SOME neither_side)) andalso
    rejected_with "witness equation's other side must be a constructor \
                  \application"
      (fn () => stream (SOME abstraction)) andalso
    rejected_with "no argument on the witness's constructor spine is the \
                  \bound variable itself"
      (fn () => register_codatatype
        {tyop = {Thy = "list", Tyop = "list"}, case_const = ``list$list_CASE``,
         constructors = [``list$NIL``, ``list$CONS``],
         witness = SOME zoo_list_free_occurrence_witness}) andalso
    rejected_with "constructor result has the wrong type operator" (fn () =>
      register_codatatype
        {tyop = {Thy = "refuteTableZoo", Tyop = "zoo_nat0"},
         case_const = ``zoo_nat0_CASE``,
         constructors = [``ZooZero``, ``combin$I : zoo_nat0 -> zoo_nat0``],
         witness = SOME zoo_nat0_instance_impostor_witness})
  end)

val _ = test "typedef and quotient registrations are validated" (fn () =>
  let
    fun three thms = register_typedef
      {ty = ``:zoo_three``, abs = ``zoo_three_abs``, rep = ``zoo_three_rep``,
       absrep_thms = thms}
    val split_ty = ``:refute_harvest_split``
    val split_abs = ``refute_harvest_split_home_abs``
    val split_rep = ``refute_harvest_split_home_rep``
    val half1 = refuteHarvestTypeTheory.refute_harvest_split_home_absrep_1
    val half2 = refuteHarvestTypeTheory.refute_harvest_split_home_absrep_2
    fun split thms = register_typedef
      {ty = split_ty, abs = split_abs, rep = split_rep, absrep_thms = thms}
  in
    accepted (fn () => three [zoo_three_absrep]) andalso
    accepted (fn () => register_typedef
      {ty = ``:zoo_univ``, abs = ``zoo_univ_abs``, rep = ``zoo_univ_rep``,
       absrep_thms = [zoo_univ_absrep]}) andalso
    rejected (fn () => three [boolTheory.TRUTH]) andalso
    rejected (fn () => register_quotient
      {qty = ``:zoo_three``, rty = ``:num``, abs = ``zoo_three_abs``,
       rep = ``zoo_three_rep``, equiv_thm = boolTheory.TRUTH}) andalso
    rejected (fn () => register_quotient
      {qty = ``:rat``, rty = ``:frac``, abs = ``rat$abs_rat``,
       rep = ``rat$rep_rat``, equiv_thm = ratTheory.RAT_EQUIV}) andalso
    rejected (fn () => register_typedef
      {ty = ``:rat``, abs = ``rat$abs_rat``, rep = ``rat$rep_rat``,
       absrep_thms = [boolTheory.TRUTH]}) andalso
    accepted (fn () => split [Thm.CONJ half1 half2]) andalso
    accepted (fn () => split [half1, half2]) andalso
    accepted (fn () => split [half2, half1]) andalso
    rejected (fn () => split []) andalso
    rejected (fn () => split [half1, half1]) andalso
    rejected (fn () => split [half1, Thm.CONJUNCT2 zoo_three_absrep])
  end)

val _ = test "frac registrations" (fn () =>
  Option.isSome (lookup_term_postprocessor ``:real``) andalso
  rejected (fn () => register_frac_type
    {tyop = {Thy = "rat", Tyop = "rat"},
     ersatz = [{original = {Thy = "rat", Name = "rat_add"},
                replacement = {Thy = "refute", Name = "plus_frac"}},
               {original = {Thy = "rat", Name = "rat_add"},
                replacement = {Thy = "refute", Name = "times_frac"}}]}))

(* fmap's built-in encoding is a classification like any registration. *)
val _ = test "fmap's built-in classification refuses a typedef" (fn () =>
  rejected_with "type operator already has an incompatible classification"
    (fn () => register_typedef
      {ty = ``:('a, 'b) fmap``, abs = ``finite_map$fmap_ABS``,
       rep = ``finite_map$fmap_REP``,
       absrep_thms = [finite_mapTheory.fmap_ISO_DEF]}))

val _ = test "an empty custom generator is refused" (fn () =>
  (register_generator ``:ind`` {enumerate = NONE, random = NONE}; false)
  handle Fail _ => true)

val _ = test "harvest_registrations reaches beyond a type's home theory"
  (fn () =>
  let
    val result = harvest_registrations ()
    val repeat = harvest_registrations ()
    val hreal = Type.mk_thy_type {Thy = "hreal", Tyop = "hreal", Args = []}
    val deep = Type.mk_thy_type
      {Thy = "refuteHarvestType", Tyop = "refute_harvest_deep", Args = []}
    fun found ty =
      List.exists (fn t => Type.compare (t, ty) = EQUAL) (#typedefs result)
  in
    found hreal andalso found deep andalso
    not (null (#theories_scanned result)) andalso
    null (#typedefs repeat) andalso null (#quotients repeat)
  end)

val _ = test "term postprocessors compose general to specific" (fn () =>
  let
    val trace = ref ([] : string list)
    fun record label term = (trace := !trace @ [label]; term)
    val _ = Datatype.Datatype `rg_unpostprocessed = RGUnpostprocessed`
  in
    not (Option.isSome (lookup_term_postprocessor ``:rg_unpostprocessed``))
    andalso
    (register_term_postprocessor ``:num list`` (record "specific-old");
     register_term_postprocessor ``:'a`` (record "general");
     register_term_postprocessor ``:'a list`` (record "list-old");
     register_term_postprocessor ``:'b list`` (record "list-new");
     register_term_postprocessor ``:num list`` (record "specific-new");
     case lookup_term_postprocessor ``:num list`` of
         SOME p => (ignore (p ``[] : num list``);
                    !trace = ["general", "list-new", "specific-new"])
       | NONE => false) andalso
    (register_term_postprocessor ``:num`` (fn _ => boolSyntax.T);
     case lookup_term_postprocessor ``:num`` of
         SOME p => Term.aconv (p ``3 : num``) ``3 : num``
       | NONE => false) andalso
    (register_term_postprocessor ``:bool`` (fn _ => raise Fail "display");
     case lookup_term_postprocessor ``:bool`` of
         SOME p => Term.aconv (p ``T``) ``T``
       | NONE => false)
  end)

(* ------------------------------------------------------------------- *)
(* Level 2: quickcheck conformance across substrates                    *)
(* ------------------------------------------------------------------- *)

val _ = level2_section "level 2: quickcheck conformance"

fun level2 name pred = if selftest_level >= 2 then test name pred else ()

val conformance = default_config |> quiet |> upd_timeout 300.0
  |> upd_iterations 100 |> upd_size 4 |> upd_max_counterexamples 1
  |> upd_sequential true

val strategies =
  (Only [Exhaustive], conformance) ::
  List.map (fn s => (Only [Random], conformance |> upd_seed (SOME s)))
    [1, 2, 3]

fun agrees (Counterexample (c1 :: _)) (Counterexample (c2 :: _)) =
      same_bindings c1 c2
  | agrees (Unknown r1) (Unknown r2) = r1 = r2
  | agrees NoCounterexample NoCounterexample = true
  | agrees _ _ = false

fun expectation_holds ExpectGenuine outcome =
      outcome |> cex_where (fn c => is_genuine c andalso
                                     Option.isSome (#cert c) andalso
                                     tag_clean (valOf (#cert c)))
  | expectation_holds ExpectNone outcome = not (is_cex outcome)
  | expectation_holds ExpectUnknown outcome = is_unknown outcome
  | expectation_holds _ _ = false

fun substrate_declines backend substrate text outcome =
  case outcome of
      Unknown reasons =>
        List.exists (String.isPrefix (backend ^ ": " ^ text)) reasons
    | _ => false

fun conformance_row (goal, expect, inapplicable, adjust) =
  List.all (fn (search, cfg) =>
    let
      val cfg = adjust cfg |> upd_search search
      val backend = case search of Only [Random] => "random" | _ => "exhaustive"
      val compute = refute (cfg |> upd_substrate Compute) goal
      fun conforms substrate =
        case List.find (fn (s, _) => s = substrate) inapplicable of
            SOME (_, text) =>
              substrate_declines backend substrate text
                (refute (cfg |> upd_substrate substrate) goal)
          | NONE =>
              agrees compute (refute (cfg |> upd_substrate substrate) goal)
    in
      expectation_holds expect compute andalso conforms NativeSML
    end) strategies

val conformance_rows = [
  (``(!n : num. n < 3 ==> n * n < 4) <=> T``, ExpectGenuine, [], I),
  (``(!n : num. 2 <= n /\ n < 5 ==> n * n < 10) <=> T``, ExpectGenuine, [], I),
  (``REVERSE (xs : num list) = xs``, ExpectGenuine, [], I),
  (``(x : num) - y + y = x``, ExpectGenuine, [], I),
  (``REVERSE (xs : num list ++ ys) = REVERSE xs ++ REVERSE ys``,
   ExpectGenuine, [], I),
  (``ALL_DISTINCT (xs : num list ++ ys) <=>
     ALL_DISTINCT xs /\ ALL_DISTINCT ys``, ExpectGenuine, [], I),
  (``nub (xs : num list ++ ys) = nub xs ++ nub ys``, ExpectGenuine, [], I),
  (``~((x : int) = x)``, ExpectGenuine, [], I),
  (``SORTED $= (xs : num list) ==> SORTED $= (x :: xs)``, ExpectGenuine, [], I),
  (``(m : num -> num option) k = SOME (v : num) ==> m k = NONE``,
   ExpectGenuine, [], I),
  (``(xs : 'a list) = ys``, ExpectGenuine, [], I),
  (``(x : 'a) = y``, ExpectGenuine, [], I),
  (``(x : 'a) = y``, ExpectGenuine, [], upd_finite_types false),
  (``(f : refute$rf2 -> refute$rf2) rf2_1 = rf2_1 /\ f rf2_2 = rf2_2 ==> F``,
   ExpectGenuine, [], I),
  (``(b : bool)``, ExpectGenuine, [], I),
  (``w2n ((a : word8) + b) = w2n a + w2n b``, ExpectGenuine, [], I),
  (``!w : word64. w = 0w``, ExpectGenuine, [], I),
  (``!n : num. n <> 2``, ExpectGenuine, [], I),
  (``!c : char. c <> #"a"``, ExpectGenuine, [], I),
  (``!s : string. s <> "x"``, ExpectGenuine, [], I),
  (``MAP SUC (xs : num list) = xs``, ExpectGenuine, [], I),
  (``FILTER ($= 0) (xs : num list) = xs``, ExpectGenuine, [], I),
  (``MAP (f : refute$rf2 -> bool) [rf2_1; rf2_2] = [T; T]``, ExpectGenuine,
   [], I),
  (``FILTER (p : refute$rf2 -> bool) [rf2_1; rf2_2] = []``, ExpectGenuine,
   [], I),
  (``word_xor (a : word8) b = a``, ExpectGenuine, [], I),
  (``(r : rg_stream_record) = s``, ExpectGenuine, [], I),
  (``rx_rose (t : rg_rose) = 0``, ExpectGenuine, [], I),
  (``HD (xs : num list) = 0``, ExpectGenuine, [], I),
  (``(r : rg_record) = s``, ExpectGenuine,
   [(NativeSML, "custom generator registered for :rg_record")], I),
  (``(x : rg_custom_matrix) = RGCustomA``, ExpectGenuine,
   [(NativeSML, "custom generator registered for :rg_custom_matrix")], I),
  (``(x : rat) = y``, ExpectGenuine,
   [(NativeSML, "custom generator registered for :rat")], I),
  (``(x : real) = y``, ExpectGenuine,
   [(NativeSML, "custom generator registered for :real")], I),
  (``(!n : num. n <= n)``, ExpectUnknown, [], I),
  (``T``, ExpectNone, [], I),
  (``REVERSE (REVERSE [T; F; T]) = [T; F; T]``, ExpectNone, [], I),
  (``(b : bool) \/ ~b``, ExpectNone, [], I),
  (``(x : refute$rf2) = rf2_1 \/ x = rf2_2``, ExpectNone, [], I)]

val _ = level2 "substrates conform on the quickcheck matrix" (fn () =>
  List.all conformance_row conformance_rows)

val _ = level2 "substrates conform on smart-generator goals" (fn () =>
  let
    fun run cfg goal substrate =
      refute (cfg |> upd_certify false |> upd_substrate substrate) goal
    fun all_agree cfg goal check =
      let
        val outcomes = List.map (run cfg goal) [Compute, NativeSML]
      in
        List.all (fn outcome => outcome |> cex_where (fn c =>
                    is_genuine c andalso uncertified c andalso check c))
          outcomes andalso
        List.all (agrees (hd outcomes)) (tl outcomes)
      end
  in
    all_agree (conformance |> only [Exhaustive] |> upd_depth 4 |> upd_size 1)
      ``zoo_sg_linear (n : num) ==> n < 3``
      (fn c => binding_is c ``n : num`` ``3 : num``) andalso
    all_agree (conformance |> only [Exhaustive])
      ``~zoo_sg_bool_duplicate (x : bool) (y, z) ==> (y, z) = (x, x)``
      (fn _ => true)
  end)

val _ = level2 "native and compute agree on datatype goals" (fn () =>
  List.all (fn goal =>
    List.all (fn (search, cfg) =>
      let val cfg = cfg |> upd_search search in
        agrees (refute (cfg |> upd_substrate Compute) goal)
               (refute (cfg |> upd_substrate NativeSML) goal)
      end) strategies)
    [``REVERSE (xs : num list) = xs``, ``(x : refute$rf3) = rf3_1``,
     ``(t : rg_tree) = RGTip n ==> F``])

(* Narrowing acceptance table. *)

val pnf_approx = "PNF testing used an incomplete finite approximation"
val eval_stuck = "evaluation stuck during testing"

fun display_bindings (c : counterexample) =
  String.concatWith "\n"
    (List.map (fn (v, x) => "  " ^ #1 (Term.dest_var v) ^ " = " ^
                            Parse.term_to_string x) (#bindings c))
fun display_evals (c : counterexample) =
  String.concatWith "\n"
    (List.map (fn (lhs, rhs) => "  " ^ Parse.term_to_string lhs ^ " = " ^
                                Parse.term_to_string rhs) (#evals c))

datatype needle = NGenuine of string option * string option
                | NPotential of string * string

fun needle_row (size, goal, verdict) =
  let
    val cfg = narrowing |> upd_substrate NativeSML |> upd_size size
      |> upd_abort_potential (case verdict of NPotential _ => true | _ => false)
    val outcome = refute cfg goal
    fun pinned NONE _ = true
      | pinned (SOME text) actual = text = actual
  in
    outcome |> single_cex_where (fn c =>
      #backend c = "narrowing" andalso #substrate c = "native" andalso
      (case verdict of
           NGenuine (bindings, evals) =>
             certifies goal c andalso pinned bindings (display_bindings c)
             andalso pinned evals (display_evals c)
         | NPotential (reason, bindings) =>
             #certainty c = Potential [reason] andalso uncertified c andalso
             null (#evals c) andalso display_bindings c = bindings))
  end

val genuine_any = NGenuine (NONE, NONE)
fun genuine_bindings text = NGenuine (SOME text, NONE)

val needle_rows = [
  (10, ``(x : int) = y``, genuine_any),
  (10, ``(x : num) = y``, genuine_any),
  (10, ``?y : num. !x. x = y``, NPotential (pnf_approx, "")),
  (10, ``(x : num) > 1 ==> ?y. x < y /\ y <= 1``,
   NPotential (pnf_approx, "  x = 2")),
  (10, ``(x : num) > 2 ==> ?y. x < y /\ y <= 2``,
   NPotential (pnf_approx, "  x = 3")),
  (7, ``!x : num. ?y. x > 3 ==> y < x /\ y > 3``, genuine_bindings "  x = 4"),
  (10, ``~rx_all_distinct (ws : num list) ==>
         ?xs ys zs y. ws = xs ++ [y] ++ ys ++ [y]``,
   NPotential (pnf_approx, "  ws = [1; 1; 0]")),
  (10, ``rx_mem (x : num) xs ==>
         ?ys zs. xs = ys ++ x :: zs /\ ~rx_mem x zs /\ ~rx_mem x ys``,
   NPotential (pnf_approx, "  x = 0\n  xs = [0; 0]")),
  (10, ``(MAP (f : num -> num) xs = y :: ys) =
         (?z zs. xs = (z' : num) :: zs /\ f z = y /\ MAP f zs = ys)``,
   genuine_bindings
     "  f = \206\187x. 0\n  xs = [0]\n  y = 0\n  ys = []\n  z' = 1"),
  (10, ``(a : num) :: xs = ys ++ [a] ==> ?zs. xs = zs ++ [a] /\ ys = a :: zs``,
   genuine_bindings "  a = 0\n  xs = []\n  ys = []"),
  (10, ``REVERSE (xs : num list) = xs``, genuine_bindings "  xs = [1; 0]"),
  (10, ``REVERSE (xs : int list) = xs``, genuine_any),
  (10, ``REVERSE (xs : bool list) = xs``, genuine_any),
  (10, ``MAP (f : bool -> bool) xs = MAP (g : bool -> bool) xs``,
   NGenuine (SOME "  f = \206\187x. T\n  xs = _::_\n  g = \206\187x. F",
             SOME "  MAP f xs = [T]\n  MAP g xs = [F]")),
  (10, ``MAP (f : bool -> bool) xs = MAP f ys ==> xs = ys``, genuine_any),
  (10, ``rx_list_rel (P : bool -> bool -> bool) (REVERSE xs) (REVERSE ys) =
         rx_list_rel P xs (REVERSE ys)``, genuine_any),
  (10, ``MAP (f : bool -> bool) xs =
         (funop : (bool -> bool) -> bool list -> bool list) f xs``,
   NGenuine (SOME "  f = _\n  xs = _::_\n  funop = \206\187x x. []",
             SOME "  MAP f xs = [T]\n  funop f xs = []")),
  (10, ``EVEN (n - 2) ==> EVEN n``, genuine_any),
  (6, ``rx_avl_ordered (RGMKT (x : num) l r h) /\
        rx_avl_height l = rx_avl_height r + 2 ==>
        rx_avl_ordered (rx_avl_l_bal (x, l, r))``, genuine_any),
  (10, ``HD ((xs : num list) ++ ys) = HD ys``,
   genuine_bindings "  xs = [0]\n  ys = [1]"),
  (10, ``LAST ((xs : num list) ++ ys) = LAST xs``,
   genuine_bindings "  xs = [1]\n  ys = [0]"),
  (10, ``(xs : num list) = [] ==> HD xs <> x``,
   NPotential (eval_stuck, "  xs = []\n  x = _")),
  (10, ``(xs : num list) = [] ==> HD xs = x``,
   NPotential (eval_stuck, "  xs = []\n  x = _")),
  (10, ``(xs : num list) = [] ==> HD xs = x ==> x = y``,
   NPotential (eval_stuck, "  xs = []\n  x = _\n  y = _")),
  (10, ``HD ((xs : num list) ++ ys) = (if xs = [] then HD ys else HD xs)``,
   NPotential (eval_stuck, "  xs = []\n  ys = []")),
  (10, ``HD (MAP (f : num -> num) xs) = f (HD xs)``,
   NPotential (eval_stuck, "  f = _\n  xs = []")),
  (1, ``FST (p : bool # bool)``, genuine_bindings "  p = (F,_)"),
  (2, ``(f : bool -> bool) F = f T``,
   NGenuine (SOME ("  f = (\206\187x. T)" ^
                   "\226\166\135T \226\134\166 F\226\166\136"),
             SOME "  f F = T\n  f T = F")),
  (1, ``(f : (bool -> bool) -> bool) (\x. T)``,
   genuine_bindings "  f = \206\187x. F"),
  (2, ``?y : bool. !x : bool. x = y``,
   genuine_bindings "  x = if y then F else T"),
  (2, ``(x : rg_enum) <> RGRed ==>
        ?y : rg_enum. x = RGRed /\ (y = RGGreen \/ y = RGBlue)``,
   genuine_any)]

val _ = level2 "narrowing acceptance table" (fn () =>
  List.all needle_row needle_rows)

val _ = level2 "a stuck existential is only Potential" (fn () =>
  let
    val cfg = narrowing |> upd_substrate NativeSML |> upd_size 2
    (* Not [HD [] = b], which normalization unwinds to [T]. *)
    val goal = ``?b : bool. HD ([] : bool list) = ~b``
    fun stuck outcome =
      outcome |> single_cex_where (fn c =>
        is_potential c andalso uncertified c andalso
        List.exists (String.isSubstring "evaluation stuck")
          (case #certainty c of Potential rs => rs | _ => []))
  in
    stuck (refute (cfg |> upd_abort_potential true) goal) andalso
    stuck (refute (cfg |> upd_abort_potential true |> upd_certify false) goal)
    andalso not (genuine (refute cfg goal))
  end)

(* Corpus: expectations are enforced by refute itself. *)

val corpus_config = default_config |> quiet |> only [Exhaustive]
  |> upd_seed (SOME 1) |> upd_sequential true |> upd_timeout 5.0

fun corpus_row (goal, expect, adjust) =
  (refute (corpus_config |> adjust |> upd_expect expect) goal; true)

val frac_ty = Type.mk_thy_type {Thy = "frac", Tyop = "frac", Args = []}
val frac_goal =
  boolSyntax.mk_eq (Term.mk_var ("x", frac_ty), Term.mk_var ("y", frac_ty))

val _ = level2 "quickcheck corpus" (fn () =>
  List.all corpus_row [
    (``REVERSE (xs : num list) = xs``, ExpectGenuine, I),
    (``(x : num) - y + y = x``, ExpectGenuine, I),
    (``REVERSE (REVERSE [T; F; T]) = [T; F; T]``, ExpectNone, I),
    (``REVERSE (xs : num list ++ ys) = REVERSE xs ++ REVERSE ys``,
     ExpectGenuine, I),
    (``ALL_DISTINCT (xs : num list ++ ys) <=>
       ALL_DISTINCT xs /\ ALL_DISTINCT ys``, ExpectGenuine, I),
    (``nub (xs : num list ++ ys) = nub xs ++ nub ys``, ExpectGenuine, I),
    (``~((x : int) = x)``, ExpectGenuine, I),
    (``SORTED $= (xs : num list) ==> SORTED $= (x :: xs)``, ExpectGenuine, I),
    (``(m1 : num -> num option) k = SOME (v : num) ==> m1 k = NONE``,
     ExpectGenuine, I),
    (``(xs : 'a list) = ys``, ExpectGenuine, I),
    (``(x : 'a) = y``, ExpectGenuine, I),
    (``(x : 'a) = y``, ExpectGenuine, upd_finite_types false),
    (``(f : refute$rf2 -> refute$rf2) rf2_1 = rf2_1 /\ f rf2_2 = rf2_2 ==> F``,
     ExpectGenuine, I),
    (``(b : bool)``, ExpectGenuine, I),
    (``(!n : num. n <= n)``, ExpectUnknown, I),
    (``(r : rg_record) = s``, ExpectGenuine, I),
    (``w2n ((a : bool[8]) + b) = w2n a + w2n b``, ExpectGenuine, I),
    (``(x : real) + y = x``, ExpectGenuine, I),
    (frac_goal, ExpectUnknown, I),
    (``!n : num. n <> 2``, ExpectGenuine, I),
    (``!c : char. c <> #"a"``, ExpectGenuine, I),
    (``!s : string. s <> "x"``, ExpectGenuine, I),
    (``T``, ExpectNone, I),
    (``(b : bool) \/ ~b``, ExpectNone, I),
    (``(x : refute$rf2) = rf2_1 \/ x = rf2_2``, ExpectNone, I),
    (``(x : rg_custom) = RGC0``, ExpectGenuine, I)] andalso
  List.all (fn goal =>
    refute (default_config |> quiet |> upd_search QuickcheckBackends
              |> upd_expect ExpectGenuine) goal |> is_cex)
    [``REVERSE (xs : num list) = xs``, ``(x : num) - y + y = x``,
     ``nub (xs : num list ++ ys) = nub xs ++ nub ys``, ``~((x : int) = x)``]
  andalso
  unknown_with "no generator" (refute corpus_config frac_goal) andalso
  refute corpus_config
    ``(f : refute$rf2 -> refute$rf2) rf2_1 = rf2_1 /\ f rf2_2 = rf2_2 ==> F``
  |> cex_where (fn c => List.exists (fn (_, v) =>
       not (null (#1 (combinSyntax.strip_update v)))) (#bindings c)) andalso
  List.all (fn goal =>
    agrees (refute (corpus_config |> only [Exhaustive, Random]) goal)
           (refute (corpus_config |> only [Exhaustive, Random]
                      |> upd_sequential false) goal))
    [``(x : num) - y + y = x``, ``(!b : bool. b \/ ~b)``])

(* ------------------------------------------------------------------- *)
(* Level 2: model finder acceptance                                     *)
(* ------------------------------------------------------------------- *)

val _ = level2_section "level 2: model finder acceptance"

fun mf_level2 name pred =
  if selftest_level >= 2 then mf_test name pred else ()

datatype cert_pin = CSome | CNone | CAny
datatype verdict = V of expectation | GenuineOrPotential

fun cert_pin_holds CAny _ = true
  | cert_pin_holds pin (Counterexample (c :: _)) =
      is_potential c orelse
      (is_genuine c andalso
       (case (pin, #cert c) of
            (CSome, SOME thm) => tag_clean thm
          | (CNone, NONE) => true
          | _ => false))
  | cert_pin_holds _ _ = false

fun mf_row group configure (name, goal, adjust, verdict, pin) =
  mf_level2 (group ^ ": " ^ name) (fn () =>
    let
      val cfg = mf |> configure |> adjust
      val outcome =
        case verdict of
            V expect => refute (cfg |> upd_expect expect) goal
          | GenuineOrPotential =>
              refute cfg goal |> (fn outcome =>
                if outcome |> cex_where (fn c => is_genuine c orelse
                                                  is_potential c)
                then outcome else raise Fail "neither Genuine nor Potential")
    in
      cert_pin_holds pin outcome
    end)

fun mf_group group configure rows = List.app (mf_row group configure) rows

fun cards cs = upd_card [(NONE, cs)]
fun num_card n cs = upd_card [(SOME ``:num``, [n]), (NONE, cs)]
val no_box = upd_box [(NONE, SOME false)]
(* Sets are boxes, whose card is searched: a box
   over [n] atoms is exact at 2^n, which a row asking for exactness names. *)
fun set_box_exact n =
  upd_card [(SOME ``:('a, bool) refute$funbox``, [List.foldl (fn (_, p) => 2 *
    p) 1 (List.tabulate (n, fn i => i))]),
            (NONE, [n])]
val no_specialize = upd_specialize false
val no_star = upd_star_linear_preds false
fun wf b = upd_wf [(NONE, SOME b)]
val unary = upd_binary_ints (SOME false)
val binary = upd_binary_ints (SOME true)
val mono = upd_mono [(NONE, SOME true)]

val _ = List.app register_typedef
  [{ty = ``:'a zoo_one_or_two``, abs = ``zoo_one_or_two_abs``,
    rep = ``zoo_one_or_two_rep``, absrep_thms = [zoo_one_or_two_absrep]},
   {ty = ``:'a zoo_bounded``, abs = ``zoo_bounded_abs``,
    rep = ``zoo_bounded_rep``, absrep_thms = [zoo_bounded_absrep]},
   {ty = ``:zoo_check``, abs = ``zoo_check_abs``, rep = ``zoo_check_rep``,
    absrep_thms = [zoo_check_absrep]}]
val _ = register_quotient
  {qty = ``:zoo_manual_my_int``, rty = ``:num # num``,
   abs = ``zoo_manual_my_int_abs``, rep = ``zoo_manual_my_int_rep``,
   equiv_thm = zoo_manual_my_int_equiv}

val _ = mf_group "baseline" I [
  ("HD", ``xs <> [] ==> HD (xs : num list) = 0``, I, V ExpectGenuine, CSome),
  ("TL", ``xs <> [] ==> TL (xs : num list) = []``, I, V ExpectGenuine, CSome),
  ("REVERSE", ``REVERSE (xs : num list) = xs``, I, V ExpectGenuine, CSome),
  ("REVERSE append",
   ``REVERSE (xs ++ ys : num list) = REVERSE xs ++ REVERSE ys``, I,
   V ExpectGenuine, CSome),
  ("tree shape", ``(tree : zoo_tree) = ZooLeaf 0``, I, V ExpectGenuine, CSome),
  ("constructor equation", ``ZooLeaf n = ZooLeaf 0``, I, V ExpectGenuine,
   CSome),
  ("record selector", ``(record : zoo_record).zoo_num = 0``, I,
   V ExpectGenuine, CSome),
  ("set membership", ``(n : num) IN (s : num set)``, I, V ExpectGenuine,
   CSome),
  ("specialized MAP", ``MAP SUC (xs : num list) = []``, I, V ExpectGenuine,
   CSome),
  ("function application", ``(f : bool -> num) b = 0``, I, V ExpectGenuine,
   CSome),
  ("TotalDefn equation", ``zoo_total n = 0``, I, V ExpectGenuine, CSome),
  (* [zoo_height]'s equations are only its theory's definition, which
     certification evaluates *)
  ("DefnBase equation", ``zoo_height (ZooLeaf n) = SUC n``, I,
   V ExpectGenuine, CSome),
  ("unary natural", ``SUC n = n``, I, V ExpectGenuine, CSome),
  ("unary integer", ``(i : int) + 1 = i``, I, V ExpectGenuine, CSome),
  ("choice spec", ``zoo_spec = 1``, I, V ExpectGenuine, CNone),
  ("existential natural", ``?n : num. n <> n``, I, V ExpectGenuine, CSome),
  ("Boolean theorem", ``!b : bool. b \/ ~b``, I, V ExpectNone, CAny),
  ("finite theorem", ``!x : refute$rf2. x = rf2_1 \/ x = rf2_2``, I,
   V ExpectNone, CAny),
  ("wf inductive", ``zoo_wf_lfp n ==> n = 0``, I, V ExpectGenuine, CNone),
  ("non-wf unrolling", ``~zoo_unroll_lfp 2``, I, V ExpectGenuine, CNone),
  ("mutual wf", ``zoo_mutual_lfp n ==> zoo_mutual_other_lfp n``, I,
   V ExpectGenuine, CNone),
  ("mutual unrolling",
   ``zoo_mutual_nonwf_lfp n ==> zoo_mutual_nonwf_other_lfp n``, I,
   V ExpectGenuine, CNone),
  ("coinductive unrolling", ``zoo_guarded_gfp F``, I, V ExpectGenuine, CNone),
  ("mutual coinductive", ``zoo_mutual_gfp F \/ zoo_mutual_other_gfp F``, I,
   V ExpectGenuine, CNone)]

fun variants goal expect pin adjusts =
  List.map (fn (suffix, adjust) => (suffix, goal, adjust, expect, pin)) adjusts
val induct_all =
  [("auto", I), ("wf", wf true), ("non_wf", wf false),
   ("non_wf dont_star", wf false o no_star)]
val induct_nonwf_no_star =
  [("auto", I), ("non_wf", wf false), ("non_wf dont_star", wf false o no_star)]
val induct_no_star = [("auto", I), ("dont_star", no_star)]
val induct_nonwf = [("auto", I), ("non_wf", wf false)]

val _ = mf_group "Induct_Nits" (cards [1, 2, 3, 4, 5, 6, 7, 8] o unary)
  (List.concat [
    variants ``zoo_induct_p1 = zoo_induct_q1`` (V ExpectUnknown) CAny
      induct_all,
    variants ``zoo_induct_p1 <> zoo_induct_q1`` (V ExpectPotential) CAny
      induct_all,
    variants ``zoo_induct_p1 (n - 2) ==> zoo_induct_p1 n`` (V ExpectGenuine)
      CNone induct_nonwf_no_star,
    variants ``zoo_induct_q1 (n - 2) ==> zoo_induct_q1 n`` (V ExpectGenuine)
      CNone induct_nonwf_no_star,
    variants ``zoo_induct_p2 = (\n : num. F)`` (V ExpectUnknown) CAny
      induct_no_star,
    variants ``zoo_induct_q2 = (\n : num. F)`` (V ExpectGenuine) CNone
      induct_no_star,
    [("q2 bottom wf", ``zoo_induct_q2 = (\n : num. F)``, wf true,
      V ExpectQuasiGenuine, CAny)],
    variants ``zoo_induct_p2 = (\n : num. T)`` (V ExpectGenuine) CNone
      induct_no_star,
    variants ``zoo_induct_q2 = (\n : num. T)`` (V ExpectUnknown) CAny
      induct_no_star,
    [("q2 top wf", ``zoo_induct_q2 = (\n : num. T)``, wf true,
      V ExpectQuasiGenuine, CAny)],
    variants ``zoo_induct_p2 = zoo_induct_q2`` (V ExpectGenuine) CNone
      induct_no_star,
    variants ``zoo_induct_p2 n`` (V ExpectGenuine) CNone
      (induct_no_star @ [("dont_specialize", no_specialize)]),
    variants ``zoo_induct_q2 n`` (V ExpectUnknown) CAny induct_no_star,
    variants ``~zoo_induct_p2 n`` (V ExpectUnknown) CAny induct_no_star,
    variants ``~zoo_induct_q2 n`` (V ExpectGenuine) CNone
      (induct_no_star @ [("dont_specialize", no_specialize)]),
    variants ``zoo_induct_p3 = zoo_induct_q3`` (V ExpectUnknown) CAny
      induct_nonwf,
    variants ``zoo_induct_p4 = zoo_induct_q4`` (V ExpectUnknown) CAny
      induct_nonwf,
    variants ``zoo_induct_p3 = (\n : num. ~zoo_induct_p4 n)``
      (V ExpectUnknown) CAny induct_nonwf,
    variants ``zoo_induct_q3 = (\n : num. ~zoo_induct_q4 n)``
      (V ExpectUnknown) CAny induct_nonwf,
    variants ``(\n. zoo_induct_p3 n /\ zoo_induct_q4 n) <> (\n : num. F)``
      (V ExpectPotential) CAny induct_nonwf,
    variants ``(\n. zoo_induct_q3 n /\ zoo_induct_p4 n) <> (\n : num. F)``
      (V ExpectPotential) CAny induct_nonwf,
    variants ``(\n. zoo_induct_p3 n \/ zoo_induct_q4 n) <> (\n : num. T)``
      (V ExpectPotential) CAny induct_nonwf,
    variants ``(\n. zoo_induct_q3 n \/ zoo_induct_p4 n) <> (\n : num. T)``
      (V ExpectPotential) CAny induct_nonwf])

val special_pair = [("specialize", I), ("dont_specialize", no_specialize)]
val special_small =
  upd_card [(SOME ``:num``, [2]), (SOME ``:'a``, [1]), (NONE, [4])]
val special_five =
  ``\one two. zoo_special_f5
      (\a. if a = one then 1 else if a = two then 2 else a)``
fun special_ho body = ``(!a : num. g a = a) ==>
    ?b1 : num. ?b2 b3 b4 b5 b6 b7 b8 b9 b10 : 'a. ?b11 : num.
      b1 < b11 /\ ^body``
val h_sum = ``h b2 + h b3 + h b4 + h b5 + h b6 + h b7 + h b8 + h b9 + h b10``

val _ = mf_group "Special_Nits" (cards [4]) (List.concat [
  variants ``zoo_special_f1 0 0 0 0 0 = zoo_special_f1 0 0 0 0 (1 - 1)``
    (V ExpectUnknown) CAny special_pair,
  variants ``zoo_special_f1 u v w x y = zoo_special_f1 y x w v u``
    (V ExpectUnknown) CAny special_pair,
  variants ``zoo_special_f2 0 0 0 0 0 = zoo_special_f2 (1 - 1) 0 0 0 0``
    (V ExpectUnknown) CAny special_pair,
  variants ``zoo_special_f2 0 (v - v) 0 (x - x) 0 =
             zoo_special_f2 (u - u) 0 (w - w) 0 (y - y)``
    (V ExpectUnknown) CAny special_pair,
  variants ``zoo_special_f2 1 0 0 0 0 = zoo_special_f2 0 1 0 0 0``
    (V ExpectGenuine) CSome special_pair,
  variants ``zoo_special_f2 0 0 0 0 0 = zoo_special_f2 0 0 0 0 0``
    (V ExpectNone) CAny special_pair,
  variants ``zoo_special_f3 a b c d e = zoo_special_f3 e d c b a``
    (V ExpectGenuine) CSome special_pair,
  variants ``zoo_special_f3 a b c d a = zoo_special_f3 a d c d a``
    (V ExpectGenuine) CSome special_pair,
  variants ``c < 1 /\ e <= a /\ a <= e ==>
             zoo_special_f3 a b c d a = zoo_special_f3 e d c b e``
    (V ExpectUnknown) CAny special_pair,
  variants ``(!u. a = u ==>
                  zoo_special_f3 a a a a a = zoo_special_f3 u u u u u) /\
             (!u. b = u ==>
                  zoo_special_f3 b b u b b = zoo_special_f3 u u b u u)``
    (V ExpectUnknown) CAny special_pair,
  variants ``zoo_special_f4 a b = zoo_special_f4 b a`` (V ExpectUnknown) CAny
    special_pair,
  variants ``zoo_special_f4 a (SUC a) = zoo_special_f4 a a``
    (V ExpectGenuine) CSome special_pair,
  variants ``?one : num. one IN {1} /\ ?two : num. two IN {2} /\
             ^special_five one two (SUC x) = x``
    (V ExpectUnknown) CAny special_pair,
  variants ``?two : num. two IN {2} /\ ?one : num. one IN {1} /\
             ^special_five one two (SUC x) = x``
    (V ExpectUnknown) CAny special_pair,
  [("15", ``(if x = 1 then 2 else if x = 2 then 1 else x) = x``, I,
    V ExpectGenuine, CSome)],
  variants ``(!a : num. g a = a) ==>
             ?one : num. one IN {1} /\ ?two : num. two IN {2} /\
             zoo_special_f5 g x = ^special_five one two x``
    (V ExpectUnknown) CAny special_pair,
  variants ``(!a : num. g a = a) ==>
             ?one : num. one IN {2} /\ ?two : num. two IN {1} /\
             zoo_special_f5 g x = ^special_five one two x``
    (V ExpectPotential) CAny special_pair,
  let val goal = special_ho ``zoo_special_f5 g x =
        zoo_special_f5 (\a. if b1 < b11 then a else h b2) x`` in
    [("19 specialize", goal, I, V ExpectPotential, CAny),
     ("19 dont_specialize", goal, no_specialize, V ExpectUnknown, CAny),
     ("19 dont_box", goal, no_box, V ExpectUnknown, CAny),
     ("19 dont_box dont_specialize", goal, no_box o no_specialize,
      V ExpectUnknown, CAny)]
  end,
  variants (special_ho ``g x = (if b1 < b11 then x else ^h_sum)``)
    (V ExpectUnknown) CAny
    [("20 specialize", special_small), ("20 dont_box", special_small o no_box),
     ("20 dont_specialize", special_small o no_specialize),
     ("20 dont_box dont_specialize",
      special_small o no_box o no_specialize)],
  (* Only [x = 0] refutes 21, where [zoo_special_f5] has no clause and so
     reads unknown. *)
  let val goal = special_ho ``zoo_special_f5 g x =
        zoo_special_f5 (\a. if b11 <= b1 then a else ^h_sum) x`` in
    variants goal (V ExpectPotential) CAny
      [("21 specialize", special_small)] @
    variants goal (V ExpectUnknown) CAny
      [("21 dont_box", special_small o no_box),
       ("21 dont_specialize", special_small o no_box o no_specialize),
       ("21 dont_box dont_specialize",
        special_small o no_box o no_specialize)]
  end])

val integer_pair = [("unary_ints", unary), ("binary_ints", binary)]
fun integer_rows (goal, expect, pin) = variants goal expect pin integer_pair

val _ = mf_group "Integer_Nits"
  (cards [1, 2, 3, 4, 5] o upd_bits [1, 2, 3, 4, 6])
  (List.concat (List.map integer_rows [
     (``SUC x = x + 1``, V ExpectUnknown, CAny),
     (``x < SUC x``, V ExpectUnknown, CAny),
     (``x + y >= (x : num)``, V ExpectUnknown, CAny),
     (``y <> 0 ==> x + y > (x : num)``, V ExpectUnknown, CAny),
     (``x + y = y + (x : num)``, V ExpectUnknown, CAny),
     (``x > y ==> x - y <> (0 : num)``, V ExpectUnknown, CAny),
     (``x <= y ==> x - y = (0 : num)``, V ExpectUnknown, CAny),
     (``x - (0 : num) = x``, V ExpectUnknown, CAny),
     (``(x <> 0 /\ y <> 0) ==> x * y <> (0 : num)``, V ExpectUnknown, CAny),
     (``0 * y = (0 : num)``, V ExpectUnknown, CAny),
     (``y * 0 = (0 : num)``, V ExpectUnknown, CAny),
     (``(x <> 0 /\ y <> 0) ==> x * y >= (x : num)``, V ExpectUnknown, CAny),
     (``(x <> 0 /\ y <> 0) ==> x * y >= (y : num)``, V ExpectUnknown, CAny),
     (``x * y DIV y = (x : num)``, V ExpectGenuine, CSome),
     (``y <> 0 ==> x * y DIV y = (x : num)``, V ExpectUnknown, CAny),
     (``5 * 55 < (260 : num)``, V ExpectUnknown, CAny),
     (``Num (&n) = n``, V ExpectUnknown, CAny),
     (``x + y >= (x : int)``, V ExpectGenuine, CSome),
     (``(x >= 0 /\ y >= 0) ==> x + y >= (0 : int)``, V ExpectUnknown, CAny),
     (``y >= 0 ==> x + y >= (x : int)``, V ExpectUnknown, CAny),
     (``x >= 0 ==> x + y >= (y : int)``, V ExpectUnknown, CAny),
     (``x >= 0 ==> x + y >= (x : int)``, V ExpectGenuine, CSome),
     (``(x <= 0 /\ y <= 0) ==> x + y <= (0 : int)``, V ExpectUnknown, CAny),
     (``y <> 0 ==> x + y > (x : int)``, V ExpectGenuine, CSome),
     (``x + y = y + (x : int)``, V ExpectUnknown, CAny),
     (``x > y ==> x - y <> (0 : int)``, V ExpectUnknown, CAny),
     (``x <= y ==> x - y = (0 : int)``, V ExpectGenuine, CSome),
     (``x - (0 : int) = x``, V ExpectUnknown, CAny),
     (``(x <> 0 /\ y <> 0) ==> x * y <> (0 : int)``, V ExpectUnknown, CAny),
     (``0 * y = (0 : int)``, V ExpectUnknown, CAny),
     (``y * 0 = (0 : int)``, V ExpectUnknown, CAny),
     (``(x <> 0 /\ y <> 0) ==> x * y >= (x : int)``, V ExpectGenuine, CSome),
     (``(x <> 0 /\ y <> 0) ==> x * y >= (y : int)``, V ExpectGenuine, CSome),
     (``(if y = 0 then 0 else x * y / y) = (x : int)``, V ExpectGenuine,
      CSome),
     (``(x * y < 0) <=> (x > 0 /\ y < 0) \/ (x < 0 /\ y > (0 : int))``,
      V ExpectUnknown, CAny),
     (``~5 * 55 > (~260 : int)``, V ExpectUnknown, CAny)]) @
   [("guarded int division unary", ``y <> 0 ==> x * y / y = (x : int)``,
     unary, V ExpectUnknown, CAny),
    ("guarded int division binary", ``y <> 0 ==> x * y / y = (x : int)``,
     binary o cards [1, 2, 3, 4] o upd_bits [1, 2, 3, 4], V ExpectUnknown,
     CAny),
    ("nat overflow bits 9", ``5 * 55 < (260 : num)``, binary o upd_bits [9],
     V ExpectGenuine, CSome),
    ("int overflow bits 9", ``~5 * 55 > (~260 : int)``, binary o upd_bits [9],
     V ExpectGenuine, CSome),
    ("labels nonempty",
     ``zoo_integer_labels (ZooIntegerNode x left right) <> ({} : num set)``,
     I, V ExpectUnknown, CAny),
    ("labels cardinality", ``CARD (zoo_integer_labels t) > 0``, I,
     GenuineOrPotential, CSome)])

fun max0 c = upd_max [(SOME c, [0])]
val nibble = ``n = ZooNibble2 ==> zoo_nibble_rot n <> ZooNibble3``

val _ = mf_group "Datatype_Nits"
  (cards [1, 2, 3, 4, 5, 6, 7, 8] o upd_max_potential 0) [
  ("rotation fixed point", ``zoo_nibble_rot n <> n``,
   cards [1, 2, 3, 4, 5, 6, 7, 8, 16], V ExpectNone, CAny),
  ("card 1", nibble, cards [1], V ExpectUnknown, CAny),
  ("max Nibble4 0", nibble, cards [2] o max0 ``ZooNibble4``, V ExpectGenuine,
   CSome),
  ("max Nibble2 0", nibble, cards [2] o max0 ``ZooNibble2``, V ExpectUnknown,
   CAny),
  ("FUNPOW 15 no fixed point", ``FUNPOW zoo_nibble_rot 15 n <> n``,
   cards [17], V ExpectUnknown, CAny),
  ("FUNPOW 15 fixed point", ``FUNPOW zoo_nibble_rot 15 n = n``, cards [17],
   V ExpectGenuine, CSome),
  ("FUNPOW 16", ``FUNPOW zoo_nibble_rot 16 n = n``, cards [17],
   V ExpectUnknown, CAny),
  ("first projection", ``zoo_pd_fs (ZooPd p) = FST p``, cards [12],
   V ExpectUnknown, CAny),
  ("wrong first projection", ``zoo_pd_fs (ZooPd p) = SND p``, I,
   V ExpectGenuine, CSome),
  ("second projection", ``zoo_pd_sn (ZooPd p) = SND p``, cards [12],
   V ExpectUnknown, CAny),
  ("wrong second projection", ``zoo_pd_sn (ZooPd p) = FST p``, I,
   V ExpectGenuine, CSome),
  ("nested projection", ``zoo_pd_fs (ZooPd ((a, b), (c, d))) = (a, b)``, I,
   V ExpectUnknown, CAny),
  ("wrong nested projection", ``zoo_pd_fs (ZooPd ((a, b), (c, d))) = (c, d)``,
   I, V ExpectGenuine, CSome),
  ("function constructor", ``zoo_fn_app (ZooFn g) y = g y``, I,
   V ExpectUnknown, CAny),
  ("different function", ``zoo_fn_app (ZooFn g) y = g' y``, I,
   V ExpectGenuine, CSome),
  ("different argument", ``zoo_fn_app (ZooFn g) y = g y'``, I,
   V ExpectGenuine, CSome)]

val _ = mf_group "Record_Nits" (cards [1, 2, 3, 4, 5, 6] o upd_max_potential 0)
  (List.map (fn (name, goal, expect, pin) => (name, goal, I, expect, pin)) [
   ("point2d all updates",
    ``zoo_point2d x y = (p : zoo_point2d) with <|zoo_xc2 := x; zoo_yc2 := y|>``,
    V ExpectUnknown, CAny),
   ("point2d partial update",
    ``zoo_point2d x y = (p : zoo_point2d) with zoo_xc2 := x``,
    V ExpectGenuine, CSome),
   ("point2d changed",
    ``((p : zoo_point2d) with <|zoo_xc2 := x; zoo_yc2 := y|>) <> p``,
    V ExpectGenuine, CSome),
   ("point2d unchanged",
    ``((p : zoo_point2d) with <|zoo_xc2 := x; zoo_yc2 := y|>) = p``,
    V ExpectGenuine, CSome),
   ("point3d all updates",
    ``zoo_point3d x y z =
      (p : zoo_point3d) with <|zoo_xc3 := x; zoo_yc3 := y; zoo_zc3 := z|>``,
    V ExpectUnknown, CAny),
   ("point3d x update",
    ``zoo_point3d x y z = (p : zoo_point3d) with zoo_xc3 := x``,
    V ExpectGenuine, CSome),
   ("point3d z update",
    ``zoo_point3d x y z = (p : zoo_point3d) with zoo_zc3 := z``,
    V ExpectGenuine, CSome),
   ("point3d changed",
    ``((p : zoo_point3d) with
       <|zoo_xc3 := x; zoo_yc3 := y; zoo_zc3 := z|>) <> p``,
    V ExpectGenuine, CSome),
   ("point3d unchanged",
    ``((p : zoo_point3d) with
       <|zoo_xc3 := x; zoo_yc3 := y; zoo_zc3 := z|>) = p``,
    V ExpectGenuine, CSome),
   ("point4d all updates",
    ``zoo_point4d x y z w = (p : zoo_point4d) with
       <|zoo_xc4 := x; zoo_yc4 := y; zoo_zc4 := z; zoo_wc4 := w|>``,
    V ExpectUnknown, CAny),
   ("point4d x update",
    ``zoo_point4d x y z w = (p : zoo_point4d) with zoo_xc4 := x``,
    V ExpectGenuine, CSome),
   ("point4d z update",
    ``zoo_point4d x y z w = (p : zoo_point4d) with zoo_zc4 := z``,
    V ExpectGenuine, CSome),
   ("point4d w update",
    ``zoo_point4d x y z w = (p : zoo_point4d) with zoo_wc4 := w``,
    V ExpectGenuine, CSome),
   ("point4d changed",
    ``((p : zoo_point4d) with
       <|zoo_xc4 := x; zoo_yc4 := y; zoo_zc4 := z; zoo_wc4 := w|>) <> p``,
    V ExpectGenuine, CSome),
   ("point4d unchanged",
    ``((p : zoo_point4d) with
       <|zoo_xc4 := x; zoo_yc4 := y; zoo_zc4 := z; zoo_wc4 := w|>) = p``,
    V ExpectGenuine, CSome)])

val _ = mf_group "Pattern_Nits"
  (cards [8] o upd_max_potential 0 o upd_destroy_constrs true)
  (List.map (fn (name, goal, expect, pin) => (name, goal, I, expect, pin)) [
   ("unit case", ``(x : 'a) = (case (u : unit) of () => y)``,
    V ExpectGenuine, CSome),
   ("Boolean case", ``(x : 'a) = (case b of T => x | F => y)``,
    V ExpectGenuine, CSome),
   ("pair case", ``(x : 'b) = (case (p : 'a # 'b) of (a, b) => b)``,
    V ExpectGenuine, CSome),
   ("natural case", ``(x : num) = (case n of 0 => x | SUC m => m)``,
    V ExpectGenuine, CSome),
   ("option case",
    ``(x : 'a) = (case (opt : 'a option) of NONE => x | SOME y => y)``,
    V ExpectGenuine, CSome),
   ("list case",
    ``(x : 'a) = (case (xs : 'a list) of [] => x | y :: ys => y)``,
    V ExpectGenuine, CSome),
   ("nested case",
    ``(x : 'b) =
      (case (xs : ('a # 'b) option list) of
           [] => x
         | y :: ys =>
             case ys of
                 [] => x
               | z :: zs =>
                   case z of NONE => x | SOME p => case p of (a, b) => b)``,
    V ExpectGenuine, CSome),
   ("f1", ``(x : 'a) = zoo_pattern_f1 (y : 'a) u``, V ExpectGenuine, CSome),
   ("f2", ``(x : 'a) = zoo_pattern_f2 x (y : 'a) b``, V ExpectGenuine, CSome),
   ("f3", ``(x : 'b) = zoo_pattern_f3 (p : 'a # 'b)``, V ExpectGenuine, CSome),
   ("f4", ``(x : num) = zoo_pattern_f4 x n``, V ExpectGenuine, CSome),
   ("f5", ``(x : 'a) = zoo_pattern_f5 x (opt : 'a option)``, V ExpectGenuine,
    CSome),
   ("f6", ``(x : 'a) = zoo_pattern_f6 x (xs : 'a list)``, V ExpectGenuine,
    CSome),
   ("f7", ``(x : 'b) = zoo_pattern_f7 x (xs : ('a # 'b) option list)``,
    V ExpectGenuine, CSome),
   ("unit constructor", ``(u : unit) = ()``, V ExpectNone, CAny),
   ("Boolean existential", ``?y : bool. b = y``, V ExpectNone, CAny),
   ("pair existential", ``?a b. (p : 'a # 'b) = (a, b)``, V ExpectNone, CAny),
   ("SUC existential", ``?m : num. n = SUC m``, V ExpectGenuine, CAny),
   ("SOME existential", ``?y : 'a. (x : 'a option) = SOME y``,
    V ExpectGenuine, CSome),
   ("CONS existential", ``?y ys. (xs : 'a list) = y :: ys``, V ExpectGenuine,
    CSome),
   ("nested constructor existential",
    ``?y a b zs. (xs : ('a # 'b) option list) = y :: SOME (a, b) :: zs``,
    V ExpectGenuine, CSome)])

val pair_swapped = ``(a, b) = ABS_prod (\x y. x = b /\ y = a)``
val fst_mutated = ``FST (ABS_prod (\x y. x = a /\ y = b)) = b``

val _ = mf_group "Typedef_Nits" (cards [1, 2, 3, 4]) [
  ("three equality", ``(x : zoo_three) = y``, I, V ExpectGenuine, CNone),
  ("unit one_or_two", ``(x : unit zoo_one_or_two) = y``, I, V ExpectNone,
   CAny),
  ("bool one_or_two", ``(x : bool zoo_one_or_two) = y``, I, V ExpectGenuine,
   CNone),
  ("collapsed one_or_two",
   ``((ARB F : bool) <=> ARB T) ==> (x : bool zoo_one_or_two) = y``, I,
   V ExpectNone, CAny),
  ("collapsed one_or_two distinct card 1",
   ``((ARB F : bool) <=> ARB T) ==> ?x y : bool zoo_one_or_two. x <> y``,
   cards [1], GenuineOrPotential, CAny),
  ("one_or_two distinct card 1", ``?x y : bool zoo_one_or_two. x <> y``,
   cards [1], GenuineOrPotential, CAny),
  ("one_or_two distinct card 2", ``?x y : bool zoo_one_or_two. x <> y``,
   no_box o cards [2], V ExpectNone, CAny),
  ("unit bounded", ``(x : unit zoo_bounded) = y``, I, V ExpectNone, CAny),
  ("bool bounded", ``(x : bool zoo_bounded) = y``, I, V ExpectGenuine, CNone),
  ("bool bounded two values",
   ``(x : bool zoo_bounded) <> y ==> z = x \/ z = y``, I, V ExpectNone, CAny),
  ("pair-bool bounded",
   ``(x : (bool # bool) zoo_bounded) <> y ==> z = x \/ z = y``,
   cards [1, 2, 3, 4, 5], V ExpectGenuine, CNone),
  ("check membership", ``zoo_check_rep (zoo_check_abs n) = n ==> n < 2``,
   cards [1, 2, 3], V ExpectUnknown, CAny),
  ("check mutation", ``zoo_check_rep (zoo_check_abs n) = n ==> n < 1``,
   cards [1, 2, 3], V ExpectGenuine, CNone),
  ("swapped product boxed", pair_swapped, cards [1, 2], V ExpectUnknown, CAny),
  ("swapped product dont_box", pair_swapped, no_box, V ExpectGenuine, CNone),
  ("mutated projection boxed", fst_mutated, cards [1, 2], V ExpectUnknown,
   CAny),
  ("mutated projection dont_box", fst_mutated, no_box, V ExpectGenuine,
   CNone)]

val cards12 = cards (List.tabulate (12, fn i => i + 1))
fun core_num n = upd_card [(SOME ``:num``, [n]), (NONE, [1, 2, 3, 4, 5, 6])]
val alternations = ``!u : 'a. ?v : 'b. !w : 'c. ?x : 'd. !y : 'e. ?z : 'f.
                      f u v w x y z = f u (g u) w (h u w) y (k u w y)``
val singleton_if = ``!x : 'a. if (!y : 'a. x = y) then F else T``
val eps_four = ``($@ (\j : num. j > SUC 2 /\ j <= 4)) = x``

val _ = mf_group "Core_Nits"
  (cards [1, 2, 3, 4, 5, 6] o unary o upd_max_potential 0) [
  ("curry composition",
   ``((\f x y. (CURRY o UNCURRY) f x y) = (\f x y. (\x. x) f x y)) /\
     ((\f p. (UNCURRY o CURRY) f p) = (\f p. (\x. x) f p))``, cards [1, 2],
   V ExpectUnknown, CAny),
  ("UNCURRY CURRY", ``UNCURRY (CURRY f) = f``, cards12, V ExpectUnknown, CAny),
  ("CURRY UNCURRY", ``CURRY (UNCURRY f) = f``, cards12, V ExpectUnknown, CAny),
  ("UNCURRY abstraction", ``UNCURRY (\x y. f (x, y)) = f``, cards12,
   V ExpectUnknown, CAny),
  ("mono inverse large cards",
   ``(?g : 'b -> 'a. !x : 'a. g (f x) = x) ==> !y : 'b. ?x : 'a. y = f x``,
   upd_card [(SOME ``:'a``, [24]), (SOME ``:'b``, [25]), (NONE, [1])],
   V ExpectGenuine, CNone),
  ("mono inverse forced",
   ``(?g : 'b -> 'a. !x : 'a. g (f x) = x) ==> !y : 'b. ?x : 'a. y = f x``,
   cards (List.tabulate (10, fn i => i + 1)) o mono, V ExpectUnknown, CAny),
  ("boxed relation", ``(R : ('a # 'a) -> ('a # 'a) -> bool) (a, a) (a, a)``,
   cards [1], V ExpectGenuine, CSome),
  ("relation dont_box", ``(R : ('a # 'a) -> ('a # 'a) -> bool) (a, a) (a, a)``,
   cards [5] o no_box, V ExpectGenuine, CSome),
  ("function argument dont_box",
   ``(f : ('a -> 'a) -> 'b) (g : 'a -> 'a) = x``, cards [3] o no_box,
   V ExpectGenuine, CNone),
  ("boxed quantifier sound",
   ``!u : 'a -> 'b. ?v : 'c. !w : 'd. ?x : 'e -> 'f.
       f u v w x = f u (g u) w (h u w)``, cards [1, 2] o no_box,
   V ExpectUnknown, CAny),
  ("boxed quantifier mutation",
   ``!u : 'a -> 'b. ?v : 'c. !w : 'd. ?x : 'e -> 'f.
       f u v w x = f u (g u w) w (h u)``, cards [1, 2] o no_box,
   V ExpectGenuine, CNone),
  ("one alternation", ``!x : 'a. ?y : 'b. f x y = f x (g x)``,
   cards [1, 2, 3, 4], V ExpectUnknown, CAny),
  ("two alternations",
   ``!u : 'a. ?v : 'b. !w : 'c. ?x : 'd. f u v w x = f u (g u) w (h u w)``,
   cards [1, 2, 3, 4], V ExpectUnknown, CAny),
  ("quantifier mutation",
   ``!u : 'a. ?v : 'b. !w : 'c. ?x : 'd. f u v w x = f u (g u w) w (h u)``,
   cards [3], V ExpectGenuine, CNone),
  ("three alternations", alternations, cards [1, 2], V ExpectUnknown, CAny),
  ("third dependency",
   ``!u : 'a. ?v : 'b. !w : 'c. ?x : 'd. !y : 'e. ?z : 'f.
       f u v w x y z = f u (g u) w (h u w y) y (k u w y)``, cards [1, 2],
   V ExpectGenuine, CNone),
  ("second dependency",
   ``!u : 'a. ?v : 'b. !w : 'c. ?x : 'd. !y : 'e. ?z : 'f.
       f u v w x y z = f u (g u w) w (h u w) y (k u w y)``, cards [1, 2],
   V ExpectGenuine, CNone),
  ("product quantifiers",
   ``!u : 'a # 'b. ?v : 'c. !w : 'd. ?x : 'e # 'f.
       f u v w x = f u (g u) w (h u w)``, cards [1, 2], V ExpectUnknown, CAny),
  ("product quantifier mutation",
   ``!u : 'a # 'b. ?v : 'c. !w : 'd. ?x : 'e # 'f.
       f u v w x = f u (g u w) w (h u)``, cards [1, 2] o no_box,
   V ExpectGenuine, CNone),
  ("singleton if", singleton_if, cards [1], V ExpectGenuine, CNone),
  ("nonsingleton if", singleton_if, cards [2, 3, 4, 5], V ExpectUnknown, CAny),
  ("let quantifier", ``let x = (!y : 'a. P y) in if x then x else ~x``, I,
   V ExpectUnknown, CAny),
  ("let product quantifier",
   ``let x = (!y : 'a # 'b. P y) in if x then x else ~x``, I,
   V ExpectUnknown, CAny),
  ("subset", ``(A : 'a set) SUBSET B``, cards [100], V ExpectGenuine, CNone),
  ("self complement", ``(A : 'a set) = COMPL A``, cards [10], V ExpectGenuine,
   CSome),
  ("union complement", ``(A : 'a set) UNION COMPL A = UNIV``, I,
   V ExpectUnknown, CAny),
  ("intersection complement", ``(A : 'a set) INTER COMPL A = {}``, I,
   V ExpectUnknown, CAny),
  ("FINITE trio",
   ``FINITE (A : 'a set) /\ (FINITE A ==> FINITE (B : 'b set)) /\
     (!C : 'c set. FINITE C)``, I, V ExpectUnknown, CAny),
  (* The liberal problem takes a FINITE premise over an infinite type as
     true, so the goal reaches the solver. *)
  ("FINITE premise", ``FINITE (s : num set) ==> 0 IN s``, I,
   V ExpectGenuine, CSome),
  ("FINITE premise true", ``FINITE (s : num set) ==> FINITE (s DELETE 0)``,
   upd_max_potential 1, V ExpectUnknown, CAny),
  ("FINITE beside folded disjuncts",
   ``((FINITE (s : num set) \/ SUC n < 1) \/ SUC m < 1) =
     ((~FINITE s /\ SUC n < 1) /\ SUC m < 1)``, I, V ExpectGenuine, CSome),
  ("ARB", ``(x : 'a) = ARB``, I, V ExpectGenuine, CNone),
  ("Eps bounded three card 2", ``($@ (\j : num. j > SUC 2 /\ j <= 3)) <> 0``,
   core_num 2 o upd_max_potential 1, V ExpectGenuine, CNone),
  ("Eps bounded three card 6", ``($@ (\j : num. j > SUC 2 /\ j <= 3)) <> 0``,
   core_num 6 o upd_max_potential 1, V ExpectGenuine, CNone),
  ("Eps bounded four nonzero card 2", ``^eps_four ==> x <> 0``,
   core_num 2 o upd_max_potential 1, V ExpectUnknown, CAny),
  ("Eps bounded four nonzero card 6", ``^eps_four ==> x <> 0``,
   core_num 6 o upd_max_potential 1, V ExpectUnknown, CAny),
  ("Eps bounded four exact card 2", ``^eps_four ==> x = 4``,
   core_num 2 o upd_max_potential 1, V ExpectUnknown, CAny),
  ("Eps bounded four exact card 6", ``^eps_four ==> x = 4``,
   core_num 6 o upd_max_potential 1, V ExpectUnknown, CAny),
  ("Eps bounded five exact",
   ``($@ (\j : num. j > SUC 2 /\ j <= 5)) = x ==> x = 4``, core_num 6,
   V ExpectGenuine, CNone),
  ("Eps bounded five range",
   ``($@ (\j : num. j > SUC 2 /\ j <= 5)) = x ==> x = 4 \/ x = 5``,
   core_num 6, V ExpectUnknown, CAny),
  (* The pair case compiles like the Boolean one, so every conjunct
     reduces to T and no type is left to search. *)
  ("destructors and ARB",
   ``((x : 'a) = (case T of T => x | F => x)) /\
     (x = (case (x, y) of (x', y') => x')) /\
     (ARB : 'b) = ARB /\ (f : 'b -> 'c) ARB = f ARB``, cards [2],
   V ExpectNone, CAny)]

val _ = mf_group "Refute_Nits" (cards [1, 2, 3, 4, 5, 6] o upd_max_potential 0)
  [("drinker", ``(?x : 'a. f x = g x ==> f = g)``, I, V ExpectUnknown, CAny),
   ("weak drinker", ``(?x : 'a. f x = g x) ==> f = g``, I, V ExpectGenuine,
    CSome),
   ("surjective gives inverse",
    ``(!y : 'b. ?x : 'a. y = f x) ==> ?g : 'b -> 'a. !x. g (f x) = x``, I,
    V ExpectGenuine, CNone),
   ("inverse gives surjective",
    ``(?g : 'b -> 'a. !x. g (f x) = x) ==> !y : 'b. ?x. y = f x``, I,
    V ExpectGenuine, CNone),
   ("choice unique mutation",
    ``(!x : 'a. ?y : 'b. P x y) ==> ?!f. !x. P x (f x)``, I, V ExpectGenuine,
    CNone),
   ("choice", ``(!x : 'a. ?y : 'b. P x y) ==> ?f. !x. P x (f x)``,
    cards [1, 2, 3, 4], V ExpectUnknown, CAny),
   ("unique choice", ``(!x : 'a. ?!y : 'b. P x y) ==> ?!f. !x. P x (f x)``,
    cards [1, 2, 3], V ExpectUnknown, CAny),
   ("Eps value", ``($@ (P : bool -> bool))``, I, V ExpectGenuine, CNone),
   ("predicate of Eps", ``($@ (\n : num. n = 0)) = 1``, I, V ExpectGenuine,
    CSome),
   ("Eps application", ``~Q ($@ (Q : num -> bool))``, I, V ExpectGenuine,
    CNone),
   ("Eps equality", ``($@ (\x : num. x = y)) = z``, I, V ExpectGenuine, CSome),
   ("Eps axiom", ``(?x : 'a. P x) ==> P ($@ P)``, I, V ExpectUnknown, CAny),
   ("T3 constructor", ``(ZooRefE f : ('a, 'b) zoo_ref_t3) = ZooRefE g``, I,
    V ExpectGenuine, CNone),
   ("T3 recursor equation", ``zoo_ref_t3_CASE (ZooRefE x) e = e x``,
    cards [1, 2, 3, 4], V ExpectUnknown, CAny),
   (* CSome: the model's FunBox atoms read back
      as plain functions, so the kernel replays it. *)
   ("T3 recursor", ``zoo_ref_t3_CASE x e = z``, I, V ExpectGenuine, CSome),
   ("BinTree leaf equation", ``zoo_ref_rec_bintree l n (ZooRefLeaf x) = l x``,
    I, V ExpectUnknown, CAny),
   ("BinTree node equation",
    ``zoo_ref_rec_bintree l n (ZooRefNode x y) =
      n x y (zoo_ref_rec_bintree l n x) (zoo_ref_rec_bintree l n y)``,
    cards [1, 2, 3, 4, 5], V ExpectUnknown, CAny),
   ("mutual aexp", ``(ZooRefNumber x : 'a zoo_ref_aexp) = ZooRefNumber x``,
    cards [1], V ExpectNone, CAny),
   ("mutual bexp", ``(x : 'a zoo_ref_bexp) = x``, cards [1], V ExpectNone,
    CAny),
   ("mutual X", ``ZooRefXA = ZooRefXB ZooRefXA``, I, V ExpectGenuine, CSome),
   ("mutual Y", ``ZooRefYF = ZooRefYD ZooRefXA``, I, V ExpectGenuine, CSome),
   ("nested option", ``ZooRefCX (SOME (ZooRefCX NONE)) = ZooRefCX NONE``, I,
    V ExpectGenuine, CSome),
   ("function option", ``ZooRefCY (SOME (\a : 'a. T)) = ZooRefCY NONE``, I,
    V ExpectGenuine, CSome),
   ("trie", ``ZooRefTR [ZooRefTR []] = ZooRefTR []``, I, V ExpectGenuine,
    CSome),
   ("infinite tree", ``ZooRefInfNode (\n. T) = ZooRefInfLeaf``, I,
    V ExpectGenuine, CSome),
   ("lambda", ``ZooRefLam (\a : 'a. T) = ZooRefVar a``, I, V ExpectGenuine,
    CSome),
   ("nested U", ``(x : 'a zoo_ref_u) = y``, I, V ExpectGenuine, CNone),
   ("point record", ``(x : ('a, 'b) zoo_ref_point) = y``, I, V ExpectGenuine,
    CSome),
   ("extended record", ``(x : ('a, 'b, 'c) zoo_ref_extpoint) = y``, I,
    V ExpectGenuine, CSome),
   ("undefined inductive set", ``zoo_ref_undefined_set (x : 'a)``, I,
    V ExpectGenuine, CNone),
   ("even-card inductive set", ``zoo_ref_even_card (ss : 'a set)``, I,
    V ExpectGenuine, CNone),
   ("mutual even odd", ``zoo_ref_odd n``, I, V ExpectGenuine, CNone),
   ("abstract even odd", ``zoo_ref_a_odd f (x : 'a)``, I, V ExpectGenuine,
    CNone),
   ("lfp equation", ``f (fixedPoint$lfp f) = fixedPoint$lfp f``,
    set_box_exact 2,
    V ExpectGenuine, CNone),
   ("gfp equation", ``f (fixedPoint$gfp f) = fixedPoint$gfp f``,
    set_box_exact 2,
    V ExpectGenuine, CNone),
   ("lfp gfp equality", ``fixedPoint$lfp f = fixedPoint$gfp f``, cards [2],
    V ExpectGenuine, CNone),
   ("empty cardinality", ``CARD (x : 'a set) = 0``, I, V ExpectGenuine, CSome),
   ("finite set", ``FINITE (x : 'a set)``, I, V ExpectUnknown, CAny),
   ("distinct list", ``ALL_DISTINCT [a; b]``, I, V ExpectGenuine, CSome),
   ("simplified distinct", ``a <> b``, I, V ExpectGenuine, CSome),
   ("WF not transitive poly", ``WF (R : 'a -> 'a -> bool) ==> transitive R``,
    I, V ExpectGenuine, CNone),
   ("WF not transitive rf3",
    ``WF (R : refute$rf3 -> refute$rf3 -> bool) ==> transitive R``, I,
    V ExpectGenuine, CNone),
   ("WF irreflexive rf3",
    ``WF (R : refute$rf3 -> refute$rf3 -> bool) ==> ~R x x``, I, V ExpectNone,
    CAny),
   ("SUM_IMAGE nonzero", ``SUM_IMAGE (f : 'a -> num) (s : 'a set) = 0``, I,
    V ExpectGenuine, CSome),
   ("SUM_SET nonzero", ``SUM_SET (s : num set) = 0``, I, V ExpectGenuine,
    CSome)]

val ten = List.tabulate (10, fn i => i + 1)
fun manual_num n = upd_card [(SOME ``:num``, [n]), (NONE, ten)]
val bisim_goal =
  ``(xs = llist$LCONS (a : num) xs /\ ys = llist$LCONS a ys) ==> xs = ys``

val _ = mf_group "Manual_Nits" (cards ten) [
  ("inverse surjective",
   ``(?g : 'b -> 'a. !x : 'a. g (f x) = x) ==> !y : 'b. ?x. y = f x``, I,
   V ExpectGenuine, CNone),
  ("universal fixed point", ``?x : 'a. !f : 'a -> 'a. f x = x``, I,
   V ExpectGenuine, CNone),
  ("reflexive not symmetric",
   ``(!x : 'a. r x x) ==> (!x y. r x y ==> r y x)``, I, V ExpectGenuine,
   CNone),
  ("integer inequality",
   ``i <= j /\ n <= (m : int) ==> i * n + j * m <= i * m + j * n``, I,
   V ExpectGenuine, CSome),
  ("integer inequality binary",
   ``i <= j /\ n <= (m : int) ==> i * n + j * m <= i * m + j * n``,
   binary o upd_bits [16], V ExpectGenuine, CSome),
  ("infinite nat axiom", ``(!n : num. SUC n <> n) ==> P``, manual_num 100,
   V ExpectPotential, CAny),
  ("P SUC", ``SUC n = n``, I, V ExpectGenuine, CSome),
  ("addition card one", ``x + y = (x : num)``, manual_num 1, V ExpectUnknown,
   CAny),
  ("addition card two", ``x + y = (x : num)``, manual_num 2, V ExpectGenuine,
   CSome),
  (* [HD []] is outside [HD]'s clauses, so it reads unknown. *)
  ("HD append", ``HD (xs ++ [y; y]) = HD xs``, I, V ExpectUnknown, CAny),
  ("singleton lists", ``LENGTH xs = 1 /\ LENGTH ys = 1 ==> xs = ys``, I,
   V ExpectGenuine, CSome),
  ("typedef three",
   ``zoo_three_abs 0 IN X /\ zoo_three_abs 1 IN X ==> (c : zoo_three) IN X``,
   upd_show_types true, V ExpectGenuine, CNone),
  ("quotient add", ``zoo_manual_add x y = zoo_manual_add x x``,
   upd_show_types true, V ExpectGenuine, CNone),
  ("record selector", ``zoo_xc2 (p : zoo_point2d) = zoo_xc2 q``,
   upd_show_types true, V ExpectGenuine, CSome),
  ("existential even", ``?n. zoo_manual_even n /\ zoo_manual_even (SUC n)``,
   manual_num 50 o unary, V ExpectPotential, CAny),
  ("bounded even",
   ``?n. n <= 49 /\ zoo_manual_even n /\ zoo_manual_even (SUC n)``,
   manual_num 50 o unary, V ExpectGenuine, CNone),
  ("non-wf even",
   ``?n. (n = 0 \/ n = 2 \/ n = 4 \/ n = 6 \/ n = 8) /\
         ~zoo_manual_even_alt n``, manual_num 10 o unary, V ExpectGenuine,
   CNone),
  ("non-wf even predecessor",
   ``zoo_manual_even_alt (n - 2) ==> zoo_manual_even_alt n``, manual_num 10,
   V ExpectGenuine, CNone),
  ("coinductive nats", ``zoo_manual_nats = (\n. n IN {0; 1; 2; 3; 4})``,
   manual_num 10, V ExpectGenuine, CNone),
  ("odd predecessor", ``zoo_manual_odd n ==> zoo_manual_odd (n - 2)``,
   manual_num 4, V ExpectGenuine, CNone),
  ("llist cyclic", ``(xs : num llist) <> llist$LCONS a xs``, I,
   V ExpectGenuine, CNone),
  ("llist iterates",
   ``(xs = llist$LCONS (a : num) xs /\ ys = zoo_manual_iterates (\b. a) b) ==>
     xs = ys``, I, V ExpectGenuine, CNone),
  ("bisim disabled", bisim_goal, upd_bisim_depth [~1] o upd_show_types true,
   V ExpectQuasiGenuine, CAny),
  ("bisim checked", bisim_goal, cards [1, 2, 3, 4, 5], V ExpectUnknown, CAny),
  ("subst1", ``~zoo_manual_loose t 0 ==> zoo_manual_subst1 sigma t = t``,
   cards [2], V ExpectUnknown, CAny),
  ("subst1 eval", ``~zoo_manual_loose t 0 ==> zoo_manual_subst1 sigma t = t``,
   cards [2] o upd_evals [``zoo_manual_subst1 sigma t``], V ExpectUnknown,
   CAny),
  ("reverse zip",
   ``LENGTH xs = LENGTH ys ==> REVERSE (ZIP (xs, ys)) = ZIP (xs, REVERSE ys)``,
   I, V ExpectGenuine, CSome),
  ("mono forced",
   ``(?g : 'a -> 'b. !x : 'b. g (f x) = x) ==> !y : 'a. ?x : 'b. y = f x``,
   mono, V ExpectUnknown, CAny),
  ("mono smart",
   ``(?g : 'a -> 'b. !x : 'b. g (f x) = x) ==> !y : 'a. ?x : 'b. y = f x``,
   I, V ExpectGenuine, CNone),
  ("AA dataset transforms",
   ``zoo_manual_dataset (zoo_manual_skew t) = zoo_manual_dataset t /\
     zoo_manual_dataset (zoo_manual_split t) = zoo_manual_dataset t``,
   cards [1, 2, 3], V ExpectUnknown, CAny),
  ("AA wf transforms",
   ``(zoo_manual_wf t ==> zoo_manual_skew t = t) /\
     (zoo_manual_wf t ==> zoo_manual_split t = t)``, cards [1, 2, 3, 4, 5],
   V ExpectUnknown, CAny),
  ("AA buggy insertion",
   ``zoo_manual_wf t ==> zoo_manual_wf (zoo_manual_insort1 t x)``, I,
   V ExpectGenuine, CSome),
  ("AA insertion eval",
   ``zoo_manual_wf t ==> zoo_manual_wf (zoo_manual_insort1 t x)``,
   upd_evals [``zoo_manual_insort1 t x``], V ExpectGenuine, CSome),
  ("AA corrected insertion",
   ``zoo_manual_wf t ==> zoo_manual_wf (zoo_manual_insort2 t x)``,
   cards [1, 2, 3, 4, 5], V ExpectUnknown, CAny),
  ("AA insertion dataset",
   ``zoo_manual_dataset (zoo_manual_insort2 t x) =
     {x} UNION zoo_manual_dataset t``, cards [1, 2, 3], V ExpectUnknown,
   CAny)]

val _ = mf_group "Hotel_Nits"
  (upd_card [(SOME ``:zoo_hotel_room``, [1]), (SOME ``:zoo_hotel_guest``, [2]),
             (SOME ``:zoo_hotel_guest option``, [3]),
             (SOME ``:zoo_hotel_key``, [4]), (SOME ``:zoo_hotel_state``, [6]),
             (NONE, [1, 2, 3, 4, 5, 6])]
   o upd_format [(NONE, [2])] o wf false o upd_show_consts true
   o upd_max_potential 0)
  [("pinned cards",
    ``zoo_hotel_pinned s r g ==> zoo_hotel_safe s r ==>
      g IN zoo_hotel_isin s r ==> zoo_hotel_owns s r = SOME g``, I,
    V ExpectGenuine, CNone)]

val _ = mf_group "refusal flips" I [
  ("RTC", ``RTC (r : num -> num -> bool) x y``, I, V ExpectGenuine, CNone),
  ("GSPEC over RTC", ``x IN GSPEC (\n : num. (n, RTC r n x))``, I,
   V ExpectUnknown, CAny)]

val _ = if selftest_level >= 2 then
  List.app register_ersatz
    [{original = {Thy = "refuteTableZoo", Name = "zoo_relation_inv"},
      replacement = {Thy = "relation", Name = "inv"}},
     {original = {Thy = "refuteTableZoo", Name = "zoo_bool_relcomp"},
      replacement = {Thy = "relation", Name = "O"}}]
  else ()

val _ = mf_group "ersatz relations"
  (upd_card [(SOME ``:num``, [2]), (NONE, [1])])
  [("inv argument order",
    ``~zoo_relation_inv (\n : num. \b : bool. n = 0 /\ b) T 0``, I,
    V ExpectGenuine, CSome),
   ("O argument order",
    ``~zoo_bool_relcomp (\b : bool. \n : num. b /\ n = 1)
                        (\n : num. \b : bool. n = 0 /\ b) 0 1``, I,
    V ExpectGenuine, CSome)]

(* Quickcheck and the model finder agree on decidable goals. *)

fun best_certainty outcome =
  case outcome of
      Counterexample cs =>
        if List.exists is_genuine cs then "genuine"
        else if List.exists is_quasi cs then "quasi" else "potential"
    | NoCounterexample => "none"
    | Unknown _ => "unknown"
    | _ => "fail"

val _ = mf_level2 "quickcheck and kodkod agree" (fn () =>
  let
    val qc_cfg = exhaustive |> upd_timeout 20.0 |> upd_size 4
      |> upd_substrate Compute |> upd_sequential true
    fun row (goal, has_cex, existence_only, adjusts) =
      let val qc = with_compset [zoo_wf_lfp_compute]
                     (fn () => refute qc_cfg goal) in
        is_cex qc = has_cex andalso
        List.all (fn adjust =>
          let val kk = refute (mf |> adjust) goal in
            is_cex kk = has_cex andalso
            (existence_only orelse best_certainty qc = best_certainty kk)
          end) adjusts
      end
  in
    List.all row [
      (``(b : bool)``, true, false, [I]),
      (``(x : refute$rf2) = rf2_1``, true, false, [I]),
      (``(x : 'a) = y``, true, true, [I]),
      (``REVERSE (xs : bool list) = xs``, true, false, [I]),
      (``(b : bool) \/ ~b``, false, false, [I]),
      (``(x : refute$rf2) = rf2_1 \/ x = rf2_2``, false, false, [I]),
      (``zoo_wf_lfp 2 ==> (2 : num) = 0``, true, false, [I]),
      (``zoo_wf_lfp 2``, false, true, [I]),
      (``zoo_special_f2 1 0 0 0 0 = zoo_special_f2 0 1 0 0 0``, true, false,
       [I, no_specialize]),
      (``(R : (unit # unit) -> (unit # unit) -> bool) ((), ()) ((), ()) \/
         ~R ((), ()) ((), ())``, false, false,
       [upd_box [(NONE, SOME true)], no_box])]
  end)

(* Soundness: true statements are never refuted; Unknown rows are
   bounds-relative facts the finder cannot decide. *)

fun sound_row group configure (name, goal, expect) =
  mf_level2 (group ^ ": " ^ name) (fn () =>
    (refute (mf |> configure |> upd_expect expect) goal; true))
fun sound_group group configure rows =
  List.app (sound_row group configure) rows

val _ = sound_group "soundness" I [
  ("reverse involution", ``REVERSE (REVERSE [T; F; T]) = [T; F; T]``,
   ExpectUnknown),
  ("closed", ``T``, ExpectNone),
  ("bool", ``(b : bool) \/ ~b``, ExpectNone),
  ("rf", ``(x : refute$rf2) = rf2_1 \/ x = rf2_2``, ExpectNone),
  ("mutual parity",
   ``(zoo_mutual_lfp n <=> zoo_even n) /\
     (zoo_mutual_other_lfp n <=> zoo_odd n)``,
   ExpectUnknown),
  ("unrolled mutual parity",
   ``(zoo_mutual_nonwf_lfp n <=> zoo_even n) /\
     (zoo_mutual_nonwf_other_lfp n <=> zoo_odd n)``, ExpectUnknown),
  ("coinductive gfp", ``zoo_guarded_gfp b <=> b``, ExpectUnknown),
  ("mutual gfp",
   ``(zoo_mutual_gfp b <=> b) /\ (zoo_mutual_other_gfp b <=> b)``,
   ExpectUnknown),
  ("llist injectivity",
   ``llist$LCONS (a : num) xs = llist$LCONS b ys ==> a = b``, ExpectUnknown),
  ("llist distinct", ``llist$LNIL <> llist$LCONS (a : num) xs``,
   ExpectUnknown),
  ("llist bisimulation", bisim_goal, ExpectUnknown),
  ("llist case",
   ``llist$llist_CASE (llist$LCONS (a : num) xs) T (\b tail. F) = F``,
   ExpectNone),
  ("lbtree injectivity",
   ``lbtree$Nd (a : num) l1 r1 = lbtree$Nd b l2 r2 ==>
     a = b /\ l1 = l2 /\ r1 = r2``, ExpectUnknown),
  ("lbtree distinct", ``lbtree$Lf <> lbtree$Nd (a : num) l r``, ExpectUnknown),
  ("lbtree bisimulation",
   ``(t = lbtree$Nd (a : num) t t /\ u = lbtree$Nd a u u) ==> t = u``,
   ExpectUnknown),
  ("lbtree leaf case",
   ``lbtree$lbtree_case T (\(a : num) l r. F) lbtree$Lf = T``, ExpectNone),
  ("lbtree node case",
   ``lbtree$lbtree_case T (\(a : num) l r. F) (lbtree$Nd b t u) = F``,
   ExpectNone),
  ("path injectivity",
   ``path$pcons (s : num) (l : bool) p = path$pcons t m q ==>
     s = t /\ l = m /\ p = q``, ExpectUnknown),
  ("path distinct",
   ``path$stopped_at (s : num) <> path$pcons s (l : bool) p``, ExpectUnknown),
  ("path bisimulation",
   ``(p = path$pcons (s : num) (l : bool) p /\ q = path$pcons s m q /\
      l = m) ==> p = q``, ExpectUnknown),
  ("typedef ABS/REP", ``zoo_three_abs (zoo_three_rep x) = (x : zoo_three)``,
   ExpectUnknown),
  ("typedef membership", ``zoo_three_rep (x : zoo_three) < 3``, ExpectUnknown),
  ("quotient ABS/REP",
   ``zoo_manual_my_int_abs (zoo_manual_my_int_rep x) =
     (x : zoo_manual_my_int)``, ExpectUnknown),
  ("quotient class",
   ``zoo_manual_my_int_rel p q ==>
     zoo_manual_my_int_abs p = zoo_manual_my_int_abs q``, ExpectUnknown)]

val _ = sound_group "binary soundness"
  (binary o upd_bits [4] o cards [1, 2, 3, 4])
  [("nat addition commutes", ``x + y = (y : num) + x``, ExpectUnknown),
   ("int addition commutes", ``x + y = (y : int) + x``, ExpectUnknown)]

val _ = sound_group "relation soundness" (cards [1, 2]) [
  ("double inverse", ``inv (inv (R : 'a -> 'b -> bool)) = R``, ExpectUnknown),
  ("composition associative",
   ``(((R : 'c -> 'd -> bool) O (rel2 : 'b -> 'c -> bool)) O
      (rel3 : 'a -> 'b -> bool)) = R O (rel2 O rel3)``, ExpectUnknown),
  ("inverse reverses composition",
   ``inv ((R : 'b -> 'c -> bool) O (rel2 : 'a -> 'b -> bool)) =
     inv rel2 O inv R``, ExpectUnknown),
  ("inverse application", ``inv (R : 'a -> 'b -> bool) y x <=> R x y``,
   ExpectUnknown)]

val frac_bounds = binary o upd_bits [4] o cards [1, 2, 3]

val _ = sound_group "rat soundness" frac_bounds (List.map (fn (n, g) =>
  (n, g, ExpectUnknown)) [
  ("additive identity", ``rat$rat_add x rat$rat_0 = (x : rat$rat)``),
  ("multiplicative identity", ``rat$rat_mul x rat$rat_1 = (x : rat$rat)``),
  ("addition commutes", ``rat$rat_add x y = rat$rat_add y (x : rat$rat)``),
  ("multiplication commutes",
   ``rat$rat_mul x y = rat$rat_mul y (x : rat$rat)``),
  ("additive inverse", ``rat$rat_add x (rat$rat_ainv x) = rat$rat_0``),
  ("double inverse", ``rat$rat_ainv (rat$rat_ainv x) = (x : rat$rat)``),
  ("strict irreflexive", ``~rat$rat_les x (x : rat$rat)``),
  ("reflexive", ``rat$rat_leq x (x : rat$rat)``),
  ("total", ``rat$rat_les x y \/ x = (y : rat$rat) \/ rat$rat_les y x``),
  ("antisymmetric",
   ``rat$rat_leq x y /\ rat$rat_leq y x ==> x = (y : rat$rat)``),
  ("inverse equality",
   ``(rat$rat_ainv x = rat$rat_ainv y) <=> x = (y : rat$rat)``),
  ("cancellation",
   ``(rat$rat_add z x = rat$rat_add z y) <=> x = (y : rat$rat)``)])

val _ = sound_group "real soundness" frac_bounds (List.map (fn (n, g) =>
  (n, g, ExpectUnknown)) [
  ("additive identity", ``realax$real_add x realax$real_0 = (x : real)``),
  ("additive identity numeral", ``realax$real_add x (0 : real) = (x : real)``),
  ("multiplicative identity",
   ``realax$real_mul x realax$real_1 = (x : real)``),
  ("multiplicative identity numeral",
   ``realax$real_mul x (1 : real) = (x : real)``),
  ("addition commutes", ``realax$real_add x y = realax$real_add y (x : real)``),
  ("multiplication commutes",
   ``realax$real_mul x y = realax$real_mul y (x : real)``),
  ("additive inverse",
   ``realax$real_add x (realax$real_neg x) = realax$real_0``),
  ("double inverse", ``realax$real_neg (realax$real_neg x) = (x : real)``),
  ("strict irreflexive", ``~realax$real_lt x (x : real)``),
  ("reflexive", ``realax$real_lte x (x : real)``),
  ("total", ``realax$real_lt x y \/ x = (y : real) \/ realax$real_lt y x``),
  ("antisymmetric",
   ``realax$real_lte x y /\ realax$real_lte y x ==> x = (y : real)``),
  ("inverse equality",
   ``(realax$real_neg x = realax$real_neg y) <=> x = (y : real)``),
  ("cancellation",
   ``(realax$real_add z x = realax$real_add z y) <=> x = (y : real)``),
  ("division equality",
   ``realax$real_of_num 1 / realax$real_of_num 2 =
     realax$real_of_num 2 / realax$real_of_num 4``)])

(* Named model-finder behaviours. *)

val _ = mf_test "polymorphic box patterns box concrete function arguments"
  (fn () =>
    let
      val goal = ``(f : (num -> bool) -> bool) p``
      fun check configure expected =
        refute (mf |> cards [1, 2] |> configure) goal
        |> cex_where (fn c =>
          Option.isSome (scope_of c ``:(num, bool) refute$funbox``)
          = expected)
    in
      check no_box false andalso
      check (upd_box [(SOME ``:num -> bool``, SOME true)]) true andalso
      check (upd_box [(SOME ``:'a -> bool``, SOME true)]) true
    end)

(* A function-typed argument is boxed whatever its
   result: a set or relation argument is an atom of a box type, whose card is
   searched like any other type's and honoured when [upd_card] names it. *)
local
  val set_box_ty = ``:(num, bool) refute$funbox``
  val set_goal = ``(f : num set -> bool) s``
  fun box_card c =
    case #model c of
        SOME {types, ...} =>
          Option.map (fn (_, values, _) => length values)
            (List.find (fn (ty, _, _) =>
              Type.compare (ty, set_box_ty) = EQUAL) types)
      | NONE => NONE
in
  val _ = mf_level2 "a set-typed argument is a box type of the model"
    (fn () =>
      refute (mf |> cards [1, 2]) set_goal
        |> cex_where (fn c => Option.isSome (box_card c)) andalso
      refute (mf |> cards [1, 2] |> no_box) set_goal
        |> cex_where (fn c => not (Option.isSome (box_card c))))

  val _ = mf_level2 "an explicit card of a set-typed argument's box is honoured"
    (fn () =>
      refute (mf |> upd_card [(SOME set_box_ty, [3]), (NONE, [2])])
        set_goal
        |> cex_where (fn c => scope_of c set_box_ty = SOME 3 andalso
                              box_card c = SOME 3))
end

val clean_certificate = certifies

val _ = mf_level2 "polymorphic goals are certified at small scopes" (fn () =>
  refute (mf |> cards [2]) ``(x : 'a) = y`` |> cex_where (fn c =>
    is_genuine c andalso Option.isSome (#cert c) andalso
    List.exists (fn (_, v) => Term.is_var v andalso
                              Type.is_vartype (Term.type_of v) andalso
                              String.isPrefix "a" (#1 (Term.dest_var v)))
      (#bindings c) andalso
    (case #model c of
         SOME {types, ...} =>
           List.exists (fn (ty, values, _) =>
             Type.is_vartype ty andalso length values >= 2) types
       | NONE => false)) andalso
  refute (mf |> cards [7]) ``(x : 'a) = y`` |> cex_where (fn c =>
    is_genuine c andalso Option.isSome (#cert c) andalso
    scope_of c ``:'a`` = SOME 2))

(* A circular [refute_simp] clause gives [zz_loose] no evidence that its
   recursion is well-founded, so it fixes nothing: its models are Potential,
   and the kernel, which evaluates by the definition, refutes them. *)
val zz_loose_def = TotalDefn.Define
  `zz_loose (n : num) = if n = 0 then 0n else zz_loose (n - 1)`
val zz_loose_circular =
  let
    val zero = prove (``!n. zz_loose n = 0``,
      Induct >> ONCE_REWRITE_TAC [zz_loose_def] >> simp [])
  in
    prove (``!n. zz_loose n = zz_loose (n - 1)``, simp [zero])
  end
fun with_loose_clause run =
  let val saved = #getDB Refute_Core.refute_simp ()
  in
    Portable.finally
      (fn () => #temp_setDB Refute_Core.refute_simp saved)
      (fn () => (#temp_setDB Refute_Core.refute_simp
                   (zz_loose_circular :: saved);
                 run ()))
      ()
  end

(* [zz_loose 0] is unconstrained, so this true goal has models, which
   replay at card 3 discards.  At card 8 the replay is cut to the two atoms
   [c] and [d] name; the cut model need not be a model, so one the
   evaluation makes true is kept uncertified. *)
val _ = mf_level2 "a cut universe that is no model stays uncertified"
  (fn () =>
    let
      val (outcome, text) = capture 2 (fn () =>
        with_loose_clause (fn () =>
          refute (mf |> cards [8] |> upd_quiet false)
            ``(c : 'a) <> d ==> zz_loose 0 = 0``))
    in
      cex_where (fn c => uncertified c andalso scope_of c ``:'a`` = SOME 8)
        outcome andalso
      String.isSubstring "Refute model replay: replayed with the universes \
        \restricted to the elements the values mention (" text andalso
      String.isSubstring "2 of its 8 elements): the kernel's evaluation \
        \contradicts the restricted model" text
    end)

(* Values that mention 7 to 10 atoms are replayed at [rf7] to [rf10]: a cut
   that keeps every atom restricts nothing, and one still over 10 has no
   replay. *)
local
  fun atoms n = List.tabulate (n, fn i =>
    mk_var ("x" ^ Int.toString (i + 1), alpha))
  fun pairs [] = []
    | pairs (x :: rest) = map (fn y => mk_eq (x, y)) rest @ pairs rest
  fun two_equal n = list_mk_forall (atoms n, list_mk_disj (pairs (atoms n)))
  fun universes values n =
    Refute_Cert_Model.replay_universes values [(alpha, atoms n)]
  fun kept_whole n = test
    ("a cut that keeps all " ^ Int.toString n ^ " atoms is no restriction")
    (fn () =>
      case universes (atoms n) n of
          Refute_Cert_Model.Within {universes = [(_, kept)],
                                    restriction = NONE} => length kept = n
        | _ => false)
  fun dropped_one n = test
    ("a cut to " ^ Int.toString n ^ " atoms that drops one says so")
    (fn () =>
      case universes (atoms n) (n + 1) of
          Refute_Cert_Model.Within {universes = [(_, kept)],
                                    restriction = SOME text} =>
            length kept = n andalso
            String.isSubstring (Int.toString n ^ " of its " ^
                                Int.toString (n + 1) ^ " elements") text
        | _ => false)
  fun certified_at n = mf_level2
    ("values that mention " ^ Int.toString n ^ " atoms are certified at rf" ^
     Int.toString n)
    (fn () =>
      refute (mf |> cards [n]) (two_equal n) |> cex_where (fn c =>
        is_genuine c andalso Option.isSome (#cert c) andalso
        scope_of c alpha = SOME n))
in
  val _ = List.app (fn n => (kept_whole n; dropped_one n)) [7, 10]
  val _ = test "values that mention 11 atoms have no replay" (fn () =>
    case universes (atoms 11) 11 of
        Refute_Cert_Model.Oversized text =>
          String.isSubstring "largest replay type has (10): " text andalso
          String.isSubstring "11 of its 11 elements" text
      | _ => false)
  val _ = List.app certified_at [7, 10]
  val _ = mf_level2 "values that mention 11 atoms stay uncertified"
    (fn () =>
      refute (mf |> cards [11]) (two_equal 11) |> cex_where (fn c =>
        is_genuine c andalso uncertified c andalso
        scope_of c alpha = SOME 11))
end

val _ = mf_level2 "type variables share a scope" (fn () =>
  refute (mf |> cards [1, 2] |> upd_max_potential 0)
    ``(?g : 'b -> 'a. !u : 'a. g (f u) = u) ==>
      !v : 'b. ?u : 'a.
        inv (\x : 'a. \y : 'b. y = f x) v u /\
        (((\y : 'b. \z : 'b. y = z) O (\x : 'a. \y : 'b. y = f x)) u v)``
  |> cex_where (fn c => is_genuine c andalso scope_of c ``:'a`` = SOME 1
                        andalso scope_of c ``:'b`` = SOME 2))

(* Adaptive refill must reach the solver before materializing the rest
   of a finite frontier. With batch size one the
   witness needs a later refill, so one batch cannot become a search cap. *)
val _ = mf_test "adaptive scopes are materialized one solver batch at a time"
  (fn () =>
    let
      val cfg = mf |> upd_iterative_card [(NONE, [1, 2, 3])]
        |> upd_batch_size 1 |> upd_quiet false
      val (result, text) = capture 2 (fn () =>
        refute cfg ``(x : refute$rf3) = y``)
      val frontiers = List.filter
        (String.isSubstring "Refute model scope frontier: ")
        (String.tokens (fn c => c = #"\n") text)
    in
      (case frontiers of
           first :: _ => String.isSuffix " = 1" first
         | [] => false) andalso
      length frontiers >= 2 andalso genuine result
    end)

val _ = mf_level2 "monotonicity is reported" (fn () =>
  let
    val base = mf |> cards [1, 2, 3] |> upd_tac_timeout 5.0 |> upd_quiet false
    val goal = ``p (x : 'a) /\ q (y : 'b)``
    val (_, smart) = capture 2 (fn () => refute base goal)
    val (_, forced) = capture 2 (fn () => refute (base |> mono) goal)
  in
    String.isSubstring "passed the monotonicity" smart andalso
    String.isSubstring "might be able to skip some scopes" smart andalso
    String.isSubstring "considered monotonic" forced
  end)

val _ = mf_level2 "max_genuine yields several distinct models" (fn () =>
  case refute (mf |> upd_card [(SOME ``:refute$rf3``, [3]), (NONE, [1])]
                  |> upd_max_potential 0 |> upd_max_genuine 3)
              ``(x : refute$rf3) = rf3_1`` of
      Counterexample cs =>
        length cs <= 3 andalso
        List.all (fn c => is_genuine c andalso Option.isSome (#cert c)) cs
        andalso
        length (Lib.op_mk_set Term.aconv
                  (List.mapPartial (fn c => Option.map #2 (List.find
                     (fn (v, _) => #1 (Term.dest_var v) = "x") (#bindings c)))
                   cs)) >= 2
    | _ => false)

val _ = mf_level2 "quantified goals get one certified model" (fn () =>
  refute (mf |> upd_card [(SOME ``:num``, [2]), (SOME ``:refute$rf3``, [3]),
                          (NONE, [1])]
             |> upd_max_potential 2 |> upd_max_genuine 1)
         ``?n : num. n <> n \/ (x : refute$rf3) = rf3_1``
  |> single_cex_where (fn c => is_genuine c andalso
                                Option.isSome (#cert c) andalso
                                tag_clean (valOf (#cert c))))

val _ = mf_level2 "a genuine model stops the potential search" (fn () =>
  case refute (mf |> upd_batch_size 1
                  |> upd_card [(SOME ``:num``, [2]),
                               (SOME ``:num list``, [1, 2]), (NONE, [1])]
                  |> upd_max_potential 2 |> upd_max_genuine 2)
              ``xs <> [] ==> HD (xs : num list) = 0`` of
      Counterexample cs =>
        length cs <= 2 andalso
        List.exists (fn c => is_genuine c andalso Option.isSome (#cert c)) cs
        andalso not (List.exists is_potential cs)
    | _ => false)

val _ = mf_level2 "a non-incremental solver is replaced with a warning"
  (fn () =>
    let
      val cfg = mf |> upd_card [(SOME ``:refute$rf3``, [3]), (NONE, [1])]
        |> upd_max_potential 0 |> upd_max_genuine 2 |> upd_quiet false
      val goal = ``(x : refute$rf3) = rf3_1``
      val (forced, forced_text) =
        capture 2 (fn () => refute (cfg |> upd_sat_solver "CryptoMiniSat_JNI")
                                   goal)
      val (_, smart_text) =
        capture 2 (fn () => refute (cfg |> upd_sat_solver "smart") goal)
    in
      is_cex forced andalso
      String.isSubstring
        "An incremental SAT solver is required: \"SAT4J\" will be used \
        \instead of \"CryptoMiniSat_JNI\"" forced_text andalso
      String.isSubstring "Using SAT solver \"SAT4J\"" smart_text andalso
      String.isSubstring "The following incremental solvers are configured:"
        smart_text
    end)

val _ = mf_level2 "cyclic codatatype countermodels" (fn () =>
  let val base = mf |> cards [2, 3] in
    refute (base |> upd_expect ExpectGenuine)
           ``(xs : num llist) <> llist$LCONS a xs``
    |> cex_where (fn c =>
         is_genuine c andalso
         List.exists (fn (_, v) =>
           String.isSubstring "\207\137" (Parse.term_to_string v))
           (#bindings c)) andalso
    List.all (fn goal => genuine (refute (base |> upd_expect ExpectGenuine)
                                         goal))
      [``t = lbtree$Nd (a : num) t t ==> t = lbtree$Lf``,
       ``lbtree$lbtree_case T (\(a : num) l r. F) t``,
       ``llist$llist_CASE (xs : num llist) T (\a tail. F)``,
       ``(p : (num, bool) path$path) <> path$pcons s l p``] andalso
    refute (base |> upd_bisim_depth [~1] |> upd_expect ExpectQuasiGenuine)
           bisim_goal
    |> cex_where (fn c =>
         case #certainty c of
             QuasiGenuine reasons =>
               List.exists (String.isSubstring "bisim_depth") reasons
           | _ => false)
  end)

val _ = mf_level2 "a registered codatatype gets cyclic countermodels"
  (fn () =>
    let
      val _ = register_codatatype
        {tyop = {Thy = "refuteTableZoo", Tyop = "zoo_stream"},
         case_const = ``zoo_stream_CASE``, constructors = [``zoo_scons``],
         witness = SOME zoo_stream_witness}
      val base = mf |> cards [2, 3]
      val eta = zoo_stream_eta |> Thm.INST_TYPE [Type.alpha |-> ``:num``]
        |> Thm.concl |> boolSyntax.strip_forall |> #2
    in
      genuine (refute (base |> upd_expect ExpectGenuine)
                      ``(s : num zoo_stream) <> zoo_scons a s``) andalso
      (* The stream's representation is a function
         type, a box whose card is below its exact one at these scopes: the
         guarded universal gives an unconfirmed candidate, which the law's
         refutation is not asked to report. *)
      let val outcome = refute (base |> upd_max_potential 0
                                     |> upd_expect ExpectUnknown) eta in
        bounds_clean outcome andalso
        unknown_with "card num zoo_stream" outcome
      end
    end)

val _ = mf_level2 "quotients and typedefs have countermodels" (fn () =>
  let
    val _ = register_quotient
      {qty = ``:zoo_bool_quot``, rty = ``:bool``, abs = ``zoo_bool_quot_abs``,
       rep = ``zoo_bool_quot_rep``, equiv_thm = zoo_bool_equiv}
    val cfg = mf |> upd_card [(SOME ``:zoo_bool_quot``, [2]),
                              (SOME ``:zoo_three``, [2]), (NONE, [2])]
  in
    genuine (refute cfg ``(x : zoo_bool_quot) = y``) andalso
    genuine (refute cfg ``zoo_three_abs (zoo_three_rep x) = (y : zoo_three)``)
  end)

val _ = mf_level2 "atoms can be named and lists finitized" (fn () =>
  let
    val atoms = [(SOME ``:'a``, ["scarlet", "azure"]), (NONE, [])]
    val named = mf |> upd_card [(SOME ``:'a``, [2]), (NONE, [1])]
      |> upd_atoms atoms |> upd_show_types true
    val lists = mf |> upd_card [(SOME ``:bool list``, [2]),
                                (SOME ``:bool``, [2]), (NONE, [1])]
  in
    #atoms (#mf named) = atoms andalso
    refute named ``(x : 'a) = y`` |> cex_where (fn c =>
      is_genuine c andalso Option.isSome (#cert c)) andalso
    is_cex (refute lists ``!xs : bool list. xs = []``) andalso
    is_cex (refute (lists |> upd_finitize [(SOME ``:bool list``, SOME true),
                                           (NONE, NONE)])
                   ``!xs : bool list. xs = []``)
  end)

val _ = mf_level2 "needed values are pinned into the model" (fn () =>
  let
    val base = mf |> upd_card [(SOME ``:num list``, [2]), (SOME ``:num``, [2]),
                               (NONE, [2])]
    val goal = ``(xs : num list) = []``
  in
    refute (base |> upd_need (SOME [``[1] : num list``])) goal
    |> cex_where (fn c =>
         case #model c of
             SOME {types, ...} =>
               List.exists (fn (ty, values, _) =>
                 ty = ``:num list`` andalso length values = 2 andalso
                 Term.aconv (List.nth (values, 1)) ``[1] : num list``) types
           | NONE => false) andalso
    unknown_with "no counterexample within the tested scopes"
      (refute (base |> upd_need (SOME [``[0] : num list``, ``[1] : num list``]))
              goal) andalso
    refute (mf |> upd_need (SOME [``SOME T``])) ``T`` == NoCounterexample
    andalso refute base ``(b : bool) \/ ~b`` == NoCounterexample andalso
    is_cex (refute base ``(xs : bool list) = []``)
  end)

val binary_ints_warning =
  "binary_ints\" will be ignored because of the presence of rationals"

val _ = mf_level2 "rat goals use the Frac encoding" (fn () =>
  let
    val (outcome, text) = capture 2 (fn () =>
      refute (mf |> binary |> cards [3] |> upd_quiet false)
             ``rat$rat_add x rat$rat_0 = rat$rat_0``)
  in
    outcome |> cex_where (fn c =>
      #backend c = "kodkod" andalso #substrate c = "kodkod" andalso
      List.exists (fn (_, v) => String.isSubstring " // "
                                  (Parse.term_to_string v)) (#bindings c))
    andalso String.isSubstring " // " text andalso
    String.isSubstring binary_ints_warning text
  end)

val _ = mf_level2 "real goals use the Frac encoding" (fn () =>
  let
    fun real_literal v =
      realSyntax.is_real_literal v orelse
      (realSyntax.is_div v andalso
       realSyntax.is_real_literal (#1 (realSyntax.dest_div v)) andalso
       realSyntax.is_real_literal (#2 (realSyntax.dest_div v)))
    val (outcome, text) = capture 2 (fn () =>
      refute (mf |> binary |> cards [3] |> upd_quiet false)
             ``realax$real_add x (0 : real) = (0 : real)``)
  in
    outcome |> cex_where (fn c =>
      #backend c = "kodkod" andalso
      List.exists (fn (v, x) =>
        real_literal x andalso
        String.isSubstring (Parse.term_to_string v ^ " = " ^
                            Parse.term_to_string x) text) (#bindings c))
    andalso String.isSubstring binary_ints_warning text
  end)

val _ = mf_level2 "real functions outside Frac are never Genuine" (fn () =>
  let
    val cfg = mf |> cards [2]
    val _ = refute (cfg |> upd_expect ExpectPotential)
                   ``real$sup (\r. r = (x : real)) = x + 1``
    val (_, text) = capture 2 (fn () =>
      refute (cfg |> upd_expect ExpectUnknown |> upd_quiet false)
             ``hreal_of_real (real_of_hreal h) = h``)
  in
    String.isSubstring "potentially spurious" text
  end)

val _ = mf_level2 "merge_type_vars trades scopes for coverage" (fn () =>
  let
    val base = mf |> cards (List.tabulate (71, fn _ => 1))
      |> upd_mono [(NONE, SOME false)] |> upd_finitize [(NONE, SOME false)]
      |> upd_need (SOME [``need_only : 'a``]) |> upd_max_potential 0
    val goal = ``(f : 'z -> 'z) x = f y ==> x = y``
  in
    unknown_with "scope limit reached; consider using \"mono\" or \
                 \\"merge_type_vars\" to prevent this"
      (refute (base |> upd_merge_type_vars false) goal) andalso
    unknown_with "no counterexample within the tested scopes"
      (refute (base |> upd_merge_type_vars true) goal)
  end)

val _ = mf_level2 "Num on atom-represented integers" (fn () =>
  let
    val cfg = mf |> unary |> cards [1, 2, 3, 4, 5, 6, 7, 8]
    fun sound goal =
      unknown_with "no counterexample within the tested scopes"
        (refute cfg goal)
  in
    is_cex (refute cfg ``!i : int. i < 0 ==> Num i = 0``) andalso
    sound ``!i : int. Num (-i) = Num i`` andalso
    sound ``!n : num. Num (&n) = n`` andalso
    sound ``Num (-1 : int) = 1`` andalso
    is_cex (refute cfg ``Num (-1 : int) = 2``)
  end)

val _ = mf_level2 "certificates replay at large and structured scopes"
  (fn () =>
    let
      val single = mf |> upd_batch_size 1 |> upd_max_potential 0
        |> upd_max_genuine 1
      fun replays cfg goal =
        refute cfg goal |> single_cex_where (clean_certificate goal)
    in
      replays (single |> upd_card [(SOME ``:num``, [32]), (NONE, [1])]
                 |> upd_need (SOME [``30 : num``, ``31 : num``]))
        ``(?x : num. p x) ==> !x. p x`` andalso
      refute (single |> upd_card [(SOME ``:num``, [7]), (NONE, [1])])
             ``(r : num -> num -> bool) x y ==> r y x``
      |> single_cex_where (fn c =>
           clean_certificate ``(r : num -> num -> bool) x y ==> r y x`` c
           andalso #backend c = "kodkod" andalso
           scope_of c ``:num`` = SOME 7 andalso
           (* a free relation is false outside the atoms, with no hole *)
           not (List.exists (fn (_, v) =>
             List.exists (fn fv => #1 (Term.dest_var fv) = "?")
               (Term.free_vars v)) (#bindings c))) andalso
      replays (single |> upd_card [(SOME ``:num list``, [2]),
                                   (SOME ``:num``, [1]), (NONE, [1])]
                 |> upd_need (SOME [``[0] : num list``, ``[] : num list``]))
        ``(?xs : num list. xs = [0]) ==> !ys : num list. ys = [0]`` andalso
      replays (single |> upd_card [(SOME ``:zoo_tree``, [2]),
                                   (SOME ``:num``, [1]), (NONE, [1])]
                 |> upd_need (SOME [``ZooLeaf 0``,
                                    ``ZooNode (ZooLeaf 0) (ZooLeaf 0)``]))
        ``(?t : zoo_tree. t = ZooLeaf 0) ==> !u : zoo_tree. u = ZooLeaf 0``
    end)

(* ------------------------------------------------------------------- *)
(* Leaf simplification.                                                 *)
(* ------------------------------------------------------------------- *)

val _ = section "leaf simplification"

val _ = test "a looping srw_ss conversion stops at the step limit" (fn () =>
  let
    val name = "refute_selftest_loop"
    val loop = simpLib.name_ss name (simpLib.conv_ss
      {name = name, key = NONE, trace = 2, conv = K (K Thm.REFL)})
    fun step _ input conversion =
      SOME (conversion input)
      handle Interrupt => raise Interrupt | _ => NONE
    val tm = ``(p : bool) /\ q``
    val _ = BasicProvers.augment_srw_ss [loop]
    val result = Exn.capture (Timeout.apply (Time.fromSeconds 30)
      (Refute_Cert.equality_portfolio 2 step)) tm
    val _ = BasicProvers.diminish_srw_ss [name]
  in
    case Exn.release result of
        SOME theorem => Term.aconv (Refute_Cert.rhs_of theorem) tm
      | NONE => false
  end)

(* Every candidate here is a counterexample once its 10^5 iterations are
   evaluated.  With a budget of 1000 steps each evaluation is cut short
   and the candidate counts as stuck, so the search ends incomplete
   instead of finding one or evaluating until the deadline. *)
val _ = test "a candidate's evaluation stops at its step budget" (fn () =>
  let
    val outcome =
      refute (exhaustive |> upd_substrate Compute |> upd_size 1
                         |> upd_max_steps 1000 |> upd_timeout 60.0)
             ``n < 2 ==> FUNPOW SUC 100000 n = 0``
  in
    unknown_with "search space not exhausted" outcome andalso
    not (unknown_with "timed out" outcome)
  end)

(* ------------------------------------------------------------------- *)
(* Word operation registry.                                            *)
(* ------------------------------------------------------------------- *)

val _ = section "word operation registry"

(* holdep does not follow the alias below, so the empty open names the
   dependency. *)
local open Refute_ModelFinder_Words in end

local
  structure W = Refute_ModelFinder_Words
  structure H = Refute_ModelFinder_HOL

  fun pow2 w = IntInf.pow (2, w)

  (* The boundary values of a width, with one value from the middle. *)
  fun boundary w =
    let
      val m = pow2 w
      fun add (v, acc) =
        if 0 <= v andalso v < m andalso not (List.exists (fn x => x = v) acc)
        then acc @ [v] else acc
    in
      foldl add []
        [0, 1, 2, m div 2 - 1, m div 2, m div 2 + 1, m - 2, m - 1, m div 3]
    end

  (* Rows of three or more arguments get fewer samples per position. *)
  fun word_samples arity w =
    if arity <= 2 then boundary w
    else List.filter (fn v => List.exists (fn x => x = v) (boundary w))
           [0, 1, pow2 w div 2, pow2 w - 1]
  fun num_samples arity =
    if arity <= 1 then [0, 1, 2, 7, 8, 9, 31, 32, 33, 255, 256, 257]
    else if arity = 2 then [0, 1, 7, 8, 9]
    else [0, 1, 7, 9]

  (* The widths the row's type variables are instantiated with, in the order
     the variables occur in the constant's type. *)
  fun instances k =
    case k of
        0 => [[]]
      | 1 => [[1], [8], [32], [256]]
      | 2 => [[1, 8], [8, 1], [8, 8], [32, 8], [8, 32], [256, 8], [8, 256]]
      | _ => [[8, 8, 8], [1, 8, 32], [32, 1, 8], [8, 32, 256], [256, 8, 1]]

  fun generic_constant ({Thy, Name, ...} : W.row) =
    Term.prim_mk_const {Thy = Thy, Name = Name}

  fun instantiate (row : W.row) widths =
    let
      val generic = generic_constant row
      val vars = Type.type_vars (Term.type_of generic)
    in
      Term.inst (ListPair.map (fn (v, w) =>
                   {redex = v, residue = fcpSyntax.mk_int_numeric_type w})
                 (vars, widths)) generic
    end

  fun positions c =
    let val (domains, range) = boolSyntax.strip_fun (Term.type_of c)
    in domains @ [range] end

  fun arbnum v = Arbnum.fromString (IntInf.toString v)

  fun literal ty W.Word v =
        wordsSyntax.mk_n2w (numSyntax.mk_numeral (arbnum v),
                            wordsSyntax.dest_word_type ty)
    | literal _ W.Num v = numSyntax.mk_numeral (arbnum v)
    | literal _ W.Char v = stringSyntax.mk_chr (numSyntax.mk_numeral (arbnum v))
    | literal _ W.Bool v = if v = 0 then boolSyntax.F else boolSyntax.T

  (* NONE where the term is not a value of the shape: a result HOL leaves
     unspecified stays an unevaluated term *)
  fun value_of W.Word t =
        (case Lib.total wordsSyntax.dest_n2w t of
             SOME (n, _) =>
               Option.mapPartial (fn n => IntInf.fromString (Arbnum.toString n))
                 (Lib.total numSyntax.dest_numeral n)
           | NONE => NONE)
    | value_of W.Char t = Option.map IntInf.fromInt (H.char_literal_code t)
    | value_of W.Num t =
        Option.mapPartial (fn n => IntInf.fromString (Arbnum.toString n))
          (Lib.total numSyntax.dest_numeral t)
    | value_of W.Bool t =
        if Term.aconv t boolSyntax.T then SOME 1
        else if Term.aconv t boolSyntax.F then SOME 0 else NONE

  fun tuples [] = [[]]
    | tuples (vs :: rest) =
        List.concat (map (fn v => map (fn t => v :: t) (tuples rest)) vs)

  fun ints xs = String.concatWith " " (map IntInf.toString xs)

  fun shape_name W.Word = "word" | shape_name W.Num = "num"
    | shape_name W.Char = "char" | shape_name W.Bool = "bool"

  (* an exponent HOL would compute in full, which the row leaves unknown *)
  fun over_bound ({Name, ...} : W.row) args =
    (Name = "word_exp" orelse Name = "word_exp_tailrec") andalso
    List.nth (args, 1) > W.exp_bound

  (* EVAL leaves [word_replicate 0 w] as it is (its compute rule starts at
     one copy), though the definition gives the zero word: the row follows
     the definition, so that tuple has no EVAL value to compare with *)
  fun eval_stuck ({Name, ...} : W.row) args =
    Name = "word_replicate" andalso List.hd args = 0

  (* A zero divisor gives HOL's value by [DIV_0] and [MOD_0]: [0w] for a
     quotient, the dividend for a remainder.  EVAL leaves [x // 0w] as
     [n2w (x DIV 0)], so those tuples are compared with that value. *)
  fun by_zero ({Name, ...} : W.row) args =
    if List.length args = 2 andalso List.nth (args, 1) = 0 then
      if Name = "word_div" orelse Name = "word_quot" then SOME 0
      else if Name = "word_mod" orelse Name = "word_rem" then
        SOME (List.hd args)
      else NONE
    else NONE

  (* [row] agrees with EVAL on every tuple of samples at one instance *)
  fun conforms (row : W.row) widths =
    let
      val c = instantiate row widths
      val types = positions c
      val arity = length (#args row)
      val word_widths = List.mapPartial (fn (W.Word, ty) => H.word_dimension ty
                                          | (W.Char, _) => SOME 8
                                          | _ => NONE)
                          (ListPair.zip (#args row @ [#res row], types))
      val argument_samples = ListPair.map (fn (shape, ty) =>
        case shape of
            W.Word => word_samples arity (valOf (H.word_dimension ty))
          | W.Char => word_samples arity 8
          | W.Num => num_samples arity
          | W.Bool => [0, 1]) (#args row, List.take (types, arity))
      fun ok args =
        let
          val expected = #sem row word_widths args
          val applied = Term.list_mk_comb (c,
            ListPair.map (fn ((s, ty), v) => literal ty s v)
              (ListPair.zip (#args row, List.take (types, arity)), args))
          val agrees =
            if over_bound row args then expected = NONE
            else if eval_stuck row args then expected = SOME 0
            else if Option.isSome (by_zero row args) then
              expected = by_zero row args
            else
              (* EVAL leaves a numeral above the width as it is ([2w] at
                 one bit), so a word result is compared modulo 2^width *)
              Option.map (fn v => if #res row = W.Word
                                  then IntInf.mod (v, pow2 (List.last
                                    word_widths))
                                  else v)
                (value_of (#res row)
                   (boolSyntax.rhs (Thm.concl (bossLib.EVAL applied)))) =
                     expected
        in
          agrees orelse
          (print ("\n  " ^ #Name row ^ " at widths " ^ ints (map IntInf.fromInt
            widths) ^
                  " on " ^ ints args ^ " disagrees with EVAL: the row gives " ^
                  (case expected of SOME v => IntInf.toString v | NONE =>
                    "unknown") ^
                  ", EVAL gives " ^
                  Parse.term_to_string
                    (boolSyntax.rhs (Thm.concl (bossLib.EVAL applied))) ^ "\n");
           false)
        end
    in
      List.all ok (tuples argument_samples)
    end

  (* EVAL does not terminate on [word_exp] at width 1: it cannot decide
     [word_mod e 2w] there ([2w] is [0w] in one bit) and unrolls the
     recursion for ever.  The row is compared with the definition's
     arithmetic at the other widths. *)
  fun row_instances (row : W.row) =
    let
      val all = instances
        (length (Type.type_vars (Term.type_of (generic_constant row))))
    in
      if #Name row = "word_exp" orelse #Name row = "word_exp_tailrec" then
        List.filter (fn widths => not (List.exists (fn w => w = 1) widths)) all
      else all
    end

  (* The value-level constants of wordsTheory: argument and result types
     all among words, num and bool. *)
  fun component_shape ty =
    if wordsSyntax.is_word_type ty then SOME W.Word
    else if H.is_char_type ty then SOME W.Char
    else if ty = numSyntax.num then SOME W.Num
    else if ty = Type.bool then SOME W.Bool
    else NONE
  fun value_level c =
    List.all (Option.isSome o component_shape) (positions c)
  val words_constants = Theory.constants "words"
  val value_constants = List.filter value_level words_constants
  fun name_of c = #Name (Term.dest_thy_const c)

  (* A value-level constant without a row, and why. *)
  val exclusions =
    [("BIT_SET",
      "no word in its type: a recursive definition over num that the \
      \definitional closure unfolds like any other, so there is no word \
      \operation to tabulate")]
in
  val _ = test "every row agrees with EVAL"
    (fn () =>
      List.all (fn (row : W.row) =>
        List.all (conforms row) (row_instances row) orelse
        (print ("\n  row " ^ #Name row ^ " disagrees with EVAL\n"); false))
        W.rows)

  val _ = test "every row names a constant of wordsTheory with its shapes"
    (fn () =>
      List.all (fn (row : W.row) =>
        #Thy row <> "words" orelse
        case List.find (fn c => name_of c = #Name row) words_constants of
            NONE => (print ("\n  " ^ #Name row ^ " is not in wordsTheory\n");
                     false)
          | SOME c =>
              map component_shape (positions c) =
              map SOME (#args row @ [#res row])
              orelse (print ("\n  " ^ #Name row ^ " has other shapes than " ^
                             String.concatWith " -> "
                               (map shape_name (#args row @ [#res row])) ^
                             "\n"); false)) W.rows)

  val _ = test "every value-level constant of wordsTheory has a row or a reason"
    (fn () =>
      let
        fun covered c =
          Option.isSome (W.find_row {Thy = "words", Name = name_of c}) orelse
          List.exists (fn (n, _) => n = name_of c) exclusions
        val missing = List.filter (not o covered) value_constants
        val stale = List.filter (fn (n, _) =>
          Option.isSome (W.find_row {Thy = "words", Name = n}) orelse
          not (List.exists (fn c => name_of c = n) value_constants)) exclusions
      in
        print ("\n  " ^ Int.toString (length value_constants) ^
               " value-level constants, " ^
               Int.toString (length (List.filter (fn (row : W.row) =>
                 #Thy row = "words") W.rows)) ^ " rows, " ^ Int.toString (length
                   exclusions) ^ " excluded\n");
        app (fn c => print ("  no row and no reason: " ^ name_of c ^ "\n"))
          missing;
        app (fn (n, _) => print ("  stale exclusion: " ^ n ^ "\n")) stale;
        null missing andalso null stale
      end)

  val _ = test "a table gives a result outside the carrier as unknown" (fn () =>
    let val carrier = {width = 2, values = [0, 1, 3]}
    in
      W.build_table (valOf (W.find_row {Thy = "words", Name = "word_add"}))
        [carrier, carrier, carrier] =
      [([0, 0], SOME 0), ([0, 1], SOME 1), ([0, 2], SOME 2),
       ([1, 0], SOME 1), ([1, 1], NONE), ([1, 2], SOME 0),
       ([2, 0], SOME 2), ([2, 1], SOME 0), ([2, 2], NONE)]
    end)

end

(* ------------------------------------------------------------------- *)
(* The value-list carrier: a type whose k atoms stand for a list of k   *)
(* values, every word width on it.                                      *)
(* ------------------------------------------------------------------- *)

val _ = section "value-list carrier"

local open Refute_ModelFinder_Words in end

local
  structure W = Refute_ModelFinder_Words
  val w8 = ``:word8``
  fun cards n = mf |> upd_card [(SOME w8, [n]), (NONE, [1])]
  fun word_card ty (c : counterexample) =
    case #scope c of
        SOME rows => Option.map #2 (List.find (fn (t, _) => t = ty) rows)
      | NONE => NONE
  fun found c = kodkod_genuine c
  fun mentions needle outcome =
    List.exists (String.isSubstring needle) (reasons_of outcome)
in

  val _ = mf_test "a 256-bit goal is searched with no 2^256 refusal" (fn () =>
    refute mf ``(w : 256 word) <> 5w``
    |> cex_where (fn c => found c andalso
                          binding_is c ``w : 256 word`` ``5w : 256 word``)
                            andalso
    not (mentions "atoms" (refute mf ``!a b : 256 word. a + b = b + a``)))

  val _ = mf_test "cards come from the window, the exact carrier last"
    (fn () =>
      refute (mf_wide |> upd_max_threads 1) ``(w : word8) <> 200w``
      |> cex_where (fn c => word_card w8 c = SOME 2) andalso
      (* 77 is no neighbour of 0 within ten values, so only the exact
         carrier, last in the window, finds it *)
      refute mf_wide ``w2n (a : word8) <> 77``
      |> cex_where (fn c => found c andalso word_card w8 c = SOME 256))

  val _ = mf_test "a fragment-typed goal never returns no counterexample"
    (fn () =>
      bounds_clean (refute (cards 3) ``(w : word8) + 0w = w``) andalso
      bounds_clean (refute (cards 2) ``!a b : word8. a + b = b + a``) andalso
      (* the control: a word type whose carrier is its exact size does
         support it *)
      refute word_cfg ``(w : 2 word) + 0w = w`` == NoCounterexample)

  val _ = mf_test "an atom prints as its value, not as a name"
    (fn () =>
      (* 1w and 255w are neighbours of 0, in neither literal of the goal *)
      refute (cards 4) ``(a : word8) = 0w \/ a = 200w``
      |> cex_where (fn c =>
           found c andalso
           (case binding c ``a : word8`` of
                SOME v => List.exists (fn w => Term.aconv v w)
                                      [``1w : word8``, ``255w : word8``]
              | NONE => false)))

  val _ = mf_test "an operation with a row is computed from its table"
    (fn () =>
      refute (cards 3) ``(a : word8) + 100w <> 100w``
      |> cex_where (fn c => found c andalso word_card w8 c = SOME 3 andalso
                            binding_is c ``a : word8`` ``0w : word8``))

  val _ = mf_test "an operation with no row is an unknown naming its constant"
    (fn () =>
      unknown_with "word operation words$word_modify is not encoded"
        (refute (cards 3) ``word_modify (\i b. ~b) (a : word8) <> a``))


end

(* The size of a numeral type is a numeral, and a
   literal beyond ML's int is unrepresentable rather than a declined goal. *)
local
  val big = "1606938044258990275541962092341162602522202993782792835301376"
  fun term_of s = Parse.Term [QUOTE s]
  fun found c = kodkod_genuine c
  fun declined outcome =
    List.exists (String.isSubstring "does not fit") (reasons_of outcome)
in

  val _ = mf_test "dimword of a numeral type is its exact power of two"
    (fn () =>
      refute mf ``(n : num) < dimword (:8) ==> n <> 255``
      |> cex_where (fn c => found c andalso
                            binding_is c ``n : num`` ``255n`` andalso
                            scope_of c ``:8`` = NONE) andalso
      bounds_clean (refute mf ``(n : num) < dimword (:8) ==> n <> 256``))

  val _ = mf_test
    "a num literal beyond ML's int is unrepresentable, not a declined goal"
    (fn () =>
      let val outcome = refute mf (term_of ("(n : num) <> " ^ big))
      in not (declined outcome) andalso bounds_clean outcome end)

end

(* ------------------------------------------------------------------- *)
(* Solver sessions: the search loop sees the   *)
(* solver only through submit / events / cancel / close.                 *)
(* ------------------------------------------------------------------- *)

val _ = section "solver sessions"

structure KK = Refute_Forl

(* A scripted solver: it hands out [events] one per [next], then calls
   [after] for every further [next] (which may block until the request's
   deadline, as a solver stuck on a hard problem does).  [calls] records
   what the search did to the session, in order. *)
fun scripted calls events after (req : KK.request) : KK.session =
  let
    val pending = ref (events req)
    val _ = calls := !calls @ ["submit " ^ Int.toString (length (#problems
      req))]
    fun note text = calls := !calls @ [text]
  in
    {next = fn () =>
       case !pending of
           event :: rest => (pending := rest; note "next"; event)
         | [] => (note "next"; after req),
     cancel = fn () => note "cancel",
     close = fn () => (note "close"; 0)}
  end

val true_goal = ``(n : num) < 3 ==> n <> 5``
val model_goal = ``(n : num) <> 2``

(* The session of a real solver, with its events and the search's calls
   to it logged. *)
fun spied log (req : KK.request) : KK.session =
  let
    val {next, cancel, close} = KK.kodkodi_session req
    fun note text = log := !log @ [text]
    val _ = note ("submit " ^ Int.toString (length (#problems req)))
  in
    {next = fn () =>
       let val event = next ()
       in
         note (case event of
                   KK.Sat (i, _) => "sat " ^ Int.toString i
                 | KK.Unsat i => "unsat " ^ Int.toString i
                 | KK.Ended _ => "ended");
         event
       end,
     cancel = fn () => (note "cancel"; cancel ()),
     close = fn () => (note "close"; close ())}
  end

(* [problem] with its formula True: any bounds-valid model satisfies it. *)
fun with_true_formula ({comment, settings, univ_card, tuple_assigns, bounds,
                        int_bounds, expr_assigns, ...} : KK.problem) =
  {comment = comment, settings = settings, univ_card = univ_card,
   tuple_assigns = tuple_assigns, bounds = bounds, int_bounds = int_bounds,
   expr_assigns = expr_assigns, formula = KK.True}

(* A real solver's session that keeps its first model event in [captured]. *)
fun capturing captured (req : KK.request) : KK.session =
  let
    val {next, cancel, close} = KK.kodkodi_session req
    fun next' () =
      let val event = next ()
      in
        (case (event, !captured) of
             (KK.Sat _, NONE) => captured := SOME event
           | _ => ());
        event
      end
  in {next = next', cancel = cancel, close = close} end

(* The models of [zz_loose 0 = 0] are Potential, so the kernel's refutation
   drops them without counting a refuted Genuine-rated model. *)
val _ = mf_test "a timeout in replay tracing cannot revive a refuted model"
  (fn () =>
    let
      val blocked = ref false
      val never = Synchronized.var "rejected model trace test" ()
      val refuted = refuted_models ()
      fun see text =
        if String.isSubstring "Refute model replay attempts:" text then
          (blocked := true;
           Synchronized.guarded_access never (fn _ => NONE))
        else ()
      fun backend ({debug, overlord, deadline, max_threads, max_file_size,
                    max_solutions, problems} : KK.request) =
        KK.kodkodi_session
          {debug = debug, overlord = overlord, deadline = deadline,
           max_threads = max_threads, max_file_size = max_file_size,
           max_solutions = max_solutions,
           problems = map with_true_formula problems}
      val (result, _) = capture_with see 2 (fn () =>
        KK.with_backend backend (fn () =>
          with_loose_clause (fn () =>
            refute (mf |> upd_card [(NONE, [2])] |> upd_timeout 4.0
                       |> upd_quiet false) ``zz_loose 0 = 0``)))
    in
      !blocked andalso unknown_with "timed out" result andalso
      refuted_models () = refuted
    end)

fun with_eval_conversion probe conv body =
  let
    val saved = computeLib.the_compset ()
    val augmented = computeLib.add_conv (probe, 1, conv)
      (computeLib.copy saved)
  in
    computeLib.put_compset augmented;
    Portable.finally (fn () => computeLib.put_compset saved) body ()
  end

(* The display callback blocks after replay, until the backend's timer. *)
val _ = mf_test "a timeout displaying a certificate keeps the decoded model"
  (fn () =>
    let
      val definition = new_definition ("zz_replay_cut_probe_def",
        ``zz_replay_cut_probe (n : num) = n``)
      val config = mf |> upd_timeout 4.0
        |> upd_evals [``zz_replay_cut_probe (n : num)``]
      val captured = ref NONE
      val _ = KK.with_backend (capturing captured) (fn () =>
        refute (config |> upd_timeout 120.0) model_goal)
      val completed_evals = ref false
      val blocked = ref false
      val never = Synchronized.var "certified display timeout test" ()
      fun probe tm =
        (completed_evals := true; Conv.REWR_CONV definition tm)
      fun display term =
        if !completed_evals then
          (blocked := true; Synchronized.guarded_access never (fn _ => NONE))
        else term
    in
      with_eval_conversion ``zz_replay_cut_probe`` probe (fn () =>
        case !captured of
            NONE => false
          | SOME event =>
              let
                val result = registration_context (fn () =>
                  (register_term_postprocessor ``:num`` display;
                   KK.with_backend
                     (scripted (ref []) (fn _ => [event])
                        (fn _ => KK.Ended {ending = KK.Finished, message = "",
                                           errors = []}))
                     (fn () => refute config model_goal)))
              in
                !blocked andalso
                cex_where (fn c => kodkod_genuine c andalso uncertified c
                  andalso binding_is c ``n : num`` ``2n``) result
              end)
    end)

(* Kodkodi solves the first problem of each request with its formula
   replaced by [True], so it finds a model of the true goal, as an unsound
   encoding would, one model per request.  [plan n] says what replay does
   with [zz_cap_probe] while the model of the [n]th request is replayed:
   [Refutes] reduces it, so replay refutes the model; [Stuck] leaves it,
   so the model gets no certificate; [Holds] blocks until the deadline.
   Each call has a goal of its own, so none is answered from another's
   cached batch.  A goal with free variables has no model of [True] that
   decodes, so its first request is answered instead by a model a real
   solve recorded ([recorded]). *)
local
  datatype replay = Refutes | Stuck | Holds
  val definition = new_definition ("zz_cap_probe_def",
    ``zz_cap_probe (n : num) = n``)
  val requests = ref 0
  (* The universe sizes of each request's problems, in order. *)
  val sent = ref ([] : int list list)
  fun counting session (request : KK.request) =
    (requests := !requests + 1;
     sent := !sent @ [map #univ_card (#problems request)];
     session request)
  fun one_model_request rewrite
        ({debug, overlord, deadline, max_threads, max_file_size, problems,
          ...} : KK.request) : KK.request =
    {debug = debug, overlord = overlord, deadline = deadline,
     max_threads = max_threads, max_file_size = max_file_size,
     max_solutions = 1, problems = rewrite problems}
  fun one_model rewrite = KK.kodkodi_session o one_model_request rewrite
  val stripping =
    counting (one_model (fn problems =>
      with_true_formula (hd problems) :: tl problems))
  val finished = KK.Ended {ending = KK.Finished, message = "", errors = []}
  fun answered events = KK.static_session (events @ [finished])
  fun recording event =
    counting (fn request =>
      if !requests = 1 then answered [event] else one_model I request)
  val never = Synchronized.var "refuted model cap tests" ()
  fun replaying plan body =
    let
      fun probe tm =
        case plan (!requests) of
            Refutes => Conv.REWR_CONV definition tm
          | Stuck => raise Conv.UNCHANGED
          | Holds =>
              (Synchronized.guarded_access never (fn _ => NONE); REFL tm)
    in
      requests := 0;
      sent := [];
      with_eval_conversion ``zz_cap_probe`` probe body
    end
  fun stripped plan config goal =
    replaying plan (fn () =>
      KK.with_backend stripping (fn () => refute config goal))
  (* The model a real solve of [seed] finds for the [index]th problem of
     its first request.  [seed] differs from the goal it is staged in by a
     numeral only, so their problems are laid out alike. *)
  fun record config seed index =
    let
      val captured = ref NONE
      val first = ref true
      fun only request =
        if !first then
          (first := false;
           capturing captured (one_model_request (fn problems =>
             [List.nth (problems, index)]) request))
        else answered []
      val _ = KK.with_backend only (fn () => refute config seed)
    in
      case !captured of
          SOME (KK.Sat (_, model)) => SOME (KK.Sat (index, model))
        | _ => NONE
    end
  fun recorded backend seed plan config goal =
    Option.map (fn event =>
        replaying plan (fn () =>
          KK.with_backend (backend event) (fn () => refute config goal)))
      (record config seed 0)
  fun kodkod_cexs (Counterexample cexs) =
        List.filter (fn c => #backend c = "kodkod") cexs
    | kodkod_cexs _ = []
  fun capped (c : counterexample) =
    uncertified c andalso
    (case #certainty c of
         Potential reasons => List.exists
           (String.isPrefix "kernel replay refuted another model") reasons
       | _ => false)
  fun all_capped outcome =
    List.all capped (kodkod_cexs outcome) andalso
    not (List.exists is_genuine (kodkod_cexs outcome))
  fun first_refutes n = if n <= 1 then Refutes else Stuck
  val config = mf |> upd_timeout 4.0
in
(* The model after the refuted one is held to the deadline, so it would be
   Genuine without a certificate.  A later call with no refutation keeps
   such a model Genuine, and with replay off the true goal is never
   Genuine. *)
val _ = mf_test "a refuted model caps the backend's uncertified ones"
  (fn () =>
    let
      val refuted = refuted_models ()
      val result =
        stripped (fn n => if n <= 1 then Refutes else Holds) config
          ``zz_cap_probe 0 = 0``
      val twin = replaying (K Holds) (fn () =>
        refute config ``zz_cap_probe 0 = 1``)
      val unreplayed =
        refute (config |> upd_certify false) ``zz_cap_probe 1 = 1``
    in
      refuted_models () = refuted + 1 andalso
      List.exists capped (kodkod_cexs result) andalso all_capped result
      andalso
      List.exists (fn c => is_genuine c andalso uncertified c)
        (kodkod_cexs twin) andalso
      not (List.exists is_genuine (kodkod_cexs unreplayed))
    end)

(* The first model gets no certificate and spends one of two Genuine
   slots; replay refutes the second.  The first is reported, capped, though
   no Potential slot is left. *)
val _ = mf_test "a model kept before the refutation is capped"
  (fn () =>
    let
      val refuted = refuted_models ()
      val result =
        stripped (fn n => if n = 2 then Refutes else Stuck)
          (config |> upd_max_genuine 2 |> upd_max_potential 0)
          ``zz_cap_probe 2 = 2``
    in
      refuted_models () = refuted + 1 andalso
      length (kodkod_cexs result) = 1 andalso all_capped result
    end)

(* After the refutation every model is uncertified and capped: each spends
   a Potential slot, none is reported once none is left, and the search
   goes on. *)
val _ = mf_test "a capped model spends a Potential slot"
  (fn () =>
    let
      val none_left = stripped first_refutes
        (config |> upd_max_potential 0) ``zz_cap_probe 3 = 3``
      val one_slot = stripped first_refutes
        (config |> upd_max_potential 1) ``zz_cap_probe 4 = 4``
    in
      null (kodkod_cexs none_left) andalso
      length (kodkod_cexs one_slot) = 1 andalso all_capped one_slot andalso
      !requests > 2
    end)

(* The first request's model, of [n = 0], is refuted.  With two Genuine
   slots, the second request's model spends the only Potential slot.  The
   round still goes on with the problems of the batch that have no result
   yet, a scope's sound and liberal problem among them. *)
val _ = mf_test
  "a spent Potential slot does not end the round after a refutation"
  (fn () =>
    let
      val refuted = refuted_models ()
      fun goal k =
        ``zz_cap_probe n <> ^k /\ (xs : (num -> bool) list) <> [\n. T]``
      val result = recorded recording (goal ``0n``) first_refutes
        (config |> upd_max_genuine 2 |> upd_max_potential 1) (goal ``1n``)
      fun twice cards card =
        length (List.filter (fn other => other = card) cards) > 1
    in
      Option.isSome result andalso refuted_models () = refuted + 1 andalso
      case !sent of
          _ :: second :: third :: _ =>
            length third < length second andalso
            third = List.drop (second, length second - length third) andalso
            List.exists (twice third) third
        | _ => false
    end)

(* The first request's model, of [n = 0], is refuted; the next request
   finds [n = 1], which replay certifies.  With no Potential slot left,
   that model is still kept, as Genuine. *)
val _ = mf_test "a certified model after a refutation spends a Genuine slot"
  (fn () =>
    let
      val refuted = refuted_models ()
      val result = recorded recording ``zz_cap_probe n <> 0`` (K Refutes)
        (config |> upd_max_potential 0) ``zz_cap_probe n <> 1``
      fun certified (c : counterexample) =
        is_genuine c andalso not (uncertified c) andalso
        binding_is c ``n : num`` ``1n``
    in
      refuted_models () = refuted + 1 andalso
      (case result of
           SOME outcome => List.exists certified (kodkod_cexs outcome)
         | NONE => false)
    end)

(* One round answers three recorded models: one of [n = 1] from the first
   scope's sound problem, one of [n = 0] from the same problem and one of
   [n = 1] from its liberal problem.  Replay is stuck on the first, which
   spends a Genuine slot and leaves no Potential one, and refutes the
   second.  The liberal model is then replayed, and its certificate fills
   the other Genuine slot. *)
val _ = mf_test "a liberal model after a refutation can fill a Genuine slot"
  (fn () =>
    let
      fun goal k =
        ``zz_cap_probe n <> ^k /\ (xs : (num -> bool) list) <> [\m. m = 9]``
      val config =
        config |> upd_card [(NONE, [1, 2])] |> upd_max_genuine 2
      val events = List.mapPartial (fn (seed, index) =>
          record config (goal seed) index)
        [(``1n``, 0), (``0n``, 0), (``1n``, 1)]
      val refuted = refuted_models ()
      val handed = ref 0
      fun staged _ =
        let
          val {next, cancel, close} =
            answered (if !requests = 1 then events else [])
        in
          {next = fn () => (handed := !handed + 1; next ()),
           cancel = cancel, close = close}
        end
      val result =
        replaying (fn _ => if !handed <= 1 then Stuck else Refutes)
          (fn () =>
            KK.with_backend (counting staged) (fn () =>
              refute config (goal ``1n``)))
    in
      length events = 3 andalso refuted_models () = refuted + 1 andalso
      List.exists (fn c => is_genuine c andalso not (uncertified c))
        (kodkod_cexs result)
    end)

(* A call ended by [Thread.kill] while its model finder replays leaves
   that replay running: with a second backend, which answers at once, the
   model finder runs on a worker of its own.  The replay refutes its
   first model, of [zz_cap_probe 5], only once the next call replays its
   own, and leaves its later models uncertified, so the killed call ends.
   That replay waits for the count, which moves only once the refuting
   backend is recorded.  The refutation caps nothing in the next call,
   whose model replay leaves uncertified. *)
val _ = mf_test "a refutation left by a killed call does not cap the next"
  (fn () =>
    let
      val refuted = refuted_models ()
      val config = config |> upd_timeout 60.0
      val enabled = ref false
      val _ = register_backend
        (stub "selftest-killed-replay-peer" ~77 enabled
           (fn _ => fn _ => Unknown []))
      val killed = config |> upd_sequential false
        |> only [ModelFinder, RegisteredBackend "selftest-killed-replay-peer"]
      (* Whether the killed call's replay started and may go on, and
         whether that call ended. *)
      val gate = Synchronized.var "killed call's replay"
        {started = false, go = false, ended = false}
      fun until_refuted tries =
        if refuted_models () > refuted orelse tries = 0 then ()
        else (OS.Process.sleep (Time.fromMilliseconds 50);
              until_refuted (tries - 1))
      val held = ref true
      fun probe tm =
        if aconv (rand tm) ``5n`` then
          if !held then
            (held := false;
             Synchronized.change gate (fn {go, ended, ...} =>
               {started = true, go = go, ended = ended});
             Synchronized.guarded_access gate (fn state =>
               if #go state then SOME ((), state) else NONE);
             Conv.REWR_CONV definition tm)
          else raise Conv.UNCHANGED
        else
          (Synchronized.change gate (fn {started, ended, ...} =>
             {started = started, go = true, ended = ended});
           until_refuted 1200;
           raise Conv.UNCHANGED)
      fun call () =
        Portable.finally
          (fn () => Synchronized.change gate (fn {started, go, ...} =>
             {started = started, go = go, ended = true}))
          (fn () => ignore (refute killed ``zz_cap_probe 5 = 5``)) ()
        handle _ => ()
      (* False if the call ended first or a minute passed. *)
      fun replay_started () =
        let val limit = Time.now () + Time.fromSeconds 60
        in
          Synchronized.timed_access gate (K (SOME limit)) (fn state =>
            if #started state orelse #ended state
            then SOME (#started state, state)
            else NONE) = SOME true
        end
    in
      with_enabled [enabled] (fn () =>
      with_eval_conversion ``zz_cap_probe`` probe (fn () =>
        KK.with_backend stripping (fn () =>
          let
            val caller = Standard_Thread.fork
              {name = "selftest killed replay caller", stack_limit = NONE,
               interrupts = false}
              call
          in
            replay_started () andalso
            let
              val _ = Thread.kill caller
              val result = refute config ``zz_cap_probe 6 = 6``
            in
              refuted_models () = refuted + 1 andalso
              List.exists (fn c => is_genuine c andalso uncertified c)
                (kodkod_cexs result)
            end
          end)))
    end)
end

local
  structure MFM = Refute_ModelFinder_Model
  fun wait_until time =
    let
      val elapsed = Synchronized.var "test deadline elapsed" false
      val wake = Event_Timer.request (time + Time.fromMilliseconds 10)
        (fn () => Synchronized.change elapsed (fn _ => true))
    in
      Portable.finally (fn () => ignore (Event_Timer.cancel wake))
        (fn () => Synchronized.guarded_access elapsed
          (fn true => SOME ((), true) | false => NONE)) ()
    end
in
val _ = test "a certificate completed before the replay cutoff is kept"
  (fn () => registration_context (fn () =>
    let
      val backend = "selftest-replay-cutoff"
      val enabled = ref true
      val reached = ref false
      val definition = new_definition ("zz_replay_evals_probe_def",
        ``zz_replay_evals_probe (n : num) = n``)
      val reconstruction : MFM.reconstruction =
        {bindings = [(``n : num``, ``2n``)], evals = [],
         skolems = [], consts = [], types = [], codatatypes_ok = true}
      fun run cfg _ =
        let
          val context = Refute_Core.search_context_for cfg backend
          val deadline = #deadline context ()
          val replay_deadline = Time.- (deadline, Time.fromSeconds 2)
          val prepared = MFM.prepare_certification
            {executable = true, original = model_goal,
             eval_terms = [``zz_replay_evals_probe (n : num)``],
             reconstruction = reconstruction, certification = reconstruction,
             replay_sidecar = {holes = [], completed = false},
             replay_hints = [],
             cex = stub_cex backend (Potential ["test encoding"]),
             sound = false, genuine_means_genuine = false,
             reasons = ["test encoding"], deadline = SOME replay_deadline}
          fun probe tm =
            let val before_cutoff = Time.now () < replay_deadline
            in
              wait_until replay_deadline;
              reached := (before_cutoff andalso Time.now () < deadline);
              Conv.REWR_CONV definition tm
            end
          fun deliver MFM.Drop = NoCounterexample
            | deliver (MFM.Keep cex) = Counterexample [cex]
        in
          with_eval_conversion ``zz_replay_evals_probe`` probe (fn () =>
            MFM.finish_certification
              {deadline = deadline, replay_deadline = replay_deadline}
              (MFM.snapshot_term_postprocessors ()) reconstruction prepared
              deliver)
        end
      val _ = register_backend (stub backend 50 enabled run)
      val result = refute (default_config |> quiet |> upd_timeout 4.0
        |> only [RegisteredBackend backend]) model_goal
    in
      !reached andalso cex_where (fn c =>
        #backend c = backend andalso is_genuine c andalso
        certifies model_goal c andalso binding_is c ``n : num`` ``2n``) result
    end))

val _ = test "the backend deadline defers until replay publication"
  (fn () => registration_context (fn () =>
    let
      val backend = "selftest-replay-publication"
      val enabled = ref true
      val in_time = ref false
      val reconstruction : MFM.reconstruction =
        {bindings = [], evals = [], skolems = [], consts = [],
         types = [], codatatypes_ok = true}
      fun run cfg _ =
        let
          val context = Refute_Core.search_context_for cfg backend
          val deadline = #deadline context ()
          val replay_deadline = Time.- (deadline, Time.fromMilliseconds 100)
          val prepared = MFM.prepare_certification
            {executable = false, original = ``F``, eval_terms = [],
             reconstruction = reconstruction, certification = reconstruction,
             replay_sidecar = {holes = [], completed = false},
             replay_hints = [], cex = stub_cex backend Genuine, sound = true,
             genuine_means_genuine = true, reasons = [],
             deadline = SOME replay_deadline}
          fun deliver MFM.Drop = NoCounterexample
            | deliver (MFM.Keep cex) =
                let
                  val _ = in_time := Time.now () < deadline
                  val _ = wait_until deadline
                in
                  Refute_Core.publish_counterexamples [cex];
                  NoCounterexample
                end
        in
          MFM.finish_certification
            {deadline = deadline, replay_deadline = replay_deadline}
            (MFM.snapshot_term_postprocessors ()) reconstruction prepared
            deliver
        end
      val _ = register_backend (stub backend 50 enabled run)
      val result = refute (default_config |> quiet |> upd_timeout 1.0
        |> only [RegisteredBackend backend]) ``F``
    in
      !in_time andalso cex_where (fn c =>
        #backend c = backend andalso is_genuine c andalso uncertified c)
        result
    end))

(* A Ctrl-C (a broadcast interrupt) landing while a verdict is delivered
   waits until it is published, then reaches the delivering thread; a plain
   mask would drop it. *)
val _ = test "a Ctrl-C during replay publication is deferred, not dropped"
  (fn () => Thread_Attributes.with_attributes
    Thread_Attributes.private_interrupts (fn _ =>
    let
      val reconstruction : MFM.reconstruction =
        {bindings = [], evals = [], skolems = [], consts = [],
         types = [], codatatypes_ok = true}
      val deadline = Time.+ (Time.now (), Time.fromSeconds 60)
      val prepared = MFM.prepare_certification
        {executable = false, original = ``F``, eval_terms = [],
         reconstruction = reconstruction, certification = reconstruction,
         replay_sidecar = {holes = [], completed = false},
         replay_hints = [], cex = stub_cex "selftest-replay-ctrl-c" Genuine,
         sound = true, genuine_means_genuine = true, reasons = [],
         deadline = SOME deadline}
      val published = ref false
      val reached = ref false
      fun deliver _ = (Thread.broadcastInterrupt (); published := true)
      val worker = Standard_Thread.fork
        {name = "selftest publication", stack_limit = NONE,
         interrupts = true}
        (fn () =>
          (MFM.finish_certification
             {deadline = deadline, replay_deadline = deadline}
             (MFM.snapshot_term_postprocessors ()) reconstruction prepared
             deliver;
           OS.Process.sleep (Time.fromSeconds 5))
          handle Interrupt => reached := !published)
    in
      Standard_Thread.join worker;
      !reached
    end))
end

val _ = mf_test "a model event stops the search and cancels the session"
  (fn () =>
    let
      val log = ref []
      val result = KK.with_backend (spied log) (fn () =>
        refute mf model_goal)
      val tail = List.rev (List.take (List.rev (!log), 3))
    in
      result |> cex_where (fn c => kodkod_genuine c andalso
        binding_is c ``n : num`` ``2n``) andalso
      (case tail of
           [sat, "cancel", "close"] => String.isPrefix "sat " sat
         | _ => false) andalso
      length (List.filter (fn call => call = "close") (!log)) = 1
    end)

(* A Ctrl-C (a broadcast interrupt) landing in the close of a finished
   session, before the rest of its problems are resubmitted, is deferred
   until the close is done, then reaches the caller; a plain mask would
   drop it and the search would go on. *)
val _ = mf_test "a Ctrl-C during the early close reaches the caller"
  (fn () =>
    let
      val sent = ref false
      fun interrupting req =
        let val {next, cancel, close} = KK.kodkodi_session req
        in
          {next = next, cancel = cancel,
           close = fn () =>
             (if !sent then ()
              else (sent := true; Thread.broadcastInterrupt ());
              close ())}
        end
    in
      (ignore (KK.with_backend interrupting (fn () =>
         refute mf_num3 ``~zoo_rb_nm 1``)); false)
      handle Interrupt => !sent
    end)

val _ = mf_test "an unnumbered solver error is counted and tied to the problems"
  (fn () =>
    let
      val calls = ref []
      val ended = KK.Ended {ending = KK.Finished, message = "",
                            errors = [("boom", 2)]}
      val submits = ref 0
      (* the first batch ends with the error, later ones finish cleanly *)
      fun events (req : KK.request) =
        (submits := !submits + 1;
         if !submits = 1 then [KK.Unsat 0, ended]
         else List.tabulate (length (#problems req), KK.Unsat) @
              [KK.Ended {ending = KK.Finished, message = "", errors = []}])
      val result = KK.with_backend (scripted calls events (fn _ => ended))
        (fn () => refute mf true_goal)
    in
      is_unknown result andalso
      unknown_with "solver error (2 times): boom" result andalso
      unknown_with "7 problems ended with no result" result andalso
      progress_has ["solver errors 2"] result andalso
      not (bounds_clean result)
    end)

(* A solver that finds no model of any problem.  The batches it answers
   are cached as a real solver's are, so only the hook keeps its answers
   and the real solver's apart. *)
local
  val finished = KK.Ended {ending = KK.Finished, message = "", errors = []}
  fun no_models calls =
    scripted calls
      (fn req => List.tabulate (length (#problems req), KK.Unsat) @ [finished])
      (fn _ => finished)
  val config = mf |> upd_card [(NONE, [3])]
in
val _ = mf_test "a scripted answer is not used after its backend hook"
  (fn () =>
    let
      val goal = ``(n : num) <> 1``
      val _ = KK.with_backend (no_models (ref [])) (fn () =>
        refute config goal)
    in
      refute config goal |> cex_where (fn c =>
        kodkod_genuine c andalso binding_is c ``n : num`` ``1n``)
    end)

val _ = mf_test "an answer cached before a backend hook is not used in it"
  (fn () =>
    let
      val goal = ``(n : num) + 0 = n``
      val calls = ref []
      val _ = refute config goal
      val _ = KK.with_backend (no_models calls) (fn () => refute config goal)
    in
      not (null (!calls))
    end)
end

(* ------------------------------------------------------------------- *)
(* The boxing pass on shared terms.           *)
(* ------------------------------------------------------------------- *)

val _ = section "boxing on shared terms"

local
  structure MFH = Refute_ModelFinder_HOL
  structure MFP = Refute_ModelFinder_Preproc
  val plain_context = MFH.make_context (#mf mf) []

in

(* Coercing a value to a pair of its selectors copies it into each of them,
   so each coercion doubles a value that nests another coercion's result.  A
   large value is bound once instead, so the coercion adds a constant to its
   size, and coercing the binding back gives the value itself. *)
val _ = test "coercing a large pair-boxed value binds it once" (fn () =>
  let
    val pair_ty = ``:num # num``
    val boxed_ty = MFH.box_type plain_context MFH.InPair pair_ty
    val f = Term.mk_var ("f", Type.-->(boxed_ty, Type.-->(boxed_ty, boxed_ty)))
    fun build 0 = Term.mk_var ("p", boxed_ty)
      | build k = let val below = build (k - 1)
                  in Term.list_mk_comb (f, [below, below]) end
    fun tree_size term =
      if Term.is_comb term then
        1 + tree_size (Term.rator term) + tree_size (Term.rand term)
      else if Term.is_abs term then 1 + tree_size (#2 (Term.dest_abs term))
      else 1
    val value = build 9
    val coerced = MFH.coerce_term plain_context pair_ty boxed_ty value
    val small = build 2
    val back = MFH.coerce_term plain_context boxed_ty pair_ty
      (MFH.coerce_term plain_context pair_ty boxed_ty small)
  in
    MFH.is_pairbox_type boxed_ty andalso
    tree_size coerced <= tree_size value + 30 andalso
    Term.aconv back small
  end)
end

(* Every boxing call the selftest's model-finder goals make was compared
   with the unshared pass's by the hook installed after [mf_test]. *)
val _ = mf_test
  "every boxing call of the selftest agrees with the unshared pass"
  (fn () => !box_compared > 0 andalso null (!box_disagreed))

(* ------------------------------------------------------------------- *)
(* Definition lookup and registries, once per *)
(* context.                                                             *)
(* ------------------------------------------------------------------- *)

val _ = section "preprocessing lookups"

local
  structure MFH = Refute_ModelFinder_HOL
  structure MFP = Refute_ModelFinder_Preproc

  val zz_twice_def = Define `zz_twice (x : num) = x + x`

  fun scans (context : MFH.mf_context) = !(#registry_scans (#counts context))

  (* [template] with each of [count] numerals in place of [i], as one
     conjunction. *)
  fun occurrences count template =
    boolSyntax.list_mk_conj (List.tabulate (count, fn index =>
      Term.subst [{redex = ``i : num``,
                   residue = numSyntax.term_of_int index}] template))

  (* A constant from each registry the unfolding consults per occurrence:
     a case constant, a record field read and its update, a whacked
     constant, a constant with an ersatz replacement, constants that are
     defined by an equation and by simplification rules. *)
  val template =
    ``((case (opt : num option) of NONE => 0 | SOME k => k + i) = i) /\
      (rg_field (r : rg_record) = i) /\
      (rg_field (r with rg_field := i) = i) /\
      (I (n : num) = i) /\
      (CARD (s : num set) = i) /\
      (DISJOINT s (t : num set)) /\
      (MAX n i = i) /\
      (zz_twice (n : num) = i)``

  fun fresh_context () =
    MFH.make_context (#mf (mf |> upd_whack [``I : 'a -> 'a``])) []
in

val _ = test "preprocessing enumerates no registry per occurrence" (fn () =>
  let
    val context = fresh_context ()
    val start = scans context
    val _ = MFP.preprocess_formulas context
      (boolSyntax.mk_neg (occurrences 20 template))
  in
    scans context = start
  end)
end

(* ------------------------------------------------------------------- *)
(* The theory-wide tables, kept across calls, and *)
(* the passes of preprocessing.                                             *)
(* ------------------------------------------------------------------- *)

val _ = section "theory tables across calls"

local
  structure MFH = Refute_ModelFinder_HOL
  structure MFP = Refute_ModelFinder_Preproc

  val zz_cached_def = Define `zz_cached (x : num) = x + x`
  val zz_rec_def = Define `(zz_rec 0 = 1) /\ (zz_rec (SUC n) = 2 * zz_rec n)`

  fun call goal = refute (mf |> upd_timeout 30.0) goal

  fun scans_during action =
    let
      val before = !MFH.ancestry_scans
      val result = action ()
    in (!MFH.ancestry_scans - before, result) end

  (* A call builds the axiom list and the tables once each, whatever the
     theory state. *)
  val per_call = 2
in
val _ = mf_test "a constant defined after a call is seen by the next call"
  (fn () =>
    let
      val _ = call ``zz_cached (x : num) = x + x``
      val _ = Define `zz_defined_late (x : num) = x + 1`
      val seen = MFH.def_of_const (MFH.make_context (#mf mf) [])
                   ``zz_defined_late``
    in
      Option.isSome seen andalso
      not (Option.isSome (first_cex
        (call ``zz_defined_late (x : num) = x + 1``)))
    end)

val _ = mf_test "a second call on an unchanged theory scans no ancestor"
  (fn () =>
    let
      val goal = ``zz_cached (x : num) = x + x``
      val (first, _) = scans_during (fn () => call goal)
      val (second, _) = scans_during (fn () => call goal)
      val (outside, _) = scans_during (fn () =>
        (MFH.make_context (#mf mf) []; MFH.all_nondefs_of ()))
    in
      first <= per_call andalso second = 0 andalso outside = 0
    end)

(* A preprocessing pass that outruns the deadline ends the call with its
   name and the count it had reached.  The observer raises what the pass's
   deadline check raises, so no wall clock decides where the call ends. *)
val _ = mf_test "a goal ended in a preprocessing pass names the pass and counts"
  (fn () =>
    let
      fun observe text =
        if String.isPrefix "choosing binary integers over " text then
          raise Timeout.TIMEOUT Time.zeroTime
        else ()
      val _ = MFP.pass_observer := observe
      val result = Portable.finally
        (fn () => MFP.pass_observer := (fn _ => ()))
        (fn () => refute mf ``zz_cached (x : num) = x + x``) ()
    in
      unknown_with "timed out" result andalso
      progress_has
        ["phase reached: preprocessing (choosing binary integers over ",
                    " axioms and ", " definitions)"] result
    end)

(* An interrupt from outside the search is passed on even when it lands in
   a certification past the certification deadline (1 s before the call's
   at a 10 s timeout): only the call's own timer, at the call's deadline,
   keeps the model there.  The new constant [zz_int_probe] is evaluated by
   a conversion alone, when the certified model's [evals] are; it waits
   past the certification deadline, then raises the interrupt.  A probe
   held up past the call's deadline is ended by the call's timer instead,
   which keeps the model, so the verdict accepts a kept model only when the
   call returns at or after its deadline; no clock decides a failure.  The
   model is one a real solver found before, handed over by a session that
   answers at once, so the certification starts when the call does, however
   long the solver would take to start and answer. *)
val _ = mf_test "an outside interrupt in a late certification is passed on"
  (fn () =>
    let
      val _ = new_constant ("zz_int_probe", ``:num -> num``)
      val config = mf |> upd_timeout 10.0
                      |> upd_evals [``zz_int_probe (n : num)``]
      val captured = ref NONE
      val _ = KK.with_backend (capturing captured) (fn () =>
        refute (config |> upd_timeout 120.0) model_goal)
      val call_deadline = ref NONE
      val raised = ref false
      fun conv _ =
        let
          val context = Refute_Core.search_context_for config "kodkod"
          val _ = call_deadline := SOME (#deadline context ())
          fun wait () =
            if Time.> (#remaining context (), Time.fromMilliseconds 800)
            then (OS.Process.sleep (Time.fromMilliseconds 10); wait ())
            else ()
        in
          wait (); raised := true; raise Interrupt
        end
      val saved = computeLib.the_compset ()
      val _ = computeLib.put_compset
        (computeLib.add_conv (``zz_int_probe``, 1, conv)
           (computeLib.copy saved))
    in
      Portable.finally (fn () => computeLib.put_compset saved) (fn () =>
        case !captured of
            NONE => false
          | SOME event =>
        (ignore (KK.with_backend
           (scripted (ref []) (fn _ => [event])
              (fn _ => KK.Ended {ending = KK.Finished, message = "",
                                 errors = []}))
           (fn () => refute config model_goal));
         case !call_deadline of
             SOME deadline => Time.>= (Time.now (), deadline)
           | NONE => false)
        handle Interrupt => !raised) ()
    end)

end

(* ------------------------------------------------------------------- *)
(* Potential counterexamples and retries.  Registers a restricted       *)
(* ``:num list`` generator, so this stays last.                         *)
(* ------------------------------------------------------------------- *)

val _ = section "potential counterexamples"

val _ = register_generator ``:num list``
  {enumerate = SOME (fn _ => [``[] : num list``, ``[0] : num list``]),
   random = NONE}

val hd_if = ``HD (xs : num list) = if xs = [] then HD ys else HD xs``

val _ = test "a stuck evaluation is Potential only on request" (fn () =>
  not (is_cex (refute corpus_config hd_if)) andalso
  refute (corpus_config |> upd_abort_potential true) hd_if
  |> cex_where (fn c => is_potential c andalso uncertified c) andalso
  not (is_cex (refute (corpus_config |> upd_genuine_only true) hd_if)))

val _ = test "a certifiable hit is upgraded to Genuine" (fn () =>
  refute (corpus_config |> upd_expect ExpectGenuine)
         ``~(HD (MAP (f : num -> num) xs) = f (HD xs))``
  |> cex_where (fn c => is_genuine c andalso Option.isSome (#cert c)))

val _ = mf_test
  "preprocessing from tables built once agrees with the scanning one"
  (fn () => !preprocess_compared > 0 andalso null (!preprocess_disagreed))

val _ = mf_test "every shared nut expanded to the tree pass's"
  (fn () => !Refute_ModelFinder_Kodkod.sharing_checks > 0)

(* A model the encoding rates Genuine that replay refutes marks an unsound
   encoding, whatever the goal or the outcome; the only ones counted here
   are the certify test's own and the eight the cap tests stage, which run
   only with Kodkodi. *)
val _ = test "no call met a Genuine-rated model that replay refutes"
  (fn () => refuted_models () = (if kodkodi_configured then 9 else 1))

val _ =
  if null (!failed_tests) then ()
  else print ("\nFailed tests:\n" ^
              String.concat (map (fn (name, call) =>
                                    "  " ^ name ^ "\n    " ^ call ^ "\n")
                                 (rev (!failed_tests))))
val _ = exit_count0 erc
