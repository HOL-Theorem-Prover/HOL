This file provides guidance to coding agents working with HolRefute in this
repository.

`README` here documents the substrate model and module layout — read it first.

## Build & test

- Plain `Holmake` in this directory builds the module, and only the
  module (boss-onwards band).  Poly/ML only; the tree build skips this
  directory on other MLs.
- The suites live in their own directories, reached through `selftest/`,
  which
  holds no sources -- just the INCLUDES naming `tests/`, the four
  `loading_tests/*/` and, at level 2, `theory_tests/`.
  `src/parallel_builds/core/Holmakefile` names `HolRefute/selftest` in
  `SRCTESTDIRS`, so the tree scans them all into one graph.
- `HOLSELFTESTLEVEL=2 Holmake` in `selftest/` runs the whole suite; the
  level decides whether `theory_tests/` is among them.
- Or build one suite in its own directory: `HOLSELFTESTLEVEL=1 Holmake`
  in `tests/` builds the fixtures and runs the selftest, teeing the
  output to `tests/holrefute-selftest.log`, and level 2 adds the
  level-2 suites.  Likewise in each `loading_tests/*/`, and in
  `theory_tests/` at level 2.
- Nothing here cleans before it builds.  The recursive `theory-tests`
  recipe used to run `Holmake -C theory_tests clean` first, to make the
  residue checks re-run every time; that is the caller's decision, not a
  Holmakefile's, and `theory_tests/` now rebuilds on the same terms as
  every other directory.  To force the checks, clean there and build.
- After building the tests, `tests/selftest.exe` reruns the selftest from
  inside `tests/`.  `HOLSELFTESTLEVEL=2 ./selftest.exe` there enables the
  level-2 suites (cross-substrate conformance, narrowing table, corpus,
  model-finder acceptance tables).  `tests/selftest.sml` is one program
  with `diemode := Remember` — there is no finer per-test selection.
- `tests/` holds everything test-only: `selftest.sml` and the fixture
  theories it loads (`refuteTableZoo`, `refuteUnused`,
  `refuteHarvestType`, `refuteHarvestAbs`).  It carries `INCLUDES = ..`
  — the dependency has to run child-to-parent, because a parent may not
  INCLUDE its own subdirectory — and the tree reaches it the other way,
  through `selftest/`.  Fixture theories stay out of the global sigobj
  namespace by living here.
- `loading_tests/persistence/` builds exported structural registrations,
  then imports them in separate processes with both Refute loading orders.
  Its unexported controls and unnamed typedef proofs prevent harvesting
  from hiding broken persistence.  Ancestry, import conflicts, and changed
  metadata have dedicated consumers.  Semantic rows use the existing
  solver availability gate; structural and loading rows need no Kodkodi.
- `Refute_RegistrationData` owns codecs and descriptor bookkeeping only.
  Validation and lazy replay belong in `Refute_ModelFinder_HOL`.  Keep the
  ancestry merge hook free of registration locks, search and callbacks.
- Interactive session: start `bin/hol`, then run `load "Refute"`.
- Quality gate: `HOLSELFTESTLEVEL=2 Holmake` in `selftest/`.  Level 2 is
  not optional — cross-substrate conformance and the acceptance tables
  only run there.
- The selftest exercises only the `Refute` signature and the shipped
  theories' ancestry: user-visible outcomes, messages, registrations, and
  what a descendant theory inherits.  Mechanism-level checks (internal
  modules, counters, serializer goldens) do not belong there.  The
  exceptions are listed, each with its reason, in the file's header;
  among them `Refute_ModelFinder_Model.lookup_term_postprocessor`, a
  registry entry point kept out of the signature for want of a user;
  `Refute_QC.strategy_run`, because an expired deadline's verdict has no
  public route that is not decided by the same budget it tests;
  `Refute_Core.normal_conv`, because the shape a goal is normalised to
  is not visible through `Refute`; `Refute_Core.search_context_for`,
  because a backend's time limit shows through `Refute` only as a timer
  winning a race; and
  `Refute_ModelFinder_Util.apply_within_budget` with its clock
  `Refute_ThreadClock`, for the inner-proof budget tests, because the
  budget is CPU time, which only a loaded machine would show through
  `Refute`.
- The root CLAUDE.md's `--seq=tools/sequences/upto-parallel` pass does not
  reach this directory and adds no signal: it stops before
  `src/parallel_builds`, which is what pulls in HolRefute (POLY-only
  `INCLUDES` in `src/parallel_builds/core/Holmakefile`, sequence
  `more-theories`).  It builds neither HolRefute nor its deps (real, sort,
  n-bit).  Nothing else INCLUDEs HolRefute, so a change confined
  here cannot break upstream; a tree-level check needs `bin/build -F`.

## Architecture

- Pipeline: `Refute_QC` compiles a goal into test-plan IR
  (`Refute_Eval.plan`: `Test`/`Gen`/`Bind`/`Split`/`Guard`/`SmartGuard`/
  `Enum`/`Prune`); a
  registered substrate (`Refute_Eval.substrate`) compiles plans into a
  `compiled_test` and runs it; `Refute_Cert` certifies candidates.
  `Refute.sml` is a thin facade over `Refute_Core` orchestration.
- Every structure `X` has `X.sig` declaring `signature X`, ascribed
  `structure X :> X`; no inline signatures.  Signature-only
  `Refute_Config` stays a `.sml`: holdep needs its `.uo`.
- Trust model: QC certainty comes from the substrate's testing verdict;
  certification is an independent, best-effort theorem audit.  With
  `certify=true` (the default), `Refute_Cert` re-evaluates the instantiated
  proposition with computeLib: proving it true discards the candidate,
  proving it false attaches a theorem, and an inconclusive replay leaves the
  substrate-derived certainty unchanged with `cert = NONE` (outside a call
  where replay refuted a Genuine-rated model-finder model of a sound
  problem, below).  With
  `upd_certify false`, replay is skipped.  Candidates already known to be
  stuck or incomplete during testing remain `Potential` in either mode.  No
  oracle tags.
- `certainty` and `cert` are independent axes: semantic strength vs. "a HOL
  theorem exists".  `Genuine` with `cert = NONE` is valid and expected,
  except in a call where replay refuted a Genuine-rated model-finder model
  of a sound problem: its models without a certificate are then Potential
  (below).
- Consequence for tests: a pin asserting any property a race can decide --
  `cert`, `backend`, `substrate`, binding shape -- must not race the
  backend pool.  A backend answering differently but correctly (e.g.
  `Genuine` with `cert = NONE` from a different substrate) will fail
  such a pin nondeterministically; restrict it to the one backend
  actually measured.
- SETTLED, do not revisit: Refute trusts Kodkodi exactly as Nitpick trusts
  Kodkod, and is never stricter.  Model-finder certainty comes from
  `fallback_certainty` (encoding soundness/exactness), not from whether a
  certificate was built, except in a call where replay refuted one of the
  model finder's Genuine-rated models of a sound problem (below).  Outside
  that case, never require a certificate for a `Genuine` model, and never
  "fix" a test expecting `Genuine, cert = NONE` from kodkod.  See README;
  3948a7bed and 2db19131b did this and were reverted, as was 92c24de7e,
  which did it as a budget.
  `max_potential` bounds models whose *encoding* is unsound: those of
  liberal problems, and those of a problem where an assigned constant's
  recursion has no evidence that it is well-founded (its assignment does
  not fix it) or a constant is sent with no definition, specification or
  axiom, which are Potential unless replay certifies them, and, from the
  moment replay refuted one of a backend's Genuine-rated models in a
  call, that backend's later uncertified models in the call (one kept as
  Genuine before it keeps its `max_genuine` slot and is Potential in the
  answer).  Every other model of a sound problem
  is charged to `max_genuine` (QuasiGenuine spends neither).
- Substrate selection: `Auto` falls through inapplicable substrates
  (NativeSML, then Compute); an explicitly selected substrate never falls
  through — inapplicability reports `Unknown`.
- SETTLED: backend admission and execution are concurrent by default through
  a worker pool local to each Refute call, even when
  `Multithreading.max_threads () = 1`.  Refute never changes that
  process-global value.  `upd_sequential true` is the complete serial opt-out;
  backend-internal parallelism remains enabled, so oversubscription is an
  intentional possibility.
- A Refute call has no deadline of its own.  Each backend has a limit
  (default 10 seconds, `upd_backend_timeout` per backend); its admission
  and its run, native compilation and Kodkodi included, each get the whole
  limit on a clock of their own.  Preprocessing runs on the longest limit
  of the selected backends.  Cleanup is mandatory and may finish after a
  limit; timing itself is never a test verdict.
- Default QC size and MF card bounds are iterative with initial window 10.
  `upd_size` and `upd_card` always select `FixedBound`; only
  `upd_iterative_size` and `upd_iterative_card` restore adaptive mode.  Do not
  turn the 5000-scope materialization batch into a total search limit, and do
  not report adaptive timeout as finite exhaustion.
- Determinism: one 64-bit PRNG (`rand_next`/`rand_out`/`rand_below`),
  defined once in `Refute_Eval`; extracted native code calls back into it.
  Both substrates must yield the identical candidate stream for a given
  seed; the level-2 conformance matrix compares seeded random outcomes
  across substrates.  Only generation and consumption *order* can now
  diverge, and a change to either must land in both substrates.
- Theory hygiene: the per-call definitions Compute makes through
  `Refute_EvalEnum` sit inside a full theory snapshot/revert bracket.  No
  Refute-created type, constant, theorem, or binding may survive in the
  user's theory on any path (success, failure, timeout, interrupt); if safe
  cleanup is unavailable, report inapplicable instead.
  `theory_tests/refuteMfClean*` and `refuteRegistrationClean*` check this.
- Ancestry: refuteTheory's parents are words, frac, finite_map,
  finite_set, listRange and path (the declared `sorting` folds into
  `finite_map`, `llist` into `path`); its `Ancestors` declaration is
  exact and the selftest asserts the parent set.

## Testing Guidelines

- Test specified behavior, not implementation internals.
- Bug fixes get a failing-first regression test.
- Tests go in `tests/selftest.sml`: `tprint "name"` then
  `require_msg (check_result f) (fn () => "failure msg") (fn () => ()) ()`.
  `diemode := Remember erc` accumulates failures instead of aborting;
  `exit_count0 erc` turns the count into the exit status.
- No wall clock in a verdict.  `Timeout.apply` raises only if its timer
  thread beats the body, so "was the deadline reached" is unassertable.
  A spent budget is decided by `Util.apply_within_budget`, degradation
  polarity by `abandoned_mono_verdict`; never assert the race.  A test of
  `apply_within_budget` itself accepts every TIMEOUT its contract allows:
  one after the thread's CPU time reached the budget, or one past the wall
  backstop.  Three level-2 flakes so far: 8f042b080, 757301f92, and
  `tac_timeout 0.0`; one at level 1, the CPU-budget test at 0642fc4a80.
- Gate by cost on `selftest_level` (reads HOLSELFTESTLEVEL, default 1):
  cheap and targeted ungated; expensive or matrix-shaped behind
  `if selftest_level >= 2`.
- `theory_tests/` only for checks needing a fresh user theory (Refute
  residue): `*Script.sml` descendant theories raising `Fail`, not
  testutils.  Runs under `Holmake` at level >= 2 only, never from
  `selftest.exe`.
- Don't validate by piping `.sml` into `bin/hol`; the harness only sees
  `tests/selftest.sml`.
- `examples/` are executable descendant theories showing *typical*
  user-facing usage: conjectures discharged by the four tactics under the
  adaptive defaults, no configuration updaters, no SML-level calls.  Keep
  them that way — pinning `upd_expect`, `upd_card` or `upd_max_threads`
  there stops showing what a user would type.  Example 11 is the sole
  SML-API example and the only one that asserts its own outcomes
  (`upd_expect` plus `raise Fail`).  Deliberately false conjectures are
  admitted by `>> cheat` after the diagnostic has printed.
- Examples are documentation, not regression tests.  `Holmake examples` is
  a manual target, outside `all` and the selftest, and only checks that the
  scripts still run; a changed verdict class shows solely on inspection, so
  reread the prose whenever behavior changes.  Pin behavior in
  `tests/selftest.sml` instead.
- Adaptive scope search makes model-finder output machine-dependent: never
  quote a scope, model or runtime figure in example prose.
  `NoCounterexample` can also come from exhaustive QC or narrowing when a
  finite generator space is completely covered (`examples/README`).
- Quality gate: `HOLSELFTESTLEVEL=2 Holmake` in `src/HolRefute/selftest/`.
