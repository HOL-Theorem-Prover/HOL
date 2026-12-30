% Release notes for HOL4, ??????

<!-- search and replace ?????? strings corresponding to release name -->
<!-- indent code within bulleted lists to column 11 -->

(Released: xxxxxx)

We are pleased to announce the ????? release of HOL4.

Contents
--------

-   [New features](#new-features)
-   [Bugs fixed](#bugs-fixed)
-   [New theories](#new-theories)
-   [New tools](#new-tools)
-   [New examples](#new-examples)
-   [Incompatibilities](#incompatibilities)
-   [Deprecations](#deprecations)

New features
------------

-   HOL warns when a word literal exceeds the range of its concrete numeric
    width. The literal still wraps modulo the word size. Set the
    `words.oversized_literals` trace to `0` to suppress the warning or `2` to
    treat it as an error.

-   `sptree$size_upto t k` counts entries in a sparse tree up to a cutoff.
    It returns the exact size if it is at most `k`, or a value above `k`.

-   `SOSLib.with_csdp_launcher` lets callers choose how CSDP is run during a nonlinear arithmetic proof.

-   Proof traces can be converted to version 0.1.0 binary PFT files and replayed in HOL4 or Candle.
    `src/postkernel/prooftrace/pft.sh` converts a theory's proof dump, and `pft.sh merge` combines selected exports and their dependencies into one file; see `src/postkernel/prooftrace/README.md`.
    Raw traces from earlier versions must be regenerated.

-   Types and constants of theories loaded from disk now get canonical kernel ids, the same in every process whatever was loaded before.
    On Poly/ML runtimes with dependent modules, `Meta.configureTheoryModuleCache` saves a loaded theory's signature, theorems and decoded data in a module (up to `Meta.theoryModuleWriteLimit` per process), so later loads skip compiling the generated code and reading the `.dat`, and repeat only the theory's registration and load hooks.  `Meta.writeTheoryModules` writes modules from `.dat` files alone, for stores the loading processes must not write.
    Missing or unusable modules fall back to source loading.

-   A new theorem attribute, `datatype_simp`, says how a datatype's induction principle should be phrased.

    A type that recurses under an operator gets induction hypotheses stated through that operator's set function, which is correct but is not how a development states its own lemmas, so proofs normalise them by hand at every induction.
    Theorems tagged `datatype_simp` are now used to normalise the principle of every type declared after them.
    With nothing tagged the hypotheses are rephrased only, by pulling out the existentials the operators leave and unwinding the resulting equalities; tagging the set functions' own laws takes `(∀e0. (∃p. e0 ∈ setSND p ∧ MEM p l) ⇒ P e0)` to `(∀x e0. MEM (x,e0) l ⇒ P e0)`.
    What a principle says is therefore a development's decision rather than the package's.

    The principle as the construction stated it is kept alongside, and `TypeBase.set_induction_of` returns it.
    Code that reads a principle should use that: `TypeBase.induction_of` now gives whatever the ambient `datatype_simp` theorems have made of it.

-   HOL4’s algebraic datatype definition machinery now implements the *Bounded Natural Functors* idea due to Traytel *et al.*, which has underpinned Isabelle type definitions for a decade or more.
    This allows easy definition of types that recurse under type oprerators such as finite sets, finite maps, and on the right of function arrows.
    The package now automatically defines map, set and relator constants for those types that are themselves functors (*e.g.*, lists), and the user can specify what names they want for those new constants.

-   `Theory` syntax now supports disabling the generation of documentation in `<thyname>Theory.sig` by following the theory name with the `[no_sig_docs]` annotation.
    Files that use this feature do not need to mention `HOLFlags.set_trace "TheoryPP.include_html_docs" 0` anymore.
    (Indeed, see below, that trace doesn’t exist with that name anymore.)

-   Lists and finite-map updates (previously achieved with `LUPDATE v i l` and `fm |+ (k,v)` syntax) can now be written with a syntax using the “maps to” arrow and special bracket delimiters.
    For `LUPDATE v i l`, one can write `l❲i ↦ v❳`, and for `fm |+ (k,v)`, one can write `fm⟨k ↦ v⟩`.
    Moreover, such updates can be chained into lists of updates between the brackets.
    For example, `fm⟨k1 ↦ v1; k2 ↦ v2⟩` represents `fm |+ (k2,v2) |+ (k1,v1)`.

    Finally, the corresponding application/selection terms can be written with the brackets around the key values: `fm⟨k⟩` for `fm ’ k`, and `l❲i❳` for `EL i l`.
    The old syntax continues to work in both cases, but the new forms are preferred when terms are printed.

-   The emacs-mode has moved its “remove Unicode” functionality to the key-binding `M-h u -`, and has added an “add Unicode” function under `M-h u +` which is roughly the inverse.
    (These functions affect either the entirety of the source buffer, or the selected region.)

    The old `M-h C-u` binding which toggles Unicode pretty-printing in the output `*HOL*` buffer has now moved to `M-h u p`.

-   There is now an LSP client (invoked under the hood by `hol lsp`, though this is unlikely to be something that users will invoke directly).
    The Visual Studio extension (available on the [Microsoft](https://marketplace.visualstudio.com/items?itemName=HOL4Developers.hol4-vscode) and [open source](https://open-vsx.org/extension/HOL4Developers/hol4-vscode/) marketplaces) will start the server appropriately.
    For `emacs`, the following is required in users’ `.emacs` or `init.el` files:

           (hol-lsp-enable)                       ; does everything
           (setq hol-lsp-goals-follow-cursor t)   ; *HOL Goals* follows point

    The emacs LSP client shares keys with the older `*HOL*`-process mode so commands like `M-h M-r`, `M-h s`, `M-h m`, `M-h M`, `M-h p`, `M-h g` and `M-h i` do LSP-analogues of what happens in the emacs REPL-mode.

-   `bin/build` has two new flags that control how per-entry HTML pages for `help/Docfiles/*.smd` are produced.
    By default, if `mdbook` is on the user's PATH, `build_help` now invokes the Manual/Reference mdbook target so that the generated `help/src-sml/htmlsigs/<struct>.html` pages link straight into the rendered reference book.
    When `mdbook` is absent, the fallback runs a single-shot `pandoc` pass to emit `help/Docfiles/HTML/<entry>.html` (one pandoc invocation total, not one per entry).
    `bin/build --no-mdbook` forces the fallback even when mdbook is present, and `bin/build --no-helpdocs` skips the entire help-documentation build (no docfile processing, no mdbook, no help DB) -- useful for partial build sequences that don't compile every HOL library and so can't successfully evaluate every polyscripter `>>` directive.

-   `Holmake` recognises a project-root marker file `holproject.toml`: dropping one at the top of a multi-directory development tells `Holmake` that every directory below is part of the same project, and the usual sub-directory `INCLUDES = ../sibling` lines tying them together can be dropped.
    Cross-directory rule and source resolution (`open Foo` from one dir reaching a `Foo.sml` in a sibling, `Ancestors X` in a theory script reaching a sibling's theory products) then works automatically across the project.
    The file is a small TOML document declaring at minimum the project name; optionally also an `[exclude]` list, an `external_includes` list (for dirs outside the project tree that act as implicit `INCLUDES` of every project dir), and `[projects.<id>]` tables for dependencies on other projects.
    A sibling `holproject.local.toml` is gitignored and lets individual developers override `[projects.<id>].path` values.
    Project mode activates only when `Holmake` is invoked from inside a project (or at its root); a `--no-project` flag suppresses it altogether.
    Duplicate source names across project directories (which would make `open Foo` ambiguous) abort the build with a pointer at `[exclude]` as the remedy.
    The `name` key also registers the project's directory in `holpathdb`, replacing the old `.holpath` marker file (whose only content was a single line naming the directory); any in-tree or downstream `.holpath` files must be migrated to a `holproject.toml` containing `name = "<the-old-content>"`.
    An optional top-level `holmake = false` key turns project mode off for that file while keeping `holpathdb` registration and `external_includes` inheritance live (used in the HOL repository itself).
    An optional `[h4pedant]` section configures the style-check tool with a global line-length limit, a `unicode_ok` toggle, an `exclude` list of skipped subdirectories, and a `[[h4pedant.dir]]` array of per-subdirectory overrides; `h4pedant` with no positional arguments walks up to find the project root and scans the whole tree.
    A flag on `h4pedant`'s command line settles the check it names wherever that check is applied, so `--linelen=`*n*, `--unicode`/`--unicodeok` and `--defaultgoal`/`--nodefaultgoal` all override whatever the project file says for a directory; `--ignore-project-file` sets the file aside altogether, scanning the directories named on the command line under the command line's options alone.

    Projects nest: a sub-directory carrying its own `holproject.toml` heads a separate project, governed by its own file rather than the enclosing one's, and `Holmake -r` and `--dirs` account for that.
    Two diagnostics guard the nesting: a project that points into an enclosing project it has not declared with `[projects.<id>]` is warned about, and any key `holproject.toml` does not recognise is reported rather than quietly discarded — a `[project.<id>]` typo for `[projects.<id>]` otherwise reads as correct and behaves as absent.

    See the *Project files* sub-section of *Maintaining HOL Formalizations with Holmake* in the DESCRIPTION manual.

-   `tools/h4pedant` now also checks `Holmakefile`s: a `Holmakefile` that declares an `all` rule must leave `all` as the directory's *default goal*, which is to say `all` must be its first explicit target.
    Because `Holmake` builds that first target when given none on the command line — and because `src/parallel_builds/core` reaches most of `src/` recursively with `CLINE_OPTIONS = -r`, which asks each included directory for exactly its default goal — a rule written above `all` silently reduces a directory to building that one rule's target.
    Nothing fails when this happens; the directory just builds less than it owes, and what goes missing is whatever nothing else depends on, typically its self-test.
    A `Holmakefile` with no `all` rule has nothing to demote and is not checked.
    The check is disabled for a subtree with `default_goal_ok = true` under `[h4pedant]` or `[[h4pedant.dir]]`, and globally with `--nodefaultgoal`.

-   Holmake now uses recorded build times to do its parallel scheduling of build tasks.
    This can make a big difference to wall clock times when building big projects.
    Further, a project can now commit a *seed* of build times for this purpose, so that a fresh checkout schedules well before it has measured anything itself.
    A seed should appear in a `build-times` file beside `holproject.toml` (or wherever a new `build_times` key in that file points).
    The seed file is read-only and any locally measured value overrides it, so it matters only until a target has been built once locally.
    Generate one with `developers/gen-build-times`.

-   `Holmake` has a new flag `--dirs` that re-interprets the positional command-line arguments as *root directories* to operate on, rather than build targets.
    `Holmake --dirs d1 d2 …` is semantically similar to running `Holmake` in each of `d1`, `d2`, … in turn, but fuses the work into a single dependency graph dispatched under one parallel scheduler.
    Each root contributes its own “must build” targets (the first target of its `Holmakefile`, with the same plausible-targets fallback as a bare `Holmake`).

-   `Holmake` (under Poly/ML) understands a new per-directory `Holmakefile` variable, `LOCAL_PARALLELISM_LIMIT = n`, which caps the total number of concurrent jobs the parallel scheduler will allow whenever a target from that directory is dispatched.
    `n = 1` gives a directory's targets exclusive access — useful for memory-heavy theory builds that would otherwise OOM when run alongside other jobs under `-j N`.
    `n = 2` allows at most two concurrent jobs total while any of this directory's targets is running, and so on.

-   `Holmake` (under Poly/ML) takes a new option `--retry-oos=n`, which allows each target up to `n` further attempts when its build fails with the Poly/ML runtime reporting that it has run out of store.

-   Every trace that a library exposes to its users is now also available as a *value*, not only as a string.
    `HOLFlags.create_trace` and `create_btrace` return a `flag` (or `bflag`) naming what they made, and the owning module exports it: `Parse.show_types`, `Theory.allow_rebinds`, `blastLib.trace`, `wordsLib.guessing_word_lengths` and so on.
    Passing one to `set_flag`, `set_bflag`, `with_flags` or `with_bflags` is checked when the caller is compiled, where `set_trace "PP.typse" 1` fails only when that line is reached.
    The string form still works and remains the right choice when the name is computed at run time.

-   `bossLib` provides three new short names for common tactics:
    * `have ‘t’` states an intermediate result, leaving it as the first subgoal and adding it (stripped) to the assumptions of the other; it is the tactic already available as `sg`.
    * `suff ‘t’` replaces the goal with a sufficient condition, leaving `t ==> goal` as the first subgoal; it is already available as `qsuff_tac`;
    * `contr` starts a proof by contradiction, and is an abbreviation for `SPOSE_NOT_THEN STRIP_ASSUME_TAC`.

-   `Holmake --strict-outputs` fails a rule whose command exits successfully without creating the target it was supposed to create.
    Without the flag such a rule draws a warning instead, which is the default for now.
    Exempt are phony targets, which name no file; commands whose errors the Holmakefile has already said to ignore with a leading `-`; and the earlier commands of a multi-command rule, only the last of which is expected to have produced the target.

-   `goalStack` has `expandf_in` and `expand_listf_in`, which run a tactic in a given `Context.t` rather than in a snapshot of the live context; `expandf` and `expand_listf` are now these applied to `Context.snapshot()`.
    A prover installed with `Tactical.set_prover` can use them to run its steps in the context it is passed.

-   `sptree` now provides `domain_list` to enumerate keys without constructing
    key/value pairs, with `set_domain_list` proving its set is `domain` and
    a standard CV translation in `cv_std`.

-   CV evaluation now supports `fCARD` on finite sets of natural numbers.

-   `listTheory.SUM_less_EVERY_less` bounds every element of a natural-number
    list by a strict upper bound on its sum.

-   Simpsets can carry solvers, loopers and case splitting, in the style
    of Isabelle's simplifier, and settings for side conditions and
    permutative rewrites; see `simpLib.GEN_SIMP_TAC`,
    `simpLib.add_unsafe_solver`, `simpLib.add_looper` and
    `simpLib.split_ss`.  A simpset without them simplifies as before.
    Also new: `simpLib.GEN_GLOBAL_SIMP_TAC` (assumptions simplified with
    each other to a fixpoint), `simpLib.SIMP_CONV_CHILD_FIRST`
    (subterms first), the markers `simpLib.Split` and `simpLib.ExclX`
    (split rules and exclusions for one call), and `splitLib` (the
    splitter on its own, and an optional `[split]` theorem attribute).

-   Under Poly/ML, `Holmake` can keep a project's standard build
    products in a separate *artifact root*.  Set `objroot` in
    `holproject.toml`, pass `--objroot`, or set `HOLOBJROOT`:

           name = "myproj"
           objroot = "/scratch/myproj-build"

    The source directory structure is preserved: `src/sub/fooTheory.dat`
    is stored at `<objroot>/objs/src/sub/fooTheory.dat`.  Dependency
    files, logs, locks and HTML documentation also use the artifact
    root.  Building, loading in `hol` and cleaning share this layout.
    Custom rules and named heaps retain their existing output paths.

    The command line takes precedence over `holproject.toml`, which
    takes precedence over the environment.  The source root defaults
    to the project root; use `--srcroot` to set it explicitly.
    The default artifact layout is unchanged.
    See *Artifact layout* in the Description manual.

-   A `Definition`'s `Termination` proof can `suspend` goals: `Resume`
    them, then `Finalise` the definition to store its equations and
    induction theorem.
    `TotalDefn.prepare_qDefine` returns a definition's termination goal,
    and `TotalDefn.complete_definition` completes the definition from a
    proof of it, so the proof can be done elsewhere, such as after
    saving a heap.

Bugs fixed
----------
-   The real simplifier now terminates on comparisons such as
    `a / (1/3) <= x` and `(1/3) pow 2 * a <= x`.


-   Finding the current theory's parents and walking theory ancestry are
    much faster in large theory graphs.

-   The term lexer and pretty-printer rebuild their token splitters after
    grammar changes without scanning every known constant name.

-   Theory export now rejects out-of-date theorems stored in theory data
    and reports which kind of theory data contains them.

-   The JSON parsers now accept literal U+007F in strings, as required by
    RFC 8259.

-   `hol buildheap --exe` exited with status 0 when linking the executable failed, so callers took a missing or broken executable for a built one.
    It now exits with a failure status.

- HolRefute's model finder now builds adaptive scopes one solver batch at
  a time, avoids repeated cardinality-repair and monotonicity work, and
  reports counted reasons when Kodkod problems cannot be assembled.

-   HolRefute now applies polymorphic `upd_box` type patterns to concrete instances.
-   Omega's model reconstruction no longer fails when eliminating a variable
    leaves a single constrained variable and another unconstrained variable.

-   Once `intLib` was loaded, simplifying a ground integer division by zero with `srw_ss`, *e.g.*, `SIMP_CONV (srw_ss()) [] “5 % 0i”`, never returned.
    The simplifier's integer-calculation conversion now fails on terms it cannot reduce, as the `num` one already did.
    HolRefute's certificate replay also bounds the simplification of each leaf, so a looping rewrite there no longer uses up the whole replay deadline.

-   `computeLib.del_persistent_consts` in an ancestor could undo a descendant's later `computeLib.add_persistent_funs` for the same constant.
    Loading a theory with more than one parent could re-run the ancestor's deletion against the global compset.
    Persistent compset deletions and `set_EVAL_skip` calls are now applied once, when the theory recording them is loaded.

-   Rules added to a compset could be used by the compset it was built from.
    After `computeLib.new_compset`, or `computeLib.add_thms` on a sealed compset such as `bool_compset` or `reduceLib.num_compset`, evaluating with the original could use the added rules; it no longer does.
    Rules added to a `computeLib.copy` of a compset are now also used when evaluating inside the rules the copy started with.

-   A definition that recursed through a higher-order function was saved with the recursive call eta-expanded.
    Writing `g n (Nd ts) = Nd (MAP (g n) ts)` stored `MAP (\a. g n a) ts`, which matches neither a goal nor a lemma stated the way it was written, so proofs unfolding such a definition carried an `SF ETA_ss` step to compensate.
    Recursions through `MAP` and `EVERY` with a substitution-like extra parameter have exactly this shape.

    TFL eta-expands such a call on the way in, because a partial application has no other form while the function's arguments are being tupled.
    The expansion is now undone before the equations and the induction principle are saved, so both say what was written.
    A definition whose value genuinely is an abstraction, and a lambda written over a tuple, are left alone.

-   `bin/hol` reading a script on its standard input, *e.g.*, something like `$(HOLDIR)/bin/hol < build.ML`, reported success however badly the script went.
    A failing run now properly exits with failure.

    An uncaught exception is deliberately not treated the same way: the declarations after it still run and the run still succeeds, because the script did reach its end.

-   `COOPER_TAC` failed on some true goals whose normalised form has two existentials with the same bound variable name, *e.g.*, `n MOD 3 + 1 - 1 + k = n ==> n DIV 3 <= n`.
    It now proves them.

-   `Holmake -r` now overrides `--no_prereqs`, as the documentation has always said it does.

-   `BBLAST_TAC` and `BBLAST_PROVE` called from several threads at once could leave a provable goal unsolved when the threads first met the same word size.

-   `Holmake`'s progress display no longer assumes that anything it can call a terminal will act on the carriage returns the display is made of.
    Emacs runs an `M-x compile` subprocess on a pty, so `Holmake` took its output for a terminal's and animated the running jobs in place; because a compilation buffer never moves back over a line it has printed, a whole build's worth of status updates piled up into one enormous line, which Emacs then hid behind a clickable `[...]` button -- taking every per-target completion line with it.
    An Emacs compilation or `comint` buffer is now recognised as not being a terminal, whatever `TERM` says, so each job is announced and reported on a line of its own instead; `M-x term`, `ansi-term` and `vterm` are terminals and still get the animated display.
    The `Scanning` frames of the opening directory walk, which mean something only while each is overwriting the last, are likewise printed only on a terminal: elsewhere just the `Scanned `*n*` directories` line they end with is.
    `Holmake` also now takes the terminal width from `COLUMNS` when `stty size` cannot answer, which is how Emacs passes it the window width.

-   Three kernel bugs (github issues [#1838](https://github.com/HOL-Theorem-Prover/HOL/issues/1838), [#1839](https://github.com/HOL-Theorem-Prover/HOL/issues/1839), and [#1840](https://github.com/HOL-Theorem-Prover/HOL/issues/1840)) in CV-compute were fixed.
    Thanks to Ramana Kumar for finding these!

-   We also fixed another [kernel soundness bug](https://github.com/HOL-Theorem-Prover/HOL/issues/1870) found by Ramana Kumar in the technology used to push constants from `bool` back into the kernel.

-   Finally (?), we fixed a soundness bug in the *experimental* kernel to do with the behaviour of `Term.subst`.  The latter has been adjusted in both kernels so that it is now an exception-raising error to try to use a substitution alist that mentions the same l.h.s. (these are usually variables) multiple times.

    The bug was found by [Gemini 4]( https://blog.google/innovation-and-ai/models-and-research/gemini-models/introducing-gemini-4-carbon/) using a [teamwork multi-agent framework in Antigravity]( https://antigravity.google/blog/teamwork-when-ai-becomes-a-research-partner).


-   The language server's goal state just after a `rpt`/`REPEAT` tactic, before the next token (*e.g.*, at the space in `rpt strip_tac >> simp[]`), showed the state after a single iteration rather than after the repetition had finished.

-   The contextual decision-procedure cache used by the arithmetic simpset fragments (`numSimps.ARITH_ss`, `realSimps.REAL_ARITH_ss`, `intSimps.OMEGA_ss`/`COOPER_ss`, and `bagSimps.SBAG_SOLVE_ss`) was unbounded.
    In long-running sessions the cache accumulated entries — both in number of cached goals and in the per-key list of `(context, result)` pairs under each goal — and `simp` invocations slowed down approximately linearly with session length, dominated by linear scans of the per-key list under `boolSyntax.F`.
    The cache now uses LRU eviction on the keyspace and a per-key list cap, with both bounds set at cache-creation time.
    See the `Cache.sig` header for the new `{capacity, per_key_cap}` constructor argument.

-   Removing many theory-qualified rewrite rules from a simpset with `-*`
    is now faster.

-   `goalFrag.close_paren`, which `goalFrag.finish` uses to close any frames left open, closed a `REPEAT` frame by applying its body to the whole goal list until that failed.
    Over an empty list nothing fails, so finishing a state where a repeat had solved every goal looped for ever; this hung the language server's try-tactic request with the cursor inside `rpt`'s argument.
    It also stopped at the first goal the body failed on, where `REPEAT` carries on with the others.
    It now closes the frame exactly as `close_repeat` does.

-   metis's finite-model heuristic, which weights clauses by how often they hold in a model of the axioms, sampled its valuations from a single random generator created when `mlibModel` was loaded and never reset, and numbered its models from a counter with the same lifetime — a number that is hashed into the model's interpretation.
    Every metis call therefore started from whatever state the previous one left behind, so what a goal cost depended on what had been proved before it in the same session: repeats of one identical relevant-logic proof in a single process ranged from 0.5s to 40s, and the theory containing it built in either 5.6s or 32s depending only on how far the generator had advanced.
    Each model now carries its own generator, and both that and the model's identity are seeded from the structure of the problem being refuted, so which models a call gets no longer depends on its predecessors.
    The two models behind `mlibSupport`'s probable-tautology filter are likewise built per call rather than once per process, which also stops their memoisation caches growing for the lifetime of the session.
    Repeats of one goal still search slightly differently, because HOL's CNF names skolem constants from a genvar counter and model interpretations are md5-derived from those names; that residual is in the naming rather than in metis.
    `developers/bench-metis-order.sml` measures what is left.

-   Translating a source offset to a file, line and column (`HOLSourceAST.mkFileline`, used whenever a script or theory file is read through the quotation filter) kept a single cursor that its callers moved back and forth between an enclosing span's start, the current token and the end of the input, rescanning the text in between each time.
    Reading a file was therefore quadratic in its length: compiling the 49 generated theory files under `integrationTheory` scanned 1,017 million characters and took 7.8s.
    `mkFileline` now reads the text once, keeping the offsets of its newlines and the position after each `#(FILE=…)` / `#(LINE=…)` pragma, and answers each query by binary search; the same files now scan 0.9 million characters and take 2.2s.
    Two errors of the cursor go with it: a backward move onto the line of a `#(LINE=n,c)` pragma reported the column as if the pragma were absent, and a malformed `#(LINE=…)` pragma could raise `Subscript`.

-   The language server's 30-second backstop on a goal-state or try-tactic answer could fail to fire, leaving the server unresponsive to every later request.
    Its single interrupt was caught by the pretty-printing of the answer, which renders as empty on any error, so a rendering that looped ran on unbounded.
    The pretty-printer now lets the interrupt through, and the request answers with a timeout instead.

-   The language server's goal state treated `FIRST_PROVE` like `FIRST`, keeping the first alternative that did not fail even when it left goals.
    `FIRST_PROVE` runs each alternative as `t THEN NO_TAC`, so on `T /\ T` the goal state after `FIRST_PROVE [conj_tac, simp[]]` showed `conj_tac`'s two goals where HOL proves the theorem, and `FIRST_PROVE [conj_tac]` was not reported as failing.
    An alternative now counts only if it proves its goal.
    
-   Loading a theory merged its parents' simpsets, grammars and other ancestry-based data by walking each parent's whole ancestry again and decoding every parent list on the way, once per kind of data.
    Each theory's ancestry is now computed once, from its parents', and kept; loading a theory with 945 ancestors now takes about half the CPU time it did.
    What is merged, and in what order, is unchanged.

-   When a process loaded a theory's ancestors, each kind of ancestry-based data (simpsets, grammars, theorem sets and the rest) built the set of ancestors of every loaded theory, though most of these sets were never read.
    A theory's ancestor sets are now built when its data is first read, and kept as bit vectors; on a theory with 3,832 ancestors, the live heap after loading them falls from 1,756 MB to 1,066 MB.
    What is merged, and in what order, is unchanged, except that a loaded theory whose recorded ancestry names the theory itself (as after `set_grammar_ancestry [current_theory(), "bool"]`) now gets its own value; before, it had none.

-   `DefnBase.current_userdefs` and `DefnBase.thy_userdefs` failed with a `prim_mk_const` error in any session that had defined a function with recursion or complex patterns.
    TFL registers the support definitions it makes on the way (the `_tupled` one, for example) as user definitions and then deletes their constants once the real definition is made, so the table of user definitions kept entries for constants that no longer existed.
    Such entries are now skipped.

-   `Term.strip_binder`, and so `strip_abs`, `strip_forall` and `strip_exists`, traversed and copied the whole of a term with no leading binder to take off.
    Such a term is now returned as it is.

-   `global_simp_tac` (behind `gvs` and `gs`) did a lot of work again on every round.
    Each round simplifies every assumption in the context of the others, and it re-simplified assumptions that had come out unchanged under exactly the same context the round before, and turned every context assumption into rewrites again for every assumption it simplified.
    It now skips the first and reuses the second; and the contextual decision-procedure cache behind `ARITH_ss` and its kin summarises each context once rather than on every lookup.
    The tactics' results are unchanged.
    Over 476 slow `gvs`/`gs` calls recorded from a large development, skipping the unchanged assumptions and summarising each context once cut the time from 96.1s to 84.8s, with identical subgoals for every call.

-   The scratch files of the SML-inspection tools (`smlOpen`, `smlExecScripts`, `smlRedirect`, and so TacticToe) went by default to one directory per user, `$XDG_CACHE_HOME/hol4/scratch`, so two HOL builds run at once by the same user overwrote each other's files there, and one could fail with `OpenStruct` while building the documentation.
    Unless `HOL4_SCRATCH` names a directory, each process now uses a subdirectory of its own there, which is removed when the process exits.
    When `HOL4_TACTICTOE_CACHE` is set, those subdirectories go under its `tmp/scratch` directory, as was intended; before, that setting was ignored whenever `XDG_CACHE_HOME` or `HOME` was set.

-   The readers of `smlExecute` (`thm_of_sml`, `tactic_of_sml` and the others, which TacticToe and HOLyHammer use) handed the value of the compiled string back through a global reference, so that two threads reading at once could each get the other's value.
    Each thread now has its own slot (the `sml_*_glob` references are gone), and `quse_string` no longer prints the compiler's messages: a string that does not compile only makes it return `false`.
    TacticToe's parser of tactic strings (`tttToken.pretacl_of_sml`) and its imports of HOLyHammer (`import_hh` of `tacticToe` and `tttEval`) did the same; they now use such slots too (`tttToken.sml_pretacl_glob`, `tacticToe.hh_lemmas` and `tttEval.hh_glob` are gone), and `smlExecute.read_slot` reads a value through a slot made with `smlExecute.new_slot`.

-   An interrupt arriving while `with_flag`, `genwith_flag`, `finally` or `HOLFlags.with_traces` was putting things back could cut the restore short and leave the flag or trace changed.
    With `Timeout.apply`, a tactic that returned just before its deadline could leave a slow restore half done.
    The restores (and the matching ones in `Context.with_context`, `Context.in_proof` and `Context.Data.with_slot_value`) now run with interrupts deferred, on the new `Portable.bracket`; an interrupt that arrives meanwhile is delivered once the restore is done.

-   In related work, a number of `handle _ => ...` occurrences (*e.g.*, in `ARITH_CONV`, `congLib`, and the dependent rewriting tactics in `dep_rewrite`) 
    were replaced with `handle HOL_ERR _ => ...`, making sure that `Interrupt` exceptions would not get caught inappropriately. 

-   HolSat and the integer conditional preprocessor now propagate
    `Interrupt`. On Unix with Poly/ML, interrupting a HolSat proof also
    stops the external SAT solver and removes its temporary files.

-   An interrupt could leave the reader-writer lock that guards the shared logical context (`RWLock`) blocked for good, so that every later update of the context through the lock (`Context.restore`, `update`, `gen_update`, `Data.write` and `Data.modify`) waited forever.
    This happened when the interrupt reached a thread waiting to write (for example in `Context.restore`) while another thread was reading, or when it arrived just as a thread took or released the lock.
    Taking and releasing the lock now run with interrupts deferred, on `Portable.bracket`; waiting for it can still be interrupted, and a writer interrupted while it waits no longer holds back the readers behind it.

New theories
------------

-   `expMod` provides binary modular exponentiation and its accumulator
    correctness equation. AKS numeric computations and elliptic prime-field
    computations now share this implementation.

-   `diagdom` (in `src/real`): a symmetric real matrix whose rows are
    (weighted) diagonally dominant has a non-negative quadratic form,
    and a positive one when the dominance is strict
    (`DIAGONALLY_DOMINANT_PSD`, `DIAGONALLY_DOMINANT_PD`).  Matrices are
    functions `num -> num -> real` and sums are `real_sigma`'s `sum`
    over `count n`.

-  `lebesgue_measure`: The equivalence of Lebesgue and Gauge integration.
   A (measurable) function is Lebesgue integrable iff it is Gauge absolutely integrable.
   Theorems in this theory (*e.g.*, `lebesgue_eq_gauge_integral`, `lebesgue_eq_gauge_integral_alt`, *etc.*) can be used to calculate concrete Lebesgue integrals found in Probability applications, etc. (in form of `integral lborel (Normal o f)` where `f IN borel_measurable borel`) by Fundamental Theorem of Calculus (FTC) from `integration` theory, if the anti-derivative of `f` is known (or computable by external CAS software).

New tools
---------

-   HOLyHammer now invokes external provers directly, without shell
    scripts.  E, Vampire, and the newly supported Zipperposition form the
    default prover set.  Pinned provers can be installed with
    `tools/download-provers`; supported binaries on `PATH` also work.
    Executables can be selected through `prover.<name>.executable` in the
    hammer configuration or the `HOL4_<PROVER>_EXECUTABLE` environment
    variables (for E, `HOL4_EPROVER_EXECUTABLE`); `src/holyhammer/README`
    gives the search order.

-   HOLyHammer now runs its provers through a parallel slice scheduler and
    returns the first proof that Metis replays, printing the `metis_tac`
    call to paste into a script.  The default timeout is now 30 seconds.  It
    bounds the proof search; proofs found within it are still
    reconstructed, so a call can return later.  Options are set with
    `hhConfig.hh_set`, in a configuration file, or through
    `HOL4_HAMMER_<OPTION>` environment variables, and
    `hhConfig.print_params` lists them; `src/holyhammer/README` describes
    them.  The replay limit (`preplay_timeout`) is now 2.5 seconds, up from
    1.0, and counts the CPU time of the replaying thread, so that a replay
    beside busy provers is not cut short.

-   HOLyHammer schedules TPTP formats, type encodings, and lambda
    translations per prover slice.  Besides FOF, it now proves goals
    through typed `tf0`, `tf1`, `tx0`, `tx0-`, `th0`, and `th1` problems
    (`tx0` and `tx0-` are new; the others were previously export-only),
    with used-axiom parse-back and Metis reconstruction.  The new
    `hhConfig` keys `format`, `type_enc`, and `lam_trans` provide
    schedule-wide overrides; `mono_iters` and `mono_instances` control the
    bounded monomorphization pass.  Empty overrides retain the tested
    per-slice schedule.

-   HOLyHammer's premise selection now includes MePo relevance filtering, a
    sparse-Naive-Bayes plus kNN MaSh learner, and their MeSh combination.  Its
    default 24-slice schedule runs 16 kNN slices followed by eight slices
    using these ensemble filters.  The `filter` option accepts `knn`, `mepo`,
    `mash`, `mesh`, and `none`; its empty default retains each slice's tested
    filter, while a nonempty value overrides the whole schedule.

-   `hhEval` (in `src/holyhammer/evaluation`, which the default build
    leaves out) is a resumable HOLyHammer evaluation harness.  `run_eval`
    evaluates experimental conditions (regime, premise selector, single
    prover or full schedule) over a set of theories in parallel, recording
    each result in per-theory JSONL journals; `report` summarizes an
    experiment as `summary.json` and `report.md`.  `smoke.exe` in
    `src/holyhammer/tests` runs a fixed end-to-end smoke suite against E,
    Vampire and Zipperposition, all of which it requires.

-   `statementDossierLib` generates Markdown and standalone HTML reports
    of stored theorem statements, their trust tags, assumptions, defining
    equations, datatypes and expansion boundaries. HTML terms use HOL's
    printer annotations for highlighting, types and links. Optional prose
    sections are checked against the theorem's hypotheses and database.
    The Poly/ML `statement-dossier` command reads a TOML configuration
    and loads the selected theories. A `case` whose arms pattern completion
    made of a wildcard prints with the wildcard arm where that reads back
    as the stored term; the flag `statementdossier.case_wildcards` turns
    this off. See `src/statementdossier/README.md` for examples.

-   A Neovim plugin for HOL's language server (`hol lsp`), in
    `tools/editor-modes/vim/neovim`. Besides the server's diagnostics,
    hover, definitions and completion, it has a goals pane that follows
    the cursor through a proof (with each step's time), SML evaluated in
    the server's session, theorem search, and background proof checking
    with marks on each theorem and a statusline tally. It needs Neovim 0.12 or later; see
    its `README.md`, or `:help hol4` once it is installed.

New examples
------------

-   `src/holyhammer/examples` is a guided tour of HOLyHammer, replacing
    the old demo: eleven theories of hammered library and case-study goals,
    an annotated interactive session, and a user guide with tips and a
    FAQ (`README.md`).

-   Added short-Weierstrass elliptic-curve groups, torsion, morphisms and
    cardinality results, with certified finite-field arithmetic and concrete
    secp256k1, P-256, BN254 and BLS12-381 instances.

-   The algebra examples now connect fields to the HOL Light-compatible
    ring interface, with inverse laws and a homogeneous-coordinate
    denominator-clearing example checked by `ringLib.RING_TAC`.

-   `examples/algebra/primality` provides kernel-checked Lucas primality
    certificates, using the shared `expMod` implementation and its `cv_std`
    translations, with examples for elliptic-curve primes. Decimal certificate
    keys are normalized before lookup, including keys with leading zeros.

-   The LaTeX munging technology has a tutorial document in the `examples/latex-generation` directory.

-  `examples/lambda/barendregt`: new theories (`solvable`, `boehm`, `lameta_complete`, `separability`, etc.) containing a formalisation of Böhm trees, Böhm's separation theorem for untyped λ-calculus, completeness of λη-equational theory, Wadsworth's theorem (solvable iff has hnf), Takahashi's modern proofs about η-reduction, etc.

Incompatibilities
-----------------

-   Under Poly/ML, a script with a `Theory` line (unless marked `bare`) now starts with only the `simp` and `EVAL` rules that follow from its header: those of `bossLib`, of the theories that it lists under `Ancestors` and their own ancestors, of the libraries that it lists under `Libs`, and of the libraries that any of these pass on.
    Previously it had the rules of every theory and library that happened to be loaded, added in the order in which they were loaded.
    If a proof fails, or `EVAL` or `simp` no longer finishes, add the theory or library whose rules it needs to the header: most often this is `wordsLib`, `intLib`, `realLib` or `cv_std`.
    `Theory foo[loaded_rules]` gives a script the old behaviour.
    A library that should pass on the rules of libraries it loads must call `DeclaredTables.reexport`.
    A function that a library passes to `computeLib.upd_compset` as it loads is called again for each script that lists the library, so it should only add or remove rules.
    See the section on script files in the DESCRIPTION manual.

-   The `holyHammer.prover` datatype has gained a `Zipperposition` constructor, so exhaustive matches on it need a new case.
    The evaluation helpers `holyHammer.hh_pb_eval_thm` and `hh_pb_eval_thy` have been removed in favor of `hhEval`.
    The file-based `hhReconstruct.get_lemmas` API and its status/output-file protocol have also been removed.
    The types of `hh`, `holyhammer`, `hh_fork`, `hh_pb`, `main_hh`, and `main_hh_lemmas` are unchanged.

-   The `holyHammer.premise_selection_flag` reference has been removed: `premise_selection_flag := false` becomes `hhConfig.hh_set ("filter", "none")`.
    The race-result reference `holyHammer.lemmas_glob` has been removed in favor of `main_hh_lemmas`.
    `holyHammer.set_timeout` has been removed: `set_timeout n` becomes `hhConfig.hh_set ("timeout", Int.toString n)`.
    `hhReconstruct.reconstruct_flag`, which turned reconstruction off, has been removed: every ATP proof is replayed.
    Z3 is no longer in the default prover set: `z3` remains registered but has no scheduler slices, and it is found only as Z3's TPTP front end, `z3_tptp`.
    The prover scripts in `src/holyhammer/provers` have been removed, and prover binaries copied there are no longer found: install them with `tools/download-provers`, put them on `PATH`, or set `prover.<name>.executable`.

-   The `cv_compute` translator no longer lets a later `cv_rep` translation of a constant or pattern silently shadow an earlier one.
    Adding a translation for a pattern that already has a different one (via `cv_trans` or the `[cv_rep]` attribute) is now an error; remove the old one first with the new `cv_transLib.cv_rep_delete "thy.name"`.
    When two independently loaded ancestors translate the same pattern differently, loading still works, but using that pattern fails with an "ambiguous translation" error naming both theorems until one is removed with `cv_rep_delete`.
    The same theorem reached through several ancestors is not a conflict.

-   The `cv_compute` translator no longer picks by load order between two from/to translations of a type (the `cv_from_to` theorems that `define_from_to` saves) that come from theories neither of which is an ancestor of the other.
    When both match a type and give different translations (whether or not their premises could be proved for it), using the type is now an error naming both theorems; keep one by removing the other with the new `cv_transLib.cv_from_to_delete "thy.name"`, which holds in descendant theories too.
    For a datatype, `define_from_to` also saves a `cv_rep` theorem for its constructors and case constant, so remove the other theory's with `cv_rep_delete` as well.
    As with `cv_rep`, a translation added in a descendant of both, or in the current theory or session (`cv_memLib.cv_from_to_add`), does not settle such a clash; it still takes precedence over the translations of the theories it descends from.

-   AKS's `computeBasic` no longer defines numeric modular exponentiation;
    use `expModTheory` for `exp_mod_binary`, `exp_mod_step`, their definitions,
    and their correctness equations. The `exp_mod_compute` wrapper and its
    theorems have been removed; use `exp_mod_binary` instead.
    Elliptic's `field$modexp` and Miller–Rabin's `miller_rabin$modexp` have
    likewise been replaced by `expMod$exp_mod_binary`. Miller–Rabin's witness
    now uses the core function's value for modulus 1 and exponent 0: 0, not 1.
    The old `MODEXP_CORRECT` and `MODEXP_ML` exports have been removed.
    The ACL2 example's fuelled `modexpa` now takes a fifth argument, an
    accumulator: use `modexpa b n a b 1` to compute `exp_mod_binary a b n`.
    With zero fuel and nonzero modulus it returns `acc MOD n`, rather than
    the old constant `1`; with modulus zero it follows the core expression
    `(acc * a ** b) MOD 0`, regardless of fuel.

-   `Term.subst` now fails if the same redex occurs more than once in its theta-list, whether or not the repeats map it to the same residue.
    Previously such a theta-list was silently resolved by letting the last entry win, which did not agree with the first-match lookup used while terms are being matched.
    Code that builds a substitution by hand and relies on the old behaviour can call the new `Lib.subst_keep_last`, which drops all but the last maplet for each redex.

-   The return types of `parse_term.mk_prec_matrix`, `type_grammar.parse_map`, `type_grammar.privileged_abbrevs`
    have been changed to return maps of type HOLdict instead of Binarymap.

-   `HOLSourceAST` no longer exports the `cursor` type, `newCursor` or `updateCursor`; `mkFileline` is the way to translate a source offset.

-   `Preterm.eq` has been replaced with `Preterm.veq` which returns `true` if and only if the two arguments are variables with the same names and types.

-   We have implemented a new policy forbidding theory names from being SML or HOL keywords (*e.g.,* `case`, `while`, `of`, …, `Theorem`, `Theory`, `Definition`, …).
    The theories `while` and `functor` have been renamed to `While` and `category_functor`, respectively, in accordance with this.

-   The `examples/fun-op-sem` directory has been renamed `examples/pl-semantics`.

-   The `examples/balanced_bst` directory has been renamed `examples/data-structures/balanced_bst`;
    the script file `examples/zipper/zipperScript.sml` has been moved to `examples/data-structures`;
    the script file `examples/balanced_bst/AVL_treeScript.sml` has been moved to a directory of its own at `examples/data-structures/AVL_tree`.

-   The left-hand side of `LIST_REL_MAP2` has been changed from `LIST_REL (\a b. R a b) l1 (MAP f l2)` to
    `LIST_REL R l1 (MAP f l2)`. We do not expect this to break proof scripts, but document this change here just in case.

-   A few theorems (ended with `'`) in `real_sigmaTheory` are renamed to avoid naming conflicts
    with `realaxTheory`, or to better reflect their nature (see the table below for details.)
    In particular, users are recommended to *not* directly open `realaxTheory` (an intermediate
    theory for constructing real numbers), in which all useful theorems should be also covered by
   `realTheory` (under same or different theorem names).

    |  Old name       | New name           | Statements                                    |
    | --------------- | ------------------ | --------------------------------------------- |
    | `REAL_LE_SUP'`  | `REAL_LE_SUP2`     | `!s a b y. y IN s /\ a <= y /\ (!x. x IN s ==> x <= b) ==> a <= sup s` |
    | `REAL_LE_MUL'`  | `REAL_LE_MUL_NEG`  | `!x y. x <= 0 /\ y <= 0 ==> 0 <= x * y`       |
    | `REAL_LT_MUL'`  | `REAL_LT_MUL_NEG`  | `!x y. x < 0 /\ y < 0 ==> 0 < x * y`          |
    | `REAL_LT_LMUL'` | `REAL_LT_LMUL_NEG` | `!x y z. x < 0 ==> (x * y < x * z <=> z < y)` |
    | `REAL_LT_RMUL'` | `REAL_LT_RMUL_NEG` | `!x y z. z < 0 ==> (x * z < y * z <=> y < x)` |

-   For better compatibility with HOL Light (making code-porting easier), arithmetic theory’s `GREATER_EQ` theorem (stating *m ≥ n ⇔ n ≤ m*) is now also available in that theory under the name `GE`.

-   As above, `Cache.CACHE` and `Cache.RCACHE` (used to build cached versions of contextual decision procedures) now take a `{capacity:int, per_key_cap:int}` record argument as their first parameter.
    `capacity` bounds the number of distinct goal terms held in the cache (LRU-evicted when exceeded); `per_key_cap` bounds the list of `(context, result)` pairs stored under each goal (oldest pair dropped when exceeded).
    Direct callers must update their constructor invocations; in-tree callers (`numSimps`, `realSimps`, `intSimps`, `bagSimps`) have been updated to pass `{capacity=2000, per_key_cap=32}`.

-   The function `Parse.remove_user_printer` now returns `unit`.

-   The precedence of the `MOD`-infix’s syntax has been changed to bring it line with convention elsewhere: instead of being tighter then multiplication but looser than exponentiation, it now lives at the same precedence level as multiplication.
    To restore it to its old level/behaviour, use the following declaration at the head of relevant `*Script.sml` files:

           val _ = temp_set_fixity "MOD" (Infixl 650)

    (If one over-arching change is desired, dropping the `temp_` prefix and putting the declaration in a root script-file will install the change for all of one’s theories.)

-   The order of the list of type variables given by `Type.type_vars` and `Term.type_vars_in_term` have changed. User code should be written to not depend on this anyway.

-   The trace `TheoryPP.include_docs` has been renamed to `TheoryPP.include_html_docs`.
    Note that the now-preferred way to have documentation omitted is to add the `[no_sig_docs]` annotation to the `Theory` declaration at the head of a `..Script.sml` file.

-   The `ind_type` theory and the `ind_types` structure have been removed.
    They implemented the original (Harrison) datatype construction, which carved every declared type out of a universal `:α recspace`.
    The BNF package now builds everything `Datatype`/`Hol_datatype` accepts, and builds it faster, so nothing was left for the older construction to do. `recspace` and its constants (`CONSTR`, `FCONS`, `FNIL`, `BOTTOM`) are gone, as is the `ind-type` OpenTheory package.

-   A datatype declaration that recurses through an operator holding none of its argument — `t = C of 'a => t itself` — is now rejected rather than built.
    Such a declaration never said anything: `τ itself` has exactly one inhabitant whatever `τ` is, so the argument carries no information and the type it would pin is already fixed by the constructor's result; `t = C of 'a => t itself` is isomorphic to `t = C of 'a`.
    An `itself` argument over a *parameter* rather than over the type being declared — a field of type `'a itself` pinning a type variable that occurs nowhere else — does not recurse and is unaffected.

-   `ind_types.munge_ind_thm` is now `legacyInduction.munge_ind_thm`.

-   HOL's flags and traces have moved out of `Feedback` and `Globals` into a new structure, `HOLFlags`.
    The settings now live in a slot of the prevailing `Context.t`, so they travel with a context across `Context.snapshot` and `Context.restore`, and the `C`-suffixed accessors (`get_flagC`, `set_bflagC`, …) read and write the flags of a context the caller supplies rather than the ambient one.

    `set_trace`, `current_trace`, `reset_trace`, `reset_traces`, `trace`, `traces` and `with_traces` keep their types and behaviour; they are reached as `HOLFlags.…` rather than `Feedback.…`, and are no longer in scope unqualified through `open HolKernel`.

-   `Feedback.register_trace` and `register_btrace` are replaced by `HOLFlags.create_trace` and `create_btrace`, which have a different shape: where the old pair adopted a reference the caller already held, the new pair creates the trace and returns `{get, set, flag}`.

    `Feedback.register_ftrace`, which registered a trace over an arbitrary get/set pair, **has no replacement**.
    One consequence is visible in the kernel: `Context`'s two ambient-read diagnostics could not be re-registered, because `HOLFlags` keeps its map in a `Context.Data` slot and so is built on `Context`.
    They are now set with `Context.set_ambient_report_level` and `Context.set_ambient_sig_report_level` instead of with a trace.

-   Trace names are now qualified by the library that owns them, and contain no spaces.
    For example `"types"` is `"PP.types"`, `"assumptions"` is `"PP.show_assums"`, `"metis"` is `"metis.trace"`, `"simplifier"` is `"simplifier.trace"`, `"word printing"` is `"words.printing"`, `"bit blast"` is `"blastLib.trace"`, and `"Univ pretty-printing"` is `"pred_set.univ_printing"`.
    `HOLFlags.traces()` lists what a session has.

    The `"Unicode"` trace is gone.
    It was registered as the *inverse* of `"PP.avoid_unicode"`, and the new machinery has no inverting alias, so uses of it should be written in terms of `Parse.avoid_unicode` with the sense flipped: `set_trace "Unicode" 0` becomes `HOLFlags.set_bflag (Parse.avoid_unicode, true)`.

-   The printing and parsing flags that used to be references in `Globals` — `show_types`, `show_assums`, `show_tags`, `show_axioms`, `show_numeral_types`, `show_scrub`, `guessing_tyvars`, `guessing_overloads` and `notify_on_tyvar_guess` — are no longer references, so `:=`, `!` and `Lib.with_flag` do not apply to them.
    They are values of type `HOLFlags.bflag`, set with `HOLFlags.set_bflag` and bracketed with `HOLFlags.with_bflags`.
    `Parse` exports the common ones; `show_tags` and `show_axioms` come from `HOLFlags` itself.
    `type_pp.pp_num_types` and `type_pp.pp_array_types` have gone the same way, as `type_pp.num_types` and `type_pp.array_types`.

Deprecations
------------

-   `Triviality` has been deprecated and may be removed in the future.
    Please update theorems of the form `Triviality foo` and `Triviality foo[..]` to
    `Theorem foo[local]` and `Theorem foo[local,..]` respectively to avoid future breakage.

* * * * *

<div class="footer">
*[HOL4, ?????](http://hol-theorem-prover.org)*

[Release notes for the previous version](trindemossen-2.release.html)

</div>
