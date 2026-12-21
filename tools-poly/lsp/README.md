# HOL LSP server — developer quick-start

The `hol lsp` subcommand starts a Language Server Protocol server over
stdio that speaks LSP 3 to any conforming client.  This file is a
practical guide to trying it out; the protocol details live in
[`Manual/Developers/lsp-server.md`](../../Manual/Developers/lsp-server.md).

## What it does today

- Runs on top of `bin/hol.state` (post-boss).
- On `didOpen` / `didChange`, incrementally compiles the file via
  `PolyML.compiler`.  Compilation is execution: every SML top-level
  declaration is type-checked, run, and its HOL side-effects (theory
  segment, DB, TypeBase, simpsets, grammars) applied to live state.
- **A file that exits takes the server with it, and is told so.**
  Because compiling is running, a top-level `OS.Process.exit` in the
  opened file ends the server process: an exit is not an exception, so
  nothing in the compile's handlers can catch it.  The server does not
  try to survive that -- shadowing `OS` beneath the compile would cover
  the buffer's own source text and not the library code it calls, and
  `testutils.die` exits too.  What it does instead is say why before it
  goes: a line on stderr, a `window/showMessage` naming the file and
  roughly where it got to, and a `$/compileInterrupted` so a client is
  not left waiting on a `$/compileCompleted` that will never come.
  Without that the client sees only EOF, and one that restarts on close
  loads another heap to die the same way.  The workaround while editing
  such a file is to comment the exit out.  (gh #2077.  `$/eval` is not
  covered: an exit there is one the user just typed.)
- **Fast-oracle prover swap.**  `holide.ML` replaces `Tactical.set_prover`
  with `fn (t, _) => mk_oracle_thm "fast_proof" t`.  `prove(term, tac)`
  never actually calls `tac`; the theorem is minted with a
  `fast_proof` oracle tag.  Compilation is therefore near-batch-build
  speed even for files heavy in tactic proofs, at the cost of not
  detecting tactic errors.
- Server capabilities advertised: `textDocumentSync`,
  `positionEncoding`, `hoverProvider`, `definitionProvider`,
  `documentSymbolProvider`, `workspaceSymbolProvider`,
  `completionProvider`, `codeActionProvider` (quick fixes only) and
  `executeCommandProvider`.  Not `referencesProvider`: see
  `Manual/Developers/lsp-server.md` for why there is no
  `textDocument/references`.  Plus LSP extensions:
  `$/setConfig` (elabOn mode, holdep behaviour, hover width),
  `$/eval` (SML at a position, restricted to questions — see below),
  `$/hol/goalState` (goal-state at cursor — see
  below), `$/hol/tryTactic` (a candidate tactic at a point in a proof),
  `$/cancelRequest`, `$/compileProgress` /
  `$/compileCompleted` / `$/compileInterrupted` /
  `$/compileBlocked`, `$/hol/retryCompile`, `$/hol/desync`.
- **`$/eval` runs its chunk in a world that is thrown away.**  The
  Context, the loaded-module set and the namespace layer are captured
  before it runs and restored after, so a `Definition` works, the
  caller sees it work, and it is gone by the time the answer is sent.
  A *semantic* guarantee rather than a syntactic one: a definition
  reached through an alias rolls back the same as a plain one.  What
  is deliberately carried across is the SML bindings a chunk made —
  a `val x = ...` that vanished by the next request would not be a
  REPL — so the thing that rolls back is the *HOL* state, not the
  prompt's own scratch names.  The bracket is taken under the state
  lock a walk uses, which is also what stops an eval perturbing the
  file's own compile; a compile already holding the state is reported
  rather than waited for.  Still refused, being what a snapshot
  cannot undo: `load` and `use` (loading a theory seals it, in
  `KernelSig`, outside the Context) and `export_theory` (it writes
  files).  Every accepted chunk goes to `window/logMessage`, which is
  the record a transient prompt is not.
- Server capabilities also cover `documentSymbolProvider`,
  `workspaceSymbolProvider` and `completionProvider`, so an editor's
  outline, symbol search and completion work with no client-side code
  — see "Symbols, completion and their scope".
- **A stale ancestor draws a warning, not a block.**  A dependency is
  consumed as a built artifact and loaded at most once per process, so
  a theory whose script has been edited since it was built goes on
  answering from the version that *was* built — names resolve, goals
  compute, proofs check, and they are all about an older theory.
  Having no symptom of its own is the whole hazard, so the server
  gives it one: a warning on the header entry that named the theory,
  saying which script is newer.  A warning rather than a block because
  a stale ancestor still elaborates, unlike a missing one, and because
  the upstream edit may not be finished.  The message says **rebuild
  and restart**: a dependency is read once per process, and
  `$/hol/retryCompile` re-reads only the ones that were *missing*, so
  a rebuild alone never reaches the running session.  The artifact's
  path is the one the loader used, recorded as the plan runs, so
  nothing searches the load path or guesses at `.hol/objs/`; the
  script is its sibling, and a theory loaded from `sigobj` has none,
  which leaves this looking at the files someone is likely to be
  editing.  Direct ancestors only — a theory built before *its* own
  ancestors is the transitive case and is not checked.
- **Unavailable ancestors stop the file.**  A script that names an
  ancestor or library the server cannot get — not built yet, raising
  on load, or stale against a HOL that has moved on — gets no compile
  at all: there is nothing to elaborate it against, so every name it
  takes from that dependency would draw its own diagnostic, at the
  price of the file's whole elaboration.  The test is whether the
  structure the header opens is actually in the namespace, not whether
  a load function raised: a module can load and bind a structure of
  some other name, and `loadPlan` skips anything already marked in
  `Meta.loadedMods`, so a retry after a failed *use* raises nothing at
  all.  Anything already in the running heap is in the namespace
  without ever being in `loadedMods`, so it passes.
  The server publishes the load failures against the
  header entries that asked for them, sends `$/compileBlocked`, and
  answers `null` to `$/hol/goalState` until the file's declared
  dependency list changes.  Editing that list — `Ancestors` / `Libs`,
  or a leading top-level `open` — is what makes it try again; so does
  `$/hol/retryCompile`, for when the ancestor has been built outside
  the editor and the header is already right — `M-h M-C` in the
  shipped eglot client, "HOL: Compile the active script again" in
  hol4-vscode.
- **The server says when its copy has drifted (`$/hol/desync`).**  The
  server holds the document by applying the incremental ranges a
  client sends, and there is nothing in LSP that resends one: if the
  two texts ever stop being identical, every position the server
  reports is wrong from the drift down, for the rest of the session.
  So each change is checked against the text it lands on — a range
  from line `l1` to line `l2` has to span exactly `l2 - l1` newlines,
  and a line the server does not have is the same disagreement one
  size larger.  On a mismatch the server applies the change clamped to
  the line the client named, so its copy at least stays structurally
  sound, and sends

  ```json
  {"uri": "file:///…", "version": 17, "message": "<what did not fit>"}
  ```

  A client answers by sending the whole buffer as a single
  full-document `didChange`.  That is cheap: `applyEdit`'s
  whole-document case keeps the declaration snapshots and takes the
  edit offset from the first byte at which the two texts actually
  differ, so a document that drifted by a few bytes re-elaborates from
  there rather than from the top.  The shipped eglot client does this
  automatically; `M-x hol-lsp-resync` forces it by hand.  A client
  that ignores the notification keeps working, badly — the whole point
  of the message is that it is not supposed to be ignorable.
- **A blamed operand, not a blamed chain.**  A tactic is one long
  left-associative chain of `>>` and `>-`, and Poly/ML blames a failed
  application on the application node — which for the root of that
  chain is the whole tactic, so a `simp` left without its `thm list`
  on the last line used to paint every line of the proof red.  Poly/ML
  reports the *innermost* application that failed to unify, so the
  blamed node's left operand has already typechecked — but that on its
  own does not clear it, because `Q.SPEC ‘x’` typechecks too and is
  not a tactic.  What clears it is the two operators, each asked its
  own question: the blamed one has to take a tactic on its *left*, and
  the left operand's own has to *give* one back.  Together those say
  the left operand already has the type its slot wants, so the operand
  at fault is the right one.  `narrowBlame` in `holide.ML` moves the
  report there, taking associativity from the parser's own infix
  table.  The two questions are two lists, and they differ at the
  edges: `by` takes a term quotation on its left and so answers only
  the second, while `>>-` takes a tactic but makes `A >>- 3` a
  *function* and so answers only the first.  Asking one question of
  both used to make `>~` opaque — its right operand is a `tmquote
  list`, so a chain that renamed a subgoal on its way past narrowed
  nowhere, though what `>~` gives back is a perfectly good tactic.
  Where both operands are leaves the failure could be either and
  nothing is claimed — the range is a token or two wide anyway.  A
  combinator left without an operand at all, `>-` at the end of a
  half-written proof, has nothing to point at and draws a complaint
  about the `()` the expansion stood in with; that one is reported on
  the combinator, with a message of our own — `` `>-` has no
  right-hand argument ``.
- **The first line of a diagnostic is the whole of it, for some
  readers.**  Emacs's flymake cuts every diagnostic at its first
  newline — for the echo area, for the mouse tooltip and for the
  end-of-line summary alike — and Poly/ML's first line is the
  *category* of the error, `Type error in function application.`,
  with the two types that would not unify four lines below it.  So a
  compile error gets a line put in front of it, and keeps everything
  the compiler said underneath: where the blame was narrowed to an
  operand, what the combinator there takes (`` `>>` needs a tactic on
  its right ``), and otherwise the compiler's own `Reason:`, lifted.
  One substitution is made in that lifted line, because Poly/ML
  expands a type abbreviation when reporting a unification it could
  not make: `goal -> Context.t -> goal list * validation` is written
  back as `tactic`, which is the word the rest of the same message
  uses.  The Emacs client does the mirror of this for hovers, where
  eldoc cuts the same way: it reports the server's markdown whole and
  supplies the echo area a one-line form of it, so a theorem's
  statement lands beside its name rather than under it.
- **Hover survives a tactic that will not compile.**  A `Theorem`
  whose proof fails to compile is quietly recompiled with the body
  replaced by `cheat`, so the name still binds and the rest of the
  file carries on.  That retry's parse tree is not the one hover and
  go-to-definition read, though: the substituted `cheat` carries the
  whole proof's span, so every identifier the user wrote inside the
  tactic would answer with a single node named after the source text
  it covered.  Poly/ML types a declaration that failed to typecheck —
  which is why a proof block still missing its `QED`, where the retry
  does not fire, keeps its hovers — so the failed compile's tree is
  the one kept and the retry does nothing but bind.

Sanity check the server works before wiring up an editor.  The
protocol requires strict CRLF line endings on the header block, so
you cannot just paste into an interactive terminal (Enter sends `\n`,
not `\r\n`, and the server will silently sit in its header-read
loop).  Send a full initialize / shutdown / exit handshake through
`printf` instead:

    printf 'Content-Length: 116\r\n\r\n{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{},"rootUri":"file:///tmp","processId":null}}Content-Length: 52\r\n\r\n{"jsonrpc":"2.0","method":"initialized","params":{}}Content-Length: 58\r\n\r\n{"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}Content-Length: 47\r\n\r\n{"jsonrpc":"2.0","method":"exit","params":null}' | bin/hol lsp

That sends the full initialize / initialized / shutdown / exit
handshake in one go.  You should see the `initialize` response
advertising `textDocumentSync`, `hoverProvider`,
`definitionProvider`, `documentSymbolProvider`,
`workspaceSymbolProvider` and `completionProvider`; a
`window/logMessage "started"` notification; the `shutdown` response
(`{"id":2,"result":null}`); and a clean exit 0.

## Source layout

The extension is deliberately **not** a Holmake directory — there is no
`Holmakefile` here, and nothing under `src/` names `LSPExtension`.  That
is what lets the Moscow ML build ignore the LSP entirely.  The file
suffix says when a file is compiled, and the two are not
interchangeable:

  - `.sig` / `.sml` — `use`d by `tools-poly/poly/poly-init2.ML` and so
    compiled into `bin/hol` by polyc.  Only `LSPExtension.{sig,sml}` is
    in this class.  Editing one means re-running polyc; no build step
    notices otherwise.
  - `.ML` — `QUse.use`d at LSP startup from `tools-poly/hol.ML`, either
    at polyc time (`lsp_namespace.ML`, `holide.ML`, `server.ML`) or when
    the server starts (the `*_init.ML` files).  The latter need no
    rebuild at all: restart the server and the new source loads.

Because none of it is dependency-tracked, a rename in `DefnBase`,
`Preterm` or `DB` would not be caught by a build.  `tests/` is what
buys that back.

## Testing

`tools-poly/lsp/tests` is not in the build sequence.  It is an
`INCLUDES` of `src/parallel_builds/core`, which is where
`HOLSELFTESTLEVEL` is consulted, so `bin/build -t` runs it and a plain
build does not.  That file's `CLINE_OPTIONS = -r` is what builds each
directory's top target, so naming the directory is enough.

There rather than in the sequence because the suite is one job that
spends nearly all of its time waiting on a server rather than on the
CPU.  As a sequence entry that is minutes of a single core with the
rest of the build stopped; among the theory builds it is close to
free.  Each log still fails the build if it fails, and the Moscow ML
build never looks at any of it.

The directories themselves check nothing: reached through INCLUDES
they are scanned into that Holmake's graph, and `Holmake` run in one
of them by hand means run the tests.

  - `lsp-init-selftest.log` — loads the nine files a server `QUse`s at
    startup.  Loading them *is* the test: it is what notices the rename
    above.
  - `lsp-init-bare-selftest.log` — the same nine, on `bin/hol.state0`;
    see *The heap a directory asks for* below for what that pins.
  - `tacticparse-selftest.log` — `TacticParse` unit tests.  Driven by
    `bin/hol` because the module is compiled into the executable by
    `poly-init2.ML` and a `selftest.exe`, which links sigobj, cannot
    see it.
  - `lsp-protocol-selftest.log` — the 154 scenarios in `lsp_tests.py`
    that need nothing beyond that heap, driving `bin/hol lsp` as a
    scripted LSP client.

Nine more tests open files needing `src/integer` or `src/sort`, which
`base-hol` never builds.  Each group has a directory of its own, in
`tools/sequences/more-theories` **after `src/parallel_builds/core`** —
the directory that does build those two:

  - `tests/integer` → `lsp-integer-selftest.log` (7 tests)
  - `tests/sorting` → `lsp-sorting-selftest.log` (2 tests)

Their Holmakefiles `INCLUDES` the source directory, which is how the
tests find it rather than what pays for it, and depend on the single
theory each group uses.  Sequencing is doing real work here: beside
the rest of the suite in `base-hol`, that same INCLUDES would have
pulled `src/integer` and `src/res_quan` into the core build, which
stops at `bossLib` and had never built either.  Both sit beside the
parent directory in `parallel_builds`' INCLUDES (see above), after the
point at which `src/integer` and `src/sort` have been built.

A test is filed under a group by the `@requires("integer")` decorator,
which is also what checks the prerequisite, so the group and the check
cannot drift apart.

Run the suite by hand with

    python3 tools-poly/lsp/tests/lsp_tests.py [test_name ...]
    python3 tools-poly/lsp/tests/lsp_tests.py --requires integer

It tests the tree it lives in; `HOL_LSP_TEST_REPO` overrides that.

Two switches exist for the tests rather than for users:

  - `bin/hol lsp --dbg` adds `$/compileResumedAt` (where a resumed
    pass starts), `$/compileScope` (whether the edit was confined
    to one proof body, whether the tail was reused, and — as `why` —
    what ruled the fast path out when it was not), and `$/staleCheck`
    (the ancestors the header declared, how many artifact paths have
    been recorded, the artifact and script the check compared for
    each, and which came out stale).  A test that cares which path a
    compile took asserts on these rather than inferring it from
    timing.  `$/staleCheck` earned its place immediately: when the
    stale check reported nothing, the question was which half was
    empty, and it showed the loader hands out the *presented* object
    path rather than the one under `.hol/objs/`.
  - `HOL_LSP_WALK_HOLD_MS` stretches a goal-state walk just before it
    puts the process state back.  A walk and a compile must not rewind
    the process at the same time, and the order that used to corrupt
    one needs the walk to still be running when the compile starts;
    holding the walk puts the two in that window without depending on
    how long a real walk happens to take.

Three things are worth knowing before reading a green run as full
coverage:

  - **Python is not a HOL build dependency.**  A tree without `python3`
    logs that the suite was not run and the build carries on.
  - **A missing prerequisite is a `SKIP`,** counted and named, never a
    pass — and `--requires <tag>` that selects nothing exits 2, since
    that means the wiring is broken rather than the tests are fine.
  - **Use `HOLFileSys` to check for Holmake products.**  Objects live
    under `.hol/objs/`, or `<objroot>/objs/<rel>/` with an artifact
    root, but are accessed through their source-relative names.
    A prerequisite check that looks only at the plain path reports
    every built directory as unbuilt, which
    shows up as a whole group quietly skipping.

`sortingTheory` is built by `src/sort`'s own Holmake run and stays
there: `bin/build` uploads to `sigobj` per *sequence* directory, and a
directory reached through INCLUDES is not one, so nothing copies it.
The two tests there write a Holmakefile naming `src/sort` into their
scratch directory, which is both what a real user's directory looks
like and the lookup the server already performs.  (`bin/hol lsp` has no
`-I`-style flag for this.)

## Vocabulary

Several words in this file and in `server.ML` are used in a narrower
sense than their English one, and two of them name the same machinery
doing different jobs.

### Threads

**Compile thread**, also **a pass** — `compileThread` in `server.ML`,
forked per compile by `startCompile`.  One per file, superseded on the
next edit.

**Pool worker** — the proof-checking pool described under *Proof
checking* below, on HOL's `Future`.  `poolBusy` asks whether any are
running.

**Request thread** — one is forked per LSP request, which is why two
`$/hol/goalState` requests can genuinely be in flight at once.

### Phases of a compile

**Preload** — before the file itself is compiled, what it depends on
has to be there: `getHoldep` works out which modules it needs,
`loadPlan` walks the `.uo` graph for the files that implies, and
`useFiles` `quse`s them.  `link_parents` runs here, so this is where a
missing ancestor surfaces.

A module the file *defines* is not among them.  `Holdep_tokens` drops
a top-level `structure M = …` whose every mention of `M` follows it,
so a `[bare]` script can supply a stand-in for something its heap
lacks — `structure bossLib = struct val Datatype = Datatype.Datatype
end` is how `listScript.sml` once reached the `Datatype:` block —
without the real module being loaded behind its back.  That mattered
rather than merely wasting time: `bossLib` brings `listTheory`,
`Theory.load_complete` seals `list` in `KernelSig`, and `new_theory`
cannot then enter the theory the file exists to build.  Should a
preload seal the header's own theory anyway, the compile says so once
against the theory name and blocks, rather than reporting "no current
theory" for every declaration below it.

**Elaboration** — compiling the declarations with the fast-oracle prover
in place.  No tactic is run; see *Proof checking*.

**Replay** — the pool afterwards running, for real, the proofs
elaboration minted oracles for.

### Operations

**Walk** — the walker (`tactic_walker.ML`) stepping a proof's tactics to
reach a goal state.  The same machinery serves two callers, so the bare
word is ambiguous:

  - a **goal-state walk** answers `$/hol/goalState` for the cursor's
    theorem, which is what the goals pane asks on every cursor move;
  - the **drain's walk** locates *where* a failed proof fails.

**Drain** — `drainFailures`.  The pool reports a failure against the
theorem's name; the drain walks each failed proof to find the step it
stops at and moves the message there.  Failures wait in
`pendingFailures` until it is safe to walk, because a walk restores
process-global state.  So "the drain's walk" is the drain doing a walk,
not a third thing.

### State

**Compile state** — what `captureCompileSnap` bundles: the `Context`,
`Meta.loadedMods`, and the file's namespace layer.  Process-global,
which is what the `compileState` lock is for.

**Context** — HOL's own (`src/prekernel/Context.sml`): the term and type
signatures, the current theory, and the session-data slots.  **The
theory graph is one of those slots** (`Theory.sml`, `structure Graph`),
so restoring a Context takes the graph back with it — every theory
loaded since the snapshot leaves the graph.  Anything that restores has
to know this.

**Snapshot**, **restore**, **rewind** — a walk captures the current
state, restores an *earlier* snapshot to get the context its theorem was
proved in, walks, then restores what it captured.  "Rewind" is that
middle step.

**declSnapshot** — the per-declaration snapshot kept so a later compile
can resume mid-file, and so a walk can find the context as of a given
theorem.

### Three questions that sound alike

| predicate | asks |
|---|---|
| `compileRunning` | is a pass alive and not superseded? |
| `usingCompileState` | is a pass still *using* the compile state?  It stops before the thread exits — see `elaborating`. |
| `poolBusy` | are workers still replaying proofs? |

The middle one is the precondition for rewinding: both the drain and the
goal-state walk ask it before touching a snapshot.  A rewind that skips
it empties the theory graph under a running preload, and the pass's next
`link_parents` reports a parent that should already be in the graph.

**`depsBlocked`** — what is known about a file's declared dependencies:
`DepsUnchecked` (no compile has resolved them yet), `DepsLoaded`, or
`DepsBlocked`.  Three states rather than two because "nobody has looked"
and "they are loaded" are different answers, and only the second admits
a walk.  "Blocked" is the user-facing sense: `$/compileBlocked`, and the
file going quiet until its header changes.

## Hover

Hover on an SML identifier gives its type and, when the identifier
names something the file namespace can resolve, its **value** --
rendered by HOL's own pretty printers, so a theorem shows its
statement:

```
val loc: Thm.thm = |- 1 + 1 = 2
val n: int = 42
val pair: int * Thm.thm = (42, |- 1 + 1 = 2)
```

Three things make that work, and each of them limits it:

- `lsp/pretty_printers_init.ML` installs Poly/ML pretty printers for
  `thm`, `term` and `hol_type` in the LSP session.  Without them
  `PolyML.NameSpace.Values.print` renders a theorem as `?`, which is
  why theorems used to be looked up in DB *by name* -- a path that
  cannot reach a `[local]` theorem, nor a value that merely contains
  one.  DB is still the fallback for a name that is not in scope at
  all.
- The compile thread's file-namespace layer is thread-local, and a
  hover is answered on its own thread, so the hover installs the
  captured layer (`nsLayer`) first.  Without that step the only values
  it can see are the ones the LSP boot session left in
  `globalNameSpace`, and that session `open`s nothing on purpose.
- A value is printed only for an identifier whose declaration is
  external (Poly/ML gives it id 0) or is one of the buffer's top-level
  declarations, matched by comparing `PTdeclaredAt` against the
  outline's `selSpan`s.  A function parameter or a `let`-bound name is
  in no namespace, and a same-named top-level binding is a different
  thing entirely, so those get their type only.

Dotted names (`numSyntax.plus_tm`) are walked a component at a time
through `PolyML.NameSpace.Structures.contents`, because Poly/ML's
value tables are flat.

Contents go out as markdown in a fenced code block.  Unfenced, a
client treats single newlines as spaces and reflows the statement in a
proportional font, which throws away every break the pretty printer
just chose.

### Entry documentation

Below the type and value, a hover carries the identifier's Reference
entry -- what `help/Docfiles/<Struct>.<name>.smd` says about it -- and
a link to the file it was read from:

```
val STRIP_TAC: Tactic.tactic = fn

---

## `STRIP_TAC`
...
Splits a goal by eliminating one outermost connective.
...

[📖 Tactic.STRIP_TAC](file:///…/Tactic.STRIP_TAC.smd)
```

Documentation comes last on purpose: an entry runs to tens of lines,
and the type would otherwise sit off the top of the box behind it.

Two build products are involved, and neither is in the repository:

- `help/HOL.Help`, the index `help/src-sml/makebase.exe` writes, is how
  a name is turned into an entry.  Matching is by the entry's own
  structure component: a bare `STRIP_TAC` matches `Tactic.STRIP_TAC`
  only if the declaring structure Poly/ML reports (`PStructureAt`) is
  `Tactic`, and a written `Tactic.STRIP_TAC` only if the prefix is.
  One name can therefore produce several entries, and all of them are
  shown.
- `Manual/build/Docfiles-processed/<Struct>.<name>.smd`, written by
  `help/src-sml/process_docfiles`, is what the hover shows and links
  to.  These are the polyscripter-evaluated entries: markdown a client
  can render, unlike the `.txt` beside each source (a pandoc
  plain-text rendering) or the source `.smd` (still carrying its
  frontmatter and `>>` directives, which the hover strips and
  evaluates respectively).

`bin/build` writes both as part of its help step, so an ordinary build
has them; one run with `--no-helpdocs` does not, and the hover then
shows what it always did -- a type and a value.  Nothing else changes,
and there is no diagnostic: a tree with no documentation built and an
identifier with no entry look the same from here.

An entry's cross-references -- its "See also" list, and the "Also
exported as" banner on an aliased entry -- are written against the
anchor scheme the Reference manual used to have (`](#Foo.bar)`).
Nothing in a hover resolves those, so each is rewritten to point at
that entry's own processed file; a reference to an entry that no
longer exists is left as it was written.

The processed tree is not finished markdown -- mdbook runs `smdpp`
over it -- so the hover repeats what `smdpp` *deletes*: `\index{}`,
`\label{}`, and `` ```{=latex} ``/`` ```{=html} `` raw blocks (body
and all; a `` ```{=mdbook} `` block keeps its body).  Those are the
constructs whose correct rendering is nothing at all, so an author has
no reason to expect one to surface, and a hover that passed them
through would be the only place they showed up.  No entry uses any of
them today, which is why `help_init.ML` carries a load-time selftest
rather than relying on the built tree to exercise the pass.

What `smdpp` *resolves* -- `\ref{}`, `\refentry{}`, `\cite{}` -- is
left as written, and renders as literal text: CommonMark escapes only
punctuation, so `\refentry{Foo.bar}` is visible.  Deleting a
cross-reference is worse than showing one the reader has to look up.
If entries start using these, resolving them here stops being
defensible and the pass belongs in `process_docfiles` instead, so that
the processed tree is markdown and can be named `.md`.

The wiring is `lsp/help_init.ML`, which installs
`LSPExtension.helpLookup`; `hol.ML`'s LSP branch loads it, and
`help/src-sml/Database` (the index reader) just before it, from
source, since neither is in any heap.  The index is read once, on the
first documented hover, and a tree that has none is remembered as
having none -- a hover is not a place to rediscover the same missing
file.  `tools-poly/poly/Help.sml` reads the same index for the REPL's
`help` command and knows nothing about any of the above.

### Inside a quotation

A hover inside a HOL quotation -- a `Theorem`'s goal, a `Definition`
or `Inductive` body, an explicit `‘…’` -- is answered by
`hover_quote_init.ML`, which re-parses the quotation and walks the
resolved `Preterm` for the innermost leaf whose `locn` covers the
cursor.  What comes back names the leaf, says what kind of thing it
is, and gives its type, all on one line:

```
constant arithmetic$SUC :num -> num
bound variable n :num
free variable m :num
overloaded MEM :α -> α list -> bool
```

An overloaded name adds a second paragraph saying what it overloads
to, because that does not fit.  Nothing else does.

Everything on one line is deliberate.  Emacs shows a hover in the echo
area, and eglot cuts the rendered markdown at its first newline --
`eglot-hover-eldoc-function` hands that index to eldoc as `:echo` --
so a second paragraph is text an Emacs reader never sees, and `SUC
:num -> num` on its own does not say whether `SUC` is a constant or a
variable.  The kind leads rather than trails for the same reason: a
long type would push a trailing note off the end of the line.  A
constant's home theory rides along in the name as `thy$name`, which is
HOL's own way of writing a constant with its theory.

Syntax that spells no constant in the source still answers.  `d⟨s⟩`
and `l❲i❳` are list forms whose application `combinpp`'s absyn
postprocessor builds, and it used to build it with `locn.Loc_None` on
the generated identifier -- so no leaf covered the brackets, and the
hover fell out to whatever enclosed the form: in `(d⟨s⟩,d)`, the
pair comma.  The identifier now carries the bracket pair's own span,
so hovering either bracket, or the `↦` of an update, names the
constant the brackets stand for.  The keys and values inside keep
their own spans, which are shorter, so they still win where the two
overlap.

### Positions

A hover's range, like every position on the wire, counts whatever
`positionEncoding` was negotiated: bytes for a client that offers
`utf-8` (eglot), utf-16 code units otherwise (anything built on
`vscode-languageclient`, which offers nothing else).

HOL's own positions -- `locn.LocA` columns, and the column a
`(*#loc*)` pragma hands to its parser -- count **bytes**, always.  Code
that works in them therefore has to stay in bytes
(`LSPExtension.getLineColBytes` / `fromLineColBytes`) and convert once,
where a range leaves for the client.  Mixing the two is invisible under
utf-8, where a byte offset and a column agree, and skews every position
after the first non-ASCII character on the line under utf-16 -- which
is how it survived: the test suite advertised utf-8 throughout, as
eglot does.

### Width

Hover text is laid out at 100 columns until a client says otherwise:

```json
{"jsonrpc":"2.0","id":1,"method":"$/setConfig",
 "params":{"hoverWidth":72}}
```

It has to come from the client -- only the client knows how wide its
hover box is, and a statement broken to some other width breaks in the
wrong places.  Widths outside 20-500 are ignored and logged.  The accepted width is echoed to
`window/logMessage` as `hoverWidth = N`, so a client can confirm it
arrived -- a client that never sends one leaves hovers at 100, which
looks the same as the width being ignored.  In VS Code this is the
`hol4-mode.lsp.hoverWidth` setting, defaulting to 50, because the
extension API does not expose a hover box's width and erring narrow
only costs line breaks whereas erring wide makes the box scroll; under
eglot, hovers land in the frame-wide echo area, so
`hol-lsp-hover-width` is nil (leave it at 100) unless you set a number
or the symbol `frame`.

`hoverWidth` is also the width a **theorem search**'s statements are
laid out at: `$/hol/search` prints them here for the same reason
hovers are printed here, and the client wanted a string.  A client
showing them in a pane rather than a tooltip can say so per request --
`$/hol/search` takes an optional `width`, bounded as above, falling
back to `hoverWidth` when it is absent or out of range.  A pane the
user can drag needs that: the line breaks are chosen here, so a
resized pane can only be fitted by asking the question again.
`$/hol/goalState` and `$/hol/declResults` take a `width` of their own
for the same reason.  What else `$/hol/search` takes and answers is
under [Theorem search](#theorem-search-holsearch).  All three shipped
clients send one: the VS Code
extension's search pane measures itself and re-asks when it is
dragged, hol-mode's `*HOL Search*` buffer sends that window's width,
and the Neovim plugin sends what a picker's preview gets (`search.
width` to override).  `hoverWidth` is the fallback for a client that
sends none.

## The heap a directory asks for

`bin/hol lsp` picks its heap the way the REPL does: the `HOLHEAP` of
the `Holmakefile` in the server's working directory, else
`bin/hol.state`.  That is usually how a project gets libraries the
core build sequence does not provide — `words`, `real`,
`binary_ieee` and friends — so the heap matters as much as the
binary.

If that heap **cannot be loaded** — deleted, or built by a `bin/hol`
that has since been rebuilt, which every `polyc` does — the server
falls back to `bin/hol.state` and sends one `window/showMessage`
naming the heap, the reason, and the fix (`Holmake` in that
directory).  Whatever the heap was supplying then shows up as an
unavailable ancestor, with the usual `cannot load …` diagnostics.

It did not always do this: it exited instead, which a client can only
report as "Server died", with no diagnostics, no `$/compileBlocked`,
and nothing in the UI naming the heap.  Every other subcommand still
dies on an unloadable heap — they have a terminal to complain to, and
a build that quietly used a different heap would be worse than a
failure.

The heap that loads also decides what the startup files can name.
Every directory up to `src/boss` asks for `bin/hol.state0`, which has
`boolLib`, `proofManagerLib` and `DB` but nothing from `src/coretypes`
onwards — a `DefnBase` reference in `defnbase_init.ML` compiled
wherever the full heap was in play, and killed the server everywhere
else.  Two runs are enough to hold the files to it because every heap
a `Holmakefile` names is built on `hol.state0`, so compiling against
that floor implies the rest; `tests/lsp-init-bare-selftest.log` is the
run that does it.

A startup step that fails anyway — one of those files, or one of the
`evalString` hooks in `tools-poly/hol.ML` — costs its own feature and
not the session, and becomes a `window/showMessage` naming it, sent
once the handshake is done.  What the step wrote goes to stderr:
`LSPServer.claimStdout` takes the wire before any of them run, so
stdout belongs to the framing from the first line of the process and
a diagnostic cannot land on it.

Note that **which `bin/hol` serves a buffer is a client decision**, and
the eglot client resolves it per directory from
`.hol/make-deps/lastmaker` — the Holmake that last built that
directory — not from `$HOLDIR`.  A directory built by another tree is
served by that tree's server, silently.  The first line of the eglot
log says which one; `cat .hol/make-deps/lastmaker` says the same
thing without starting anything.

## Where a term error is squiggled

A parse or type error inside a quotation — a `Theorem`'s goal, a
`Definition` or `Inductive` body, a `Termination` obligation — is
reported on the subterm at fault, not on the declaration's keyword.

The position is HOL's own and arrives in buffer coordinates already.
`HOLSourceExpand.mkLocPragma` prefixes every quotation literal the
expander emits with `(*#loc LINE COL*)` in whole-file coordinates, and
`base_lexer`'s `dolocpragma` rebases each token through
`locn.rel_to_abs`, so the `locn` inside the `HOL_ERR` that escapes the
declaration is a pair of absolute `LocA`s in the text the client sent.

`server.ML` cannot read any of that: it is compiled before HOL exists
and cannot name `Feedback` or `locn`.  The seam is
`LSPExtension.exnReport`, installed by `error_locn_init.ML`, which
answers with a byte-counting line/column range and HOL's own message.

Three things about it are easy to get wrong:

  - **The innermost origin, not the first.**  `Q.store_thm_at` catches
    and re-raises through `wrap_exn`, which conses an origin carrying
    `Loc_Unknown` onto the *front* — so `Feedback.top_location_of`
    answers about the wrapper.  Nor is the first *located* origin
    right: an intermediate one can hold a `locn.between`-merged span
    straddling two different pragmas, which as a range runs from
    somewhere else entirely to the fault.  `exnToReportIn` re-checks
    the answer against the declaration's start byte for that reason.

  - **The end is widened as an offset, never as a column.**  A region
    whose last character ends a line has an end column past that line,
    and `fromLineColBytes` clamps such a column back onto the line —
    collapsing the range to nothing.  `hover_quote_init`'s `locn_range`
    had this right first.

  - **`locn` columns count bytes**, as does the column a `(*#loc*)`
    pragma carries.  Handing them to a client that negotiated utf-16
    without converting agrees exactly under utf-8 and skews every
    position on a line holding a non-ASCII character.

The message is `Feedback.message_of`, not `format_ERR`: the latter
prepends `Exception raised ` and prints the whole origin chain *with*
its locations, which is the squiggle's job.  Where a range was found,
a trailing line that is nothing but `locn.toString` text is dropped —
the term grammar bakes its own location into its message.

An exception with no usable `locn` keeps the old answer, a zero-width
range at the declaration's start.  So does one that is not a
`HOL_ERR`, which also keeps the old rendering.

Two limits worth knowing.  `Pretype.unify` reports `Loc_Unknown`
(`src/parse/Pretype.sml`), so the position is the enclosing
application's *argument* rather than the exact clashing subterm; in
practice that is the subterm a reader would point at anyway.  And a
term quotation inside a *tactic* fails during proof replay, in the
pool, where the exception is reduced to a string before a diagnostic
is built — those are still reported against the failing tactic.

## What an error says about its terms (`$/hol/message`)

A HOL error message mentions terms and types.  Until the message
reaches a client they are *values*, not text: `Msg.tm` and `Msg.ty`
(`src/parse/Msg.sml`) put a suspension into the message rather than a
printed form, and `HOL_ERR` carries it unrendered.  Two things follow.

Nothing is printed at the raise site.  Most of the errors HOL raises
are caught and discarded — `can`, `Lib.total` and some 1800 `handle
HOL_ERR` sites use them as a control structure — so a message that
rendered its terms eagerly would charge every one of those for output
nobody reads.  `realSimps.mulrelnorm` was doing exactly that, inside a
simplifier conversion, because `dest_binop` takes its exception by
value.

And the reader chooses the rendering.  A terminal gets colour, EmitTeX
gets `\HOLConst{}`, and this server gets
`PPBackEnd.lsp_terminal` — the back end that says in data what the
others say in colour.  `error_locn_init.ML` renders the message that
way alongside the plain one and hands both to `exnToReportIn` through
`LSPExtension.exnReport`, whose `segments` field is the result.

### Why not simply put it in the diagnostic

Because the protocol has nowhere to put it.  `Diagnostic.message` is a
plain `string` in every version of the LSP — never `MarkupContent` —
and so is `DiagnosticRelatedInformation.message`.  There is no way to
hang a tooltip off a word inside a diagnostic, which is the thing one
would actually want for a message that prints a term.

Nor are the near misses usable.  eglot advertises
`relatedInformation: false` and `codeDescriptionSupport: false` in its
client capabilities and flattens every diagnostic to `source [code]:
message` for flymake.  `InlayHintLabelPart` *does* carry a per-part
`tooltip` and `location`, which is exactly the shape wanted — but
eglot's renderer destructures only `value`, so it is VS Code-only and
cannot be the mechanism here.

So the information takes two routes that do work in both editors.

### The hover at the squiggle

Both editors consult the hover provider at a position they are already
showing a diagnostic at, and display the two together.  So `hover`
appends a legend for whichever diagnostic covers the cursor and has
segments to offer: one line per distinct constant, variable or type
operator the message names, with its theory-qualified name and type.

It is a legend rather than a repeat of the message — the message is
already on screen beside it, and eglot shows only the *first rendered
line* of a hover in the echo area, so anything spent restating it is
spent in the one place that is certain to be read.  This needs no
protocol extension and no client change at all.

### The request

`$/hol/message` is for a client that wants to render the message
somewhere its own mouseover machinery applies — an Emacs buffer with
`help-echo` text properties, a VS Code virtual document with a hover
provider registered on its scheme.

Request: `textDocument.uri` and a `position`, as for a hover.

Response, or `null` when nothing at that position has more to say than
its text already does:

```json
{"range": {"start": {...}, "end": {...}},
 "message": "Type error in function application.\n  Function: SUC ...",
 "segments": [{"text": "Type error in function application.\n  Function: "},
              {"text": "SUC", "kind": "const", "name": "num$SUC",
               "ty": "num -> num"},
              {"text": " :"},
              {"text": "num", "kind": "tyop", "name": "num$num"}]}
```

`kind` is one of `const`, `fv`, `bv`, `tyvar`, `tyop`, `tysyn`, or
absent for text carrying no annotation — the same vocabulary
`$/hol/goalState` uses, and the same `pp_segment` record.

**Concatenating `segments`' `text` reproduces `message` exactly.**
`lsp_terminal` emits its markers at zero width, so the annotated
rendering and the plain one lay out identically; a client therefore
inserts the text once and decorates by arithmetic rather than by
searching it.  `hol-mode`'s `hol-lsp--apply-segments` is written to
that contract and is shared verbatim between the goals pane and the
message buffer.

Where several diagnostics cover the position, the innermost wins: a
tactic failure's squiggle sits inside the declaration's, and the
narrower one is what the cursor is really on.

In Emacs, `M-h w` (`hol-lsp-show-message`) renders it into `*HOL
Message*`, where point or the mouse over any constant in the message
says what it is.

## Proof checking

Elaboration does not run tactics: `holide.ML` swaps in a prover that
mints an oracle-tagged theorem, which is what makes compilation fast.
With checking on, the server instead *queues* each proof and a worker
pool (`lsp/deferred_proofs.ML`, on HOL's `Future`) replays them, one
cancellable group per proof, one worker per processor capped at eight.

**A replay restores the `Context`, and nothing else.**  Each proof runs
under `Context.with_context` on the snapshot its own declaration took, so
theory state -- the signature, `TypeBase`, the grammars, `temp_delsimps`,
registered attributes -- is as that declaration left it.  SML-level state
is not, and cannot be: a `ref` has no snapshot.  That matters because
`Theorem ... Proof tac QED` expands to `(name, quote, fn g => tac g)`
(`wrapTac` in `tools/parsing/HOLSourceExpand.sml`), so the tactic
*expression* is evaluated when the proof runs -- which, with checking on,
is after the whole file has elaborated.  A script whose tactics read a
`ref` therefore reads it as of end-of-elaboration, with every later
declaration's additions already in it.  The shape that bites is an
accumulating rewrite list fed by a custom attribute and spliced into
every simplifier call: proofs the build accepts then start failing from
wherever the larger set first changes a goal, and the first failure is
nowhere near the declaration that caused it.

The fix is on the script's side, and it is not a workaround: keep such
state in a `Context.Data` slot (`src/prekernel/Context.sig`) and read it
from the context the tactic is handed, the way `BasicProvers.Induct_on`
reads the rule-induction map.  `Context.Data.get` against that context
answers from the pin, which *is* the declaration's own snapshot, so the
server and the build agree by construction.  `Context.Data` is also the
right tool rather than `ThmSetData`, which exists to persist a set past
the script boundary.  `lsp_tests.py`'s
`a_context_slot_answers_from_its_declaration` pins this.

The server starts with it off and both shipped clients switch it on:

```json
{"jsonrpc":"2.0","id":1,"method":"$/setConfig",
 "params":{"checkProofs":true}}
```

It takes effect without a restart.  Switching it **on** re-elaborates
every open script from byte 0 -- the pass that already ran cheated its
proofs and enqueued nothing, so without that nothing would happen
until the next edit.  Switching it **off** cancels the running proofs
and drops the pool's diagnostics, which would otherwise sit there
describing proofs no longer being checked.  `--lsp-check-proofs` still
works and only sets the initial value, which is what the tests use.

In VS Code it is `hol4-mode.lsp.checkProofs`; under eglot it is
`hol-lsp-check-proofs`, with `hol-lsp-toggle-check-proofs` to flip it
for the running server.  Turn it off on a machine you would rather
keep for yourself: the pool runs the proofs for real.

How long one such replay may run is `proofTimeoutMs`
(`hol-lsp-proof-timeout-ms`, neovim's `proof_timeout_ms`), and a proof
that outruns it draws the `hol.proofTimeout` warning, which carries a
quick fix that doubles it.  Note this is a *different* budget from the
walk's, with a different mechanism behind it — `Timeout.apply` around
a pool replay, not the walk canary — and raising one does nothing for
the other.  Zero means no limit here, which it does not for the walk.

Three of the pool's verdicts are diagnostics, keyed by theorem name
and squiggled on the theorem's own name.  A `Failed` gains a second
squiggle once the walk finds the step it stops at, on that step (see
`failedRange` under `$/hol/goalState`):

| verdict | severity | means |
|---|---|---|
| `Failed` | error | the replay did not go through.  A real build would have raised out of `store_thm_at`, so nothing below it is trustworthy. |
| `Diverged` | warning | the proof went through but produced extra hypotheses, so what elaboration stood in for was not what the proof gives. |
| `TimedOut` | warning | the replay was still running when its budget ran out.  Nothing is known to be wrong; the server stopped waiting. |

The three have three different relationships to the file, which is
why they are separate rather than one "something is up" bucket.
`Failed` says the file is wrong.  `Diverged` says our model of it is.
`TimedOut` says neither — only that nobody found out, which a reader
still needs told, the alternative being a theorem that silently never
gets checked.

### Locating a failure

The walk that places a failed proof's diagnostic restores a compile
snapshot, which is process-global, so it has to exclude whatever else
might be rewinding the process.  That is the compile, and only the
compile: a pass elaborating and enqueueing proofs rewinds the very
cell the walk restores, and missing that exclusion had a dozen sound
proofs reporting failures that varied from run to run.

A worker still replaying a proof is deliberately *not* excluded.  It
was, and the cost was that the walk waited for the pool to go idle --
which means waiting for the file's slowest proof.  One proof that
never returns then held up the localisation of every failure in the
file, so a file with a hanging proof showed its other failures only
on the `Theorem` line and never on the tactic, with nothing to say
anything was being waited for.

What makes that safe is that a replaying worker does not read what the
walk rewinds.  `replay` pins its own `Context` for the whole replay --
it has to, so that a pass resuming part-way down the file is invisible
to it — and that pin covers this walk for the same reason.  The rest
of the snapshot is the loaded-module set and the file's namespace
layer, and a worker needs neither: its tactic was elaborated during
the pass, and only compiling tactic *text* wants the layer.

The walk that locates stops at the first failure, and consults no
snapshot cache.  Both differ from the walk that serves a goals pane,
and deliberately.  That one stands `cheat` in for a `>-` branch which
has not discharged its goal and carries on — an unfinished branch is
the ordinary condition of a proof being written, and the reader still
wants the state further down.  Used to place a diagnostic, that is
exactly wrong: it sails past the tactic that failed and runs aground
later, on whatever structure it cannot get through, and the proof's
verdict is then pinned to a `>-` that had nothing to do with it.  On
cakeml's `lex_aux_sexp_to_list` that put the squiggle on the third
`>-` rather than on the `drule_all` in the first branch.  Resuming
from the cache has the same effect by a different route: it starts the
walk past the very failure it is looking for.

The located squiggle is kept *beside* the one on the theorem's name
rather than replacing it, because the two are not equally certain.
The verdict is a fact about the theorem: the replay ran the whole
tactic and raised.  The position is the walker's, and the walker is a
different execution — it cheats past a branch that fails so it can
carry on, so where it stops need not be where the replay raised, and
on a proof with several failing branches it is the last one walked
rather than the first.  Replacing the one with the other traded a
certain claim for an uncertain one.

The other states are not diagnostics: `Proved` and `Cheated` are not
complaints, and `Checking` is not one yet.

`Suspended` is not one either, though it used to be.  Splitting a long
proof with `suspend` and resuming it below is how the feature is meant
to be used, and the verdict is not a report that the model is wrong so
much as the thing that *corrects* it: it puts the proof in the
no-cheat set, and the pass after that stashes the theorem exactly as a
build would.  The warning therefore marked a file doing the right
thing, with a claim that had already stopped being true by the time
anyone read it.  The subgoal names still travel, on the `suspended`
status.

These entries are **not** cleared by a fresh compile, unlike the
walker's.  The pool owns their lifetime and announces every change,
the `Cheated` of a dropped proof included, so clearing them on a
compile that reuses its entries would lose a squiggle with nothing
left to restore it.  A proof that gets fixed therefore clears in two
steps: the edit drops the entry (`cheated`), and the re-elaborated
proof settles as `proved`.

The exception is a declaration that is no longer there.  A proof whose
`Theorem` block has been deleted gets no further transition -- a pass
that stops early never reaches it to announce one -- so its entry
would outlive the text it points into.  `finishPass` drops those
against the census below, and a failure still queued for localisation
is dropped the same way, rather than being placed into a buffer that
no longer has anywhere to put it.

Every change is also announced on `$/proofStates` as a transition --
`checking`, then a verdict, `cheated` when an entry is dropped.

A client sorting those seven statuses wants three buckets, and should
decide each one rather than take a default:

| bucket | statuses | |
|---|---|---|
| settled | `proved`, `suspended` | nothing to do.  A proof that suspends *ran*, and did what it said; the subgoals it stashed are proved by the `Resume` blocks, which are entries in their own right. |
| outstanding | `checking`, `cheated` | not checked yet.  `cheated` especially: it means the pool is **not** working on this one. |
| wrong | `failed`, `diverged`, `timedout` | worth going to look at. |

`timedout` belongs with the other two rather than with `cheated`,
even though nothing is known to be wrong with the proof, because the
buckets are about what happens next.  A `cheated` proof is waiting for
a pass that is coming; a timed-out one has had its pass, and the next
one re-uses its entry rather than forking a second attempt, so nothing
is on its way to settle it.  It is retried when an edit reaches it --
the same point at which a `failed` proof is -- which is also the point
at which raising `proofTimeoutMs` takes effect for it.  Counting it as
outstanding would leave the tally short with nothing coming to fill
it.

Deciding by exclusion is the trap -- a catch-all that counts
everything which is not `proved`/`checking`/`cheated` as wrong put
`suspended` in the "to look at" column in both clients, so a file
finished off with suspensions reported work the reader did not have.

### The budget

A replay runs under a wall-clock budget, after which the pool settles
the entry as `timedout` and stops waiting on it.  Default 120s;
`$/setConfig`'s `proofTimeoutMs` sets it, `HOL_LSP_PROOF_TIMEOUT_MS`
in the environment is the default it starts from, and `0` means no
limit.

The budget is about saying so.  An entry that stays `checking` for
ever is indistinguishable from a proof that is merely slow, so a
client's tally sits one short with nothing on its way to fill it and
no account of why.

It is *not* what keeps a wedged proof from holding up the rest of the
file.  Nothing waits for the pool any more: see "Locating a failure"
below.

Two things enforce it, because the first can be defeated.  The replay
runs under `Timeout.apply`, which interrupts the tactic; a tactic that
catches broadly can swallow that interrupt and carry on, which is why
the compile thread polls a flag rather than relying on
`Thread.interrupt` at all.  So the entry also settles on an
`Event_Timer` request a few seconds behind the budget, whether or not
the worker ever notices.  A runaway thread then costs a core, but
the server is not wedged behind it.

Both shipped clients consume this as a **tally**, shown in the emacs
mode line (`⊢12/37`, with `!2` appended when something is wrong, and
nothing at all once everything is checked) and in the VS Code status
bar (`HOL LSP — proofs 12/37`, or `HOL LSP — 37 proofs checked`).  A
count rather than a bar,
because the states regress: a proof that suspends makes the server
re-elaborate and drops the entries below it, so a bar would run
backwards while a count falling from 30 to 12 reads as what it is.
And a tally rather than per-declaration marks first, because the
proofs settle in whatever order the workers finish -- what a per-proof
mark cannot answer is "is it done?".

The tally is also the only sign of a file whose proofs all pass: no
diagnostics, nothing in the gutter, so without it a session that
checked 61 proofs looks identical to one that checked none.  There is
deliberately no full-state message: the state would have to be
sampled and only then sent, so a worker settling in between would have
its newer verdict overwritten by the older sample.

### The census, on `$/compileCompleted`

What a client cannot accumulate its way to is a *deletion*.  The pool
announces a dropped entry as `cheated` whether an edit merely reached
the proof or its declaration is gone, and those want opposite
treatment: the first is outstanding work, the second is nothing at
all.  A client that forgot every `cheated` would under-count the
proofs still waiting; a client that keeps them reports a theorem the
user deleted, for the life of the session, with a line number that now
belongs to something else.

So `$/compileCompleted` carries a census -- what the buffer still
declares, under the names a proof there would be given:

```json
{"uri": "file:///…/fooScript.sml", "version": 7,
 "declared": ["fooScript", "thm_a", "helper", "thm_b", "thm_b#2",
              "thm_c[sub1]"]}
```

A client drops any proof the list does not mention, and keeps every one
it does, `cheated` included.

It names *every* declaration, not only the ones that can carry a
proof -- the `Theory` header and each `val` and `fun` are in there too.
The question a client asks is "is the name I am holding still
declared?", and for that a superset is not merely harmless but safer.
Narrowing it means filtering on declaration kind, and a filter that is
wrong errs by dropping a name that *is* declared -- which silently
deletes a live proof from the tally, the failure this exists to fix.
Erring the other way keeps a name one pass longer.

Names, not verdicts -- which is why this is not the full-state message
refused just above.  A snapshot of what the pool *thinks* has to be
sampled and only then sent, so a worker settling in between loses its
newer verdict to the older sample.  Nothing a worker does can add or
remove a declaration from the buffer, so a list of names has no such
race.

The names are the pool's own: `LSPExtension.qualifyProof` applied to
the outline's declarations, which is the same rule, from the same
walk, that gives a proof its `foo#2` in the first place.  A `Resume`
block appears as `thm[label]`, as it does on `$/proofStates`.

Both fields are **absent** unless the server is checking proofs.
Absent is not the same as present-and-empty: absent means the server
is not saying, and a client must leave its tally alone; `[]` means the
buffer declares nothing at all and every entry goes.  A client that
knows neither field ignores both, which is what makes this additive.

`version` is the text the census was read from.  A client that has
edited since can skip the prune -- that edit starts a pass of its own,
whose census will apply -- but need not: a name wrongly dropped is
re-announced by the next pass, where a name wrongly kept is kept
forever.

## Goal-state at cursor (`$/hol/goalState`)

Custom LSP request that returns the goal-state for a cursor position
inside a `Proof … QED` block.  The server walks the tactic body via
`goalFrag` up to the step under the cursor, snapshotting states in a
per-theorem cache so subsequent queries at nearby cursors reuse work.

A `Resume thm[label]: … QED` block answers too, and the same way: the
only difference is where the walk starts from.  A `Theorem` parses its
statement out of the buffer; a `Resume` has none to parse, so the
subgoal `thm` suspended under `label` is read out of markerLib's
suspension store — the same lookup `markerLib.resume` itself does, so
the goal shown is the goal the body will be handed.  A cursor placed
just past the opening `:`, before any tactic, is step 0 and shows that
subgoal.  `theorem` comes back as `thm[label]`, which is also what the
proof pool calls the body.

Reading the store works because the handler restores the per-dec
compile snapshot taken just before the declaration (`snapBefore`): the
store is a `Context.Data` slot, so that rewind puts back the parent's
suspension *and* undoes a `Finalise` lower down the file, which would
otherwise have removed it.

The subgoal only exists once the parent's proof has actually run,
which elaboration does not do by default.  So a Resume cursor that
finds nothing answers `pending` and asks for the parent to be run —
`addNoCheatSite` plus a recompile from its declaration, the same route
a discovered suspension takes.  Once per parent: the name already
being in the no-cheat set is what stops a cursor-following goals pane
scheduling a compile per keystroke.

A `Definition foo: <eqns> Termination tac End` block is the third, and
the same again with the goal coming from a third place.  It is written
nowhere in the file: it is the termination obligation the definition
principle derives from `<eqns>`, so the server builds the defn —
`Defn.Hol_defn` then `Defn.tc_obligation`, which is what
`TotalDefn.located_tDefine` does — and shows the goal the tactic is
handed, `∃R. WF R ∧ …`.  `tgoal` answers the same question by parking a
goalstack in the proof manager, which a request thread must not touch.
The window runs from `Termination` to `End`, that keyword standing in
for `Proof`; a cursor in the equations above it is not in a proof body
and gets `null`.  `theorem` comes back as `foo_termination`, which is
what `Defn` calls the obligation and what the proof pool calls the
proof.

An *empty* `Termination … End` answers with the initial obligation, as
an empty `Proof … QED` answers with the theorem's own statement.
Neither declaration compiles, so neither answer can come from anything
the elaboration saw — which is why the obligation is rebuilt rather
than captured as the compile goes past.

Two answers are particular to this block.  A definition that needs no
termination proof — `Defn.triv_defn`, the case HOL reports as
"Termination argument ignored" — has no goal and is not waiting for
one, so it answers `status: "ok"` with no goals and the reason in
`note`; `error` is for a walk that failed, which this is not.  A
definition that will not build yet answers `status: "pending"` with the
reason in `error` and no `failedRange`, so nothing is squiggled: the
block is there and the cursor is in it, and `null` would read as a
fault in the proof.

Building the obligation mints the function constant, so it has to run
where that constant does not already exist.  It does, for the same
reason the `Resume` lookup works: the handler restores the per-dec
snapshot taken just before the declaration.

The pool runs this proof too, under `foo_termination`, and the census
carries that name — the outline has it as a `Termination` child of the
`Definition` — so a termination tactic that does not discharge its
obligation is reported like any other failing proof, narrowed to the
step inside the block where the walk stopped.  Elaboration cheats it
either way: the constant is defined and every declaration below is
elaborated against it, which is the contract the rest of the file
depends on.

A snapshot is a state the statement and some prefix of the tactics
reached together, so an entry is addressed by both: editing either the
statement or the tactics past that prefix discards the snapshots it
invalidates.  An edit at or above the declaration drops the entry
outright, there being nothing below the edit worth keeping.

### Request

```json
{
  "jsonrpc": "2.0", "id": <n>,
  "method": "$/hol/goalState",
  "params": {
    "textDocument": {"uri": "file:///path/to/Script.sml"},
    "position": {"line": <0-based>, "character": <0-based, in the
                 negotiated encoding>},
    "width": <optional: column width to render `pretty` at; default 75>,
    "step": <optional: a step index within the theorem the position
             picked out; negative means the last step>
  }
}
```

`step` is for a caller that has no cursor.  An editor has one and
should keep sending `position` alone; a program driving the server
knows which *step* it wants — the frontier, or the one before the
tactic it is about to change — and cannot work out the offset for
itself, because steps are counted over the parsed tactic body.  With
`step` given, the position only has to land somewhere in the right
`Proof … QED`; `documentSymbol` already says where each theorem is, so
the two together address a step by name.

It is the index the response reports: `0` is the body's start, before
any tactic has run, and `k` is the end of the k'th step, so the state
that comes back is the one that step produced.  A negative index asks
for the last.  An index past the end of the body leaves the position's
own cursor in place rather than failing, so a caller walking forward
stops seeing new states rather than starting to see errors.

### Response

`result` is `null` when the cursor isn't inside a `Proof … QED`, a
`Resume … QED` or a `Termination … End` (or when a `Theorem`'s
statement can't be parsed).  Otherwise:

```json
{
  "theorem": "<theorem name>",
  "step": <int>,
  "goals": [{"asms": ["<assumption>", ...], "goal": "<goal>"}, ...],
  "pretty": "<the goals, REPL-style>",
  "context": ["<combinator tag>", ...],
  "note": <string or null>,
  "status": "ok" | "pending",
  "error": <string or null>,
  "failedRange": <range or null>,
  "failedCloseRange": <range or null>
}
```

- `step` — 0-based tactic-step index at the cursor, counting only
  `Expand` / `ExpandList` steps (structural markers like `>-` /
  `THEN1` don't advance it).
- `goals` — structured per-subgoal render for clients that want to
  format goals themselves.
- `width` — the column width to break lines at, which only the client
  knows: it is the width of the pane the answer is going into.  Both
  `pretty` and the strings in `goals` respect it.  Omit it for the
  75 columns HOL's own goalstack printing uses.  The shipped clients
  measure: eglot from `window-body-width` of the *HOL Goals* window,
  hol4-vscode from a hidden monospace ruler in the webview, re-asking
  when the pane is resized.

The state arrives in three independent pieces, and a client showing
all three shows what the REPL shows.  They are separate because only
the last of them is worth scrolling: the goals are listed with the
current one last, so a pane long enough to scroll is scrolled to its
end, and anything in the same flow above them goes out of sight.

- `pretty` — **the goals**, rendered by HOL's `goalFrag.pp_goals_only`
  via the VT100 backend, so bound / free variables carry ANSI colour
  escapes (`\x1B[…m`).  Clients that don't render ANSI can strip the
  escapes with `\x1B\[[0-9;]*m` or fall back to `goals`.  What
  `pp_goalstate` prints *above* the goals is not in here; it is the
  two fields below.
- `segments` — the same text again with **what each symbol is**: see
  below.
- `context` — the combinator tags naming what is still open around
  the focus, outermost first: `"branch 2 of 3 of THENL"`,
  `"inside 2 nested >-"`.  Render them as `[tag] [tag]` to match the
  REPL.
- `note` — the line HOL puts above the goals when the focused
  subgoals have just been proved and stepping out is what makes the
  next ones visible: `"Focused subgoal(s) solved; remaining after
  close:"`.  `null` when there is nothing to say.

  Servers before this field sent `context` *and* repeated it at the
  top of `pretty`; a client that strips the tag line from `pretty`
  keeps working against both, since the prefix is simply no longer
  there to find.
- `status` — `"pending"` means "ask again when the compile is done",
  and arrives two ways.

  The answer may be *provisional*: the walker compiles each tactic
  against the file's namespace, so until the file's `open`s have run
  the tactic names aren't there and nothing can be applied.  Such a
  reply carries goals, and a client should show what it gets but not
  treat it as settled.

  Or there may be *no* answer yet, in which case `status` arrives on
  its own with no other field set.  A walk restores process-global
  state, so it is refused outright while the ancestors are still
  loading or a compile owns that state (see `stateNotReady`) — a
  rewind there empties the theory graph under the running pass.
  Answering `null` instead would say "no goal state at this position",
  which reads as a fault in the proof rather than a server that is not
  ready.

  The refusal is the one a client has to have something to do about,
  and `$/compileCompleted` is what it waits for: **that notification
  is sent only once a request made on hearing it will be answered.**
  It goes out from `finishPass`, after the pass has put the reused
  tail back, committed what it elaborated and let go of the process.
  A client is therefore right to refresh on it and right to expect
  nothing further, which is why a refusal announced before it left a
  pane empty with nothing coming to fill it.  State a pass sets
  belongs before that call; a *notification* the completion would
  undo belongs after it, which is where the block on a failed header
  goes — a client clears what it was blocked on when it hears a
  compile finished.

  A tactic whose source doesn't compile never produces an `error`
  either way: the file's compile reports the real message against that
  very text, and the walker would only duplicate and misdescribe it.

  Nor does a branch the user has not written.  `>-` with nothing after
  it parses to a repair that `linearize` drops, so the bracket arrives
  with an empty body and no end byte to walk to; the walk used to bail
  there and report a close that never ran as a branch that failed to
  prove its goal, handing back the goals *unfocused* into the bargain.
  It now opens the bracket and stops, which is the same answer every
  written branch gets at that cursor: the goal the branch was handed,
  and no complaint.  Opening waits on the cursor reaching the
  combinator, as it does for a branch that *is* written — before the
  `>-` the goals it is about to act on are what the reader wants, and
  those are all of them.  The boundary is the combinator token here
  and the branch's first token everywhere else, there being no branch
  to take one from.
- `error` — non-null either when the walker gave up (e.g. wall-clock
  budget exceeded), in which case `goals` / `pretty` are empty and the
  message is all there is to render; or when a step the walk ran did
  not do what it promised, in which case a state comes *with* it and a
  client should show both.  Rendering the message in place of the
  state loses exactly the thing the reader wanted.

  Which state, for a branch that proves nothing, is the cursor's to
  say.  `>- b` obliges `b` to discharge the goal it is handed, and
  that discharge is `b`'s whole effect on the rest of the proof — so
  once the cursor is past the branch, `cheat` stands in for what `b`
  owed and the walk carries on, and the goals after the branch are
  what comes back.  Before then, and anywhere inside the branch, the
  goal `b` owes is what comes back.  Both carry the same `error`.
  Only the three combinators that make the demand — `>-`, `by`,
  `suffices_by` — are stood in for; a plain paren demands nothing, so
  a failure under one stops the walk where it happened.  A branch that
  will not compile is the ordinary case of this while a proof is being
  written: `>- ()` as a placeholder reports nothing of its own (the
  file's compile has already said what is wrong with `()`) and the
  proof after it stays readable.

  A mid-walk partial state is complete for its own
  step but wrong for the cursor's step, so the server refuses to send
  it and returns `error` instead.  A stderr line `goal-state walker
  exceeded Nms budget; interrupting` is also emitted for visibility.

  There are two budgets.  The walk's own is 1.5s, and is about keeping
  a goals pane that follows the cursor responsive.  Around the whole
  answer -- parsing the statement, stepping the tactics, rendering the
  goals -- there is a much looser 30s, which is about something else:
  the caller holds the process's compile state for all of it, so a
  request that never returns stops every compile and every other
  goal-state request in the process.  That one should never fire on
  work that is merely slow; a first request against a cold walker
  cache has tactic leaves to compile and takes seconds.

  A blown **walk** budget says what it was running, not just that it
  ran out:

  ```
  walker exceeded its 1500ms budget in `metis_tac [foo, bar]`, which
  had not finished (4 step(s) completed; slowest completed `simp[]`
  at 180ms)
  ```

  and `failedRange` points at that step, so it can be squiggled like
  any other failure.  The two halves answer different questions, which
  is why both are there: a step that blows up eventually reports a
  time among the completed ones, while a step that loops only ever
  appears as the one in flight.  No context size predicts either —
  `metis_tac` and the normalisers can run away on a small goal — so an
  empirical per-step time is the only thing that separates them.

  The walk budget is overridable with **`HOL_LSP_WALK_BUDGET_MS`**;
  the 1.5s default is what a keystroke can afford, because the shipped
  clients follow the cursor, and a client replaying whole proofs
  rather than painting a pane should raise it.  A walk that fits its
  budget reports no cost at all — the attribution is a failure report,
  not telemetry, and a healthy proof stays silent.

  The excerpts are sliced out of the proof body, so they are built
  **before** `rebaseStepCosts` moves the recorded spans to file
  offsets.  Reading a rebased span against the body excerpts a window
  shifted by the proof's start: text from the wrong place, cut
  mid-token.  Only the completed costs were ever affected — `inFlight`
  is a separate ref the rebase does not touch — which is the asymmetry
  to look for if the "slowest completed" excerpt ever reads as
  gibberish while the in-flight one reads correctly.

  Raising the budget is also an **action on the diagnostic**, because
  the reader who needs it is looking at the message that says they
  need it.  A blown walk budget carries the diagnostic code
  `hol.walkBudget`, and a proof the pool stopped waiting for carries
  `hol.proofTimeout`; `textDocument/codeAction` offers a quick fix on
  each that doubles the budget concerned, via the
  `workspace/executeCommand` commands `hol.setWalkBudget` and
  `hol.setProofTimeout` (one integer argument, milliseconds).

  The action sets an explicit value rather than saying "double", so
  the title a reader was shown — `1500ms → 3000ms` — is exactly what
  running it does, and running the same action twice does not
  quadruple.  Doubling is the increment because what a walk *needs*
  cannot be read off a walk that did not finish: the server knows how
  long it was given and how far it got, never how much was left.

  Doubling is a poor way to cross a large gap, and the gaps are large.
  CakeML's `pegSoundScript.sml` has a 923-line `peg_sound` whose walk
  is 1236 steps and about 27s, so from the 1.5s default it is five
  failed doublings before the sixth succeeds, each billing its full
  budget before giving up — around 73s of waiting to put a cursor
  somewhere.  A client with a settings box should offer the number
  directly as well; both shipped clients do (`hol-lsp-set-walk-budget`,
  `require('hol4').set_walk_budget`).

  Neither command touches disk: a raised budget lasts as long as the
  server process, and a restart is back to 1.5s.  That is deliberate —
  the cost is paid per walk, and a budget raised for one awkward proof
  should not quietly slow every cursor move in every later session.

  The outer budget has no step to name — nothing got far enough to
  count one — so it reports an `error` with no `failedRange`, and a
  client should read that as "this walk learned nothing" rather than
  "there is nothing wrong here".  In particular it is not grounds for
  withdrawing a squiggle the walker drew earlier.

  The server keeps squiggles of its own from these replies, one per
  distinct failure per theorem, and **only ever adds to them**.  A
  reply that reports no failure withdraws nothing.

  That is not caution, it is what the replies mean.  This walk answers
  from wherever it happens to start and stops wherever the cursor is:
  it stands `cheat` in for a `>-` branch that has not discharged its
  goal and carries on, so for a proof full of unfinished branches it
  routinely reports nothing; and it resumes from a snapshot cache, so
  whether it notices a failure depends on how much of the proof that
  particular walk replayed.  The same cursor position can report a
  failure on one visit and nothing on the next.  Withdrawing a
  squiggle on a quiet reply therefore made them appear and disappear
  as the cursor moved over a buffer nobody had edited, and a proof
  with several failing tactics could never show more than one.

  What withdraws them is an edit: every edit goes through
  `startCompile`, which clears the map wholesale, and fixing a tactic
  is an edit.

  Which also decides what may be accumulated.  `failMsg` has two kinds
  of answer.  One names a tactic that would not apply, or a branch
  obliged to prove its goal that did not: a reader can go and look at
  that.  The other — "Combinator open failed", "Group failed",
  "Bracket failed" — says the walk could not get through a piece of
  structure, which is a statement about the walker's progress from
  wherever the cursor put it, and parking the cursor just past a `>-`
  is enough to produce one.  Only the first kind earns a
  `failedRange`.  The second still travels as `error`, because a pane
  asking about that exact spot has nothing else to show, but a mark
  that depended on where the cursor was would otherwise sit in the
  file afterwards claiming to be a property of the text.
  An empty focus is not a proved goal when the walk had to stand
  `cheat` in for a branch that failed.  `pp_goals_only` renders one as
  "Initial goal proved.", which for a proof that demonstrably does not
  go through is false, and it is the first thing a reader sees — so a
  reply carrying a failure *and* no goals says that instead, and sends
  no `segments`, there being no state worth taking apart.

  Where the walk came to rest is the news, unless coming to rest is all
  it describes.  A walk that recovered from a real failure and then
  could not get through some piece of structure would report the
  structure, burying the thing a reader can act on; the real failure
  wins instead.

- `failedRange` — where in the file the `error` belongs, when the walk
  stopped somewhere with a natural extent.  For a combinator that
  obliged what it brackets to prove a goal — `>-`, `by`,
  `suffices_by` — it is the combinator, **not** the branch under it: a
  branch that proves nothing yet is usually the text being written,
  and marking all of it says nothing the reader doesn't know.
- `failedCloseRange` — the paren closing that branch, when it has one,
  so a client marks the branch at its two ends and leaves the middle
  alone.  `null` for a branch written without parens, and for any
  failure that is not one of those three combinators.  The server
  publishes both as ordinary diagnostics; a client reading
  `textDocument/publishDiagnostics` needs no work for this.

## What a declaration came out as (`$/hol/declResults`)

Between declarations there is no goal state, and `$/hol/goalState`
says so with `null`.  A cursor parked there is asking a different
question, though — *what did the thing above me come out as* — and
this request answers it: the `val name = value : type` lines a REPL
would have printed for the declaration, theorems included.

```json
{
  "jsonrpc": "2.0", "id": <n>,
  "method": "$/hol/declResults",
  "params": {
    "textDocument": {"uri": "file:///path/to/Script.sml"},
    "range": {"start": {"line": <0-based>, "character": <0-based>},
              "end":   {"line": <0-based>, "character": <0-based>}},
    "width": <optional; columns to render at, as for $/hol/goalState>
  }
}
```

A **range** rather than a position, because what the user indicated is
what gets told back to them.  An empty range is a cursor, and the two
mean different things:

- **Cursor between declarations** — the last declaration above it that
  has anything to say.  "Above it" counts a cursor sitting exactly on
  a declaration's last byte as past that declaration, which is what
  makes a cursor just after a `QED` answer with the theorem.  Walking
  past the ones with nothing to say is what makes a cursor after
  `val y = 5;` answer about `y` rather than about the semicolon.
- **Cursor inside a declaration** — `null`.  A cursor in a
  declaration's interior is editing it, not asking about it.
- **Selection** — every declaration it contains whole, in source
  order.  A selection that lies *within* one declaration (a
  subexpression, say) is `null` for the same reason a cursor inside
  one is.

```json
{
  "status": "ok",
  "results": [
    {"range": {"start": {...}, "end": {...}},
     "text": "val y = 5: int\n"}
  ],
  "omitted": 0,
  "tornStart": false,
  "tornEnd": false
}
```

- `status` — `"ok"`, or `"pending"` with no results when a compile
  owns the process state.  The same refusal `$/hol/goalState` makes,
  and it passes on its own.
- `results` — one entry per declaration, in source order, each with
  that declaration's span (so a client can point back at it) and the
  lines it bound.
- `omitted` — how many declarations were dropped off the **front**.  A
  selection of more than ten answers with the last ten: a reader who
  selected a page of script is asking what it ended up with.
- `tornStart` / `tornEnd` — the selection began or ended part-way
  through a declaration.  A client should say so; it is the difference
  between a short answer and a wrong one.

### Where the values come from

Not from re-running anything.  Each compile already hands the server
what every declaration bound (`onDecCompleted`'s `bindings`, which is
the list `$/eval`'s `printBindings` renders), and the server keeps it
beside the per-declaration snapshots as `declBindings`, keyed by the
declaration's `HOLSourceAST.decSpan` stop.  A later parse of the
buffer computes the same number, so matching a declaration to its
bindings is an equality test.

Printing happens when asked rather than when compiled: a theorem's
`val` line is a term print, and making every compile pay for one per
declaration — for an answer almost no declaration is ever asked for —
is the wrong trade.  The handler restores the snapshot taken just
after the last declaration it is about to print, so terms render in
the grammar that was live when the declaration ran.

Two things are left out, both deliberately.  A declaration that bound
nothing (`open`, a bare `;`, an `Overload`) has nothing to print, and
one that bound more than a dozen values is an `open` in disguise — a
`Theory` header expands to four of them — so it is passed over rather
than answered with a few thousand lines of library.

An edit that moves a declaration moves its `decSpan` stop with it, so
its recorded bindings stop matching until the next compile reaches it.
That is the right answer: they were made from text the user has since
replaced.

Because the stop is the whole of the match, **two declarations must
not share one**, and one pair can: the parser synthesises a zero-width
end-of-theory declaration at `(size, size)`, so in a file that does
not end in a newline it sits on the last real declaration's stop.  It
binds nothing, so as the newer entry at that byte it hid the
declaration the user was looking at and the pane answered about the
one above it — in a file whose last declaration was still being typed,
which is when it is asked about most.  A declaration is therefore
recorded only if it has source text of its own (`start < stop`); the
resume snapshot is still taken for the synthetic one, which is what
keeps an append off the from-boot path.

The request side applies the same rule to the spans it parses out of
the buffer, and has to: the collision is still there once the
synthetic declaration is no longer *recorded*, because both spans end
at the same stop and so both find the one surviving set of values.  A
selection reaching the end of such a file then answered twice about
its last declaration, and a cursor there answered about it under the
synthetic declaration's zero-width range instead of its own.  A span
with no text in it is nothing a range can contain or a cursor can sit
at the end of, so `declResultsAt` drops it.

### Client cookbook

The pane that shows a goal state is the pane that shows this — it is
one question, *what is the state at the cursor*, and between
declarations the answer is what the declarations came out as.  So ask
for both and render whichever answers:

- no selection: `$/hol/goalState` first, `$/hol/declResults` if it
  answers `null`;
- a selection: the other way round, because a selection is an explicit
  question about declarations.  Falling back to `goalState` is what
  keeps a selection *inside* one proof body showing goals.

`hol-mode`'s `hol-lsp--goals-answer` is exactly that, and
`hol-lsp--render-decls` puts the result in `*HOL Goals*` with the
torn-selection warning on the header line.

## Theorem search (`$/hol/search`)

What `M-h M` asks: a selector is a theory name in single quotes, a
fragment of a theorem's name in double quotes, or anything else, which
is a term pattern whose free variables are wildcards.  Several
selectors *narrow* rather than widen — `"ASSOC"` and `'arithmetic'`
together ask for `arithmetic`'s theorems whose names mention ASSOC.
The quoting is read by the server so that the same thing typed into
two clients asks the same question; a client with one input box rather
than a prompt per selector sends the lot as `query` and the split
happens here.

```jsonc
{"selectors": ["\"ASSOC\"", "'arithmetic'"],  // or "query": "..."
 "limit": 100,
 "width": 72,                                  // see "Width" above
 "textDocument": {"uri": "file:///…/fooScript.sml"},
 "position": {"line": 41, "character": 2}}
```

`textDocument` and `position` say **where the answers are going**: the
script the search was made from, and the point a name would be written
at.  Both are optional, and a client that sends neither gets the
qualified form of every name and no flags — the safe answer, and the
one each client used to work out for itself.

### What a hit carries

```jsonc
{"name": "ADD_COMM", "theory": "arithmetic", "class": "Thm",
 "statement": "⊢ ∀m n. m + n = n + m",   // laid out at `width`
 "uri": "file:///…/arithmeticScript.sml", // absent if unrecorded
 "line": 310,                             // 1-based, 0 if unrecorded
 "reference": "arithmeticTheory.ADD_COMM",
 "later": true,                           // only when true
 "maskedBy": "numeral",                   // only when masked
 "alsoIn": ["numeral"]}                   // only when non-empty
```

`reference` is **the text to insert**, and the only field a client
needs in order to write a name down.  Three things decide it, none of
them readable from the hit alone:

- A theorem the script is itself proving goes in bare.  There is no
  `fooTheory` structure yet inside `fooScript.sml`, so the qualified
  form is the one that will not compile.
- A theorem of a theory the header already opened goes in bare too.
  `Ancestors arithmetic` *is* `open arithmeticTheory`, and writing
  `arithmeticTheory.ADD_COMM` under it is noise.
- Anything else is qualified, which wants the theory on the load path
  rather than an `open`, and is the safe direction.

The flags are the ways writing it down can still go wrong, and are
omitted rather than sent false:

- **`later`** — this script proves it, *below* the point the name
  would go.  SML takes the name and the build does not have it yet, so
  it reads as an unbound identifier in a file that looked fine in the
  editor.
- **`maskedBy`** — the bare name here means *that* theory's theorem.
  Two ancestors with a theorem of one name is the ordinary cause, and
  the later `open` wins; the script's own theorem beats both, the
  whole header running ahead of everything it declares.  `reference`
  is qualified whenever this is set, so the inserted text is right
  either way — the flag is there because the hazard outlives this one
  insertion.
- **`alsoIn`** — the other theories in scope binding that name, whether
  or not one of them won.  On an unmasked hit it says the bare name is
  not this theorem's alone.

### What the scope is, and what it is not

The theories in scope are read off the script's own header by
`headerModules`, in the order their `open`s run: the implicit opens of
a non-`[bare]` `Theory` line, then each `Ancestors` entry, then any
old-style top-level `open` ahead of the first declaration, then the
script's own theory last.  An `Ancestors[qualified]` entry expands to
`local open X in end` and contributes nothing, which is already what
`headerModules` reports in `opens`.  `DB` then says which of those
theories actually bind the name.

Two kinds of theorem `DB` knows about are not bindings, and they are
opposites.  An `[unlisted]` theorem is saved in its theory but gets no
`val` of its own (`TheoryPP.pr_bind`), so `open fooTheory` does not
bring it into scope and it masks nothing.  A `[local]` theorem is
never saved in any theory, and is a real binding — under its bare name
and no other — in the script that proves it; so it counts for the
current theory, it is what a bare name there reaches, and it masks an
ancestor's theorem of that name.  Searching finds it too: `selectDB`
folds the local map alongside the name map, as matching by term
pattern already did.

`bool` is in scope without being in any `Ancestors` line: the implicit
opens include `boolLib`, which is an unconstrained structure that
opens `boolTheory` (`src/1/boolLib.sml`), so every `bool` theorem is
bound bare in a script that did not ask for `[bare]`.

A **`Libs` entry is not read**.  What an arbitrary SML module binds is
not a question `DB` can answer, so a name masked by one of those goes
unreported — the only known gap in `maskedBy`, and the reason the
flags are warnings rather than a guarantee.  `reference` is unaffected:
a `Libs` module can only add a binding, never take the qualified form
away.

## Trying a tactic (`$/hol/tryTactic`)

What a candidate tactic would do at a point in a proof, committing
nothing:

```json
{
  "jsonrpc": "2.0", "id": <n>,
  "method": "$/hol/tryTactic",
  "params": {
    "textDocument": {"uri": "file:///path/to/Script.sml"},
    "position": {"line": <0-based>, "character": <0-based>},
    "step": <optional, as for $/hol/goalState>,
    "tactic": "rw[] >> metis_tac[FOO]",
    "width": <optional>,
    "budgetMs": <optional; 0 or absent = the server's own budget>
  }
}
```

The reply is a `$/hol/goalState` response, so a client that renders one
renders this.  Empty `goals` means the candidate closed what was in
front of it.

**The candidate is never spliced into the body.** Splicing needs a
separator that depends on whether the prefix ends mid-chain, and a
cursor inside a tactic makes nonsense of it.  The walker works on goal
*states*, so the server walks the body to the anchor — the ordinary
cached path — and then walks the candidate from the state that
reached.  A chain is therefore as good as a leaf: `tactic` goes
through the same fragment parser the file does, so `>>`, `>-`, `>~`
and the rest behave as they would in the proof.

**Nor is a goal accepted in place of an anchor**, which is the other
shape this could have had.  A goal handed back as text is not reliably
the same goal: printing omits types that were inferred from context,
and what a numeral denotes depends on which theories are loaded.  A
probe against a goal that is subtly not the one on screen is worse
than no probe, so the anchor is required — and `step` means a caller
without a cursor can still name one.

Nothing persists.  The walk is already bracketed by a Context snapshot
under the state lock, a goalstate is a value, and the speculative walk
is passed no plugin data so it cannot write the walker's per-theorem
cache — which is keyed by theorem name and would otherwise leave the
next real request re-walking from the top.

`failedRange` is `null` when the *candidate* fails: it is not in the
file, so there is nothing to point at, and `error` names the step
instead.  A failure in the body above the anchor is a different thing
— the probe would be answering about a state the caller does not
think it is asking about — so that is reported against the file,
ranges and all, and the candidate is not run.

### Client cookbook

- **eglot (shipped in this repo)** — `hol-lsp-show-goal-state` on
  `M-h p`, shared with `hol-print-goal` (see [Keys, shared with the
  REPL mode](#keys-shared-with-the-repl-mode)); `M-h g` reaches it
  too.  The *HOL Goals* window is scrolled to the buffer's
  end, the current goal being last and the subgoal count printed
  after them, with `theorem`, `step`, `context` and `error` in the
  window's `header-line-format` so they stay visible.  An empty
  `goals` with no `error` means the focused subgoal(s) are proved —
  what `pretty` announces on its first line, which scrolling to the
  end would carry out of sight — so the header shows that too.
  The pane goes beside the script window when that window is at
  least `hol-lsp-goals-side-min-width` columns (default 160, so both
  halves clear HOL's 75-column render), and below it otherwise.
  Set `hol-lsp-goals-follow-cursor` non-nil to make
  `*HOL Goals*` auto-refresh on cursor movement (debounced via
  `hol-lsp-goals-follow-delay`).  `hol-lsp--render-goals` runs
  `ansi-color-apply-on-region` on the inserted `pretty` text so the
  bound / free variable colouring survives.
- **VS Code** —
  [hol4-vscode](https://github.com/HOL-Theorem-Prover/hol4-vscode)
  ships a client and a HOL Goals pane on `main`; see
  [`vscode-setup.md`](vscode-setup.md) for a step-by-step install.
  To drive `$/hol/goalState` yourself,
  `client.sendRequest("$/hol/goalState", params)`
  returns the response object.  For the simplest path, strip the ANSI
  escapes (regex `\x1B\[[0-9;]*m`) and display `pretty` as plain text
  in a `WebviewPanel`, or ignore `pretty` entirely and render the
  `goals` array structurally.  Keeping the colours requires an
  ANSI-to-HTML converter (e.g. `ansi_up` on npm) plus a small CSS
  palette in the webview.

The server picks its position encoding (LSP 3.17) from the client's
`general.positionEncodings` at `initialize`: `utf-8` when that is on
offer, because the server's own offsets are bytes and nothing then has
to be converted, and `utf-16` otherwise — including for a client that
offers nothing, which is what the spec says its silence means.  Either
way `position.character` counts in the encoding the `initialize` reply
names, in both directions and for every request, so a client need only
speak the units it already has.

Note for a client built on `vscode-languageclient`: it advertises only
`utf-16` and throws on any other answer, so it gets `utf-16` and must
not translate positions itself.

## Evaluating a chunk (`$/eval`)

`$/eval` compiles a string of HOL/SML source in the server's own
session and reports what it printed, which is the protocol's answer to
"send a string, get its value back".  LSP has no evaluate request —
it is a document protocol — so this is a custom method, which is what
every language server that wants one does.

The request takes `uri`, `code`, and optionally `incr`, `holdep` and
`position`; `Manual/Developers/lsp-server.md` is the reference.  The
reports come back as a list (`incr = None`), per chunk
(`$/eval/P`), or one at a time as they happen (`$/eval/1`).  A
`toplevelOut` report carries what Poly printed — `val it = … : …` —
which for a `thm` is the theorem, via the pretty-printers installed in
`pretty_printers_init.ML`.

**Send the cursor.**  `position` decides what is in scope.  A file's
declarations run in order, so a name is in scope from the point the
compile reached it; evaluating with no position evaluates after the
file's last declaration, where everything later in the file is in
scope too.  For a scratch buffer that is what you want and for a
script it is a quietly wrong answer.

This is the supported form of a trick that works by accident
otherwise: typing `val x = <expr>` into blank space and hovering `x`.
That reads the right thing because the compiler runs the inserted text
where it sits — which is exactly what `position` reproduces, without
editing the buffer.

**A report body is text, not a line.**  Poly's pretty printer calls
its output function once per item — `val`, ` `, `it`, ` `, `=`, … —
so a report is not a unit of layout.  The batch modes coalesce
adjacent reports (`mergeInto`); the stream, which cannot wait for the
end, holds a partial line until its newline arrives (`lineBuffer`).
Either way a client should append what it gets and let the newlines in
it do the breaking.  Appending a *line* per report is what rendered
`val it = 39: int` down the left margin, a lone space to a line.

**Bindings persist** for the next chunk evaluated at the same
position, and are dropped anywhere else; see the protocol reference
for why.

**It can be refused.**  A chunk runs on the compile state, and a
compile may hold it — the 300 ms-debounced one behind the user's last
keystroke, most often.  `$/eval` does not wait: it answers with an
`error` report saying the state is held.  A client should show that as
what it is and let the user ask again.

### Client cookbook

- **eglot (shipped in this repo)** — `hol-lsp-eval-region` on
  `M-h M-r`, shared with `copy-region-as-hol-definition`, with the
  region (or, with no region, the top-level phrase around point) sent
  as `code` and the region's start sent as `position`.
  `hol-lsp-eval-string` on `M-h s`, shared with
  `interactive-send-string-to-hol`, prompts for an expression and
  sends point as `position`.  Output is appended to `*HOL LSP Eval*`.
- **VS Code (`hol4-vscode`)** — `HOL: Evaluate selection`, bound to
  `Ctrl+H Ctrl+E`, writing to the `HOL4 LSP Eval` output channel.  With
  nothing selected it prompts for an expression (also `HOL: Evaluate
  expression…`) and sends the cursor, which is what emacs's `M-h s`
  does: there is then nothing to type into the script and delete
  again.

## Emacs

### Keys, shared with the REPL mode

A script is driven from the `*HOL*` process or from a server, never
from both at once, so the key for a thing means that one thing and the
buffer decides who answers it.  Each of these runs the LSP command
where a server is serving the buffer, and the `*HOL*`-process command
where none is:

| key | LSP | `*HOL*` process |
|---|---|---|
| `M-h M-r` | `hol-lsp-eval-region` | `copy-region-as-hol-definition` |
| `M-h s` | `hol-lsp-eval-string` | `interactive-send-string-to-hol` |
| `M-h m` | `hol-lsp-search` | `hol-db-match` |
| `M-h M` | `hol-lsp-search` | `hol-db-select` |
| `M-h p` | `hol-lsp-show-goal-state` | `hol-print-goal` |
| `M-h g` | `hol-lsp-show-goal-state` | `hol-do-goal` |
| `M-h i` | hover, via `eldoc-doc-buffer` | `hol-type-info` |

In the `*HOL Search*` buffer the two keys worth knowing are `w`, which
puts a theorem's name on the kill ring, and `i`, which inserts it into
the script the search was made from, at that buffer's own point, and
selects its window so the proof can be carried on with.  Both write
the name *that* script needs — the server's `reference`, which is bare
for a theorem the script is itself proving or one its `Ancestors` line
has already opened, and qualified otherwise.  A hit the server flagged
shows the flag in the results, under its name, and says it again in
the message that confirms the insertion: see [Theorem
search](#theorem-search-holsearch) for what `later`, `maskedBy` and
`alsoIn` mean.  Each entry also carries `[insert]` and `[copy]`
buttons, which mouse-1 and `RET` both press — the same two actions for
a reader who would rather point at them than remember a key, as the
VS Code pane's buttons are.  `hol-lsp-search-buttons` to nil turns
them off and leaves the entries as plain text; the keys are
unaffected either way.  `RET` still visits where a theorem was proved
anywhere else in the entry.  The
Neovim plugin's picker has the same two on `<C-y>` and `<C-o>`
(`search.keys` to rebind, or `false` to turn one off), marks a flagged
row with a `!`, and spells the flag out when the key is pressed.

`M-h M-C` (`hol-lsp-retry-compile`) is LSP-only — it has no
`*HOL*`-process counterpart.  `M-h M-m` is `holmake` in both: a server
is pinned to the artifacts it first loaded, so rebuilding a stale
ancestor and then `M-h M-C` is the way out, which makes Holmake more
wanted in a served buffer rather than less.

Every other `M-h` key still addresses the `*HOL*` process whatever the
buffer — `M-h e` and `M-h M-e` (applying a tactic; under the server
the goals follow the cursor instead), `M-h b`, `M-h d`, `M-h r`,
`M-h R`, `M-h ,`, `M-h f` and `M-h c`.  `M-h f`'s question is
reachable through `M-h m` as a `"name"` selector.

The repo ships `holscript-mode` (`tools/editor-modes/emacs/`), which
does the syntax highlighting and structural editing but is not itself
an LSP client.  Pair it with either **eglot** (built into Emacs ≥ 29)
or **lsp-mode** (from MELPA).

### With eglot

Eglot documentation: `M-x info` → `(eglot)`.  Minimal `init.el`:

```elisp
;; hol-mode.el / holscript-mode.el on the load-path.
(add-to-list 'load-path
             "/absolute/path/to/HOL/tools/editor-modes/emacs")
(require 'hol-mode)

;; Registers the server for both holscript-mode and its tree-sitter
;; variant holscript-ts-mode, gives each buffer its own LSP project,
;; and auto-starts eglot from each mode hook.
(hol-lsp-enable)

;; Optional: *HOL Goals* follows point.
(setq hol-lsp-goals-follow-cursor t)
```

That is the whole configuration — in particular there is no need to
add an `eglot-server-programs` entry, call `eglot-ensure`, or send
`$/setConfig` by hand:

- `hol-lsp-enable` registers `hol-lsp--server-program`, which resolves
  `bin/hol` per file through `.hol/make-deps/lastmaker`.  A literal
  `("/path/to/HOL/bin/hol" "lsp")` entry pins every buffer to one
  tree, which is wrong as soon as you have more than one worktree.
  It also covers both modes: `holscript-ts-mode` derives from
  `prog-mode`, not from `holscript-mode`, so a single-mode entry
  misses one of the two.
- Auto-start is `hol-lsp-enable`'s job as well; it adds
  `hol-lsp--setup-buffer` (which ends in `eglot-ensure`) to both mode
  hooks.  Note `eglot-managed-mode-hook` is *not* an auto-start hook —
  it runs only once eglot is already managing the buffer.
- `elabOn` already defaults to `Change`, so setting it to `1`
  changes nothing; see Troubleshooting for the case where you want
  `2`.

#### One server per buffer

`hol-lsp-enable` gives every script buffer its own LSP project, so
every buffer gets its own server process.  This is not a tuning
choice; a server cannot be re-aimed at a second file.  A file's
ancestors have to be present in the theory graph, only loading puts
them there, and loading a theory seals it (`Theory.load_complete`) —
so an ancestor already loaded for the first file can neither be
re-read for the second nor withdrawn.  Serve two files from one
process and the second one's goals and hovers are quietly wrong.
The server says so via `window/showMessage` if a client opens a
second file anyway.

Two consequences worth knowing:

- **Each server holds a HOL heap.**  Ten open script buffers means
  ten `bin/hol lsp` processes.  `hol-lsp-autoshutdown` (default `t`)
  therefore shuts a buffer's server down when the buffer is killed,
  set buffer-locally over `eglot-autoshutdown` so other languages
  keep your own policy.
- **`M-x eglot` is not equivalent.**  It connects one server for the
  current project and adopts every same-mode buffer under it, which
  is exactly the arrangement that breaks.  Let `hol-lsp-enable`'s
  hook start the server.

#### What one file's server can see of another

Two files edited at once, in two servers, are completely isolated:
neither server can read the other's buffer, and no unsaved edit in one
can change any answer given for the other.  This holds whichever way
the dependency runs -- a library that opens this script's theory, or a
script that opens that library -- because a server has exactly three
inputs and none of them is another editor buffer: its own client's
text, the Holmake-built artifacts on disk, and `bin/hol.state`.

Isolation is not freshness, and the difference bites:

- **A server is pinned to the artifacts it first loaded.**  `Meta.load`
  records a module as loaded and never re-reads it, and the server
  keeps that record across recompiles on purpose -- re-reading a
  theory is impossible once it is sealed.  So rebuilding a dependency
  with `Holmake` does *not* update an already-running server.  Restart
  it.
- **The exception is a dependency that was missing.**  One that failed
  to resolve is genuinely re-read, which is what `$/hol/retryCompile`
  ("Compile the active script again", `M-h M-C`) is for.  A
  *half-built* dependency -- `.uo` present, a file it names absent --
  is the awkward case: nothing loaded but the module is marked, and
  only a restart clears it.
- **Stale locations look like cross-talk.**  Go-to-definition into a
  theory, and hover on a theorem, report the path, line and statement
  recorded in the *built* theory.  Edit that script in another window
  and the numbers drift, though nothing was shared.
- **`Holmakefile` `INCLUDES` are read once per directory per server.**
  Add one and restart.

Isolation is a property of the process boundary, not of the code: two
files served by one process would share the whole of HOL's `Context`,
the sealed-theory set and `Meta.loadedMods`.  The server therefore
declines to compile a file it is not bound to, so the guarantee does
not rest on the client starting one process per script.  A consequence
worth stating: `.sig` files and library `.sml` files get no IDE
features at all.

#### Symbols, completion and their scope

`textDocument/documentSymbol` is answered from the parser, not from
the last compile, so the outline works on a file that does not compile
-- including one the server has refused to compile because an ancestor
is missing.

`workspace/symbol` and `textDocument/completion` answer from HOL:
theorems of the theories this server loaded, and beyond them any
theory built in the project, read from its `Theory.dat` without being
loaded.  The two are distinguished, because only the first is usable
as it stands: a hit from the second is marked *not an ancestor*, and
using it means adding the theory to `Ancestors` first.  Neither
scans sources that have never been built; declarations of the buffers
you have open are included, so something typed a minute ago is still
findable.

There is no `textDocument/references`.  It was advertised for a long
time with no handler behind it; an honest implementation is not
available, since Poly records references only within the compilation
unit it is compiling and HOL keeps no index of which proofs cite a
theorem.

Then open a `*Script.sml` file.  Diagnostics appear as flymake
underlines; `M-x eldoc` (or `eldoc-mode`) shows hover at point;
`M-.` (`xref-find-definitions`) jumps to definitions; `M-x
eglot-events-buffer` shows the raw traffic.

Compile progress: with `eglot-report-progress` at its default `t`,
the mode-line reads `[eglot:HOL/42%]` and the token/title only appear
in the tooltip.  With `eglot-report-progress` set to `'messages`,
eglot unconditionally echoes `[eglot] <nick> <token>: <title>` on
every progress update — that's an eglot formatting choice, not
something the server can suppress.

### With lsp-mode

Lsp-mode documentation:
<https://emacs-lsp.github.io/lsp-mode/>.  Minimal `init.el`:

```elisp
(add-to-list 'load-path
             "/absolute/path/to/HOL/tools/editor-modes/emacs")
(require 'holscript-mode)

(with-eval-after-load 'lsp-mode
  (add-to-list 'lsp-language-id-configuration
               '(holscript-mode . "holsml"))
  (add-to-list 'lsp-language-id-configuration
               '(holscript-ts-mode . "holsml"))
  (lsp-register-client
   (make-lsp-client
    :new-connection
      (lsp-stdio-connection
       '("/absolute/path/to/HOL/bin/hol" "lsp"))
    :activation-fn (lsp-activate-on "holsml")
    :server-id 'hol-lsp)))

(add-hook 'holscript-mode-hook #'lsp)
(add-hook 'holscript-ts-mode-hook #'lsp)
```

This recipe shares one server across every script under a workspace
root, which is the arrangement described in **One server per buffer**
above: the second file you open gets wrong goals and dead hovers, and
the server will warn you about it.  Only the eglot setup arranges a
server per buffer today.  With lsp-mode, open one file per session, or
give each file its own workspace root.

## Vim / Neovim

The repo's `tools/editor-modes/vim/` mode is a REPL-oriented setup
without LSP client integration.  Two known-good LSP clients.  Both
attach one server per `rootPatterns`/root match, so the caveat in
**One server per buffer** applies to them as it does to lsp-mode.

### With coc.nvim

Coc.nvim: <https://github.com/neoclide/coc.nvim>.  Add to
`~/.config/nvim/coc-settings.json` (open with `:CocConfig`):

```json
{
  "languageserver": {
    "hol": {
      "command": "/absolute/path/to/HOL/bin/hol",
      "args": ["lsp"],
      "filetypes": ["hol4script"],
      "rootPatterns": ["Holmakefile", ".git/"]
    }
  }
}
```

`filetype=hol4script` is what the shipped `filetype.vim` sets for
`*Script.sml`, so the mapping picks up automatically.

### With vim-lsp

Vim-lsp: <https://github.com/prabirshrestha/vim-lsp>.  Add to
`~/.vimrc`:

```vim
let s:hol_bin = '/absolute/path/to/HOL/bin/hol'
if executable(s:hol_bin)
  au User lsp_setup call lsp#register_server({
    \ 'name': 'hol-lsp',
    \ 'cmd': {server_info->[s:hol_bin, 'lsp']},
    \ 'allowlist': ['hol4script'],
    \ })
endif
```

## VS Code

There is a first-party extension, `hol4-vscode`, and `vscode-setup.md`
in this directory is the walkthrough for installing it.  Prefer that to
anything below; what follows is kept for someone building a client of
their own.

1. **Write a minimal client extension.**  Yeoman scaffold + a few
   lines of `LanguageClient` glue.  Marketplace has several LSP
   sample extensions; adapting one is under an hour.  Rough shape of
   `extension.ts`:

   ```typescript
   import { workspace, ExtensionContext } from "vscode";
   import { LanguageClient, LanguageClientOptions,
            ServerOptions } from "vscode-languageclient/node";

   let client: LanguageClient;
   export function activate(ctx: ExtensionContext) {
     const serverOptions: ServerOptions = {
       command: "/absolute/path/to/HOL/bin/hol",
       args: ["lsp"]
     };
     const clientOptions: LanguageClientOptions = {
       documentSelector: [{ scheme: "file", pattern: "**/*Script.sml" }],
     };
     client = new LanguageClient("hol", "HOL LSP",
                                 serverOptions, clientOptions);
     client.start();
   }
   export function deactivate() {
     return client ? client.stop() : undefined;
   }
   ```

2. **Use a generic-LSP extension** from the marketplace (search "LSP
   client generic").  Quality varies; expect to configure a JSON
   stanza much like coc.nvim's above.

## Troubleshooting

- **No responses at all** — check that `bin/hol.state` exists and
  matches `bin/hol` (`Fail "Saved state was exported from a different
  executable"` on stderr indicates a stale heap; rebuild with
  `bin/build`).
- **Diagnostics appear only after saving** — `$/setConfig`'s
  `elabOn` defaults to `Change` (auto-compile on edit).  Send
  `{"jsonrpc":"2.0","id":N,"method":"$/setConfig","params":{"elabOn":2}}`
  to switch to save-triggered compilation.
- **Client sees garbage on the wire** — capture the eglot events
  buffer / coc log; a genuine framing bug in the server would surface
  as `Content-Length` mismatch or malformed JSON.
- **Tactic errors don't surface** — expected; the fast-oracle path
  skips `tac`.  The pending proof-state work adds a background
  walker that evaluates tactics for `$/getState`; until it lands,
  tactic-level checking still requires a real `Holmake` build.
- **Go-to-definition on a Basis Library identifier finds nothing** —
  Poly/ML records a Basis declaration as a path relative to the tree it
  was *built* in: `OS.Process.isSuccess` comes back as
  `./basis/OS.sml`, line 98.  An installed compiler need not ship those
  sources at all (Homebrew's does not), so there is nothing for the
  client to open, and the server answers nothing rather than a target
  the editor declines in silence.  Point `HOL_LSP_POLYML_SRC` at a
  Poly/ML checkout and those jumps resolve, landing in the signature
  the declaration is written in.  Use the release the server runs on
  (`poly -v`): the line number is Poly's own, and another tag's copy of
  the file resolves just as well to the wrong line.  A checkout that is
  not there, that has no `basis/`, or whose `configure.ac` names
  another version, is named once in a `window/showMessage` at startup
  — the unset case stays silent, since that is the default.
