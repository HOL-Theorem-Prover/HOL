signature LSPExtension = sig

val markServerStarted: unit -> unit
val serverRunning: unit -> bool

type posLC = int * int
type rangeLC = posLC * posLC
type range = int * int

type lines
val mkLineCounter: string -> lines
val getLineCol: lines -> int -> posLC
val fromLineCol: lines -> posLC -> int

(* The same, in bytes, whatever the client negotiated.  HOL's own
   positions -- `locn.LocA' columns, and the column a `(*#loc*)' pragma
   carries -- count bytes, so code that works in them has to convert in
   bytes and convert to the client's units once, at the boundary.
   Mixing the two silently works under utf-8, where they agree, and
   skews every position in a line containing a non-ASCII character
   under utf-16. *)
(* Whether a client-sent position names a column past the end of its
   line, in the negotiated units.  `fromLineCol' clamps such a position
   rather than running into the next line; this is how a caller finds
   out that it had to. *)
val posOvershoots: lines -> posLC -> bool

val getLineColBytes: lines -> int -> posLC
val fromLineColBytes: lines -> posLC -> int

(* Whether a `character' on the wire counts utf-16 code units rather
   than bytes.  Chosen from the client's `general.positionEncodings' at
   initialize; `getLineCol' / `fromLineCol' convert accordingly. *)
val setUTF16Positions: bool -> unit
val utf16Positions: unit -> bool

type 'a tag
type plugin_data
val emptyPluginData: plugin_data
val getPluginData: plugin_data * 'a tag -> 'a option
val setPluginData: plugin_data * 'a tag * 'a option -> plugin_data

(* Carry a previous compile's records forward, for a compile that
   re-ran only the declaration an edit was confined to.  Everything the
   previous pass recorded at or after `fromByte` -- in that pass's
   coordinates -- is still true of the file, but has moved `bytes`
   bytes and `lines` lines down it.

   An edit inside a `Proof ... QED` body cannot move anything below it
   sideways, only down, which is why a line count is enough for
   anything held as row/column. *)
type reuse = {fromByte: int, bytes: int, lines: int}

type 'a plugin = {
  name: string,
  init: 'a tag -> unit,
  beforeCompile: unit -> unit,
  afterCompile: range * 'a option -> 'a option,
  (* `reuseFrom r old new` adds the reusable part of `old` to `new`.
     A plugin holding nothing positional can return `new`, but it must
     say so: getting this wrong shows up as answers quietly off by an
     edit's width, which is why it is a field rather than an optional
     hook. *)
  reuseFrom: reuse -> 'a option -> 'a option -> 'a option }

type uplugin = {
  name: string,
  init: unit -> unit,
  beforeCompile: unit -> unit,
  afterCompile: range * plugin_data -> plugin_data,
  reuseFrom: reuse -> plugin_data -> plugin_data -> plugin_data }

exception DuplicatePlugin
val registerPlugin: bool -> 'a plugin -> 'a tag
val getPlugins: unit -> uplugin list
val registerInit: bool -> string -> (unit -> unit) -> unit
(* Every registered plugin's `reuseFrom`, applied in turn. *)
val reusePluginData: reuse -> plugin_data -> plugin_data -> plugin_data

type location_link = {
  origin: rangeLC option,
  range: rangeLC,
  selRange: rangeLC,
  uri: string option }

type goto_def_context = {
  uri: string, lines: lines, plugins: plugin_data,
  fromFileLine: {file: string, line: int, origin: rangeLC option} -> location_link }

val gotoDefinition: (goto_def_context * int -> location_link list) ref

type hover = {markdown: string, range: rangeLC option}

type hover_context = {
  uri: string, lines: lines, plugins: plugin_data,
  ppToString: PrettyImpl.pretty -> string,
  (* Column width to wrap a rendered goal state at: the width of the
     pane the client is going to put it in, so its line breaking is the
     one the reader sees. *)
  width: int }

val hover: (hover_context * (int * int) -> hover list) ref

(* Hover inside a HOL quotation.  server.ML calls this after the
   default (SML) hover returns nothing and the cursor sits inside a
   PQuote span.  `quote` is the raw quotation body (no backticks);
   `quoteStart` is its file byte offset; `target` is the cursor's
   file byte offset (inside the quote).  Default no-op; the LSP
   runtime init installs a Preterm-based implementation. *)
val hoverQuotation:
  (hover_context *
   {quote: string, quoteStart: int, target: int} -> hover list) ref

(* Goal-state at cursor for `$/hol/goalState`.  Server locates the
   enclosing `Theorem NAME: … Proof … QED` block by scanning the file
   text and calls this hook with the raw statement quote and cursor
   position; the hook parses the quote (against the live HOL Context)
   and returns the goal-state to render.  Returns NONE if the cursor
   isn't inside a proof body or the quote can't be parsed. *)
type goal_state = {asms: string list, goal: string}
(* Structurally the same record as `PPBackEnd.pp_segment`, and so the
   same type -- declared again here because this file is `use`d at
   bootstrap, long before `src/parse` exists. *)
type pp_segment = {text: string, kind: string, name: string, ty: string}
type goal_state_response = {
  theorem: string, step: int, goals: goal_state list,
  (* The goals, and only the goals: HOL's own `pp_goals_only`
     pretty-print, matching the REPL's "N subgoals: … ⊨ …" layout
     (no turnstile, blank-line-separated assumptions, `----`
     separator).  Clients that just want to display the state
     verbatim should prefer this; `goals` remains for clients that
     want to render individual subgoals structurally.

     What `pp_goalstate` puts *above* the goals is not in here: it is
     in `context` and `note`.  A client showing all three is showing
     what the REPL shows, and can put the first two where the goals
     scrolling will not take them away. *)
  pretty: string,
  (* The combinator tags, outermost first ("branch 2 of 3 of THENL",
     "inside >-"). *)
  context: string list,
  (* SOME line when the focused subgoals have just been proved and
     stepping out is what makes the next ones visible: "Focused
     subgoal(s) solved; remaining after close:".  Like `context` it
     belongs above the goals, and for the same reason is not in
     `pretty`. *)
  note: string option,
  (* "ok", or "pending" when the answer is provisional because the
     file's own compile hasn't finished: the walker compiles each
     tactic against the file's namespace, and until the file's
     `open's have run the names simply aren't there yet.  A client
     should show the state but not treat it as settled. *)
  status: string,
  (* SOME msg when the walker gave up (e.g. wall-clock budget
     exceeded) or halted at a failed tactic.  On timeout `goals`
     and `pretty` are empty; on a failed tactic they hold the
     pre-fail state so the client can render both the failure
     signal and the state the walker halted at. *)
  error: string option,
  (* SOME (fileStart, fileEnd) when a specific leaf tactic
     failed — the file byte range the client should surface as a
     runtime diagnostic (LSP squiggle).  NONE when there is no
     failure or the failure has no natural byte range (e.g. a
     structural marker, or a timeout).

     For a combinator that obliged what it brackets to prove a goal —
     `>-`, `by`, `suffices_by` — this is the combinator itself, not
     the branch under it: the branch is usually the text being
     written, and marking all of it says nothing the reader doesn't
     already know. *)
  failedRange: (int * int) option,
  (* The paren closing the branch `failedRange` points at, when the
     branch is parenthesised, so a client can mark both ends of it and
     leave the middle alone.  NONE otherwise, and for every failure
     that is not one of the three combinators above. *)
  failedCloseRange: (int * int) option,
  (* `pretty` again, but taken apart: consecutive pieces whose texts
     concatenate to exactly what `pretty` prints once its colour
     escapes are removed.  Each piece carries what the pretty-printer
     knew and colour could only hint at -- whether a symbol is a
     constant, a free or bound variable, a type operator; a constant's
     theory-qualified name; and its type.  A client applies it as a
     tooltip, or reads it out for whatever the cursor is on.

     Text rather than offsets into `pretty` deliberately: the client
     rebuilds the string from these, so there is no third convention
     for what an offset counts (bytes here, utf-16 on the wire) to get
     wrong.  Empty when the state could not be rendered.

     `kind` is one of "const", "fv", "bv", "tyvar", "tyop", "tysyn",
     or "" for text that carries no annotation.  `name` is set for a
     constant ("listTheory$MAP") and a type operator; `ty` for the
     three term kinds. *)
  segments: pp_segment list}
type theorem_context = {
  name: string,           (* theorem name, e.g. "foo" *)
  quote: string,          (* raw text of the theorem statement *)
  quoteStart: int,        (* file byte offset of the quote's start *)
  tacText: string,        (* raw text between `Proof` and `QED` *)
  tacStart: int,          (* file byte offset of `tacText` start *)
  cursor: int,            (* cursor byte offset (file coords) *)
  compileDone: bool,      (* has the file's own compile finished? *)
  (* SOME for a `Resume thm[label]: tac QED' block.  The goal such a
     body discharges is written nowhere in the file -- it is whatever
     the parent proof suspended under `label' -- so `quote' is empty
     and the hook looks the goal up in the suspension store instead of
     parsing it.  NONE for Theorem and Triviality.

     An option rather than an empty `suspension', because "" is a
     legal label: `Resume foo:' with no attribute list defaults to it.
     Strings only, like the rest of this signature: the structure is
     compiled into `bin/hol' by polyc, below the kernel, and cannot
     name a term. *)
  resumeOf: {suspension: string, label: string} option,
  (* SOME for a cursor in the `Termination … End' region of a
     `Definition'.  Like a `Resume', the goal such a body discharges is
     written nowhere in the file: it is the termination obligation the
     definition principle derives from the equations.  So `quote' holds
     those equations rather than a statement, and the hook builds the
     defn and asks it for its obligation instead of parsing a term.

     `stem' is the Definition's name, which the parser already hands
     over without its attribute block, and is what `Hol_defn' is given.
     `quoteStart' is the `Definition' keyword rather than the quote, so
     that the snapshot restored before the walk is one in which the
     constant the defn is about to mint does not yet exist.

     Strings only, for the reason given above. *)
  terminationOf: {stem: string} option,
  (* Ask where the proof first goes wrong, rather than what the state
     is at `cursor'.

     A cursor walk stands `cheat' in for a `>-' branch that has not
     discharged its goal and carries on, because an unfinished branch
     is the ordinary condition of a proof being written and the reader
     still wants the state further down.  That makes it useless as a
     source of diagnostics: what it reports is the last branch it
     walked past, not the first thing that failed, and whether it
     reports anything at all depends on how much of the proof this
     particular walk replayed rather than on the proof.

     A locating walk stops at the first failure and consults no cache,
     so its answer is a property of the text.  `cursor' is ignored.
     Set by the server for the walk that places a failed proof's
     diagnostic; false for anything serving a goals pane. *)
  locate: bool
}
val goalStateAtPos:
  (hover_context * theorem_context -> goal_state_response option) ref

(* The cursor offset that puts a walk at a given step of this body --
   the inverse of the `step' a `goal_state_response' comes back with.

   A caller holding a cursor does not need this; a caller that has no
   cursor does.  An agent driving the server asks for "the state after
   step 7 of this proof", or for the frontier, and cannot work the
   offset out for itself: steps are counted over `TacticParse's
   fragments, so mapping one to a byte means parsing the tactic body,
   which is exactly the work the server already did.  `documentSymbol'
   already answers the easier half, which theorem a name denotes.

   The int is the step index, as `goal_state_response.step' reports it;
   a negative one asks for the last step in the body.  NONE when the
   body has no such step.  Offsets are file coordinates, matching
   `theorem_context.cursor'.  Default no-op; installed by
   `lsp/goal_state_init.ML'. *)
val stepCursor: (theorem_context * int -> int option) ref

(* Apply a candidate tactic to the state a walk reaches, and report
   what it did -- without committing it anywhere.

   The candidate is never spliced into the body.  Text splicing needs a
   separator that depends on whether the prefix ends mid-chain, and a
   cursor inside a tactic makes nonsense of it; the walker works on
   goal *states*, so the candidate is simply walked from the state the
   anchor reached.  Nor is the goal passed in: a goal round-tripped
   through its printed form is not reliably the same goal, since
   printing omits types that were inferred and what a numeral denotes
   depends on what is loaded.  The anchor is the only honest way to
   name a goal.

   `budgetMs' is per request, 0 meaning the server's own: a model's
   candidate can loop, and what a speculative probe may spend is not
   what a goals pane following a cursor may spend.

   `failedRange' always comes back NONE for a failure in the candidate
   -- it is not in the file, so there is no range to point at, and
   `error' names the step instead.  A failure in the *anchor* is a
   different thing and is reported against the file as usual. *)
val tryTacticAt:
  (hover_context * theorem_context * {tactic: string, budgetMs: int} ->
   goal_state_response option) ref

val fixupTheoremLink:
  ({start: int, stop: int, text: string, uri: string} ->
   {file: string, line: int} option) ref

val helpLookup: (string * (string -> bool) -> string list) ref

(* Given an SML identifier name (possibly dotted, e.g.
   "arithmeticTheory.ADD_COMM" or bare "plus_comm"), return the
   theorem's statement if the name resolves to a theorem in the current
   DB.  Default no-op; the LSP runtime init installs a version that
   calls DB + Parse.pp_thm.

   A pretty *tree* rather than a string, so the caller lays it out:
   only the client knows how wide its hover box is, and a statement
   broken to some other width breaks in the wrong places.
   `PrettyImpl.pretty' is `HOLPP.pretty', so an installer hands back
   exactly what HOL's own printers produce.

   This is the fallback for a name that is *not* a value in scope --
   in practice a dotted reference, which Poly/ML's flat value tables
   cannot resolve.  A theorem the file has in scope is printed from its
   own value by the pretty printer that `lsp/pretty_printers_init.ML'
   installs, which is better: it also covers `[local]' theorems, and
   values that merely contain theorems. *)
val thmLookup: (string -> PrettyImpl.pretty option) ref

(* A stored theorem as the IDE wants it: `workspace/symbol' and
   completion both answer from HOL's own record of what exists, which
   `server.ML' cannot reach for itself -- it is compiled into the heap
   before HOL exists, so everything HOL-side arrives through a ref like
   this one.

   `visible' is the difference between a theorem this file could use
   right now and one that merely exists.  True means the theory is
   loaded -- it is in this script's ancestry, and `fooTheory.NAME'
   resolves as an SML value.  False means it was read from a built
   `Theory.dat' on disk: real, and locatable, but using it means adding
   the theory to `Ancestors' first.  A client should say which it is
   rather than offering the two as equals.

   `line' is 1-based; 0 means the theorem's location was not recorded.
   `file' is NONE for the same reason, and has already had its
   pathvars expanded. *)
type ide_symbol = {
  name: string,
  theory: string,        (* segment name, no "Theory" suffix *)
  class: string,         (* "Thm" | "Def" | "Axm" *)
  file: string option,
  line: int,
  visible: bool }

(* `prefixOnly' asks for completion's filter (the name starts with the
   query) rather than search's (the query occurs anywhere).  `limit'
   caps the answer: the caller is on a keystroke path and the database
   is large.  Default returns nothing. *)
val ideSymbols:
  ({query: string, prefixOnly: bool, limit: int} -> ide_symbol list) ref

(* Asking the theorem database a question, the way `M-h M' does: a
   selector is a theory name in single quotes, a theorem-name fragment
   in double quotes, or anything else, which is a term pattern.  Several
   of them narrow: `"ASSOC"' and `'arithmetic'' together ask for the
   theorems of `arithmetic' whose names mention ASSOC.

   The selectors arrive as the user wrote them.  Reading the quoting is
   the server's job rather than each client's, so that the same thing
   typed into emacs and into VS Code asks the same question; deciding
   how the answers *look* is the client's.

   `statement' is a pretty tree rather than a string so the caller can
   lay it out at whatever width it is going to show it in, as
   `thmLookup' does.  `line' is 1-based and 0 when unrecorded, and
   `file' has had its pathvars expanded, both as for `ide_symbol'. *)
type search_result = {
  name: string,
  theory: string,
  class: string,                (* "Thm" | "Def" | "Axm" *)
  statement: PrettyImpl.pretty,
  file: string option,
  line: int }

val dbSearch:
  ({selectors: string list, limit: int} -> search_result list) ref

(* Which of `theories' bind a theorem called `name', in the order they
   were given.  `open fooTheory' binds exactly the theorems theory
   `foo' stores -- which is what `DB' knows -- so this answers both
   halves of the question an `Ancestors' line raises about a name: can
   it be written bare here, and does some other ancestor's theorem of
   that name get there first.

   An `[unlisted]' theorem is saved in the theory but gets no `val' of
   its own (`TheoryPP.pr_bind'), so it is not a binding and is not
   reported.  A `[local]' one is the opposite: never in any theory, and
   a real binding under its bare name in the segment being compiled, so
   the current theory reports it.

   A name in no theory at all, and a module that is not a theory, come
   back as the empty list: the caller strips the `Theory' suffix off
   what the header opened and cannot tell a theory from a library by
   its name alone. *)
val boundIn: ({name: string, theories: string list} -> string list) ref

(* Called at the start of each LSP compile pass.  Intended to restore
   the HOL Context to a snapshot taken at LSP startup, so recompiles
   run against a clean state (no accumulated theorems / retired
   constants / stale DB entries).  Default is a no-op; installed by
   the LSP runtime init in tools-poly/hol.ML. *)
val resetForCompile: (unit -> unit) ref

(* Called at the start of each LSP compile pass, alongside
   `resetForCompile`.  The int-option argument is the buffer's
   current `minEditOffset` — the minimum byte offset of any pending
   edit — or NONE if no edit is pending.  Consumers use this to
   invalidate downstream cached state without discarding entries
   whose byte position is before the edit. *)
val notifyCompileStart: (int option -> unit) ref

(* Snapshot / restore of the per-compile state channels needed for
   mid-file recompile resume: the HOL Context, the Poly/ML loaded-
   modules set, and the LSP file-namespace layer (see
   `lsp/lsp_namespace.ML`).  `captureCompileSnap ()` runs at a dec
   boundary and returns a thunk that restores each channel when
   applied; the parsers and printers derived from the grammars travel
   in the Context, so nothing else needs resetting.
   `restoreCompileSnap` is
   a small indirection so callers can apply it uniformly.  Defaults
   are no-ops; installed by the LSP runtime init in tools-poly/hol.ML.
   Concrete type is exposed (rather than opaque) because the runtime
   wiring in `hol.ML` needs to construct one via `evalString`, which
   sees the compilation-environment view of the sig. *)
type compileSnap = unit -> unit
val captureCompileSnap: (unit -> compileSnap) ref
val restoreCompileSnap: (compileSnap -> unit) ref

(* Whether the kernel considers a theory sealed, i.e. already loaded
   from disk or exported in this session, so that `new_theory' on that
   name must fail.  Sealing is process-global and deliberately outside
   the Context (`KernelSig.sealed_ref'), so no snapshot restores it.

   The compile uses this to notice that its own preload has sealed the
   theory the file is about to create -- which `bossLib' does to
   `list', by way of `listTheory' -- and say so once, rather than
   elaborate a file in which nothing below the header can work.
   Default answers "no"; installed by the LSP runtime init in
   tools-poly/hol.ML. *)
val theorySealed: (string -> bool) ref

(* What a HOL exception says about itself: where in the file it blames,
   and the message HOL itself would print for it.  `server.ML' is
   compiled before HOL exists and so cannot name `Feedback' or `locn';
   this is the seam, filled in by `lsp/error_locn_init.ML'.

   The range is a pair of 0-origin line/column positions counting
   BYTES -- `locn.LocA' coordinates, the ones a `(*#loc*)' pragma
   speaks -- and the end names the last character, not the one after
   it.  Widening it belongs on the far side of the conversion, on the
   byte offset: a region whose last character ends a line has an end
   column past that line, and a column past a line clamps back onto
   it.  Converting to the client's units is the caller's job too, as
   the note on `fromLineColBytes' above requires.

   `range = NONE' means the exception carries no usable file position,
   which is the answer for everything that is not a located `HOL_ERR'.
   `message = NONE' asks the caller to keep whatever rendering it
   already had.  The default says both, so a server whose init files
   did not load behaves exactly as it did before this hook existed.

   `segments' is the same message again, rendered through the back end
   that says in data what a terminal says in colour: which spans of it
   are constants and which are free variables, and their types.  A
   diagnostic's `message' is a plain string and the protocol gives no
   way to put anything else there, so this is how the types of the
   terms an error talks about reach a client -- see `$/hol/message'
   and the hover in `server.ML'.  Empty when the message holds no HOL
   values, which is the common case and costs nothing to notice. *)
val exnReport: (exn -> {range: rangeLC option, message: string option,
                        segments: pp_segment list}) ref

(* ----------------------------------------------------------------------
   Deferred proofs — Phase A of the LSP's proof replay.

   Instead of running a tactic during elaboration, the prover hook
   enqueues a self-contained item and returns an oracle-tagged theorem,
   so elaboration stays fast and something else runs the proofs later.

   The queue itself is not here.  It belongs to the pool in
   `deferred_proofs.ML`, which is both what fills it and what drains
   it, and which tags each item with the compile pass that produced it
   -- a notion this structure, sitting below the kernel, does not
   have.  What is here is the shape of an item, which is all a reader
   of `proof_status` needs.

   An item's `run` is opaque — it reports a `proof_status` and nothing
   about the theorem — because this structure sits below the kernel and
   cannot name `Context.t`, `goal` or `tactic`.  The hook closes over all
   three, so
   an item is independent of every other: the context is an immutable
   value and the tactic is already elaborated.  In particular a worker
   replaying one of these does *not* need the LSP namespace layer; that
   is only for compiling tactic *text*, which Phase A has already done.

   `deferProofs` is off by default, in which case the hook behaves
   exactly as it does today and skips the proof outright.
   ---------------------------------------------------------------------- *)
(* `run` replays the proof and reports what it established: `Proved`,
   `Failed` or `Diverged` (see proof_status below -- it cannot return the
   other two, which are statements about declarations the pool was never
   given). *)
(* ----------------------------------------------------------------------
   Status of a proof, for reporting back to the user.

   Two of these the pool cannot produce, because they say something
   about declarations the pool has never been given:

     Unseen   the text has not been elaborated at all, so we do not even
              know that its statement and tactic type-check.  This is
              everything past the compile frontier.
     Cheated  elaborated -- statement and tactic both type-check, in HOL
              and in SML respectively -- but no pool entry exists, so the
              theorem is being taken on trust.  This covers "never
              submitted" and "we stopped checking it" alike: from the
              user's point of view those are the same thing.  A cancelled
              proof therefore reverts to Cheated by having its entry
              dropped, which is right, because an edit above it means its
              recorded position is about to be stale.

   The rest are the pool's own:

     Checking  a worker is on it
     Proved    the replay went through
     Failed    the replay ran and the proof did not go through.  Really a
               diagnostic rather than a resting state, carried here so
               status and diagnostic can be reported together.
     Suspended the replay went through and suspended subgoals, naming
               them.  The proof is *correct*; what is wrong is our model
               of the file, since the cheating pass stood in a theorem
               with no suspendlabel hypotheses.
     Diverged  the replay went through but produced extra hypotheses for
               some other reason.  Everything elaborated below this
               declaration is suspect.
     TimedOut  the replay was still running when its budget ran out, so
               nobody knows whether the proof goes through.  Not a
               verdict on the proof: a report that we stopped asking.
               It exists because the alternative -- leaving the entry
               `Checking' -- reads exactly like a proof that is merely
               slow, and a pool that never settles holds up everything
               downstream that waits for it to.

   Suspended and Failed want opposite treatment downstream, which is why
   they are separate states rather than one "did not match" bucket.

   A failed proof means the real build would have raised out of
   `store_thm_at`, so strictly nothing below it should be trusted -- but
   it is a proof the user is about to fix, and re-elaborating below it
   would bury them in errors they did not ask about.  Report and leave
   the file alone.

   A suspension is the other way round: the user's file is right and we
   are wrong.  In a real build the theorem is *stashed* rather than
   saved, so it is absent from the DB, a downstream citation of it is a
   hard error from `save_thm_attrs`, and `Resume` bodies get their real
   subgoal statements instead of the `|- T` the cheating pass hands out.
   That difference is exactly what the user needs to see, so it is worth
   re-elaborating for -- which means running that proof rather than
   cheating it, since its result is not predictable from its statement.

   So a caller assembling a display walks its own list of declarations
   and consults the pool: an entry gives one of the pool's own, and
   absence means Unseen or Cheated according to whether elaboration has
   reached that declaration.
   ---------------------------------------------------------------------- *)
datatype proof_status =
         Unseen | Cheated | Checking | Proved
       | Failed of string | Suspended of string | Diverged of string
       | TimedOut of Time.time
type proof_state = {site: string, offset: int, status: proof_status}

type deferred = {site: string, offset: int, run: unit -> proof_status}
val deferProofs: bool ref
(* How long a replay may run before the pool stops waiting on it and
   reports `TimedOut'.  `Time.zeroTime' means no limit, which is the
   behaviour this had before there was a budget at all.

   A budget is not an optimisation.  A replay that never returns leaves
   its entry `Checking' for the life of the process, and `poolBusy'
   then answers yes for ever -- which stops the server localising *any*
   failed proof in the file onto the tactic that failed, since that walk
   restores process-global state and may not run while a worker might
   be reading it.  One wedged proof otherwise silences the diagnostics
   for every other proof beside it.

   Set from `$/setConfig`'s `proofTimeoutMs`, or from
   `HOL_LSP_PROOF_TIMEOUT_MS` in the environment. *)
val proofTimeout: Time.time ref
(* What a goal-state walk may spend before the canary interrupts it.

   The default suits the shipped clients, which follow a cursor and so
   want a keystroke's worth.  A caller replaying a whole proof to
   measure it wants orders of magnitude more -- and until this was
   settable, could not ask: a proof whose steps take minutes reported
   only that the budget blew, which is a fact about the budget rather
   than about the proof.

   Set from `$/setConfig`'s `walkBudgetMs`, or from
   `HOL_LSP_WALK_BUDGET_MS` in the environment. *)
val walkBudgetMs: LargeInt.int ref
(* The opening words of the walker's budget report, and the test for
   them.  A blown budget and a halt at a failed tactic both arrive as
   `error` on a `goal_state_response`, and the handler that turns that
   into a diagnostic has to tell them apart: only a blown budget is
   worth offering to raise the budget for.  The formatter in
   `goal_state_init` and this recogniser share the constant, so there
   is no second spelling to keep in step. *)
val walkBudgetReportPrefix: string
val isWalkBudgetReport: string -> bool
(* Set by the compile driver while it retries a declaration whose tactic
   would not compile, with the proof body replaced by `cheat`.  Such a
   proof must not be enqueued: replaying `cheat` would report `Proved`
   for a theorem whose proof the user cannot even compile.  The
   declaration ends up with no pool entry at all, which is right -- the
   compile error in the tactic is the report. *)
val cheatSubstituted: bool ref

(* Proofs the checker has found are not safely cheatable, because their
   result is not predictable from their statement: so far, the ones that
   suspend subgoals.  The prover hook runs these for real during
   elaboration instead of standing in an oracle theorem, so the
   declarations below them are elaborated against the theorem a real
   build would produce -- stashed rather than saved, with its
   suspendlabel hypotheses.

   Keyed by proof *name*, not offset: the set outlives edits, and an edit
   moves offsets while leaving names alone.

   Nothing clears it wholesale.  Clearing on a full re-elaboration was
   tried and is wrong: the declaration that suspends is often early
   enough that re-elaborating from it forces a full restart, which would
   then discard the very fact that prompted the restart and cheat the
   proof again.  Instead an entry is dropped by *evidence* --- when the
   proof is run and turns out not to suspend after all (`dropNoCheatSite`
   from the prover hook), which is also what stops a proof the user has
   since fixed from being run for real forever.

   `addNoCheatSite` reports whether the name was new, which is what makes
   the discover-then-re-elaborate loop terminate: re-elaboration must
   only be triggered for a name that was not already in the set. *)
val addNoCheatSite: string -> bool
val dropNoCheatSite: string -> unit
val isNoCheatSite: string -> bool

(* How long a proof took, keyed by proof name.

   The pool knows this and nothing else did: `proof_status` says whether
   a proof worked, never what it cost, so a client could report a file's
   verdict but not which of its proofs was the slow one.  That is the
   first question anyone asks of a script that takes ten minutes to
   build, and answering it meant instrumenting the script by hand.

   Keyed by name rather than carried in `proof_state` because the state
   is constructed in a dozen places, several of them describing proofs
   that never ran (`Unseen`, a dropped entry announced `Cheated`) and so
   having no time to offer.  Names are already unique per occurrence --
   `qualifyProof` appends `#n` -- so the key is as precise as the state
   it belongs to.

   Recorded by whichever path actually ran the tactic: the deferred
   replay, and the run-for-real one that elaboration performs itself.
   An entry is overwritten by the next run of the same proof and
   otherwise kept, so a stale time belongs to a proof that has not been
   re-run rather than to a different proof. *)
val recordProofElapsed: string * Time.time -> unit
val proofElapsed: string -> Time.time option

(* What each tactic step of the last walk cost.

   The walker has always measured this -- it times every atom it
   applies -- but kept it to itself, so the one question asked of a
   proof that takes three minutes, *which tactic*, had no answer short
   of hand-instrumenting the script.  `proofElapsed` above answers it
   per proof; this answers it per step.

   `span` is the step's byte range in the file, so a cost maps back to
   a line.  `goalsBefore`/`goalsAfter` is the other half of the
   diagnosis: it separates "this tactic is slow" from "this tactic is
   ordinary but the state it was handed had exploded".

   Published rather than returned because `goal_state_response` is
   built in nine places, several of them describing walks that ran no
   steps at all.  Valid for the walk that has just finished; a second
   concurrent walk overwrites it, which is the exposure the walker's
   own counter already had. *)
type step_cost = {span: (int * int) option, ms: int,
                  goalsBefore: int, goalsAfter: int}
val lastStepCosts: step_cost list ref
(* Shift the spans of the walk just finished from tactic-text offsets
   to file offsets.  The walker measures inside `tacText`, as every
   other span it produces does; `failedRange` is rebased the same way
   before it leaves `goal_state_init`.  Call once per walk -- `walkTo`
   clears the list on entry, so there is nothing to double-shift. *)
val rebaseStepCosts: int -> unit

(* The byte offset of the declaration currently being elaborated, set by
   the compile driver before each one.  The prover hook reads it when
   enqueueing, so a deferred proof knows where in the file it came from
   and the pool can decide whether an edit invalidates it.  A plain ref
   is enough: elaboration is single-threaded. *)
val currentProofOffset: int ref
(* Which occurrence of its name the declaration being compiled is,
   counted from the start of the file.  A name can occur twice --
   `Theorem foo' and a later `Theorem foo[allow_rebind]' -- and the pool
   identifies a proof by name, the only identity an edit above it does
   not move.  Set alongside `currentProofOffset' from the buffer, which
   is the only authority on how many times a name occurs: counting
   occurrences from pool state instead invented a second `Real_thm' for
   a file that has one. *)
val currentProofOrd: int ref
(* How a proof is named, here and on the wire: the declaration's name
   paired with that occurrence number, the first occurrence left
   unadorned -- `foo' and `foo#2'.

   Lives here, rather than in the pool that coined it, because two
   baked-in callers need it and the pool is loaded later: the pool
   names the proofs it is running, and the server names the
   declarations the buffer still *has*, so that a client can compare
   the two and forget a proof whose `Theorem' block has gone.  A
   second definition of the rule would be a second thing to keep in
   step with the first. *)
val qualifyProof: string -> int -> string


(* Hooks installed by the LSP runtime (tools-poly/lsp/deferred_proofs.ML);
   defaults are inert so a non-LSP session behaves as before.

   - checkDeferred: hand the queued proofs to the worker pool.
     `resumeFrom` is the byte the pass re-elaborated from; a proof
     already being checked is not started again, see the pool's
     `sameProof`.  `keptFrom` is for a pass that stopped early: it did
     not re-enqueue the proofs at or after that byte, but they are
     still the right proofs -- so rather than orphaning them the pool
     keeps them, moved `bytes` down the file.  `NONE` means the pass
     ran to the end and anything it did not re-enqueue is gone. *)
type check_scope = {resumeFrom: int, keptFrom: int option, bytes: int}
(*
   - poolBusy: whether any proof is still being checked.  A predicate
     rather than the list it used to be: the only caller asks a yes/no,
     and building a record per entry -- with a `Future.peek` apiece --
     to answer it ran once per settled proof, so a file's worth of
     proofs cost a traversal each.
   - cancelProofsAtOrAfter n: give up on any proof whose declaration
     starts at or after byte n.  An edit invalidates the proofs below
     it in the file and leaves the ones above alone, so this is what a
     compile pass calls with its minimum edit offset.
   - cancelAllProofs: give up on all of them. *)
val checkDeferred: (check_scope -> unit) ref
val poolBusy: (unit -> bool) ref
val cancelProofsAtOrAfter: (int -> unit) ref
(* Bumped by the two cancellations that take proofs away wholesale --
   `cancelProofsAtOrAfter` and `cancelAllProofs`, not `cancelProofAt`.
   A pass that reuses the tail of an earlier one keeps that pass's
   proofs rather than re-enqueueing them, which is only sound while
   they are still there: an abandoned pass in between can have
   cancelled the lot, and an abandoned pass leaves no other trace for
   the next one to read.  Compare the value at the start of a pass
   with the value the last completed pass recorded. *)
val proofGeneration: int ref
(* Give up on just this declaration's proofs, for an edit inside a
   `Proof ... QED` body: a tactic contributes nothing to the elaboration
   context, so every later declaration's obligation is unchanged and the
   proofs already running on them are still the right ones. *)
val cancelProofAt: (int -> unit) ref
val cancelAllProofs: (unit -> unit) ref
(* Called by the pool when one proof's outcome is decided, so the
   caller can report it without polling.  Just the state that changed:
   a caller reporting all of them on every settled proof is quadratic in
   the number of proofs in the file.  It runs on the worker thread that
   finished the proof, so it must be cheap and must not raise. *)
(* A batch, not one state: a pass announces `Checking` for every proof
   it forks and a new position for every one an edit moved, and each
   announcement is a separate handoff to the writer thread -- a message
   apiece for a file's worth of proofs, where the wire has always
   carried a list.  Individual verdicts arrive as singletons. *)
val proofStateChanged: (proof_state list -> unit) ref

end;
