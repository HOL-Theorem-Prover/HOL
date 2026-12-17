signature LSPServer =
sig
  (* Take stdout for the JSON-RPC frames and send everything else to
     stderr.  `start' does this itself; call it first if anything runs
     before the server does -- `tools-poly/hol.ML' compiles the
     startup files there, and their diagnostics would otherwise go on
     the wire. *)
  val claimStdout : unit -> TextIO.StreamIO.outstream

  (* Start working out which git revision the run-time sources are at.
     The `initialize' reply quotes it, and arriving at it means two
     `git' subprocesses, one of which walks the whole work tree.  Call
     this as early as there is anything to overlap it with --
     `tools-poly/hol.ML' does, before compiling the startup files --
     and the handshake finds the answer already waiting.  Optional:
     not calling it only means `initialize' pays for it inline, as it
     always used to. *)
  val beginStamp : unit -> unit

  (* `warnings' are things that went wrong before the server could
     speak -- a heap the directory asked for that would not load, say.
     They are shown to the user once the handshake is done, because a
     process that exits before answering `initialize' can only be
     reported as "died". *)
  val start : {diag: string -> unit, dbg: bool,
               warnings: string list} -> unit
end;

(* load "JSONDecode"; *)

structure LSPServer :> LSPServer =
struct

(* structure Thread = PolyThread; *)
open Thread LSPExtension

fun I x = x
fun leLC (l,c) (l',c') = l <= l' andalso (l <> l' orelse c <= c')

type encode = (string -> unit) -> unit
fun encOut str: encode = fn print => print str
val encNull = encOut "null"
fun encInt x = if x < 0 then encOut ("-" ^ Int.toString (~x)) else encOut (Int.toString x)

local

fun encodeSubstring {str, start, stop} print = let
  fun cleanup start i =
    if start < i then print (String.substring (str, start, i - start)) else ()
  fun hexdigit n = Char.chr (n + (if n < 10 then 48 else 55))
  fun inner start i =
    if i >= stop then cleanup start i
    else
      let val c = String.sub (str, i) in
        if #" " <= c then
          if c = #"\\" then breakStreak start i "\\\\" else
          if c = #"\"" then breakStreak start i "\\\"" else
          inner start (i+1)
        else breakStreak start i (case c of
            #"\b" => "\\b"
          | #"\f" => "\\f"
          | #"\n" => "\\n"
          | #"\r" => "\\r"
          | #"\t" => "\\t"
          | _ => let
            val n = Char.ord c
            in "\\u00" ^ String.implode [hexdigit (n div 16), hexdigit (n mod 16)] end)
      end
  and breakStreak start i next = (cleanup start i; print next; inner (i+1) (i+1))
  in inner start start end

in

(* fun encSubstringContents str = let
  val (str, start, length) = Substring.base str
  in encodeSubstring {str=str, start=start, stop=start+length} end *)

fun encStringContents str =
  encodeSubstring {str=str, start=0, stop=String.size str}

end

fun encString str print = (print "\""; encStringContents str print; print "\"")

(* fun encSubstring str print = (print "\""; encSubstringContents str print; print "\"") *)

fun encOrNull _ NONE = encNull
  | encOrNull encode (SOME a) = encode a

fun encArray encode ls print = case ls of
    [] => print "[]"
  | a :: ls => let
    fun inner [] = print "]"
      | inner (a :: ls) = (print ","; encode a print; inner ls)
    val () = print "["
    val () = encode a print
    in inner ls end

fun encPosition (line, col) print = (
  print "{\"line\":"; encInt line print;
  print ",\"character\":"; encInt col print;
  print "}")

fun encRange encPos (start, stop) print = (
  print "{\"start\":"; encPos start print;
  print ",\"end\":"; encPos stop print;
  print "}")

type location_link = {
  origin: rangeLC option,
  range: rangeLC, selRange: rangeLC, uri: string option}

fun encLocationLink uri0 ({origin, uri, range, selRange}: location_link) print = (
  print "{\"targetUri\":"; encString (Option.getOpt (uri, uri0)) print;
  print ",\"targetRange\":"; encRange encPosition range print;
  print ",\"targetSelectionRange\":"; encRange encPosition selRange print;
  case origin of
    NONE => ()
  | SOME origin => (print ",\"originSelectionRange\":"; encRange encPosition origin print);
  print "}")

fun encHover ({markdown, range}: hover) print = (
  print "{\"contents\":{\"kind\":\"markdown\",\"value\":";
    encString markdown print; print "}";
  case range of
    NONE => ()
  | SOME range => (print ",\"range\":"; encRange encPosition range print);
  print "}")

fun encGoalState ({asms, goal}: goal_state) print = (
  print "{\"asms\":"; encArray encString asms print;
  print ",\"goal\":"; encString goal print;
  print "}")

(* `encRng` rather than a range encoder of its own: the byte offsets
   the walker reports mean nothing without the line table of the text
   they were measured against, and that is not in scope this early. *)
fun encSegment ({text, kind, name, ty}: LSPExtension.pp_segment) print = (
  print "{\"text\":"; encString text print;
  (* Only what this piece actually knows: a run of ordinary text is
     three empty strings otherwise, and the state is mostly ordinary
     text. *)
  if kind = "" then () else (print ",\"kind\":"; encString kind print);
  if name = "" then () else (print ",\"name\":"; encString name print);
  if ty = "" then () else (print ",\"ty\":"; encString ty print);
  print "}")

(* A step's measured cost.  `span` is a file byte range, so a client
   can put the number on the line that earned it; `goalsBefore` and
   `goalsAfter` say whether a slow step was slow in itself or was
   handed an exploded state. *)
fun encStepCost ({span, ms, goalsBefore, goalsAfter}
                   : LSPExtension.step_cost) print = (
  print "{\"ms\":"; encInt ms print;
  print ",\"goalsBefore\":"; encInt goalsBefore print;
  print ",\"goalsAfter\":"; encInt goalsAfter print;
  print ",\"span\":";
  (case span of
       NONE => print "null"
     | SOME (a, b) => (print "["; encInt a print; print ","; encInt b print;
                       print "]"));
  print "}")

fun encGoalStateResponse encRng
                         ({theorem, step, goals, pretty, context, note,
                           status, error, failedRange, failedCloseRange,
                           segments}
                            : goal_state_response) print = (
  print "{\"theorem\":"; encString theorem print;
  print ",\"step\":"; encInt step print;
  print ",\"goals\":"; encArray encGoalState goals print;
  print ",\"pretty\":"; encString pretty print;
  print ",\"context\":"; encArray encString context print;
  print ",\"note\":"; encOrNull encString note print;
  print ",\"status\":"; encString status print;
  print ",\"error\":"; encOrNull encString error print;
  (* Where the walk stopped, so a client can point at it rather than
     make the reader find it from the message. *)
  print ",\"failedRange\":"; encOrNull encRng failedRange print;
  (* And the paren closing what it points at, when there is one, so a
     client marks both ends of a branch rather than all of it. *)
  print ",\"failedCloseRange\":"; encOrNull encRng failedCloseRange print;
  print ",\"segments\":"; encArray encSegment segments print;
  (* What each step of this walk cost.  `costsRef` accumulates newest
     first, so reverse to proof order -- the same order `lastCosts`
     hands to the walker's other readers. *)
  print ",\"stepCosts\":";
  encArray encStepCost (List.rev (!LSPExtension.lastStepCosts)) print;
  print "}")

(* What `$/hol/declResults' answers: what a REPL would have printed
   for each top-level declaration the client's selection covers.

   `results' is in source order, one entry per declaration, holding
   that declaration's span (so a client can point back at it) and the
   `val name = value : type' lines it bound.  `omitted' counts the
   declarations dropped off the *front* when a selection covered more
   than the cap -- later declarations are the ones a reader asked
   about.  `tornStart' / `tornEnd' say the selection began or ended
   part-way through a declaration, which is the one thing a client
   cannot see for itself and the one thing that makes a short answer
   honest rather than quietly wrong. *)
type decl_results = {
  status     : string,
  results    : (range * string) list,
  omitted    : int,
  tornStart  : bool,
  tornEnd    : bool }

fun encBool b print = print (if b then "true" else "false")

fun encDeclResult encRng (rng, text) print = (
  print "{\"range\":"; encRng rng print;
  print ",\"text\":"; encString text print; print "}")

fun encDeclResults encRng ({status, results, omitted, tornStart,
                            tornEnd}: decl_results) print = (
  print "{\"status\":"; encString status print;
  print ",\"results\":"; encArray (encDeclResult encRng) results print;
  print ",\"omitted\":"; encInt omitted print;
  print ",\"tornStart\":"; encBool tornStart print;
  print ",\"tornEnd\":"; encBool tornEnd print;
  print "}")

(* Stream an in-memory buffer's declarations.  The parser pulls its
   input through a callback and we have the whole text in hand, so give
   it over in one chunk and nothing after that.  Errors are dropped: a
   buffer being edited is mildly invalid most of the time. *)
fun bufferDecs text = let
  val consumed = ref false
  fun read _ = if !consumed then "" else (consumed := true; text)
  fun errSink _ _ _ = ()
  val {parseDec, ...} =
    HOLSourceParser.parseSML "" read errSink HOLSourceParser.initialScope
  in parseDec end

(* ----------------------------------------------------------------
   What `$/eval' will not run.

   `inEvalContext' below brackets a chunk: the Context, the loaded
   module set and the namespace layer are captured before it runs and
   put back after, with the SML bindings deliberately carried forward
   so the thing still behaves like a REPL.  So a `Definition' typed
   into the prompt is undone, and that is a *semantic* guarantee where
   a list of forbidden constructs would be only a syntactic one -- a
   definition reached through an alias rolls back just the same.

   This list is for what the bracket cannot undo.  `load' and `use'
   bring in a theory, and loading one *seals* it -- that lives in
   `KernelSig', outside the Context, so restoring leaves the theory
   sealed while marking it unloaded, which is worse than not having
   rolled back at all.  `export_theory' writes files.  Those three are
   turned away; everything else runs and is rolled back.
   ---------------------------------------------------------------- *)

(* Comments and string literals blanked, length preserved.  Non-nested,
   so `(* (* load *) *)' leaves the inner text visible -- a refusal too
   many rather than one too few, and the message says what it matched. *)
fun blankNonCode s = let
  val n = String.size s
  val buf = CharArray.array (n, #" ")
  fun code i =
    if i >= n then ()
    else if i + 1 < n andalso String.sub (s, i) = #"(" andalso
            String.sub (s, i + 1) = #"*" then comment (i + 2)
    else if String.sub (s, i) = #"\"" then quoted (i + 1)
    else (CharArray.update (buf, i, String.sub (s, i)); code (i + 1))
  and comment i =
    if i >= n then ()
    else if i + 1 < n andalso String.sub (s, i) = #"*" andalso
            String.sub (s, i + 1) = #")" then code (i + 2)
    else comment (i + 1)
  and quoted i =
    if i >= n then ()
    else if String.sub (s, i) = #"\\" then quoted (i + 2)
    else if String.sub (s, i) = #"\"" then code (i + 1)
    else quoted (i + 1)
  in code 0; CharArray.vector buf end

(* The entry points whose effects outlive a Context restore. *)
val evalIrreversible = ["load", "use", "export_theory"]

fun irreversibleIn s = let
  val t = blankNonCode s
  val n = String.size t
  fun isIdChar c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"
  fun go i =
    if i >= n then NONE
    else if isIdChar (String.sub (t, i)) then let
      fun endOf j = if j < n andalso isIdChar (String.sub (t, j))
                    then endOf (j + 1) else j
      val j = endOf i
      val w = String.substring (t, i, j - i)
      in if List.exists (fn m => m = w) evalIrreversible then SOME w
         else go j
      end
    else go (i + 1)
  in go 0 end

fun evalRefusal code =
  Option.map
    (fn nm =>
       "`$/eval' runs its chunk in a world that is thrown away, and a \
       \call to `" ^ nm ^ "' is not something that world can throw: \
       \loading a theory seals it, and writing one leaves a file \
       \behind.  Name the dependency in the script -- `Ancestors', or \
       \a top-level `open' -- and the server will load it for the \
       \file.")
    (irreversibleIn code)

(* ----------------------------------------------------------------
   Stale ancestors.

   A dependency is consumed as a built artifact and loaded at most once
   per process, so a theory whose script has been edited since it was
   built goes on answering from the version that *was* built.  Nothing
   about that looks wrong -- names resolve, goals compute, proofs check
   -- they are simply about an older theory.  Having no symptom of its
   own is the whole hazard, so the point of this is to give it one.

   Reported rather than blocked, unlike a missing ancestor.  A missing
   one leaves nothing to elaborate against; a stale one elaborates
   perfectly well, and taking the editor away over an upstream edit the
   reader may not have finished making would cost more than it saves.

   The artifact's path is the one the loader actually used, recorded as
   the plan runs, so nothing here searches the load path or guesses at
   the `.hol/objs' indirection.  The script is its sibling; where there
   is none -- a core theory loaded from `sigobj' -- nothing is claimed,
   which leaves this looking at the files someone is likely to be
   editing.
   ---------------------------------------------------------------- *)
val loadedFrom : (string, string) Binarymap.dict ref =
  ref (Binarymap.mkDict String.compare)

(* Every file the loader uses, keyed by the module it belongs to.  The
   plan covers transitive dependencies too, so this ends up knowing
   where more theories came from than the header names.  A plan names
   files with path variables such as $(HOLDIR), or a project's own,
   which only the loader expands. *)
fun noteLoadedFrom path0 =
  let val path = holpathdb.subst_pathvars path0
  in
    loadedFrom :=
      Binarymap.insert (!loadedFrom, OS.Path.base (OS.Path.file path), path)
  end handle _ => ()

(* Holmake writes `d/fooTheory.uo' as `d/.hol/objs/fooTheory.uo' and
   presents it as if it were the former; the script is beside the
   former.  NONE for anything that is not a theory artifact. *)
fun scriptBeside path = let
  val dir = OS.Path.dir path
  val dir = if OS.Path.file dir = "objs" andalso
               OS.Path.file (OS.Path.dir dir) = ".hol"
            then OS.Path.dir (OS.Path.dir dir)
            else dir
  val stem = OS.Path.base (OS.Path.file path)
  in
    if String.isSuffix "Theory" stem andalso size stem > 6 then
      SOME (OS.Path.concat
              (dir, String.substring (stem, 0, size stem - 6) ^ "Script.sml"))
    else NONE
  end handle _ => NONE

(* Where a logical object path really is.  Holmake keeps a directory's
   objects in `.hol/objs', or under an artifact root, and presents them
   as if they sat beside the source, so the path the loader reports is
   the presented one and stat-ing it answers "absent" for every built
   directory.  Try the path as given -- an unmunged tree, or sigobj --
   then the munged one. *)
fun physicalArtifact path =
  (if OS.FileSys.access (path, []) then SOME path
   else case HFS_NameMunge.HOLtoFS path of
          SOME {fullfile, ...} =>
            if OS.FileSys.access (fullfile, []) then SOME fullfile else NONE
        | NONE => NONE)
  handle _ => NONE

(* Of the modules named, those whose script is newer than the artifact
   in use, with the script that says so.  Silent about anything it
   cannot see both halves of. *)
fun staleAncestors names = let
  fun newer (a, b) =
    Time.compare (OS.FileSys.modTime a, OS.FileSys.modTime b) = GREATER
  fun stale m =
    (case Binarymap.peek (!loadedFrom, m) of
       NONE => NONE
     | SOME logical =>
       (case (scriptBeside logical, physicalArtifact logical) of
          (SOME src, SOME art) =>
            if OS.FileSys.access (src, []) andalso newer (src, art)
            then SOME (m, src) else NONE
        | _ => NONE))
    handle _ => NONE
  in List.mapPartial stale names end

(* The label of a `Resume thm[label, smlname=x]' block.  The expander
   takes the first attribute carrying no `=' as the label and leaves
   the rest as proof kvals (`HOLSourceExpand.expandDec', the
   `HOLResume' case); an attribute list that opens with `smlname=x',
   or none at all, leaves the label empty -- and "" is a label like
   any other, which is why `resumeOf' is an option rather than a
   string that could be blank.

   Kept in step with the expander by hand, there being no export to
   share.  A disagreement names the subgoal the pool never reports
   under that name, and the goal looked up would be somebody else's. *)
fun resumeLabel (attrs: HOLSourceAST.kvals HOLSourceAST.attrs) =
  case (case attrs of NONE => [] | SOME v => #args (#attrs v)) of
      {key = (_, k), bind = NONE} :: _ => k
    | _ => ""

(* Given the buffer text and a cursor byte offset, return the enclosing
   `Theorem NAME[attrs]: … Proof … QED` block (also `Triviality`) as a
   `theorem_context`, or NONE if the cursor isn't inside one.  The
   declaration's start byte comes back with it: that is how the proof
   pool names a proof, and finding it here saves a second walk over the
   buffer.

   Drives HOLSourceParser over the current buffer text — same parser
   the compile uses — so keyword matching, attribute brackets, strings
   and comments are handled correctly.  parseDec streams decs one at a
   time; we bail on the first matching HOLTheoremDecl. *)
(* The byte just past the tactic of the theorem declared at `decStart`.
   The walker needs a cursor to walk to, and the end of the tactic is
   the whole proof -- which is what to walk when the question is where
   a proof that failed stopped working. *)
fun theoremTacEnd text decStart = let
  val parseDec = bufferDecs text
  fun loop () =
    case parseDec () of
        NONE => NONE
      | SOME (dec as HOLSourceAST.HOLTheoremDecl {tac, ...}) =>
        if #1 (HOLSourceAST.decSpan dec) = decStart
        then SOME (#2 (HOLSourceAST.expSpan tac))
        else loop ()
      (* A `Resume' body is a tactic proof like any other, and the
         pool reports it failing like any other, so it gets the same
         narrowing: without this the message stays on the whole
         declaration. *)
      | SOME (dec as HOLSourceAST.HOLResume {tac, ...}) =>
        if #1 (HOLSourceAST.decSpan dec) = decStart
        then SOME (#2 (HOLSourceAST.expSpan tac))
        else loop ()
      (* And a `Termination' body, which the pool reports under
         `<stem>_termination' at the declaration's own offset -- so
         `decStart' identifies the Definition and the tactic to walk is
         the one between `Termination' and `End'. *)
      | SOME (dec as HOLSourceAST.HOLDefinition {
                termination = SOME {tac, ...}, ...}) =>
        if #1 (HOLSourceAST.decSpan dec) = decStart
        then SOME (#2 (HOLSourceAST.expSpan tac))
        else loop ()
      | SOME _ => loop ()
  in loop () end
  handle _ => NONE

(* Where `Theorem nm' is declared in the buffer, if it is.  Only the
   first occurrence: that is the one whose proof-pool site is the bare
   name, which is the name a `Resume' of it refers to. *)
fun theoremDeclStart text nm = let
  val parseDec = bufferDecs text
  fun loop () =
    case parseDec () of
        NONE => NONE
      | SOME (dec as HOLSourceAST.HOLTheoremDecl {id = (_, n), ...}) =>
        if n = nm then SOME (#1 (HOLSourceAST.decSpan dec)) else loop ()
      | SOME _ => loop ()
  in loop () end
  handle _ => NONE

fun findEnclosingTheorem locate compileDone text cursor = let
  val parseDec = bufferDecs text
  fun loop () =
    case parseDec () of
      NONE => NONE
    | SOME (dec as HOLSourceAST.HOLTheoremDecl {
              id = (_, name), colon, tac,
              proof_ = SOME {proof_, ...}, qed_, stop, ...}) =>
        (* An in-progress Proof-QED block has `qed_ = NONE`; treat the
           dec's `stop` as the upper bound so the LSP can drive live
           goal-state while the user is still typing the tactic body
           (Slice G.1). *)
        let val upperBound = case qed_ of SOME q => q | NONE => stop in
        if proof_ <= cursor andalso cursor <= upperBound
        then let val (tacStart, tacEnd) = HOLSourceAST.expSpan tac
                 (* The declaration's own span, not the tactic's: a
                    tactic that does not parse has a span stopping
                    wherever the parser gave up, and callers asking
                    "where does this declaration end" would then place
                    the rest of it -- and any diagnostic in it -- in the
                    declaration below. *)
                 val decSpan = HOLSourceAST.decSpan dec
        in SOME (decSpan,
                 {name = name,
                  quote = String.substring (text, colon + 1,
                                            Int.max (0, proof_ - colon - 1)),
                  quoteStart = colon + 1,
                  tacText = String.substring (text, tacStart,
                                              Int.max (0, tacEnd - tacStart)),
                  tacStart = tacStart,
                  cursor = cursor,
                  compileDone = compileDone,
                  resumeOf = NONE,
                  terminationOf = NONE,
                  locate = locate})
        end
        else loop ()
        end
    (* `Resume thm[label]: tac QED'.  The same thing as the block
       above with the statement taken away: the goal this body
       discharges is the subgoal `thm' suspended under `label', which
       is recorded in the suspension store rather than written in the
       file.  `resumeOf' is what tells the hook to look it up. *)
    | SOME (dec as HOLSourceAST.HOLResume {
              resume_, id = (_, nm), attrs, colon, tac, qed_, stop}) =>
        let
          val (tacStart, tacEnd) = HOLSourceAST.expSpan tac
          (* There is no `Proof' keyword to open the body, so the
             colon does it.  Starting at the colon rather than at the
             first tactic is what makes a cursor parked just after it
             -- which is where a reader looks to ask "what am I
             proving?" -- land inside the block. *)
          val lower = case colon of SOME c => c | NONE => tacStart
          val upperBound = case qed_ of SOME q => q | NONE => stop
          val label = resumeLabel attrs
        in
          if lower <= cursor andalso cursor <= upperBound
          then SOME (HOLSourceAST.decSpan dec,
                     {(* The name `markerLib.resume' gives the proof
                         (`prove_named', markerLib.sml), so the walker
                         cache, the walker's diagnostics and the
                         pool's own entry all agree -- and none of
                         them collides with `Theorem thm'. *)
                      name = nm ^ "[" ^ label ^ "]",
                      quote = "",
                      (* The declaration's own start: `goalStateAtPos'
                         restores the last per-dec snapshot before
                         this byte, which is the Context the compile
                         had when it reached this `Resume' -- the
                         parent stashed, and any `Finalise' below not
                         yet run. *)
                      quoteStart = resume_,
                      tacText = String.substring (text, tacStart,
                                            Int.max (0, tacEnd - tacStart)),
                      tacStart = tacStart,
                      cursor = cursor,
                      compileDone = compileDone,
                      resumeOf = SOME {suspension = nm, label = label},
                      terminationOf = NONE,
                      locate = locate})
          else loop ()
        end
    (* `Definition foo: <eqns> Termination tac End'.  A third body
       whose goal is not written in the file: it is the termination
       obligation the definition principle derives from `<eqns>', which
       is what `terminationOf' tells the hook to go and build.

       The window opens at `Termination', the keyword standing in for
       `Proof', and closes at `End' -- or at the declaration's `stop'
       when the user has not typed `End' yet, exactly as a missing
       `QED' is handled above. *)
    | SOME (dec as HOLSourceAST.HOLDefinition {
              definition_, id = (_, stem), colon = SOME colon,
              termination = SOME {termination_, tac}, end_, stop, ...}) =>
        let
          val (tacStart, tacEnd) = HOLSourceAST.expSpan tac
          val upperBound = case end_ of SOME e => e | NONE => stop
        in
          if termination_ <= cursor andalso cursor <= upperBound
          then SOME (HOLSourceAST.decSpan dec,
                     {(* What `Defn.tc_obligation' calls the proof, and
                         therefore what the pool's site is and what the
                         census publishes.  No `Theorem' can collide
                         with it: a theorem of that name would have to
                         be declared, and then it is the same proof
                         under the same name twice, which `declOrds'
                         numbers. *)
                      name = stem ^ "_termination",
                      (* The equations: colon to `Termination', which is
                         precisely the slice the expander hands to
                         `located_qDefine' -- `parseQuoteBody' ends the
                         quote at that keyword. *)
                      quote = String.substring
                                (text, colon + 1,
                                 Int.max (0, termination_ - colon - 1)),
                      (* The declaration's own start, not the quote's:
                         `goalStateAtPos' restores the last snapshot
                         before this byte, and building the defn mints
                         the constant, which must not already be
                         there. *)
                      quoteStart = definition_,
                      tacText = String.substring
                                  (text, tacStart,
                                   Int.max (0, tacEnd - tacStart)),
                      tacStart = tacStart,
                      cursor = cursor,
                      compileDone = compileDone,
                      resumeOf = NONE,
                      terminationOf = SOME {stem = stem},
                      locate = locate})
          else loop ()
        end
    | SOME _ => loop ()
  in loop () end

(* SML identifier characters, for the three places that scan raw text:
   the `Datatype:' name scrape, completion's prefix, and
   `tacticBodyDecl'.  Not `HOLSourceParser''s own `isIdRest', which it
   does not export. *)
fun isIdentChar c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"

(* The identifiers `HOLSourceParser' treats as HOL keywords when they
   open a line (`identKind', and `colZero' for the position).  Kept in
   step with that list by hand, there being no export to share: a name
   missing here is a barrier `tacticBodyDecl' fails to see, which is
   how a scan runs past a declaration and pairs up a `Proof' that is
   not the one the edit is in.  `Datatype' is the one name the parser
   qualifies further -- it is a keyword only before a `:' -- and
   treating it as a barrier unconditionally is the safe direction. *)
val holKeywords =
    ["Datatype", "Type", "Overload", "Definition", "Theorem",
     "Triviality", "Quote", "Inductive", "CoInductive", "Proof", "QED",
     "Termination", "End", "Theory", "Ancestors", "Libs", "Resume",
     "Finalise"]

(* The declarations of a buffer, for `textDocument/documentSymbol'.

   Driven by the parser rather than by the last compile's `builtTrees':
   an outline is wanted most exactly when the file does not compile --
   its ancestors are missing, or it is halfway through an edit -- and
   `bufferDecs' needs neither a compile nor any HOL state.  It is also
   the only source that covers the whole file rather than the part the
   compile frontier has reached.

   `span' is the whole declaration and `selSpan' the name as written;
   LSP wants both, the second to highlight when you pick the symbol. *)
datatype symbol = Sym of {
  name: string,
  detail: string option,
  kind: int,
  span: int * int,
  selSpan: int * int,
  (* Set on a *child* that names a proof in its own right, which is
     how `declOrds' knows to count it.  Every top-level symbol is
     counted whether or not this is set -- a declaration's proof is
     named after the declaration -- so the flag exists for the one
     symbol that is neither: a `Definition's termination obligation,
     which sits among the labelled conjuncts, which are not proofs.
     A flag rather than a test on `detail', which is a human-facing
     string nobody should be parsing. *)
  proofSite: bool,
  children: symbol list }

(* LSP SymbolKind, the few we use. *)
val symModule = 2 and symMethod = 6 and symConstructor = 9
val symEnum = 10 and symInterface = 11 and symFunction = 12
val symVariable = 13 and symConstant = 14 and symStruct = 23
val symOperator = 25

(* A file with more declarations than this is pathological; the cap
   keeps a runaway parse off the request thread. *)
val maxSymbols = 2000

fun bufferSymbols text = let
  val parseDec = bufferDecs text
  val count = ref 0
  fun bump () = (count := !count + 1; !count <= maxSymbols)
  open HOLSourceAST
  (* `selSpan' given outright, for the one symbol whose name is not
     the source text at the ident's offset. *)
  fun mkSymSel {name, selSpan, detail, kind, span, proofSite, children} =
      if name = "" then NONE
      else SOME (Sym {name = name, detail = detail, kind = kind,
                      span = span, selSpan = selSpan,
                      proofSite = proofSite, children = children})
  (* `false' because `mkSym' builds top-level declaration symbols,
     which `declOrds' counts regardless; see the field's comment. *)
  fun mkSym {name = (p, nm), detail, kind, span, children} =
      if nm = "" then NONE   (* parse repair invents empty idents *)
      else mkSymSel {name = nm, selSpan = (p, p + size nm),
                     detail = detail, kind = kind, span = span,
                     proofSite = false, children = children}
  (* `[simp]', `[local]' and friends.  LSP's SymbolTag has only
     Deprecated, so an attribute cannot be structural; it goes in the
     detail line where a client will show it beside the name. *)
  fun attrsText render (attrs: 'a attrs) =
      case attrs of
        NONE => ""
      | SOME {attrs = {args, ...}, ...} =>
        (case List.mapPartial render args of
           [] => ""
         | ss => " [" ^ String.concatWith ", " ss ^ "]")
  fun kvalText ({key = (_, k), bind} : kvals) =
      SOME (case bind of
              NONE => k
            | SOME {vals, ...} =>
              k ^ " = " ^ String.concatWith "," (map #2 vals))
  fun identText ((_, s) : ident) = SOME s
  fun kw base attrs = SOME (base ^ attrsText kvalText attrs)
  fun kwI base attrs = SOME (base ^ attrsText identText attrs)
  (* Names bound by a `val' pattern.  Constructor positions are not
     bindings: `val SOME x = e' binds x, and `val h::t = e' binds h and
     t, so the head of an application and an infix operator are both
     skipped. *)
  fun patNames e acc = case e of
      Ident {id, ...} => id :: acc
    | Parens {exp, ...} => patNames exp acc
    | Typed {exp, ...} => patNames exp acc
    | Tuple {elems = {args, ...}, ...} => foldl (fn (a, c) => patNames a c) acc args
    | List {elems = {args, ...}, ...} => foldl (fn (a, c) => patNames a c) acc args
    | App (_, arg) => patNames arg acc
    | Infix {left, right, ...} => patNames left (patNames right acc)
    | Layered {id, pat, ...} => id :: patNames pat acc
    | _ => acc
  (* `fun f x y = ...': the name is the head of the clause's pattern. *)
  fun funName e = case e of
      Ident {id, ...} => SOME id
    | App (f, _) => funName f
    | Parens {exp, ...} => funName exp
    | Infix {id, ...} => SOME id
    | _ => NONE
  (* `Datatype:' carries no parsed identifier -- the names live in the
     quotation, which the expander hands to Datatype.Datatype unread.
     A QuoteLiteral is (file offset, raw slice), so scan the text for
     the identifier before each top-level `=' and keep its offset. *)
  fun quoteTypeNames qs = let
    fun literals [] acc = rev acc
      | literals (QuoteLiteral (i, s) :: r) acc = literals r ((i, s) :: acc)
      | literals (_ :: r) acc = literals r acc
    (* One declaration: its name is the leading identifier, and it
       counts only if this piece goes on to define something. *)
    fun nameOf (base, piece) = let
      val ss = Substring.full piece
      val trimmed = Substring.dropl Char.isSpace ss
      val lead = Substring.size ss - Substring.size trimmed
      val (nm, rest) = Substring.splitl isIdentChar trimmed
      in
        if Substring.isEmpty nm orelse not (Substring.isSubstring "=" rest)
        then NONE
        else SOME (base + lead, Substring.string nm)
      end
    fun namesIn (base, s) = let
      (* `String.fields' loses the offsets, so carry one along: each
         piece starts after the previous piece and its `;'. *)
      fun step (piece, (off, acc)) =
          (off + size piece + 1, nameOf (off, piece) :: acc)
      val pieces = String.fields (fn c => c = #";") s
      val (_, acc) = List.foldl step (base, []) pieces
      in List.mapPartial (fn x => x) (rev acc) end
    in List.concat (map namesIn (literals qs [])) end
  (* Labelled conjuncts of a Definition or Inductive appear in the
     source, so they can be children with honest spans; the generated
     names (foo_ind, foo_rules) cannot. *)
  fun labelNames qs =
      List.mapPartial
        (fn DefinitionLabel {label = SOME (HOLLabel {id, ...}), ...} => SOME id
          | _ => NONE) qs
  fun symsOf dec =
      if not (bump ()) then []
      else let
        val span = decSpan dec
        (* One symbol from an id, for the many shapes that differ only
           in what to call them. *)
        fun simple detail kind id =
            mklist {name = id, detail = SOME detail, kind = kind,
                    span = span, children = []}
        (* The `x and y and z' shapes.  Takes idents rather than the
           binding records: those differ per declaration kind, and SML
           has no row polymorphism, so each caller selects its own. *)
        fun simpleIds detail kind ids =
            List.mapPartial
              (fn id => mkSym {name = id, detail = SOME detail, kind = kind,
                               span = span, children = []})
              ids
        fun thmSym triv attrs id children =
            mklist {name = id,
                    detail = kw (if triv then "Triviality" else "Theorem")
                                attrs,
                    kind = symConstant, span = span, children = children}
      in case dec of
        HOLTheory {id, ...} => simple "Theory" symModule id
      | HOLTheoremDecl {triv, id, attrs, quote, ...} =>
          thmSym triv attrs id (childrenOf quote)
      | HOLSimpleThm {triv, id, attrs, ...} => thmSym triv attrs id []
      (* A `Termination' block is a proof, and the pool reports it under
         `<stem>_termination' -- the name `Defn.tc_obligation' gives
         it.  Without a symbol of that name the census does not have
         it, `proofStillDeclared' is false for it, and every verdict
         the pool reaches about it is dropped on the floor.

         A child rather than a sibling: the server emits `syms' without
         nesting them, so a top-level symbol whose range sits inside
         the `Definition's would be an overlapping sibling, which
         `DocumentSymbol' does not allow.  A child whose range is
         contained is exactly the shape it asks for, and the flat form
         names the parent in `containerName' anyway. *)
      | HOLDefinition {id = id as (_, stem), attrs, quote,
                       termination, stop, ...} => let
          val tcSym = case termination of
              NONE => []
            | SOME {termination_, ...} =>
              (case mkSymSel {
                      name = if stem = "" then "" else stem ^ "_termination",
                      selSpan = (termination_,
                                 termination_ + size "Termination"),
                      detail = SOME "Termination", kind = symConstant,
                      span = (termination_, stop), proofSite = true,
                      children = []} of
                 NONE => [] | SOME sym => [sym])
        in
          mklist {name = id, detail = kw "Definition" attrs,
                  kind = symFunction, span = span,
                  children = childrenOf quote @ tcSym}
        end
      | HOLInductiveDecl {co, id, quote, ...} =>
          mklist {name = id,
                  detail = SOME (if co then "CoInductive" else "Inductive"),
                  kind = symFunction, span = span,
                  children = childrenOf quote}
      | HOLDatatype {quote, ...} =>
          List.mapPartial
            (fn (p, nm) => mkSym {name = (p, nm), detail = SOME "Datatype",
                                  kind = symEnum, span = span, children = []})
            (quoteTypeNames quote)
      | HOLQuoteDecl {id, ...} => simple "Quote" symVariable id
      | HOLType {overload, id, attrs, ...} => let
          val nm = case id of UnquotedId i => i | QuotedId (p, s) => (p, s)
          in mklist {name = nm,
                     detail = kwI (if overload then "Overload" else "Type") attrs,
                     kind = if overload then symOperator else symStruct,
                     span = span, children = []}
          end
      (* `thm[label]', not the bare `thm'.  Every `Resume' of one
         theorem shares its name, so the bare form gave an outline of
         identically-named entries -- eighteen of them in CakeML's
         `type_e_subst' -- with no way to tell which subgoal each
         one discharges.

         It also decides what the pool calls the proof.  `decOrds'
         counts occurrences of a symbol's name to disambiguate a
         rebound one, so under the bare name each `Resume' read as
         another occurrence of the parent and the proof came back as
         `thm[label]#2'.  There is exactly one `thm[label]'.

         The name is synthesised, so `selSpan' has to be given: it
         runs from the identifier to the end of the attribute block,
         which is the `thm[label]' the reader sees.  `Resume thm [l]'
         with a space is legal, hence the attributes' own `stop'
         rather than the length of the name. *)
      | HOLResume {id = (p, nm), attrs, ...} =>
          (case mkSymSel {
                  name = if nm = "" then ""
                         else nm ^ "[" ^ resumeLabel attrs ^ "]",
                  selSpan = (p, case attrs of
                                    SOME {stop, ...} => stop
                                  | NONE => p + size nm),
                  detail = SOME "Resume", kind = symConstant,
                  span = span, proofSite = false, children = []} of
             NONE => [] | SOME sym => [sym])
      | HOLFinalise {id, ...} => simple "Finalise" symConstant id
      | DecVal {elems = {args, ...}, ...} =>
          List.concat (map (fn {pat, ...} =>
              List.mapPartial
                (fn id => mkSym {name = id, detail = SOME "val",
                                 kind = symVariable, span = span,
                                 children = []})
                (rev (patNames pat []))) args)
      | DecFun {fvalbind = {args, ...}, ...} =>
          List.mapPartial
            (fn [] => NONE
              | ({pat, ...} :: _) =>
                (case funName pat of
                   NONE => NONE
                 | SOME id => mkSym {name = id, detail = SOME "fun",
                                     kind = symFunction, span = span,
                                     children = []}))
            args
      | DecType {tybind = {args, ...}, ...} =>
          List.mapPartial
            (fn {tycon, ...} => mkSym {name = tycon, detail = SOME "type",
                                       kind = symStruct, span = span,
                                       children = []})
            args
      | DecDatatype {datbind = {args, ...}, ...} =>
          List.mapPartial
            (fn {tycon, rhs, ...} =>
                mkSym {name = tycon, detail = SOME "datatype", kind = symEnum,
                       span = span,
                       children = case rhs of
                           DatvalElems cs =>
                             List.mapPartial
                               (fn {id, ...} =>
                                   mkSym {name = id, detail = NONE,
                                          kind = symConstructor,
                                          span = idSpan id, children = []})
                               cs
                         | _ => []})
            args
      | DecException {elems = {args, ...}, ...} => let
          fun exnId (ExnNew {id, ...}) = id
            | exnId (ExnReplicate {id, ...}) = id
          in List.concat (map (simple "exception" symConstructor o exnId) args)
          end
      | DecStructure {elems = {args, ...}, ...} =>
          simpleIds "structure" symModule (map #id args)
      | DecSignature {elems = {args, ...}, ...} =>
          simpleIds "signature" symInterface (map #id args)
      | DecFunctor {elems = {args, ...}, ...} =>
          simpleIds "functor" symModule (map #id args)
      (* `local ... in ... end' is scoping, not structure: its
         declarations belong beside their neighbours. *)
      | DecLocal {dec1, dec2, ...} =>
          List.concat (map symsOf dec1) @ List.concat (map symsOf dec2)
      | DecExpansion {orig, ...} => symsOf orig
      | _ => [] end
  and mklist r = case mkSym r of NONE => [] | SOME s => [s]
  and childrenOf quote =
      List.mapPartial
        (fn id => mkSym {name = id, detail = NONE, kind = symMethod,
                         span = idSpan id, children = []})
        (labelNames quote)
  fun loop acc =
      if !count > maxSymbols then rev acc
      else case parseDec () of
             NONE => rev acc
           | SOME dec => loop (List.revAppend (symsOf dec, acc))
  in loop [] handle _ => [] end

(* The outline's declarations, each paired with the occurrence number
   of its name: the first `Theorem foo' is 1, a later rebound one is 2.

   One walk, two readers.  `compileForReport' wants the number, to tell
   the pool which occurrence a proof it is enqueuing belongs to;
   `finishPass' wants the qualified name, to tell the client which
   names the buffer still has.  The two lists are compared against each
   other, entry by entry, so they must be counted the same way -- hence
   one function rather than two that agree today. *)
(* Children count too, but only the ones marked `proofSite': a
   `Definition's termination obligation is a proof the pool reports on
   and the labelled conjuncts beside it are not.  Visited after their
   parent, which is where they are in the file -- the obligation starts
   at `Termination', inside the declaration whose name came first. *)
fun declOrds syms = let
  fun go [] _ acc = rev acc
    | go (Sym {name, span = (start, _), children, ...} :: rest)
         seen acc =
      let val n = 1 + getOpt (Binarymap.peek (seen, name), 0)
          val seen = Binarymap.insert (seen, name, n)
          val acc = (start, name, n) :: acc
          val sites = List.filter (fn Sym {proofSite, ...} => proofSite)
                                  children
          val (seen, acc) = countSites sites seen acc
      in go rest seen acc end
  and countSites [] seen acc = (seen, acc)
    | countSites (Sym {name, span = (start, _), ...} :: rest) seen acc =
      let val n = 1 + getOpt (Binarymap.peek (seen, name), 0)
      in countSites rest (Binarymap.insert (seen, name, n))
                    ((start, name, n) :: acc)
      end
  in go syms (Binarymap.mkDict String.compare) [] end

(* The modules a script names as its dependencies: the theories and
   libraries of its `Theory ... Ancestors ... Libs ...' header, plus the
   identifiers of any top-level `open' preceding the first real
   declaration (old-style scripts name their ancestors that way).  Each
   comes with the byte range of the name as written, so a load failure
   can be reported against the text that asked for it.  `Ancestors foo'
   loads the module `fooTheory'; `Libs bar' loads `bar'.

   Order is significant, and so are two further facts about the scope
   each name is resolved in, because one entry can be what makes the
   next one resolve (see `missingDeps'):

     - `opens' says whether the header brings the name into scope
       unqualified.  A `[qualified]' entry -- on the element or on its
       `Ancestors' / `Libs' keyword -- expands to `local open X in end'
       (`HOLSourceExpand.sml:635-642') and so contributes nothing to
       what follows it.
     - `bare' is the `Theory foo[bare]' attribute, which suppresses the
       implicit `open Parse bossLib boolLib HolKernel holTheory' that
       otherwise runs ahead of the declared list
       (`HOLSourceExpand.sml:681').  `header' distinguishes "not bare"
       from "no `Theory' header at all", where no such prefix exists
       either.

   `parseDec' streams, and we stop at the first declaration that is
   neither the header nor an `open', so this reads no further than the
   top of the file.

   `theory' is the name the header gives, with the byte range of the
   name as written: the one declaration whose failure the compile
   wants to be able to explain by itself. *)
fun headerModules text = let
  val parseDec = bufferDecs text
  val bare = ref false
  val sawHeader = ref false
  val theory = ref (NONE : (string * (int * int)) option)
  fun attrArgs (NONE: HOLSourceAST.kvals HOLSourceAST.attrs) = []
    | attrArgs (SOME v) = #args (#attrs v)
  fun hasKey k a =
      List.exists (fn ({key = (_, s), ...}: HOLSourceAST.kvals) => s = k)
                  (attrArgs a)
  fun named suffix opens ((p, nm): HOLSourceAST.ident) =
      {name = nm ^ suffix, pos = (p, p + size nm), opens = opens}
  fun entries suffix q es =
      map (fn {id, attrs} =>
              named suffix (not (q orelse hasKey "qualified" attrs)) id) es
  fun header (HOLSourceAST.HOLAncestors {elems, attrs, ...}) =
        entries "Theory" (hasKey "qualified" attrs) elems
    | header (HOLSourceAST.HOLLibs {elems, attrs, ...}) =
        entries "" (hasKey "qualified" attrs) elems
  fun loop acc =
    case parseDec () of
      NONE => rev acc
    | SOME (HOLSourceAST.HOLTheory {id = (p, nm), elems, attrs, ...}) => (
        sawHeader := true;
        bare := (!bare orelse hasKey "bare" attrs);
        if isSome (!theory) then () else theory := SOME (nm, (p, p + size nm));
        loop (List.revAppend (List.concat (map header elems), acc)))
    | SOME (HOLSourceAST.DecOpen {elems, ...}) =>
        loop (List.revAppend (map (named "" true) elems, acc))
    | SOME (HOLSourceAST.HOLLinePragmaWith _) => loop acc
    | SOME (HOLSourceAST.HOLFilePragmaWith _) => loop acc
    | SOME _ => rev acc
  val mods = loop [] handle _ => []
  in {bare = !bare, header = !sawHeader, theory = !theory, mods = mods} end

(* The structures a non-`bare' `Theory' header opens before anything the
   file declares; `HOLSourceExpand.sml:681' is the authority. *)
val implicitHeaderOpens =
    ["Parse", "bossLib", "boolLib", "HolKernel", "holTheory"]

(* `Meta.load' reports a module it cannot find or read by raising
   `Fail msg'; unwrap that, so a diagnostic reads as the message rather
   than as an exception constructor wrapped round it. *)
fun depExnMessage (Fail s) = s
  | depExnMessage e = exnMessage e

exception MalformedData

datatype req_id = Id of int | Str of string
datatype 'v result = Ok of 'v | Err of {code: int, message: string, data: 'v option}
datatype 'v message =
  Request of {id: req_id, method: string, params: 'v}
| Response of {id: req_id, result: 'v result}
| Notification of {method: string, params: 'v}

fun mkResponse id r = Response {id = id, result = r}
fun mkNotif method params = Notification {method = method, params = params}
fun mkErr code message = Err {code = code, message = message, data = NONE}

(* val ParseError = ~32700 *)
val InvalidRequest = ~32600
(* val MethodNotFound = ~32601 *)
val InvalidParams = ~32602
val InternalError = ~32603
(* val ServerErrorStart = ~32099 *)
(* val ServerErrorEnd = ~32000 *)
val ServerNotInitialized = ~32002
(* val UnknownErrorCode = ~32001 *)
(* val RequestCanceled = ~32800 *)
(* val ContentModified = ~32801 *)
(* val ServerCancelled = ~32802 *)
(* val RequestFailed = ~32803 *)

(* Column width a goal state is rendered at when the client does not
   say.  75 is what HOL's own goalstack printing uses. *)
val defaultGoalWidth = 75

val ErrorSeverity = 1
val WarnSeverity = 2
(* val InfoSeverity = 3 *)
(* val HintSeverity = 4 *)

datatype incremental = IncrNone | IncrChunk | IncrStream
datatype holdep_kind = HoldepNone | HoldepQuiet | HoldepList
datatype elab_on = ElabOnNone | ElabOnChange | ElabOnSave

local
  open JSONDecode JSON
  exception Invalid
in

val error = map3 (fn (code, message, data) => {code = code, message = message, data = data})
  (field "code" int, field "message" string, fieldO "data" raw)

val incr = ofRaw (fn jv =>
  case decode int jv of
    0 => IncrNone | 1 => IncrChunk | 2 => IncrStream
  | _ => raise JSONError (Invalid, jv))

val holdepKind = ofRaw (fn jv =>
  case decode int jv of
    0 => HoldepNone | 1 => HoldepQuiet | 2 => HoldepList
  | _ => raise JSONError (Invalid, jv))

val req_id = orElse (map Id int, map Str string)
val decMessage: JSON.value message decoder = ofRaw (fn jv =>
  case decode (fieldO "id" req_id) jv of
    NONE => Notification {
      method = decode (field "method" string) jv,
      params = decode (fieldD "params" raw NULL) jv}
  | SOME id => case decode (fieldO "method" string) jv of
    SOME method => Request {
      id = id, method = method,
      params = decode (fieldD "params" raw NULL) jv}
  | NONE => let
    val result = case decode (fieldO "error" error) jv of
      SOME e => Err e
    | NONE => Ok (decode (field "result" raw) jv )
    in Response {id = id, result = result} end)

val elabOn = ofRaw (fn jv =>
  case decode int jv of
    0 => ElabOnNone | 1 => ElabOnChange | 2 => ElabOnSave
  | _ => raise JSONError (Invalid, jv))

val position = tuple2 (field "line" int, field "character" int)
val range = tuple2 (field "start" position, field "end" position)

val textDocumentPositionParams =
  map2 (fn (uri, pos) => {uri = uri, pos = pos})
    (field "textDocument" (field "uri" string), field "position" position)

(* `$/hol/goalState': a position request plus the column width to
   render the goal state at.  Absent means `defaultGoalWidth', so a
   client that does not measure its pane gets what it always got. *)
val goalStateParams =
  map4 (fn (uri, pos, width, step) =>
           {uri = uri, pos = pos, width = width, step = step})
    (field "textDocument" (field "uri" string), field "position" position,
     fieldD "width" int defaultGoalWidth, fieldO "step" int)

(* `$/hol/declResults': a *range* rather than a position, because what
   the user indicated is what they want told back to them -- a bare
   cursor arrives as an empty range.  `width' is the pane's, as for
   `$/hol/goalState'. *)
val declResultsParams =
  map3 (fn (uri, rng, width) => {uri = uri, range = rng, width = width})
    (field "textDocument" (field "uri" string), field "range" range,
     fieldD "width" int defaultGoalWidth)

(* `$/hol/tryTactic': the goal-state request plus a candidate to apply
   at it, and what that probe may spend.  `budgetMs' 0 means the
   server's own: a model's candidate can loop, and what a speculative
   probe may cost is not what a goals pane following a cursor may. *)
val tryTacticParams =
  map2 (fn ((uri, pos, width, step), (tactic, budgetMs)) =>
           {uri = uri, pos = pos, width = width, step = step,
            tactic = tactic, budgetMs = budgetMs})
    (tuple4 (field "textDocument" (field "uri" string),
             field "position" position,
             fieldD "width" int defaultGoalWidth,
             fieldO "step" int),
     tuple2 (field "tactic" string, fieldD "budgetMs" int 0))

(* One diagnostic's `code', and only that.  Tolerant of anything that
   is not a string -- the protocol allows an integer code, and a
   diagnostic the client carried over from some other source is not
   this server's to understand -- because a single odd entry must not
   cost the whole request its actions. *)
val diagCode = ofRaw (fn jv =>
  case decode (fieldO "code" raw) jv of
      SOME (JSON.STRING s) => SOME s
    | _ => NONE)

(* `textDocument/codeAction'.  The range is not read: every action this
   server offers changes a server setting rather than the text, so what
   decides is which coded diagnostic the client is standing on, not
   where in the line it stands.  `uri' travels so the command can name
   the file whose goals want recomputing. *)
val codeActionParams =
  map2 (fn (uri, codes) =>
           {uri = uri, codes = List.mapPartial (fn c => c) codes})
    (field "textDocument" (field "uri" string),
     fieldD "context"
       (fieldD "diagnostics" (array diagCode) []) [])

(* `workspace/executeCommand'.  Arguments stay raw: each command reads
   its own, and there is no shape they share. *)
val executeCommandParams =
  map2 (fn (command, arguments) => {command = command, arguments = arguments})
    (field "command" string, fieldD "arguments" (array raw) [])

val workspaceSymbolParams = field "query" string

(* Each selector as the user typed it, quoting and all -- reading that
   is `dbSearch's job, so that the same thing typed into two clients
   asks the same question.  A default limit because the database is
   large and a bare `'arithmetic'` is a plausible thing to ask.

   A client with one input box rather than a prompt per selector sends
   `query' instead, and the split happens here so that one box means
   the same thing wherever it is: a quoted run is one selector, and
   everything left over, taken together, is one term pattern.  That is
   the only split that does not cut `x + y = y + x' into five -- a
   theory or a name has no spaces in it and a pattern usually does. *)
fun splitQuery q = let
  val n = String.size q
  fun trim s = let
    val cs = Substring.dropr Char.isSpace (Substring.dropl Char.isSpace
                                             (Substring.full s))
    in Substring.string cs end
  fun flush (bare, acc) =
    case trim (String.concat (List.rev bare)) of
        "" => acc
      | p => p :: acc
  (* `bare' collects the unquoted text; `acc' the quoted selectors,
     both reversed until the end. *)
  fun scan (i, bare, acc) =
    if i >= n then List.rev (flush (bare, acc))
    else let val c = String.sub (q, i) in
      if c = #"'" orelse c = #"\"" then
        case CharVector.findi (fn (j, c') => j > i andalso c' = c) q of
            NONE => scan (i + 1, str c :: bare, acc)
          | SOME (j, _) =>
            scan (j + 1, bare, String.substring (q, i, j - i + 1) :: acc)
      else scan (i + 1, str c :: bare, acc)
    end
  in scan (0, [], []) end

(* `textDocument' and `position' say where the answers are going: the
   script the search was made from, and the point a name would be
   written at.  Both optional, a client with no script to write into
   having nothing to say here -- and a hit is then described the way it
   has to be described when nothing is known about the destination.
   `position' without a `textDocument' is not a place and is dropped. *)
val searchParams = map4 (fn (sels, query, (limit, width), origin) =>
    {selectors = sels @ (case query of NONE => [] | SOME q => splitQuery q),
     limit = limit, width = width,
     origin = case origin of
                (NONE, _) => NONE
              | (SOME uri, pos) => SOME {uri = uri, pos = pos}})
  (fieldD "selectors" (array string) [], fieldO "query" string,
   tuple2 (fieldD "limit" int 100, fieldO "width" int),
   tuple2 (fieldO "textDocument" (field "uri" string),
           fieldO "position" position))

val cancelParams = field "id" req_id

(* `position' is where in the file to evaluate: absent means after the
   file's last compiled declaration, which is all a client that does
   not track a cursor can mean. *)
val evalParams = map4 (fn (uri, code, incr, (holdep, position)) =>
    {uri = uri, code = code, incr = incr, holdep = holdep,
     position = position})
  (field "uri" string, field "code" string, fieldD "incr" incr IncrNone,
    tuple2 (fieldD "holdep" holdepKind HoldepQuiet,
            fieldO "position" position))

val textDocumentParams = field "textDocument" (
  map3 (fn (uri, version, text) => {uri = uri, version = version, text = text})
    (field "uri" string, field "version" int, field "text" string))

val versionedTextId = tuple2 (field "uri" string, field "version" int)

val changeEvent = map2 (fn (range, text) => {range = range, text = text})
  (fieldO "range" range, field "text" string)

val didChangeParams =
  map2 (fn ((uri, version), changes) => {uri = uri, version = version, changes = changes})
    (field "textDocument" versionedTextId, field "contentChanges" (array changeEvent))

val textDocumentId = field "textDocument" (field "uri" string)

end

fun encReqId (Id id) = encInt id
  | encReqId (Str s) = encString s

fun encMessage (Request {id, method, params: encode}) print = (
    print "{\"jsonrpc\":\"2.0\",\"id\":"; encReqId id print;
    print ",\"method\":"; encString method print;
    print ",\"params\":"; params print; print "}")
  | encMessage (Response {id, result}) print = (
    print "{\"jsonrpc\":\"2.0\",\"id\":"; encReqId id print;
    case result of
      Ok r => (print ",\"result\":"; r print)
    | Err {code, message, data} => (
      print ",\"error\":{\"code\":"; encInt code print;
      print ",\"message\":"; encString message print;
      case data of NONE => () | SOME data => (print ",\"data\":"; data print);
      print "}");
    print "}")
  | encMessage (Notification {method, params}) print = (
    print "{\"jsonrpc\":\"2.0\",\"method\":"; encString method print;
    print ",\"params\":"; params print; print "}")

structure Channel: sig
type 'a sender
type 'a receiver
exception Disconnected
val channel: unit -> 'a sender * 'a receiver
val send: 'a sender -> 'a -> unit
val closeSender: 'a sender -> exn option -> unit
val recv: 'a receiver -> 'a
end = struct

exception Disconnected
(* One condition variable serves both ends, so every wake-up must be a
   broadcast rather than a signal.  With more than one sender -- which
   the proof pool introduced, its workers announcing outcomes from their
   own threads while the compile thread also sends -- `signal` can hand
   the wake-up to the *other* sender instead of the receiver: that sender
   sees the slot still Full, waits again, and the signal is consumed with
   the receiver never woken.  Nobody signals after that.  Broadcasting
   makes each waiter re-test its own predicate, which the loops below
   already do. *)
datatype 'a slot = Empty | Full of 'a | Disconn of exn option
type 'a sender = ConditionVar.conditionVar * Mutex.mutex * 'a slot ref
type 'a receiver = 'a sender

fun channel () = let
  val x = (ConditionVar.conditionVar (), Mutex.mutex (), ref Empty)
  in (x, x) end

(* All three take the lock through `Multithreading.synchronized`, which
   unlocks on the way out however the body leaves -- returning, raising,
   or being interrupted.  Hand-rolled, each of these leaked the mutex on
   its two `Disconn` arms, and that is not a tidiness point: the main
   loop's `recv` raises `Disconnected` when the client goes, so it left
   the mutex held and the next `recv` deadlocked on a mutex its own
   thread owned, which is exactly how a closed editor window left a
   `bin/hol` sitting on a heap for ever.  The same leak on `send`'s
   `Full` arm silences the server permanently when a `$/cancelRequest`
   interrupts a job thread that is waiting to write.

   The broadcast now happens inside the lock, which is the ordinary
   shape; a woken waiter may block for the few instructions until
   `synchronized` unlocks.  The choice of broadcast over signal is
   unaffected -- see the note above. *)
fun send (cvar, mutex, r) v =
  Multithreading.synchronized "Channel.send" mutex (fn () => let
    fun loop () =
      case !r of
        Disconn (SOME e) => PolyML.Exception.reraise e
      | Disconn NONE => raise Disconnected
      | Empty => (r := Full v; ConditionVar.broadcast cvar)
      | Full _ => (ConditionVar.wait (cvar, mutex); loop ())
    in loop () end)

fun closeSender (cvar, mutex, r) e =
  Multithreading.synchronized "Channel.closeSender" mutex (fn () => let
    fun loop () =
      case !r of
        Disconn (SOME e) => PolyML.Exception.reraise e
      | Disconn NONE => raise Disconnected
      | Full _ => (ConditionVar.wait (cvar, mutex); loop ())
      | _ => (r := Disconn e; ConditionVar.broadcast cvar)
    in loop () end)

fun recv (cvar, mutex, r) =
  Multithreading.synchronized "Channel.recv" mutex (fn () => let
    fun loop () =
      case !r of
        Disconn (SOME e) => PolyML.Exception.reraise e
      | Disconn NONE => raise Disconnected
      | Full v => (r := Empty; ConditionVar.broadcast cvar; v)
      | Empty => (ConditionVar.wait (cvar, mutex); loop ())
    in loop () end)

end

type connection = {recv: unit -> JSON.value message,
                   send: encode message -> unit,
                   drain: unit -> unit}

(* Hijack the real stdOut for our JSON-RPC frames, and re-point
   TextIO.stdOut at TextIO.stdErr so anything that writes via
   TextIO.stdOut -- `print' at top level in a HOL script, a compiler
   error message, a HOL_MESG -- cannot corrupt the wire.

   Separate from `stdioConnection' because it has to happen first.
   `tools-poly/hol.ML' compiles the server's startup files before it
   calls `start', and a diagnostic from one of those went to stdout,
   where the framing ate it: the user got "server exited" and no
   reason.  Claiming the wire before anything else runs puts every
   such message on stderr, whoever writes it.  Idempotent, so a caller
   that does not claim it still gets the wire from here. *)
val wireOut : TextIO.StreamIO.outstream option ref = ref NONE
fun claimStdout () =
  case !wireOut of
      SOME out => out
    | NONE => let val out = TextIO.getOutstream TextIO.stdOut
              in
                TextIO.setOutstream (TextIO.stdOut,
                                     TextIO.getOutstream TextIO.stdErr);
                wireOut := SOME out;
                out
              end

fun stdioConnection (): connection = let
  val recv = let
    val (send, recv) = Channel.channel ()
    fun readHeaders sz =
      case TextIO.inputLine TextIO.stdIn of
        NONE => NONE
      | SOME line =>
        case String.fields (fn x => x = #":") line of
          ["\r\n"] => (case sz of SOME n => SOME n | NONE => raise MalformedData)
        | ["Content-Length", n] => ((
          if String.sub(n, 0) = #" " andalso String.substring(n, size n - 2, 2) = "\r\n" then
            case Int.fromString (String.substring (n, 1, size n - 3)) of
              SOME n => readHeaders (SOME n)
            | NONE => raise MalformedData
          else raise MalformedData)
          handle Subscript => raise MalformedData)
        | _ => readHeaders sz
    fun loop () =
      case readHeaders NONE of
        NONE => ()
      | SOME size => let
        val inp = TextIO.inputN (TextIO.stdIn, size)
        val msg = JSONDecode.decodeString decMessage inp
        in Channel.send send msg; loop () end
    fun readerThread () =
      (loop (); Channel.closeSender send NONE)
      handle e => (Channel.closeSender send (SOME e); PolyML.Exception.reraise e)
    val _ = Thread.fork (readerThread, [])
    in fn () => Channel.recv recv end

  val lspOut = claimStdout ()
  (* Frames go out on a thread of their own, so a `send' that returns
     says only that the writer has been handed the message -- not that
     any of it has reached the client.  Everywhere but one place that
     is exactly right.  The exception is a process about to die: a
     frame still held by a thread that will never run again is the same
     as a frame never sent, and the `atExit' notice below is worth
     nothing if it goes that way.  `drain' is how that one caller waits
     for the writer to finish what it has been given.

     `owed' is what the writer has taken on and not yet flushed.  It is
     bumped by `send' before the handoff and dropped by the writer
     after the flush -- on the failure arm too, or a message the
     encoder choked on would be owed for ever.  It floors at zero so
     that a drop with no matching bump (a `recv' that raised, which the
     same handler covers) cannot leave `drain' waiting on a debt that
     will never be paid. *)
  val wlock = Mutex.mutex ()
  val wcond = ConditionVar.conditionVar ()
  val owed = ref 0
  fun owe d = Multithreading.synchronized "Conn.owed" wlock (fn () => (
        owed := Int.max (0, !owed + d); ConditionVar.broadcast wcond))
  (* Bounded, and deliberately: a client that has stopped reading
     wedges the writer, and an exit must not become a hang because of
     it.  The deadline is tested here rather than read off
     `waitUntil's result, which keeps this correct whichever way that
     flag runs. *)
  fun drain () = Multithreading.synchronized "Conn.drain" wlock (fn () => let
    val deadline = Time.+ (Time.now (), Time.fromMilliseconds 2000)
    fun loop () =
      if !owed <= 0 then ()
      else if Time.>= (Time.now (), deadline) then ()
      else (ConditionVar.waitUntil (wcond, wlock, deadline); loop ())
    in loop () end)
  val send = let
    val (send, recv) = Channel.channel ()
    (* The recursive call sits outside the handler, so the loop is a
       tail call and does not stack a handler frame per message. *)
    fun writerThread () = ((let
      val msg: encode message = Channel.recv recv
      val buf = ref []
      val () = encMessage msg (fn s => buf := s :: !buf)
      fun write (n, a :: buf, acc) = write (n + size a, buf, a :: acc)
        | write (n, [], acc) =
          TextIO.StreamIO.output (lspOut,
            String.concat ("Content-Length: " :: Int.toString n :: "\r\n\r\n" :: acc))
      in write (0, !buf, []); TextIO.StreamIO.flushOut lspOut; owe ~1 end
       (* An encode-time exception must not kill the writer: the
          channel would stay Full and every send would hang. *)
       handle e => (
         TextIO.output (TextIO.stdErr,
           "[LSP-writer] dropping message; encode raised: " ^ exnMessage e ^ "\n");
         TextIO.flushOut TextIO.stdErr;
         owe ~1));
      writerThread ())
    val _ = Thread.fork (writerThread, [])
    in fn v => (owe 1; Channel.send send v) end
  in {send = send, recv = recv, drain = drain} end

exception ProtocolError

(* Which HOL this server actually is.  Two answers, and they can
   differ, which is the whole reason for saying both: `server.ML` is
   baked into `bin/hol` by polyc, but the walker, the goal-state driver
   and the rest are `QUse.use`d from `Systeml.HOLDIR` when the server
   starts.  A binary can therefore be older than the code it runs, and
   quoting one hash would be worse than quoting none.

   `builtFrom` is a `val`, so Poly evaluates it while polyc is
   compiling this file and freezes the answer into the executable.
   `sourcesNow` is a `fun`, so it runs at startup and describes the
   tree the run-time sources are being read from. *)
local
  fun gitOut args = let
    val tmp = OS.FileSys.tmpName ()
    val cmd = "git -C \"" ^ Systeml.HOLDIR ^ "\" " ^ args
              ^ " > \"" ^ tmp ^ "\" 2>/dev/null"
    val ok = OS.Process.isSuccess (OS.Process.system cmd)
    val out = if not ok then ""
              else (let val is = TextIO.openIn tmp
                        val s = TextIO.inputAll is
                    in TextIO.closeIn is; s end handle _ => "")
    val () = (OS.FileSys.remove tmp handle _ => ())
  in
    Substring.string (Substring.dropr Char.isSpace (Substring.full out))
  end handle _ => ""
in
  (* "abc1234" or "abc1234-dirty"; "" when this is not a git checkout,
     which is the release-tarball case and not an error. *)
  fun gitStamp () =
    case gitOut "rev-parse --short HEAD" of
        "" => ""
      | sha => if gitOut "status --porcelain --untracked-files=no" = ""
               then sha else sha ^ "-dirty"
end
val builtFrom = gitStamp ()

(* `sourcesNow' off the handshake.  The sha half is a ref read; the
   `-dirty' half is `git status' walking the work tree, which on a
   tree a build has just rewritten measured 1.4-3.7s here -- and
   0.03-0.15s for every caller after, the first one having left a
   refreshed index behind.  Either way it is not work to do between
   receiving `initialize' and answering it, which is where it sat:
   `initialize' is the one request that timed out when the protocol
   suite, which starts ~300 servers, ran beside a parallel build on
   2026-11-17.

   So compute it on its own thread, started by `beginStamp' before the
   init files load -- ~0.4s to hide behind -- and collect here.
   `sourcesNow' starts it itself if nobody did, so a path that forgets
   is slow rather than wrong, and gives up after 20s rather than
   blocking the handshake for ever: `unknown' in a field nothing reads
   but a log beats a server that never answers.  Interrupts are
   deferred on that thread for the same reason -- a client interrupt
   landing in the middle of `git' must not leave the answer unpublished. *)
local
  val cell : string option ref = ref NONE
  val started = ref false
  val slock = Mutex.mutex ()
  val scond = ConditionVar.conditionVar ()
  fun publish s =
    Multithreading.synchronized "stamp.publish" slock (fn () => (
      cell := SOME s; ConditionVar.broadcast scond))
  fun compute () = publish (gitStamp () handle _ => "")
in
  fun beginStamp () = let
    val fresh = Multithreading.synchronized "stamp.begin" slock (fn () =>
                  (not (!started)) before (started := true))
  in
    if not fresh then ()
    else (ignore (Thread.fork
                    (compute, [Thread.InterruptState Thread.InterruptDefer]))
          handle _ => compute ())
  end
  (* The deadline is tested here rather than read off `waitUntil's
     result, which keeps this correct whichever way that flag runs --
     same reasoning as `Conn.drain' above. *)
  fun sourcesNow () = let
    val () = beginStamp ()
    val deadline = Time.now () + Time.fromSeconds 20
  in
    Multithreading.synchronized "stamp.collect" slock (fn () => let
      fun loop () =
        case !cell of
            SOME s => s
          | NONE => if Time.>= (Time.now (), deadline) then ""
                    else (ConditionVar.waitUntil (scond, slock, deadline);
                          loop ())
    in loop () end)
  end
end

fun encBuildInfo print = let
  val now = sourcesNow ()
  fun str s = encString (if s = "" then "unknown" else s) print
in
  print "{\"name\":\"HOL4\",\"version\":"; str builtFrom;
  (* Non-standard, and ignored by clients that do not know it -- but
     `eglot-events-buffer` prints the whole reply, which is the point:
     a log can then say which HOL produced it. *)
  print ",\"builtFrom\":"; str builtFrom;
  print ",\"sources\":"; str now;
  print ",\"holdir\":"; encString Systeml.HOLDIR print;
  print "}"
end

fun initialize ({send, recv, ...}:connection) capabilitiesFor = let
  fun init () =
    case recv () of
      Request {method = "initialize", id, params} => (id, params)
    | Request {id, ...} => (
      send (mkResponse id (mkErr ServerNotInitialized "expected initialize request"));
      init ())
    | Notification {method = "exit", ...} => raise ProtocolError
    | Notification _ => init ()
    | _ => raise ProtocolError
  val (id, params) = init ()
  val _ = send (mkResponse id (Ok (fn print => (
    print "{\"capabilities\":"; print (capabilitiesFor params);
    print ",\"serverInfo\":"; encBuildInfo print;
    print "}"))))
  val _ = case recv () of
    Notification {method = "initialized", ...} => ()
  | _ => raise ProtocolError
  in params end

fun encPosLC lines = encPosition o getLineCol lines
val encRangeLC = encRange o encPosLC
fun locToRange ({startPosition,endPosition,...}:PolyML.location) =
  (FixedInt.toInt startPosition, FixedInt.toInt endPosition)
(* fun encLocLC lines = encRangeLC lines o locToRange *)

(* DocumentSymbol: hierarchical, with `children' and `detail' omitted
   when empty so the wire form stays the shape clients expect. *)
fun encDocumentSymbol lines (Sym {name, detail, kind, span, selSpan,
                                  children, ...}) print = (
    print "{\"name\":"; encString name print;
    (case detail of
       NONE => ()
     | SOME d => (print ",\"detail\":"; encString d print));
    print ",\"kind\":"; encInt kind print;
    print ",\"range\":"; encRangeLC lines span print;
    print ",\"selectionRange\":"; encRangeLC lines selSpan print;
    (case children of
       [] => ()
     | cs => (print ",\"children\":";
              encArray (encDocumentSymbol lines) cs print));
    print "}")

(* SymbolInformation: the flat form, for a client that does not
   advertise hierarchical support, and the only form `workspace/symbol'
   has. *)
fun encSymbolInformation uri lines container (Sym {name, kind, span, ...})
                         print = (
    print "{\"name\":"; encString name print;
    print ",\"kind\":"; encInt kind print;
    (case container of
       NONE => ()
     | SOME c => (print ",\"containerName\":"; encString c print));
    print ",\"location\":{\"uri\":"; encString uri print;
    print ",\"range\":"; encRangeLC lines span print;
    print "}}")

(* Flatten for the same reason: `containerName' is how the flat form
   says what a child belonged to. *)
fun flatSymbols syms = let
  fun go parent (sym as Sym {name, children, ...}) acc =
      List.foldl (fn (c, a) => go (SOME name) c a)
                 ((parent, sym) :: acc) children
  in rev (List.foldl (fn (s, a) => go NONE s a) [] syms) end

fun encPretty textWidth pp print = let
  fun print' s = encStringContents s print
  in print "\""; PolyML.prettyPrint (print', textWidth) pp; print "\"" end

fun encDArray encode ls print = case DArray.size ls of
    0 => print "[]"
  | n => let
    fun inner i = if i < n then
      (print ","; encode (DArray.sub (ls, i)) print; inner (i+1))
    else print "]"
    in print "["; encode (DArray.sub (ls, 0)) print; inner 1 end

fun lastIndexOf c s = let
  fun go i = if i = 0 then ~1 else case i - 1 of i' =>
    if c = String.sub (s, i') then i' else go i'
  in go (String.size s) end

(* A file name with its extension removed, or the whole of it when
   there is none.  `lastIndexOf` answers ~1 for absent, and
   `String.extract (s, 0, SOME ~1)` raises `Subscript`: Poly names the
   compile unit it is being fed "", so hovering an identifier declared
   in a script that has not been built yet -- a new file, before its
   first save -- asked for the stem of "" and killed the request. *)
fun fileStem name =
  case lastIndexOf #"." name of
      ~1 => name
    | i => String.extract (name, 0, SOME i)

fun splitOn c s = let
  fun loop i j out =
    if i = 0 then String.substring (s, i, j - i) :: out
    else case i - 1 of i' =>
      if c = String.sub (s, i')
      then loop i' i' (String.substring (s, i, j - i) :: out)
      else loop i' j out
  in case String.size s of sz => loop sz sz [] end

(* `extend_path_with_includes` reads `getDir()`'s Holmakefile and
   blindly appends its INCLUDES to `Meta.loadPath` with no dedup
   against existing entries.  Cache each canonical dir we've
   already walked so per-didOpen calls don't grow the load path
   linearly in the number of opened files. *)
val walkedDirs : string Binaryset.set ref =
  ref (Binaryset.empty String.compare)

(* The chdir is process-wide, and so visible to a compile running on
   another thread for as long as the INCLUDES closure takes to walk.
   It cannot simply be dropped: `extend_path_with_includes' seeds its
   worklist from `getDir()', and the Holmakefile parse below it chdirs
   per directory anyway, because INCLUDES may use `$(wildcard ...)',
   which globs the process cwd.  In practice this runs once per
   server, at the first didOpen, before any compile has started: one
   server serves one script. *)
fun walkIncludesFrom dir = let
  val abs = OS.Path.mkAbsolute {path = dir, relativeTo = OS.FileSys.getDir()}
             handle _ => dir
in
  if Binaryset.member (!walkedDirs, abs) then ()
  else let
    val saved = OS.FileSys.getDir()
    fun restore () = OS.FileSys.chDir saved handle _ => ()
  in
    (OS.FileSys.chDir dir;
     ReadHMF.extend_path_with_includes
       {verbosity = 0, lpref = Meta.loadPath};
     walkedDirs := Binaryset.add (!walkedDirs, abs);
     restore ())
    handle _ => restore ()
  end
end

fun uriToPath uri =
  if String.isPrefix "file://" uri
  then SOME (String.extract (uri, 7, NONE)) else NONE

(* Optional Poly/ML source checkout for resolving Basis declarations.
   This must be read at server startup, not frozen into `bin/hol'. *)
fun polymlSrc () =
    case OS.Process.getEnv "HOL_LSP_POLYML_SRC" of
        NONE => NONE
      | SOME "" => NONE
      | SOME d =>
        SOME (OS.Path.mkCanonical
                (OS.Path.mkAbsolute {path = d,
                                     relativeTo = OS.FileSys.getDir ()}))
        handle _ => NONE

(* The `basis/<file>' tail of a path that has one. *)
fun basisTail path = let
  val (_, tail) = Substring.position "basis/" (Substring.full path)
  in if Substring.isEmpty tail then NONE
     else SOME (Substring.string tail) end

(* Poly/ML records source paths relative to their compilation roots.
   Resolve HOL paths against the installation and Basis paths against
   the optional Poly/ML checkout. *)
fun absolutePath path =
  if OS.Path.isAbsolute path then SOME path
  else
    let
      fun under base p =
        let
          val q = OS.Path.mkCanonical
                    (OS.Path.mkAbsolute {path = p, relativeTo = base})
        in
          if OS.FileSys.access (q, []) then SOME q else NONE
        end
        handle _ => NONE
      fun first [] = NONE
        | first ((b, p) :: bs) =
          (case under b p of SOME q => SOME q | NONE => first bs)
      val holBases = [OS.Path.concat (Systeml.HOLDIR, "tools-poly"),
                      Systeml.HOLDIR,
                      OS.FileSys.getDir ()]
      (* Poly/ML paths may be relative to the checkout or a build directory. *)
      val polyBases =
        case polymlSrc () of
          NONE => []
        | SOME d =>
          (d, path) ::
          (case basisTail path of NONE => [] | SOME t => [(d, t)])
    in
      first (map (fn b => (b, path)) holBases @ polyBases)
    end

fun pathToUri path =
  if String.isPrefix "file://" path then SOME path
  else Option.map (fn p => "file://" ^ p) (absolutePath path)

(* Warn about unusable or version-mismatched Poly/ML sources. *)
local
  (* Extract the first dotted version number from an AC_INIT line. *)
  fun dottedNumber s = let
    fun part c = Char.isDigit c orelse c = #"."
    fun ok t = Char.isDigit (String.sub (t, 0)) andalso
               String.isSubstring "." t
    in List.find ok (String.tokens (not o part) s) end
  fun acInitVersion dir = let
    val f = TextIO.openIn (OS.Path.concat (dir, "configure.ac"))
    fun look 0 = NONE
      | look n =
        case TextIO.inputLine f of
            NONE => NONE
          | SOME l => if String.isSubstring "AC_INIT" l
                      then dottedNumber l else look (n - 1)
    val out = look 100 handle _ => NONE
    in TextIO.closeIn f; out end
    handle _ => NONE
  fun runningVersion () =
    case String.tokens Char.isSpace PolyML.Compiler.compilerVersion of
        v :: _ => SOME v
      | [] => NONE
in
fun polymlSrcComplaint () =
    case polymlSrc () of
        NONE => NONE
      | SOME d => let
          val what = "HOL_LSP_POLYML_SRC=" ^ d
          val stays = "; Basis declarations keep answering no definition"
          fun isDir p = OS.FileSys.isDir p handle _ => false
        in
          if not (isDir d) then SOME (what ^ ": not a directory" ^ stays)
          else if not (isDir (OS.Path.concat (d, "basis"))) then
            SOME (what ^ ": no `basis' subdirectory, so this is not a \
                  \Poly/ML source tree" ^ stays)
          else
            case (acInitVersion d, runningVersion ()) of
                (SOME src, SOME running) =>
                if src = running then NONE
                else SOME (what ^ ": Poly/ML " ^ src ^ ", but this \
                           \server runs on " ^ running ^ "; a Basis \
                           \jump will land on the right file at the \
                           \wrong line")
              | _ => NONE
        end
end

(* `hol.ML` at boot preloads project_dirs / external_includes from
   cwd's `holproject.toml`; this handler catches files whose
   Holmakefile chain isn't reached that way -- HOL4 dev under a
   `holmake = false` toml, or files opened outside any holproject. *)
fun augmentLoadPathForUri uri = case uriToPath uri of
    NONE => ()
  | SOME path => walkIncludesFrom (OS.Path.dir path)

fun start {diag, dbg, warnings} = let
  val _ = PolyML.print_depth 100
  val conn as {send, recv, drain} = stdioConnection ()
  (* LSP 3.17 position encoding.  Server-side buffers and offsets count
     bytes, so utf-8 is what this server would rather speak: it costs
     nothing and an edit crossing a multi-byte character (`⇒`, `∧`)
     cannot land mid-codepoint and corrupt the buffer -- which surfaces
     as a HOL "Lexical error" on the first byte of the split character.

     But the choice is the client's to offer and ours to make from what
     it offers, and declaring utf-8 regardless is not a way of getting
     it: vscode-languageclient hardcodes `["utf-16"]' and throws on any
     other answer, so its users had the encoding stripped back out and
     every position off by (bytes - code units) on any line with a
     non-ASCII character before it.  Take utf-8 when offered -- eglot
     offers `["utf-32" "utf-8" "utf-16"]' -- and otherwise convert, so
     the client that cannot count bytes need not.

     A client that offers nothing gets utf-16, which is what the spec
     says its silence means. *)
  val clientEncodings = fn params =>
      JSONDecode.decode
        (JSONDecode.fieldD "capabilities"
           (JSONDecode.fieldD "general"
              (JSONDecode.fieldD "positionEncodings"
                 (JSONDecode.array JSONDecode.string) []) []) [])
        params
      handle _ => []
  (* Whether the client takes the nested DocumentSymbol form.  The spec
     says a silent client gets the flat one. *)
  val hierarchicalSymbols = ref false
  fun capabilitiesFor params = let
    val utf8 = List.exists (fn e => e = "utf-8")
                           (clientEncodings params)
    val () = LSPExtension.setUTF16Positions (not utf8)
    val () = hierarchicalSymbols :=
      (JSONDecode.decode
         (JSONDecode.fieldD "capabilities"
            (JSONDecode.fieldD "textDocument"
               (JSONDecode.fieldD "documentSymbol"
                  (JSONDecode.fieldD "hierarchicalDocumentSymbolSupport"
                     JSONDecode.bool false) false) false) false)
         params
       handle _ => false)
    in concat [
      "{\"textDocumentSync\":2", (* 2 = Incremental; applyEdit supports it *)
      ",\"positionEncoding\":",
      if utf8 then "\"utf-8\"" else "\"utf-16\"",
      ",\"hoverProvider\":true",
      ",\"definitionProvider\":true",
      ",\"documentSymbolProvider\":true",
      ",\"workspaceSymbolProvider\":true",
      ",\"completionProvider\":{\"triggerCharacters\":[\".\"]}",
      (* Quick fixes only, and only on the two coded diagnostics: both
         budgets report a limit rather than a fault, and the fix is to
         raise the limit.  Advertising the kind lets a client that
         pre-filters by kind ask at all. *)
      ",\"codeActionProvider\":{\"codeActionKinds\":[\"quickfix\"]}",
      ",\"executeCommandProvider\":{\"commands\":",
      "[\"hol.setWalkBudget\",\"hol.setProofTimeout\"]}",
      (* No `referencesProvider'.  It was advertised for a long time
         with no handler behind it, so a client that believed it got
         "unknown method".  An honest implementation is not available
         either: Poly records references only within the compilation
         unit it is compiling, and HOL has no index of which proofs
         cite a theorem -- `DB.revlookup' says where a theorem was
         stored, not who cites it. *)
      "}"]
    end
  (* A client that dies *during* the handshake gets the same end as one
     that dies later.  Raising here escaped `start` altogether and was
     reported by hol.ML as an uncaught exception with a failure exit
     code; swallowed, the loop below finds the closed channel on its
     first receive and exits normally.  The result is discarded either
     way. *)
  val _ (*clientCapabilities*) =
      initialize conn capabilitiesFor handle Channel.Disconnected => JSON.NULL
  fun logMessage str =
    send (Notification {
      method = "window/logMessage",
      params = fn print => (
        print "{\"type\":4,\"message\":"; encString str print; print "}")})
  (* type 2 = Warning; unlike `logMessage` this one is meant to be
     seen without opening the log. *)
  fun warnUser str =
    send (Notification {
      method = "window/showMessage",
      params = fn print => (
        print "{\"type\":2,\"message\":"; encString str print; print "}")})
  (* The two budgets have two ways in now -- `$/setConfig', which a
     client sends once at startup, and `workspace/executeCommand',
     which a reader triggers from the lightbulb on the diagnostic the
     budget produced.  Both land here, so the bounds check and the log
     line cannot come to differ between the route a client configures
     by and the route a user clicks. *)
  fun setWalkBudget ms =
      (* Zero is not "no limit" here, unlike the proof timeout: a walk
         with no ceiling wedges the thread that a cursor move is
         waiting on, and there is no watchdog behind it to settle it
         the way the proof pool has one. *)
      if ms <= 0 then (logMessage ("ignoring walkBudgetMs " ^
                                   Int.toString ms); false)
      else (LSPExtension.walkBudgetMs := Int.toLarge ms;
            logMessage ("walkBudgetMs = " ^ Int.toString ms); true)
  fun setProofTimeout ms =
      if ms < 0 then (logMessage ("ignoring proofTimeoutMs " ^
                                  Int.toString ms); false)
      else (LSPExtension.proofTimeout :=
              Time.fromMilliseconds (IntInf.fromInt ms);
            logMessage ("proofTimeoutMs = " ^ Int.toString ms); true)
  val _ = diag "started"
  val _ = logMessage "started"
  val _ = markServerStarted ()
  (* Held until after the handshake: `window/showMessage' before the
     client is initialized has nowhere to go. *)
  val _ = List.app (fn w => (logMessage w; warnUser w)) warnings
  val _ = case polymlSrcComplaint () of
              NONE => ()
            | SOME w => (logMessage w; warnUser w)

  (* A file the server compiles can end the process under it: compiling
     a file runs it, and `OS.Process.exit' is not an exception, so
     nothing in the compile's handlers ever sees one.  `compileThread'
     arms the notice below for exactly as long as it is compiling, so
     `NONE' means no pass was running and there is nothing to say.

     `atExit' runs on the thread that called `exit', and other threads
     are still scheduled while it runs, so the notice can go out and
     `drain' can wait for the writer to put it on the wire before the
     process goes.  See gh #2077.

     Which thread that is decides whether there is anything to say.
     The file's exit runs on the compile thread, so the notice is
     armed with the thread that armed it and fires only there.  The
     server's own exit -- a `shutdown'/`exit' pair, a client that
     dropped the pipe -- comes off the main thread, and it can perfectly
     well arrive with a pass still running: without the test, every
     editor window closed mid-compile would be told its file called
     `OS.Process.exit'.

     The pass's `cancelled' ref comes along as its identity.
     `stopCompile' does not wait for the thread it supersedes, so a
     pass on its way out would otherwise disarm the notice of the pass
     that replaced it, and that loss would show up as exactly the
     silence this is here to remove. *)
  val onUnexpectedExit
        : (bool ref * Thread.thread * (unit -> unit)) option ref = ref NONE
  val reportingExit = ref false
  val _ = OS.Process.atExit (fn () =>
    case !onUnexpectedExit of
        NONE => ()
      | SOME (_, owner, report) =>
        (* An exit raised from inside the notice must not re-enter it,
           and a notice that raises must not make the shutdown worse
           than the one it was explaining. *)
        if !reportingExit orelse not (Thread.equal (Thread.self (), owner))
        then ()
        else (reportingExit := true;
              (report (); drain ()) handle _ => ()))

  (* A server process is bound to the first file it opens.  A second
     file cannot be served correctly: its ancestors have to be in the
     theory graph, only loading puts them there, and loading a theory
     seals it (`Theory.load_complete'), so an ancestor already loaded
     for the first file can be neither re-read nor withdrawn.  The
     result is a broken environment for the second file -- wrong goals
     and dead hovers -- with nothing in either file to explain it.

     Clients are expected to run one server per buffer; `hol-lsp-enable'
     does this by giving each buffer its own eglot project.  Say so
     when a client does otherwise, rather than answering with quiet
     nonsense.

     Only `*Script.sml' takes the binding.  A `.sig' or an ordinary
     `.sml' declares no theory of its own, and a client can sync them
     alongside a script: the shipped ones attach only to scripts
     (hol4-vscode gates on `isHolScript', and `holscript-mode' claims
     only `*Script.sml'), but a generic SML client -- or the scripted one
     the protocol suite uses -- syncs whatever is open.  Letting those
     claim the process would hand it to whichever file the client
     happened to sync first and then report the user's actual script
     as the offender.

     One warning per process, not per file: a client that opens N
     scripts syncs them all at once (vscode-languageclient replays
     `didOpen' for every already-open match when it registers), and N
     toasts is a worse way to learn one fact.  Every offending file
     still reaches the log. *)
  val boundUri : string option ref = ref NONE
  val warnedOnce = ref false
  fun isScriptUri uri = String.isSuffix "Script.sml" uri
  (* Whether this file may run a compile.  Everything HOL-side --
     the Context, the sealed-theory set, `Meta.loadedMods' -- is
     process-global, so a second file's compile does not merely answer
     for itself: it rewinds and re-establishes the very state the bound
     file's goals and hovers are read from.  Refusing keeps the
     isolation guarantee a property of the code and not only of the
     client's willingness to start one process per script.

     The test is the binding, not `isScriptUri': a file that never
     claimed the binding is welcome, and much of the test suite opens
     a second such file and expects it to compile. *)
  fun mayCompile uri =
    case !boundUri of NONE => true | SOME first => first = uri
  fun checkSingleFile uri =
    if not (isScriptUri uri) then ()
    else case !boundUri of
      NONE => boundUri := SOME uri
    | SOME first =>
      if first = uri then ()
      else let
        val msg = String.concat [
          "This HOL server is bound to ", first,
          ".  Goal states and hovers for ", uri,
          " will be unreliable: one server can serve only one script, ",
          "and closing the first does not release it.  Configure your ",
          "editor to start a server per buffer -- see ",
          "tools-poly/lsp/README.md, \"One server per buffer\"."]
        in
          logMessage msg;
          if !warnedOnce then () else (warnedOnce := true; warnUser msg)
        end

  (* Column width hover text is rendered at until the client says
     otherwise via `$/setConfig'.  It has to come from the client: a
     hover is markdown in a box whose width only the client knows, and
     rendering a theorem at a width the box does not have is what makes
     it break in the wrong places.  Emacs shows hovers in the echo area,
     which is frame-wide, so 100 has always looked right there; VS
     Code's hover box is far narrower. *)
  val textWidth = 100
  val hoverWidth = ref textWidth
  val printDepth = 100

  val jobs = let
    val mutex = Mutex.mutex ()
    val jobs = ref []
    (* Synchronized rather than raw lock/unlock: a `$/cancelRequest`
       interrupts job threads, and an interrupt landing between the two
       left this mutex held and every later `spawnJob` waiting on it. *)
    fun modify f =
      Multithreading.synchronized "server.jobs" mutex
        (fn () => let val j = !jobs in jobs := f j; j end)
    in modify end

  (* The fork comes before the registration, which looks like a window
     a `$/cancelRequest' could fall into and be dropped.  It is not:
     `main' is one thread, and it both spawns jobs and handles
     cancels, so the registration is finished before the next message
     is even read.  Anything that moves dispatch onto more than one
     thread has to close this. *)
  fun spawnJobCore id job = let
    val jobThread = Thread.fork (job, [])
    in jobs (fn js => (id, jobThread) :: js); () end

  fun spawnJob id params decode f = spawnJobCore id (fn () => let
    val result = f (JSONDecode.decode decode params) handle
      JSONErrors.JSONError _ => mkErr InvalidParams "json decode failed"
    | e => mkErr InternalError (exnMessage e ^
             (case PolyML.Exception.exceptionLocation e of
                  NONE => " <no location>"
                | SOME {file, startLine, ...} =>
                  " at " ^ file ^ ":" ^ FixedInt.toString startLine))
    val _ = send (mkResponse id result)
    val _ = jobs (fn js => let
      fun go (_, []) = js
        | go (acc, j::js) = if #1 j = id then List.revAppend (acc, js) else go (j::acc, js)
      in go ([], js) end)
    in () end)

  val elabOnRef = ref ElabOnChange
  val holdepMode = ref HoldepQuiet

  (* Server-initiated request ids and progress tokens for
     window/workDoneProgress. *)
  (* Read and bumped in one step.  Both are handed out at the start of
     a compile pass, and two passes can be starting at once -- a
     debounce thread whose epoch still matches, and the compile thread
     retrying for the state.  As two steps they can issue the same
     number twice, which for a request id means the client matches a
     response to the wrong request, and for a progress token means one
     `end' closes both spinners. *)
  val nextRequestId : int Sref.t = Sref.new 100000
  fun allocRequestId () = Sref.gen_update nextRequestId (fn n => (n + 1, n))
  val progressIdCounter : int Sref.t = Sref.new 0
  fun allocProgressToken () =
      Int.toString (Sref.gen_update progressIdCounter (fn n => (n + 1, n)))
  (* Exclusive use of the process's compile state -- the Context, the
     loaded-module set and the file's namespace layer that
     `captureCompileSnap` bundles.  Whoever restores a snapshot holds
     this: a compile pass, a goal-state request (one thread per
     request) and the walk a failed proof is localised by.
     Process-global because the state is.

     Two locks, because there are two different questions.
     `compileState` queues walks behind one another, so a second
     goal-state request waits for the one ahead of it rather than
     being turned away.  `compileStateOwner` says who is *actually*
     rewinding the process right now, and is what a compile and a walk
     exclude each other with.

     A single sampled check used to stand in for the second: a walk
     asked whether a compile was in flight and, seeing none, went
     ahead.  That is not an exclusion.  `stopCompile` drops the
     compile record before its replacement is registered, so a walk
     could enter in that gap; and even outside it, a compile starting
     while a walk was running was excluded by nothing at all.  Either
     way the walk's closing `restoreLater ()` -- which puts back the
     state the process was in when the walk *started* -- lands after
     the compile's `restoreSnap ()` and silently hands the compile the
     previous pass's end-of-file Context.  The compile then
     re-elaborates the file's tail against a state that already holds
     everything the tail declares, and every declaration that mints a
     constant fails: `Term.list_mk_binder: expected list of variables`
     from a `new_recursive_definition` whose function is already a
     constant, `No rule for [MOD]` from a `?MOD. ...` whose name has
     already been given a fixity further down the file, and an SML
     cascade below each of them.  See `tests/lsp_tests.py`'s
     `test_walk_and_compile_do_not_share_the_context`. *)
  val compileState : unit Sref.t = Sref.new ()
  datatype state_owner = Free | ByCompile | ByWalk
  (* One concept, two mechanisms, and they answer different questions:
     the `Sref' says only one walk is inside the state, the owner
     below says who is allowed to take it at all.  `withWalkState' is
     where the pair is used together, and the only place a walk should
     reach for either of them. *)
  (* `Synchronized` rather than `Sref` for this one: a compile that
     finds the state held has to wait for it, and a condition variable
     waits without a poll loop -- `releaseCompileState` broadcasts, so
     a waiter wakes when the state is actually free rather than at the
     next tick of its own clock. *)
  val compileStateOwner = Synchronized.var "lsp.compileState" Free
  (* Claim it, or find it already claimed -- in one step; see
     `claimDrain` for why that has to be atomic.  Never waits: the
     walk wants an answer, not a turn. *)
  fun claimCompileState who =
      Synchronized.change_result compileStateOwner
        (fn Free => (true, who) | held => (false, held))
  fun releaseCompileState () =
      Synchronized.change compileStateOwner (fn _ => Free)
  (* Is a *compile* rewinding the process?  This is the question
     `stateNotReady` asks -- a walk holding the state is not a reason
     to turn a goal-state request away, since it will queue on
     `compileState` and get its turn.

     Read from the state's own side rather than from the compile
     record, which answers a question about the pass: `stopCompile`
     clears it while the thread it belonged to is still elaborating.

     Whatever the answer, it has to be asked before rewinding and not
     after.  The theory graph is a slot in the Context
     (`Theory.Graph`), so a restore takes back every theory the pass
     has loaded since the snapshot, and the pass's next `link_parents`
     reports a parent that "should already be in the theory graph (but
     isn't)". *)
  fun compileUsingState () =
      case Synchronized.value compileStateOwner of
          ByCompile => true
        | _ => false
  (* Test hook: stretch a walk by this long, just before it puts the
     state back, so a test can place a walk's closing `restoreLater ()`
     after a compile's `restoreSnap ()` without depending on how long a
     real walk happens to take.  That is the order that used to hand
     the compile the previous pass's end-of-file Context.  Unset (the
     default) means no hold. *)
  val walkHoldMs =
      getOpt (Option.mapPartial Int.fromString
                (OS.Process.getEnv "HOL_LSP_WALK_HOLD_MS"), 0)
  fun holdForTests () =
      if walkHoldMs <= 0 then ()
      else OS.Process.sleep (Time.fromMilliseconds (IntInf.fromInt walkHoldMs))

  (* Hold the compile state for a walk: `body' runs with it claimed,
     and `busy ()' answers instead when a compile or another walk
     already holds it.

     Three steps have to happen together, and this is the one place
     that spells them out:

       - the `Sref' serialises walks against each other, where the
         owner excludes compiles.  Both are needed, and they say
         different things: the owner says who may take the state, the
         `Sref' says only one walk is inside it;
       - `captureCompileSnap` records the state the walk found, and
         putting that back must happen *before* the claim is dropped.
         A compile taking the state in between would have its own
         `restoreSnap` undone by it;
       - the restore and the release belong on the raise path too.  A
         walk that leaves by exception has still rewound the process
         to its theorem's snapshot, and dropping the claim without
         putting that back hands the next compile a Context belonging
         to somebody else's declaration.  That is the one case easy to
         arrange and hard to see afterwards, since the symptom lands
         on whoever takes the state next rather than on the walk.

     `cleanup' is whatever else the caller must undo on both paths.
     It runs first, while the walk's own state is still installed. *)
  fun withWalkState {busy, cleanup} body =
      Sref.gen_update compileState (fn held =>
        (held,
         if not (claimCompileState ByWalk) then busy ()
         else let
           val restoreLater = !LSPExtension.captureCompileSnap ()
           fun finish () =
               (cleanup (); restoreLater (); releaseCompileState ())
         in (body () handle e => (finish (); raise e)) before finish ()
         end))

  (* Test hook: stretch the gap between a compile finishing and it
     installing its trees, so a test can land a `didChange` in the
     window that used to lose it.  The loss needs no help to happen in
     real use -- a user typing while a half-second compile finishes is
     enough, and two recorded sessions show it -- but it needs help to
     happen on demand.  Unset (the default) means no hold. *)
  val commitHoldMs =
      getOpt (Option.mapPartial Int.fromString
                (OS.Process.getEnv "HOL_LSP_COMMIT_HOLD_MS"), 0)
  fun holdBeforeCommit () =
      if commitHoldMs <= 0 then ()
      else (
        (* Announced at both ends so a test can send its edit *inside*
           the window rather than guessing at a sleep.  A race test that
           quietly missed its window would report the same "passed" as
           one that hit it. *)
        logMessage "commit hold: begin";
        OS.Process.sleep (Time.fromMilliseconds (IntInf.fromInt commitHoldMs));
        logMessage "commit hold: end")

  datatype report =
    (* `segs' is the message again as annotated spans -- which parts of
       it are constants, which are free variables, and their types.  A
       `Diagnostic.message' is a plain string in every version of the
       protocol, so a client that wants to show the type of a term an
       error mentions gets it from here instead, through the hover at
       the squiggle or `$/hol/message'.  Empty for every report that
       does not come from a HOL exception carrying HOL values, which
       is most of them. *)
    (* `code' is the protocol's `Diagnostic.code': a stable tag for
       diagnostics an *action* is offered on, as against the message,
       which is prose and changes with the numbers in it.  Set for the
       two budgets -- "hol.walkBudget", "hol.proofTimeout" -- and NONE
       for everything else, there being nothing to offer.  The
       `textDocument/codeAction' handler matches on it, and so does a
       client deciding whether to draw its own affordance. *)
    Error of {hard: bool, pos: range, msg: encode, code: string option,
              segs: LSPExtension.pp_segment list}
  | CompilerOut of int * string list
  | ToplevelOut of int * string list
  | Progress of int
  | Completed
  | Interrupted

  (* One diagnostic, at the line counter of whatever text it belongs
     to.  Both senders -- the compile as it goes and
     `publishAllDiagnostics' when anything changes -- want the same
     JSON and differ only in which `lines' they have in hand, so this
     takes that and nothing else.  The other report kinds never reach
     a client: they are the compile's own channel.  *)
  fun encDiagAt lines (Error {hard, pos, msg, code, ...}) print = (
      print "{\"range\":"; encRangeLC lines pos print;
      print ",\"severity\":";
      encInt (if hard then ErrorSeverity else WarnSeverity) print;
      (* Omitted, not sent as null, when there is none: a client that
         shows the code beside the message would otherwise print
         "null" against every ordinary diagnostic.  Parenthesised
         because a bare `case' here would swallow the rest of the
         sequence into its last arm. *)
      (case code of
           NONE => ()
         | SOME c => (print ",\"code\":"; encString c print));
      print ",\"message\":"; msg print; print "}")
    | encDiagAt _ _ _ = raise Fail "unexpected report kind"

  (* Per-dec snapshot; see `parse_data.declSnapshots` below.  A resume
     to `endByte` seeds the new compile with `builtTrees` and `plugins`
     from this snapshot, restores HOL state via `compileSnap`, and
     uses `diags` as the frozen prefix of the diagnostic list. *)
  type declSnapshot = {
    endByte     : int,
    builtTrees  : HOL_IDE.built list,
    diags       : report DArray.darray,
    plugins     : plugin_data,
    compileSnap : LSPExtension.compileSnap }

  (* What one declaration's compilation entered at the SML top level,
     and which declaration that was -- `endByte` is its
     `HOLSourceAST.decSpan` stop, the same number `declSnapshot` is
     keyed by and the same one a later parse of the buffer computes, so
     a reader matches a declaration to its bindings by that alone.

     Kept as values rather than as rendered text: rendering a theorem
     means printing a term, which every compile would then pay for on
     every declaration whether anyone asks or not.  `$/hol/declResults`
     prints them when asked. *)
  type declBinding = {
    endByte : int,
    values  : (string * PolyML.NameSpace.Values.value) list }

  type parse_data = {
    done: bool,
    pos: int,
    builtTrees: HOL_IDE.built list,
    diags: report DArray.darray,
    plugins: plugin_data,
    (* Newest-first list of per-dec snapshots taken by the current /
       last-completed compile.  Consulted by `startCompile` to resume
       from the largest snapshot with `endByte <= the edit mark`
       instead of restarting from byte 0. *)
    declSnapshots: declSnapshot list,
    (* Newest-first, one entry per declaration the compile actually
       ran.  Unlike `declSnapshots` this is kept for a declaration that
       drew a diagnostic of its own: what it bound is still what a REPL
       would have printed for it, and an error above does not change
       that. *)
    declBindings: declBinding list}
  fun emptyParseData n: parse_data = {
    done = false, pos = 0, builtTrees = [],
    diags = DArray.new (n, Completed),
    plugins = emptyPluginData,
    declSnapshots = [], declBindings = [] }
  (* Preserve `declSnapshots` from `p` but zero the rest.  Used by
     `applyEdit` so a `didChange` doesn't discard the snapshots the
     previous compile computed. *)
  fun carryOverSnapshots ({declSnapshots, declBindings,
                           ...}:parse_data): parse_data = {
    done = false, pos = 0, builtTrees = [],
    diags = DArray.new (0, Completed),
    plugins = emptyPluginData,
    declSnapshots = declSnapshots, declBindings = declBindings }
  fun addBuiltTree t {done, pos, builtTrees, diags, plugins, declSnapshots,
                      declBindings} =
    {done = done, pos = pos, builtTrees = t :: builtTrees, diags = diags,
     plugins = plugins, declSnapshots = declSnapshots,
     declBindings = declBindings}
  fun setParsePos pos {done, pos = _, builtTrees, diags, plugins,
                       declSnapshots, declBindings} =
    {done = done, pos = pos, builtTrees = builtTrees, diags = diags,
     plugins = plugins, declSnapshots = declSnapshots,
     declBindings = declBindings}
  fun setParseDone pos {done = _, pos = _, builtTrees, diags, plugins,
                        declSnapshots, declBindings} =
    {done = true, pos = pos, builtTrees = builtTrees, diags = diags,
     plugins = plugins, declSnapshots = declSnapshots,
     declBindings = declBindings}
  fun setPlugins plugins {done, pos, builtTrees, diags, plugins = _,
                          declSnapshots, declBindings} =
    {done = done, pos = pos, builtTrees = builtTrees, diags = diags,
     plugins = plugins, declSnapshots = declSnapshots,
     declBindings = declBindings}
  fun addDeclSnapshot snap {done, pos, builtTrees, diags, plugins,
                            declSnapshots, declBindings} =
    {done = done, pos = pos, builtTrees = builtTrees, diags = diags,
     plugins = plugins, declSnapshots = snap :: declSnapshots,
     declBindings = declBindings}
  fun addDeclBinding b {done, pos, builtTrees, diags, plugins,
                        declSnapshots, declBindings} =
    {done = done, pos = pos, builtTrees = builtTrees, diags = diags,
     plugins = plugins, declSnapshots = declSnapshots,
     declBindings = b :: declBindings}

  (* Why a file is not being compiled: the declared dependency list
     whose change clears the block, and what went wrong. *)
  type deps_blocked = {mods: string list, message: string}

  (* What is known about a file's declared dependencies.  Three states,
     not two: "nobody has looked yet" is not the same answer as "they
     are there", and a consumer that cannot tell them apart reads the
     window between `didOpen' and the first compile's verdict as though
     the ancestors were already loaded.  `goalStateAtPos' is the
     consumer that matters -- walking a proof in that window rewinds a
     Context the preload is still building. *)
  datatype deps_state =
      DepsUnchecked
    | DepsLoaded
    | DepsBlocked of deps_blocked

  type text_data = {text: string, version: int, lines: lines}
  type compile_data = {parse: parse_data ref, text: text_data,
                       thread: Thread.thread, cancelled: bool ref}
  (* Everything one open document has, and the rule for which of it
     is synchronised.  The map itself is behind `withFileInfo's mutex;
     this is about the fields, which that mutex does not cover -- a
     holder of a `file_data' keeps using it long after letting the map
     go.

     Five threads reach in here: the reader thread running the message
     loop, a compile thread, the debounce threads `scheduleCompile'
     forks, one request thread per `spawnJob', and the proof pool's
     workers.

     `Sref.t' is for a field that **more than one thread writes**, or
     one where a read and the write that depends on it have to be a
     single step.  `lastTrees' (the reader thread and a finishing
     compile), `minEditOffset' (two lower it, one consumes it) and
     `debounce' (four bump it) are those; `publishLock' is an Sref
     used only for its lock.

     A plain `ref' is for a field **one thread writes** and others
     read as a cache, where reading a value one pass out of date is
     harmless.  The compile thread owns `compile', `compiledText',
     `reusableFrom', `lastProofGen', `depsBlocked', `nsLayer' and
     `nsGen'; the reader thread owns `closed'; `symbols' and
     `nsNames' are memos a request thread fills, where two requests
     racing compute the same answer.

     So the obligation on anyone adding to this: a second writing
     thread, or a check-then-act, means `Sref.t'.  Both have been got
     wrong here before, and neither announces itself -- a lost bump
     looks like a compile that did not happen. *)
  type file_data = {
    compile: compile_data option ref,
    (* Synchronised, and not a plain `ref', because two threads write
       it: the reader thread through `applyEdit', which is the only
       thing that knows what the buffer says, and a finishing compile
       installing the trees it built.  `stopCompile' used to be the
       whole defence -- it sets `cancelled', and a pass tests that
       before writing -- but a test and a write are two steps, and an
       edit that lands between them is overwritten by the text the
       pass started from.  That edit is then gone for good: the client
       never resends it, so our copy of the document is permanently a
       few bytes short of the buffer.  See `commitTrees'. *)
    lastTrees: {parse: parse_data, text: text_data} Sref.t,
    (* debounce epoch: incremented on didChange and at startCompile
       entry.  scheduleCompile's forked thread captures the epoch and
       only fires startCompile if its epoch still matches when it
       wakes up.  Rapid-fire edits fork many threads but only the
       last (whose epoch survives to wake time) actually compiles.

       Synchronised, because bumping it is a read and a write and four
       threads do it: the reader thread on `didChange', the compile
       thread retrying for the state, a pool worker retracting a
       cheat, and a request thread demanding a parent proof.  Two that
       interleave take the same epoch and both survive to wake time,
       so two compiles run where one was wanted -- and a bump made to
       *invalidate* a pending compile, which is what `closeFile' and
       `startCompile' use it for, can be the one that is lost. *)
    debounce: int Sref.t,
    (* Rolling minimum edit offset across `applyEdit` batches, and
       across a pool worker's retractions, since the last compile took
       it.  `startCompile` takes it -- one atomic step, since two
       threads lower it and one consumes it -- and picks the largest
       snapshot in `lastTrees.parse.declSnapshots` with `endByte <=`
       it, falling back to a full boot-restore if there is none.
       `NONE` means no edit info is available (a fresh file, or a
       previous compile took it) — treated as 0, a full restart. *)
    minEditOffset: int option Sref.t,
    (* Runtime-diagnostic squiggles the walker has observed since
       the last compile: keyed by theorem name, value is the Error
       reports for the failed leaf -- more than one when the failure
       is a combinator marked at both ends.  Fresh compiles clear
       these; a successful walker query for a theorem removes its
       entry so a user-fix removes the squiggle without waiting
       for the next compile.  A theorem with nothing to say has no
       entry; an entry is never the empty list. *)
    (* Held across taking a diagnostic snapshot and sending it, by both
       publishers.  Each of them reads the compile's list and the two
       maps, dedups, encodes and sends; without this two threads can
       interleave so that the *older* snapshot is the one that lands
       last, and the client keeps it.  A squiggle that is genuinely
       there then goes missing, and nothing re-publishes on a timer, so
       if it was the pass's last verdict it never appears at all.

       Nothing but a publisher takes it, so blocking on the client here
       delays only other publishes -- which would have blocked on the
       same channel regardless. *)
    publishLock: unit Sref.t,
    (* Squiggles the walker drew, keyed by theorem name.  Every failure
       a walk of that theorem has reported, accumulated.

       Accumulated, and never withdrawn by a walk that saw nothing,
       because a walk that sees nothing is not evidence of anything.
       A goals pane asks for a state on every cursor movement, and
       such a walk answers from wherever it happens to start and stops
       wherever the cursor is: it stands `cheat' in for a `>-' branch
       that has not discharged its goal and carries on, so it routinely
       reports no failure for a proof full of them; and it resumes from
       a snapshot cache, so whether it notices a failure at all depends
       on how much of the proof that particular walk replayed.  The
       same cursor position would report a failure on one visit and
       nothing on the next.

       Holding one failure per theorem and clearing it on a quiet walk
       therefore made squiggles appear and disappear as the cursor
       moved over an unedited buffer, and a proof with several failing
       tactics could never show more than one of them.

       What does withdraw them is `startCompile', which clears this map
       wholesale -- and every edit goes through `startCompile'.  Fixing
       a tactic is an edit, so that is the event that matters. *)
    walkerDiags: (string, report list) Binarymap.dict Sref.t,
    (* Squiggles for the proofs the pool has an opinion about, keyed by
       theorem name.  Deliberately *not* cleared by a fresh compile,
       unlike `walkerDiags': the pool owns these entries' lifetime and
       announces every change, including the `Cheated' it sends when it
       drops one.  A compile that re-enqueues an unchanged proof reuses
       its entry rather than re-announcing it, so clearing here would
       lose a squiggle with nothing left to restore it. *)
    proofDiags: (string, report list) Binarymap.dict Sref.t,
    (* The text the last compile elaborated, or "" before there has
       been one.  Comparing it with the buffer says exactly which
       bytes have changed since -- one region, however many
       `didChange`s delivered it -- which is what decides whether the
       change is confined to a single proof body.  `minEditOffset`
       cannot answer that: it is only the first differing byte. *)
    (* Failed proofs whose failing step has not been found yet, as
       (declaration offset, message).  Walking one restores a compile
       snapshot, which is process-global, so it cannot be done while
       the pool is still replaying other proofs -- doing it on a thread
       of its own corrupted them, and a dozen sound proofs would report
       failures that varied from run to run.  Held here until the pool
       is idle. *)
    pendingFailures: (string * int * string) list Sref.t,
    compiledText: string ref,
    (* The offset from which the last compile reported nothing: one
       past its last diagnostic, or `0` if it reported none.  `~1` when
       the pass did not run to the end of the file and so left no
       usable record at all.

       It bounds what a later pass may splice in unexamined.  Reusing
       the tail keeps everything the last pass recorded below the
       edited declaration -- but takes the diagnostics wholly from the
       new pass, which stops at that declaration.  So the tail may be
       reused only from a point this says the last pass was silent
       about; below one of its diagnostics, the squiggle would vanish
       while the error was still in the file. *)
    reusableFrom: int ref,
    (* `LSPExtension.proofGeneration` as the last completed pass left
       it.  Reusing a tail keeps that pass's proofs instead of
       re-enqueueing them, so it is only sound while they are still
       there; a pass abandoned in between can have cancelled every
       proof below the edit, and leaves nothing else behind to say
       so. *)
    lastProofGen: int ref,
    (* The oldest snapshot -- normally the header's -- that any pass
       over this buffer has captured, kept outside `lastTrees' so that
       a pass which captures none cannot take it away.  See
       `baseSnap' in `startCompile' for what a full recompile does
       with it, and why losing it is fatal rather than merely slow.

       A pass captures none whenever the buffer holds no declaration
       that compiles: deleting the closer of a comment above the
       `Ancestors' block does it, since the rest of the file is then
       comment.  That pass completes normally and commits its
       empty `declSnapshots', and before this field existed the next
       keystroke found nothing to resume from and went to the boot
       state -- which is the one thing a session cannot come back
       from. *)
    lastBaseSnap: LSPExtension.compileSnap option ref,
    (* Set when a compile was abandoned because the file's declared
       dependencies -- the modules of `headerModules' -- could not be
       loaded; it carries that module list.  See `startCompile' for what
       lifts the block. *)
    depsBlocked: deps_state ref,
    (* Set while the client holds no buffer for this uri.  The record
       outlives the close, which is the whole point of the flag: a
       buffer revert reaches us as `didClose' followed at once by
       `didOpen', and dropping the record in between left the reopen
       with no `declSnapshots' -- which is what sends `startCompile'
       down the from-boot path, fatal for the reason `baseSnap' gives.
       Kept, the reopen is just the full-text `applyEdit' that the
       `didChange' spelling of the same gesture performs, and resumes
       from a snapshot like any other edit.

       What the flag itself gates is the two walks over the whole map:
       a buffer that is not on screen is not one `workspace/symbol'
       should quote from, nor one `$/setConfig' should set compiling. *)
    closed: bool ref,
    (* The outline for this buffer, with the text version it was parsed
       from.  documentSymbol is asked on every edit and
       `workspace/symbol' re-asks for every open buffer on every
       keystroke of the search box, so parsing per request would repeat
       work the text has not invalidated. *)
    symbols: (int * symbol list) option ref,
    (* The compile thread's LSP namespace layer, as of the last
       declaration it finished.  The layer is thread-local
       (lsp_namespace.ML), so a request thread answering completion sees
       globals only until it installs this.  Captured even when the
       compile has errors: a file that does not compile is exactly when
       its own names are worth offering. *)
    nsLayer: (unit -> unit) option ref,
    (* Names in scope, with the `nsLayer' generation they came from.
       `#allVal' and friends walk the whole global namespace and filter
       it, which is far too much to redo per keystroke; the layer only
       changes when a declaration finishes compiling. *)
    nsGen: int ref,
    nsNames: (int * (string * int) list) option ref}
  local
    val mutex = Mutex.mutex ()
    val fileInfo = ref (Binarymap.mkDict String.compare: (string, file_data) Binarymap.dict)
  in
    fun withFileInfo f =
      Multithreading.synchronized "server.fileInfo" mutex
        (fn () => let val (v, r) = f (!fileInfo)
                  in fileInfo := v; r end)
  end

  fun newFile text version = let
    val text = {text = text, version = version, lines = mkLineCounter text}
    in {compile = ref NONE,
        lastTrees = Sref.new {parse = emptyParseData 0, text = text},
        debounce = Sref.new 0, minEditOffset = Sref.new NONE,
        publishLock = Sref.new (),
        walkerDiags = Sref.new (Binarymap.mkDict String.compare),
        proofDiags = Sref.new (Binarymap.mkDict String.compare),
        pendingFailures = Sref.new [],
        compiledText = ref "", reusableFrom = ref ~1,
        lastProofGen = ref 0, lastBaseSnap = ref NONE,
        depsBlocked = ref DepsUnchecked, closed = ref false,
        symbols = ref NONE,
        nsLayer = ref NONE, nsGen = ref 0, nsNames = ref NONE} end

  (* Cooperative cancel: signal the flag, which the compile thread
     checks at each Progress event and raises Thread.Interrupt.  We
     can't use Thread.interrupt directly for two reasons: the compile
     thread runs InterruptDefer (so Poly wouldn't deliver it), and
     HOL's tactic-level `handle _ =>` would swallow it mid-proof
     without stopping the wider compile.

     stopCompile does NOT wait for the thread to exit — it's called
     from the recv thread on every didChange, and a stuck compile
     (e.g., HOL's parser recovering from an unterminated `Theorem`)
     would otherwise block recv, freezing hover requests and further
     didChanges.  The `cancelled` flag doubles as a "no longer
     current" marker, which is enough for deciding not to publish but
     was never enough for `lastTrees`: testing a flag and writing the
     trees are two steps, and an edit landing between them was lost.
     `commitTrees` does the deciding and the writing together. *)
  (* Alive and not superseded.  Not the same question as "is a pass
     using the compile state", which `compileUsingState ()` answers
     from the state's own side. *)
  fun compileRunning r =
      case !r of
          NONE => false
        | SOME {thread, cancelled, ...} =>
          Thread.isActive thread andalso not (!cancelled)

  fun stopCompile r = case !r of
    NONE => ()
  | SOME {cancelled, ...} => (r := NONE; cancelled := true)

  (* Retire a buffer the client has closed, without losing what a
     reopen needs.  The record stays in `fileInfo' and keeps its text,
     its snapshots and its last pass's record; all that changes is that
     no compile is running, none that was scheduled will fire, and the
     two walks over the whole map pass it by.

     It stays because a close is not always the end of a buffer: a
     version-control revert, or anything else that re-runs the major
     mode, reaches us as `didClose' immediately followed by `didOpen',
     and `didOpen' on a record that is still there is the full-text
     `applyEdit' that the `didChange' spelling of the same gesture
     performs.  Removing the record made the reopen build a fresh one,
     whose empty `declSnapshots' is precisely the from-boot case
     `baseSnap' exists to avoid. *)
  fun closeFile ({compile, debounce, closed, ...}: file_data) = (
    stopCompile compile;
    (* A `scheduleCompile' thread forked before the close is still
       asleep holding the old epoch.  Without this, it wakes and
       compiles a buffer the client has let go. *)
    Sref.update debounce (fn n => n + 1);
    closed := true)

  (* Push `off` into the rolling min-edit tracker; a later `startCompile`
     consults this to decide whether to resume from a snapshot.  An edit
     is not the only thing that can move it: so can discovering that a
     declaration's proof suspends. *)
  (* Lower the mark, atomically: the reader thread lowers it for each
     edit, and a pool worker lowers it when a proof retracts, so a
     read-then-write would let one silently discard the other's -- and
     losing the reader's means resuming *below* an edit the user has
     made, with nothing to correct it until they type again. *)
  fun bumpMinEdit minEditOffset off =
      Sref.update minEditOffset
        (fn NONE => SOME off
          | SOME m => SOME (Int.min (m, off)))

  (* Length of the longest common suffix of `a` and `b` that does not
     reach back past `stop` in either.  With `commonPrefixLen` this
     brackets the changed region from both ends. *)
  fun commonSuffixLen (a, b, stop) = let
    val (na, nb) = (size a, size b)
    fun go i = if i >= na - stop orelse i >= nb - stop then i
               else if String.sub (a, na - i - 1) = String.sub (b, nb - i - 1)
               then go (i + 1) else i
    in go 0 end

  fun commonPrefixLen (a, b) = let
    val n = Int.min (size a, size b)
    fun go i = if i >= n orelse String.sub (a, i) <> String.sub (b, i) then i
               else go (i + 1)
    in go 0 end

  (* Said out loud once per server run.  The client resyncs on the
     notification without the user doing anything, but a condition that
     should never arise correcting itself in silence is how it goes
     unnoticed for a release. *)
  val desyncAnnounced = ref false

  (* Our copy of a document no longer matches the buffer.  Tell the
     client, which answers by sending the whole text back (`$/hol/desync'
     in the README); `applyEdit's `range = NONE' case takes it from
     there, keeping the declaration snapshots and re-elaborating from
     the first byte that actually differs rather than from scratch. *)
  fun reportDesync uri version msgs =
      if null msgs then () else let
        val detail = String.concatWith "; " msgs
        val what = "copy of the document is out of step with the client \
                   \at version " ^ Int.toString version ^ ": " ^ detail
      in
        logMessage (uri ^ ": " ^ what);
        send (mkNotif "$/hol/desync" (fn print => (
          print "{\"uri\":"; encString uri print;
          print ",\"version\":"; print (Int.toString version);
          print ",\"message\":"; encString detail print;
          print "}")));
        if !desyncAnnounced then ()
        else (desyncAnnounced := true;
              warnUser ("HOL LSP: " ^ what ^ " -- resynchronising"))
      end

  (* Install the trees a finishing compile built -- but only if the text
     they describe is not older than the one already in place.
     `applyEdit' is the authority on what the buffer says; a pass that
     started before an edit carries a text that predates it, and
     installing that text drops the edit.  Nothing resends it, so from
     then on our copy of the document is a few bytes short of the
     buffer's, which is how a position the client computed honestly
     ends up naming the wrong byte here.

     `stopCompile' setting `cancelled' was meant to be the defence, and
     cannot be: reading the flag and writing the trees are two steps,
     and an edit that lands between them is overwritten anyway.  The
     test and the write happen together here instead. *)
  fun commitTrees lastTrees (new as {text, parse = _}) = (
    (* Outside the lock on purpose: holding it would make `applyEdit'
       wait, and waiting is the one thing that would hide the race the
       hold is there to expose. *)
    holdBeforeCommit ();
    Sref.update lastTrees (fn cur =>
      if #version text < #version (#text cur) then cur else new))

  (* Newlines in `s[i..j)'. *)
  fun newlinesIn (s, i, j) = let
    fun go (k, n) =
      if k >= j then n
      else go (k + 1, if String.sub (s, k) = #"\n" then n + 1 else n)
    in go (Int.max (i, 0), 0) end

  fun applyEdit uri ({compile, lastTrees, minEditOffset, ...}:file_data)
                version changes = let
    val _ = stopCompile compile
    fun getLines text NONE = mkLineCounter text
      | getLines _ (SOME lines) = lines
    val bumpMin = bumpMinEdit minEditOffset
    (* The client computed its range from its own buffer, so what the
       range says about the text it replaces is a fact we can check
       against ours: a span from line `l1' to line `l2' crosses exactly
       `l2 - l1' newlines.  It is not a malformed request when it
       doesn't -- it is proof that the two texts have drifted apart,
       and this is the last moment at which saying so is cheap.  Left
       unsaid, the drift is only discovered later, as a declaration
       that lost its `Proof' or a goal state that stopped answering,
       with nothing left to point at the edit that caused it. *)
    fun overshot lines what (p as (l, c)) =
        if not (posOvershoots lines p) then NONE
        else SOME ("its " ^ what ^ " names column " ^ Int.toString c ^
                   " of line " ^ Int.toString l ^ ", past the end of the \
                   \line we hold")
    fun checkSpan lines base (f as (fl, _)) (t as (tl, _)) (from, to) =
        (* Asked of the positions first, because `fromLineCol' has
           already clamped an overshooting column back to its line end
           by the time the span exists -- which is what stops the
           splice from eating the newline, and also what would hide the
           disagreement from the newline count below. *)
        case List.mapPartial (fn x => x)
               [overshot lines "start" f, overshot lines "end" t] of
          m :: _ => SOME m
        | [] =>
          if from > to then SOME "the range ends before it starts"
          else let val n = newlinesIn (base, from, to) in
            if n = tl - fl then NONE
            else SOME ("the text it spans holds " ^ Int.toString n ^
                       " newline(s), not the " ^ Int.toString (tl - fl) ^
                       " the range claims")
          end
    (* The old `parse` value is carried through the fold so we can
       preserve its `declSnapshots` on each step (via
       `carryOverSnapshots`).

       A full-text replace (`range = NONE`) used to drop the
       snapshots and push min-edit-offset to 0, on the grounds that
       their `endByte` offsets no longer index anything meaningful.
       That holds only past the point where the two texts diverge --
       and a whole-document replace is typically a revert or a
       reformat, where they diverge late or not at all.  Sending
       those down the from-scratch path recompiled the file in a
       process that has already run its `Ancestors', which does not
       give the same result: a `C-x v u' left the goal state
       reporting tactics as failing that had just worked.

       So take the offset from the texts rather than from the edit:
       the first byte at which old and new differ.  That is never
       earlier than the edit's own start -- everything before it is
       untouched by construction -- and is often much later, because
       a replacement usually re-inserts what it replaced.  It matters
       for a range as well as for a whole-document change: reverting
       a buffer has Emacs report one change spanning the entire
       document, whose `from' is 0 like any other. *)
    fun applyText [] data = data
      | applyText ({range = NONE, text}::cs) (parse, base, _, bad) =
        (bumpMin (commonPrefixLen (base, text));
         applyText cs (carryOverSnapshots parse, text, NONE, bad))
      | applyText ({range = SOME (f, t), text}::cs)
                  (parse, base, lines, bad) = let
        val lines = getLines base lines
        (* A line we do not have is the same disagreement, one size
           larger; `Subscript' from `bolOf' is how it arrives.  Treat
           the position as the end of our text: the splice then still
           produces something, and the resync below replaces it. *)
        fun conv p = SOME (fromLineCol lines p) handle Subscript => NONE
        val (from, to, bad) =
            case (conv f, conv t) of
              (SOME a, SOME b) =>
                (a, Int.max (a, b),
                 case checkSpan lines base f t (a, b) of
                   NONE => bad | SOME m => m :: bad)
            | _ => (size base, size base,
                    "it names a line the server's copy does not have" :: bad)
        val text = Substring.concat [
          Substring.substring (base, 0, from),
          Substring.full text,
          Substring.substring (base, to, size base - to)]
        val _ = bumpMin (commonPrefixLen (base, text))
        in applyText cs (carryOverSnapshots parse, text, NONE, bad) end
    (* The whole fold runs under the lock.  Splicing a buffer-sized
       string is microseconds, and doing it outside would put the read
       and the write back on either side of a window a didChange can
       land in -- the bug this is here to close. *)
    val bad = Sref.gen_update lastTrees (
      fn {parse, text = {text, lines, ...}} => let
      val (parse, text, lines, bad) =
          applyText changes (parse, text, SOME lines, [])
      val text = {text = text, lines = getLines text lines, version = version}
      in ({parse = parse, text = text}, rev bad) end)
    in reportDesync uri version bad end

  fun exceptionMessage (exn: exn) =
    PolyML.PrettyBlock(0, false, [], [
      PolyML.PrettyBlock(0, false, [], [PolyML.PrettyString "Exception"]),
      PolyML.PrettyBreak(1, 3),
      PolyML.prettyRepresentation(exn, printDepth),
      PolyML.PrettyBreak(1, 3),
      PolyML.PrettyString "raised"])

  (* An exception escaping a declaration, as a diagnostic.

     `i' is where the declaration begins, and used to be the whole
     answer for anything HOL raised: a type error in a `Theorem' goal
     landed as a zero-width squiggle on the `Theorem' keyword.  It is
     still the fallback, and still the only answer for an exception
     that knows nothing about the file.

     `bounds' is the window a claimed position has to fall inside --
     the declaration's start byte and the end of the text being
     compiled.  A `HOL_ERR' is a chain of origins and only the
     innermost speaks about the user's term; `exnReport' picks that
     one, and this is the check that it did.  Rejecting a position
     below `#1 bounds' is what keeps a span merged across two
     different quotations from painting a whole declaration red.

     `linesOpt' is NONE where there is no file to be positioned in --
     the `$/eval' channel -- which is also how that caller keeps the
     behaviour it had before any of this. *)
  fun exnToReportIn linesOpt bounds i e = let
    val fallback =
      case PolyML.Exception.exceptionLocation e of
        (* A HOL kernel exception (raised from Theory.new_theory or
           similar) carries a location inside the HOL source that
           raised it — mapping its byte offset via the current file's
           `lines` table produces a nonsense line.  Trust the
           location only when its `file` field is empty (meaning
           "the anonymous compile unit we're currently feeding to
           PolyML.compiler"). *)
        SOME (l as {file = "", ...}) => locToRange l
      | _ => (i, i)
    val {range, message, segments} = !LSPExtension.exnReport e
    (* `locn' columns count bytes, so the conversion out of them does
       too; `encDiagAt' turns the byte offsets back into whatever the
       client negotiated.  Going through the client's units here would
       agree under utf-8 and skew every position on a line holding a
       non-ASCII character under utf-16. *)
    val pos =
      case (linesOpt, range) of
        (SOME lines, SOME (p1, p2)) => let
          val (lo, hi) = bounds
          val s = LSPExtension.fromLineColBytes lines p1
          (* `p2' names the last character, and the byte after it is
             what a range ends at.  Widening here rather than in the
             column keeps a region ending at a line's last character
             from collapsing: that column is past the line, and
             `fromLineColBytes' clamps it back. *)
          val t = LSPExtension.fromLineColBytes lines p2 + 1
        in
          if lo <= s andalso s < t andalso t <= hi then (s, t)
          else fallback
        end
      | _ => fallback
    (* The message is about rendering, not about position, so it
       stands even where the position above was refused. *)
    val msg = case message of
                  SOME m => encString m
                | NONE => encPretty textWidth (exceptionMessage e)
  in
    Error {hard = true, pos = pos, msg = msg, code = NONE,
           segs = segments}
  end

  fun exnToReport i e = exnToReportIn NONE (0, 0) i e

  fun mergeInto msg buf =
    case (msg, DArray.last buf) of
      (CompilerOut (pos', [s]), SOME (CompilerOut (pos, ss))) =>
      if pos = pos' then DArray.setLast (buf, CompilerOut (pos, s :: ss))
      else DArray.push (buf, msg)
    | (ToplevelOut (pos', [s]), SOME (ToplevelOut (pos, ss))) =>
      if pos = pos' then DArray.setLast (buf, ToplevelOut (pos, s :: ss))
      else DArray.push (buf, msg)
    | _ => DArray.push (buf, msg)

  (* The same coalescing as `mergeInto', for a stream that cannot wait
     for the end.

     Poly's pretty printer calls the output function once per item --
     "val", " ", "it", " ", "=", ... -- and a stream that forwarded
     each report as it arrived left a client no way to tell those
     apart from successive lines: `val it = 39 : int' reached the
     transcript as ten of them.  So text is held here until its
     newline comes, and what goes out is always whole lines.

     `flush' is what makes a chunk that printed without a trailing
     newline arrive at all, and every other kind of report runs it
     first: an error sent while output was pending would otherwise
     overtake the output that preceded it. *)
  fun lineBuffer send = let
    (* Toplevel output or compiler output, where it came from, and the
       part of it that has no newline yet. *)
    val pending: (bool * int * string) option ref = ref NONE
    fun emit (_, _, "") = ()
      | emit (true, pos, s) = send (ToplevelOut (pos, [s]))
      | emit (false, pos, s) = send (CompilerOut (pos, [s]))
    fun flush () = case !pending of
        NONE => ()
      | SOME p => (pending := NONE; emit p)
    (* One past the last newline; 0 when there is none. *)
    fun afterLastNL s = let
      fun go i = if i < 0 then 0
                 else if String.sub (s, i) = #"\n" then i + 1
                 else go (i - 1)
      in go (size s - 1) end
    fun add (k, pos, s) = let
      val s = case !pending of
          SOME (k', pos', prev) =>
          if k' = k andalso pos' = pos then (pending := NONE; prev ^ s)
          else (flush (); s)
        | NONE => s
      val i = afterLastNL s
      in
        if i = 0 then pending := SOME (k, pos, s)
        else (emit (k, pos, String.substring (s, 0, i));
              pending :=
                (if i < size s then SOME (k, pos, String.extract (s, i, NONE))
                 else NONE))
      end
    fun msg (ToplevelOut (pos, ss)) = add (true, pos, concat (rev ss))
      | msg (CompilerOut (pos, ss)) = add (false, pos, concat (rev ss))
      | msg m = (flush (); send m)
    in {msg = msg, flush = flush} end

  fun getHoldep text = let
    val {read, ...} = HOLSource.stringToReader {quietOpen = false, print = fn _ => ()} text
    in
      Binarymap.foldr (fn (a, _, r) => a :: r) [] (Holdep_tokens.reader_deps ("", read))
      handle _ => []
    end

  fun compileForReport uri code startByte stopAfter lastPos builtTree
                       onDecStarted' onDecCompleted report = let
    (* The line table for `code', for turning a HOL exception's
       `locn.LocA' line/column back into a byte offset.  Built on first
       use and not before: a compile that raises nothing never pays for
       the scan, and most compiles raise nothing. *)
    val codeLinesRef = ref (NONE : LSPExtension.lines option)
    fun codeLines () =
      case !codeLinesRef of
          SOME ls => ls
        | NONE => let val ls = LSPExtension.mkLineCounter code
                  in codeLinesRef := SOME ls; ls end
    (* A deferred proof belongs to the declaration being compiled when it
       is enqueued, so record that declaration's start as each one
       begins.  Elaboration is single-threaded, so a plain ref is
       enough.

       Also which occurrence of its name that declaration is.  The pool
       identifies a proof by name -- the only identity an edit above it
       does not move -- so a repeated name, `Theorem foo' and a later
       `Theorem foo[allow_rebind]', needs the number to go with it.
       Counted here because the buffer is the only authority on how
       many times a name occurs: counting from the pool's own entries
       invented a second `Real_thm' for a file that has one, the
       entries being a mixture of live and moved-since offsets.

       Skipped entirely unless proofs are being deferred: the number is
       the pool's alone, and `bufferSymbols` parses the whole file,
       which on a resumed compile re-elaborating one declaration is the
       dominant cost of the pass. *)
    val decOrds = let
      fun add ((start, _, n), acc) = Binarymap.insert (acc, start, n)
      val empty = Binarymap.mkDict Int.compare
      in
        if not (!LSPExtension.deferProofs) then empty
        else List.foldl add empty (declOrds (bufferSymbols code))
             handle _ => empty
      end
    (* The compile driver's notion of where a declaration begins and
       the outline's normally agree, so the exact hit is the usual
       answer.  The fold is the fallback for a disagreement: it visits
       in increasing key order, so the last declaration at or before
       `off` wins, and a file with none gives the first occurrence. *)
    fun ordAt off =
      case Binarymap.peek (decOrds, off) of
          SOME n => n
        | NONE =>
          Binarymap.foldl (fn (start, n, best) =>
                              if start <= off then n else best)
                          1 decOrds
    fun onDecStarted off = (
      LSPExtension.currentProofOffset := off;
      LSPExtension.currentProofOrd := ordAt off;
      onDecStarted' off)
    val _ = HOL_IDE.initialize {
      text = code,
      filename = uri,
      (* `unclosed quotation` / `expected ...` almost always mean an
         in-progress edit; surface those as Warning, not Error.  So does
         a theory name disagreeing with the file name: the header
         recompiles on every keystroke, so the name a user is part-way
         through typing disagrees at each one. *)
      parseError = fn pos => fn s => let
        val soft = String.isSubstring "unclosed quotation" s
                   orelse String.isSubstring "expected" s
                   orelse String.isSubstring "does not match file" s
      in report (Error {hard = not soft, pos = pos, msg = encString s,
                        code = NONE, segs = []}) end,
      compilerOut = fn s => report (CompilerOut (!lastPos, [s])),
      toplevelOut = fn s => report (ToplevelOut (!lastPos, [s])),
      progress = fn i => (lastPos := i; report (Progress i)),
      error = fn {hard, location, message, ...} => report (Error {
        hard = hard, pos = locToRange location,
        msg = encPretty textWidth message, code = NONE, segs = []}),
      (* The declaration's own start as the floor for a claimed
         position, so an exception cannot squiggle something above the
         declaration that raised it. *)
      runtimeExn = fn e => report (exnToReportIn (SOME (codeLines ()))
                                                 (!lastPos, size code)
                                                 (!lastPos) e),
      builtTree = builtTree,
      onDecStarted = onDecStarted,
      onDecCompleted = onDecCompleted,
      startByte = startByte,
      stopAfter = stopAfter }
    in lastPos := size code end

  (* Materialise an `encode` (`(string -> unit) -> unit`) into a plain
     string.  Used to build dedup keys for Error reports whose `msg`
     is a pretty-printer callback. *)
  fun encodeToString enc = let
    val buf = ref []
    fun sink s = buf := s :: !buf
    val () = enc sink
    in String.concat (rev (!buf)) end

  (* Drop later Error reports whose (pos, msg) matches an earlier one.
     A single mis-typed dec often triggers multiple parser recovery
     passes each emitting the same "expected 'QED'" / "expected an
     expression" pair -- users don't need to see them twice.  Non-
     Error reports pass through unchanged. *)
  (* What makes two reports the same report: where they point and what
     they say.  Shared with the walker's accumulation below, so that
     revisiting a failing tactic adds nothing and a second failure
     elsewhere in the same proof adds an entry of its own. *)
  fun reportKey (Error {pos = (s, e), msg, ...}) =
        SOME (Int.toString s ^ ":" ^ Int.toString e ^ ":"
              ^ encodeToString msg)
    | reportKey _ = NONE

  fun dedupReports d = let
    val seen = ref (Binaryset.empty String.compare)
    val out = DArray.new (DArray.size d, Completed)
    fun step r = case reportKey r of
        SOME k =>
          if Binaryset.member (!seen, k) then ()
          else (seen := Binaryset.add (!seen, k);
                DArray.push (out, r))
      | NONE => DArray.push (out, r)
    val () = DArray.app step d
    in out end

  (* A per-theorem diagnostic map holds a *list*: one failure can be
     marked in more than one place.  Counting entries would count
     theorems, and the count is what decides whether anything moved
     since the last publish -- so a theorem that grows a second
     squiggle would never ship it. *)
  fun nReports m = Binarymap.foldl (fn (_, l, n) => n + length l) 0 m
  fun pushReports (d, m) =
      Binarymap.app (fn (_, l) => List.app (fn r => DArray.push (d, r)) l) m

  (* The diagnostic covering `offset' that has annotated spans to
     offer, as `(start, end, segments, message)'.

     Same union `publishAllDiagnostics' sends -- compile, walker and
     pool -- so what a hover says here and what the squiggle says
     cannot come apart.  Innermost wins: a tactic failure's squiggle
     sits inside the declaration's, and the narrower one is the one
     the cursor is really on.  Reports with no segments are skipped
     rather than returned empty, so a plain diagnostic does not mask
     a rich one that also covers the position. *)
  fun richReportAt ({lastTrees, walkerDiags, proofDiags, ...}: file_data)
                   offset = let
    val {parse, ...} = Sref.value lastTrees
    val compileDiags = #diags parse
    val wd = Sref.value walkerDiags
    val pd = Sref.value proofDiags
    val all = DArray.clone (compileDiags,
                DArray.size compileDiags + nReports wd + nReports pd)
    val _ = pushReports (all, wd)
    val _ = pushReports (all, pd)
    (* An exception with no usable `locn' is squiggled zero-width at
       the declaration's start, and a zero-width span covers no
       cursor at all -- so count it as one character wide, or such an
       error could never be asked about.  Widths are compared the same
       way, which keeps a real one-character squiggle from losing the
       innermost-wins tie to it. *)
    fun width (s, e) = Int.max (e - s, 1)
    fun pick (Error {pos = (s, e), segs, msg, ...}, best) =
          if List.null segs orelse offset < s orelse offset >= s + width (s, e)
          then best
          else (case best of
                    SOME (bs, be, _, _) =>
                      if width (s, e) < width (bs, be)
                      then SOME (s, e, segs, msg) else best
                  | NONE => SOME (s, e, segs, msg))
      | pick (_, best) = best
  in
    DArray.foldl pick NONE all
  end

  (* Emit `$/proofStates` for `uri`: one change in what the
     proof-checking pool is doing.

       {"uri": ..., "states": [{"pos": {"line": l, "character": c},
                                "name": "foo",
                                "status": "checking" | "proved" | "failed"
                                        | "suspended" | "diverged"
                                        | "cheated" | "timedout",
                                "detail": "..."}, ...]}

     `detail` is present only for `failed`, `suspended`, `diverged` and
     `timedout`.

     A transition stream, not a snapshot: merge each state in, keyed by
     `pos`.  The pool announces every change from the thread that causes
     it -- `checking` when a proof is forked, its verdict when it
     settles, `cheated` when its entry is dropped -- so a client that
     accumulates them tracks the pool exactly.

     There is deliberately no full-state message.  Sending one cannot be
     made correct: the state has to be sampled and only then sent, so a
     worker settling in between has its newer verdict overwritten by the
     older sample.  Per proof the transitions are ordered, which is what
     a client needs.

     Positions shift when the buffer is edited, but an edit invalidates
     the proofs it reaches, and those are announced as `cheated` under
     their old positions before any new ones are announced.

     A position rather than a range: a client wanting to decorate the
     whole Theorem-QED block can find the end itself, and ranges can be
     added if one would rather not.  The position is where the proof
     *is*, not what the pool calls it -- identity is the name and the
     occurrence number (`site`), the only handle an edit above a proof
     does not move.

     A declaration *absent* from the list is one the pool is not working
     on.  Per the state model in LSPExtension: if the compile has reached
     it, it is `cheated` -- statement and tactic type-check, and the
     proof is taken on trust; if not, it is `unseen`.  The server does
     not distinguish those on the wire, having no list of declarations
     past the compile frontier; a client can tell them apart from its own
     parse and the last `$/compileProgress`. *)
  fun sendProofStates uri lines states = let
    fun statusName st =
        case st of
            LSPExtension.Unseen => "unseen"
          | LSPExtension.Cheated => "cheated"
          | LSPExtension.Checking => "checking"
          | LSPExtension.Proved => "proved"
          | LSPExtension.Failed _ => "failed"
          | LSPExtension.Suspended _ => "suspended"
          | LSPExtension.Diverged _ => "diverged"
          | LSPExtension.TimedOut _ => "timedout"
    (* The budget that was hit, not how long the replay actually ran:
       the latter is not known -- the point of the state is that nobody
       waited to find out -- and the former is the number a reader can
       act on, raising it being the response. *)
    fun detailOf st =
        case st of
            LSPExtension.Failed m => SOME m
          | LSPExtension.Suspended m => SOME m
          | LSPExtension.Diverged m => SOME m
          | LSPExtension.TimedOut t => SOME (Time.fmt 0 t ^ "s")
          | _ => NONE
    (* Milliseconds, and only when the proof actually ran.  A client
       folding this stream is usually asking "is the file healthy",
       but the other question it gets asked -- "which proof is slow" --
       had no answer at all before, because `proof_status` carries a
       verdict and no cost. *)
    fun encState ({site, offset, status} : LSPExtension.proof_state) print = (
        print "{\"pos\":"; encPosLC lines offset print;
        print ",\"name\":"; encString site print;
        print ",\"status\":"; encString (statusName status) print;
        (case LSPExtension.proofElapsed site of
             NONE => ()
           | SOME t => (print ",\"elapsedMs\":";
                        print (IntInf.toString (Time.toMilliseconds t))));
        (case detailOf status of
             NONE => ()
           | SOME m => (print ",\"detail\":"; encString m print));
        print "}")
    in
      send (mkNotif "$/proofStates" (fn print => (
        print "{\"uri\":"; encString uri print;
        print ",\"states\":"; encArray encState states print;
        print "}")))
    end

  (* Give up on the proofs a compile is about to invalidate, and tell the
     client.  `resumeStart` is where it will re-elaborate from, NONE
     meaning the whole file.

     `inProofBody` is the declaration containing the edit, when the edit
     lies inside a `Proof ... QED` body.  That case is worth separating
     out, because a tactic contributes nothing to the elaboration
     context: every later declaration's statement parses to the same term
     against the same context, so the proofs already running on them are
     still the right proofs and only the edited one need be abandoned.
     The pass that follows re-enqueues all of them anyway; `check`
     recognises the ones already in progress and leaves them running
     rather than forking a second copy.

     Text being unchanged is *not* on its own enough to justify this.  A
     declaration below an edited *definition* also has unchanged text,
     but its context has changed, so its statement can parse to a
     different term.  Hence the test is "the edit is confined to a
     tactic", not "this declaration was not touched".

     The declaration's start is safe to compare against offsets recorded
     in the previous pass for the same reason the resume decision is: an
     edit cannot move anything before itself. *)
  fun invalidateProofs {resumeStart, inProofBody} = (
    case (inProofBody, resumeStart) of
        (SOME d, _) => !LSPExtension.cancelProofAt d
      | (NONE, NONE) => !LSPExtension.cancelAllProofs ()
      | (NONE, SOME b) => !LSPExtension.cancelProofsAtOrAfter b)

  (* The declaration whose `Proof ... QED` body contains the edit, if the
     edit is in one.  `findEnclosingTheorem` answers exactly that and is
     the same walk the goal-state handler does.  Its `compileDone`
     argument only reaches the `theorem_context` it builds, which we
     discard, so anything will do here. *)
  (* A `Termination' body is a tactic body and `findEnclosingTheorem'
     now answers for it, but it is deliberately not one of these.  The
     fast path's warrant is that re-elaborating the edited declaration
     leaves every later one alone, and a `Definition' declares a
     constant: that warrant has not been established here, so the
     conservative branch is kept rather than silently widened.  Nothing
     stops it being claimed later, with a test of its own. *)
  fun proofBodySpan text off =
      (case off of
           NONE => NONE
         | SOME b =>
           (case findEnclosingTheorem false false text b of
                SOME (span, {terminationOf = NONE, ...}) => SOME span
              | _ => NONE))
      handle Empty => NONE
  fun proofBodyAt text off = Option.map #1 (proofBodySpan text off)

  (* Tell the client the file is not being compiled, and why.  Sent
     when the block is first recorded and again on each later edit that
     leaves the declared dependencies unchanged, so a client can show
     the state without having to remember it. *)
  fun sendDepsBlocked uri ({mods, message}: deps_blocked) =
      send (mkNotif "$/compileBlocked" (fn print => (
        print "{\"uri\":"; encString uri print;
        print ",\"modules\":"; encArray encString mods print;
        print ",\"message\":"; encString message print;
        print "}")))

  (* Record the block, and announce it once where the user will see it
     without opening the LSP log: the file simply going quiet is the
     one thing worse than the cascade of squiggles this replaces. *)
  fun markDepsBlocked uri ({depsBlocked, ...}:file_data) b = let
    (* Only the first block says so out loud.  A user fixing the header
       gets a compile attempt per edit, and most of those attempts fail
       again while the name is half-typed; one warning per keystroke is
       worse than the silence it is there to explain. *)
    val fresh = case !depsBlocked of DepsBlocked _ => false | _ => true
    in
      depsBlocked := DepsBlocked b;
      sendDepsBlocked uri b;
      if fresh then
        warnUser ("HOL: not compiling " ^ OS.Path.file uri ^ ": "
                  ^ #message b ^ " (edit the Ancestors / Libs header to "
                  ^ "try again)")
      else ()
    end

  (* The buffer's outline, parsed at most once per text version: the
     outline is asked for on every edit, and `workspace/symbol' asks
     every open buffer on every keystroke of the search box. *)
  fun symbolsOfText symbols (text, version) = let
    fun parse () = let val syms = bufferSymbols text
                   in symbols := SOME (version, syms); syms end
    in
      case !symbols of
        SOME (v, syms) => if v = version then syms else parse ()
      | NONE => parse ()
    end

  fun symbolsOf ({lastTrees, symbols, ...}: file_data) = let
    val {text = {text, version, ...}, ...} = Sref.value lastTrees
    in symbolsOfText symbols (text, version) end

  (* What the buffer declares, under the names a proof there would be
     given, and the text version it was read from.

     This is what lets a client forget a proof whose `Theorem' block
     has been deleted.  The pool cannot tell it: an entry it drops is
     announced `cheated' whether an edit merely reached the proof or
     whether the declaration is gone, and a client that forgot every
     `cheated' would under-count the proofs still waiting to be
     re-checked.  The buffer's outline can tell it, and does.

     Every declaration, not only the ones that can carry a proof: the
     `Theory' header and each `val' and `fun' are in here too.  The
     question a client asks is "is the name I am holding still
     declared?", and for that a superset is not merely harmless but
     safer.  Narrowing it means filtering on declaration kind, and a
     filter that is wrong errs by dropping a name that *is* declared --
     which silently deletes a live proof from the tally, the failure
     this is here to fix.  Erring the other way keeps a name a moment
     longer, and the next pass settles it.

     Names, not verdicts.  A snapshot of what the pool *thinks* cannot
     be sent correctly -- it would have to be sampled and only then
     put on the wire, so a worker settling in between would have its
     newer verdict overwritten by the older sample.  Nothing a worker
     does can add or remove a declaration from the buffer, so this
     list has no such race; it says which names are legitimate, and
     leaves every verdict to `$/proofStates'.

     Read from one snapshot of `lastTrees' so that the version and the
     names cannot come from different texts. *)
  fun proofCensus ({lastTrees, symbols, ...}: file_data) = let
    val {text = {text, version, ...}, ...} = Sref.value lastTrees
    val syms = symbolsOfText symbols (text, version)
    in
      (version,
       map (fn (_, nm, n) => LSPExtension.qualifyProof nm n) (declOrds syms))
    end

  (* Is this proof site still one the buffer declares?  A failed proof
     waits in `pendingFailures' for a compile to finish before its
     diagnostic can be placed, and the user can delete the theorem in
     between -- and placing it is precisely putting an entry *back*
     into `proofDiags', under a key no later transition will remove,
     pointing into text that has gone. *)
  fun proofStillDeclared v site =
      List.exists (fn s => s = site) (#2 (proofCensus v))

  (* The range to squiggle for a proof: the theorem's own name, via
     the outline symbol whose span covers the declaration's start byte.
     Falls back to that byte itself -- the `Theorem' keyword, visible
     if less pointed -- when no symbol covers it, which is a proof
     inside a declaration whose name the outline did not recognise. *)
  fun proofRange v limit offset = let
    fun containing [] = NONE
      | containing (Sym {span = (s, e), selSpan, ...} :: rest) =
        if s <= offset andalso offset < e then SOME selSpan
        else containing rest
    val (s, e) = case containing (symbolsOf v) of
                     SOME sp => sp
                   | NONE => (offset, offset + 1)
    (* Byte offsets: `encDiag' turns them into line/column against
       whatever text is current when the diagnostic goes out.  Clamped
       because the offset was recorded against the text the proof was
       elaborated from, which an edit may have shortened since. *)
    fun clamp i = Int.max (0, Int.min (i, limit))
    in (clamp s, clamp e) end

  (* What a verdict means for the file, as a diagnostic.
     `Failed' is an error: the real build would have raised out of
     `store_thm_at', so nothing below it is trustworthy.  `Diverged' is
     a warning about our *model* of the file rather than about the
     file -- the proof itself went through -- so it says what is
     actually wrong.  `TimedOut' is a warning for a third reason again:
     nothing is known to be wrong with anything.  It says only that the
     server stopped waiting, which a reader needs to see, because the
     alternative is a theorem that silently never gets checked.  The
     remaining states are not diagnostics: they say the pool has no
     complaint, or none yet. *)
  (* `exn_to_string' comes with a leading newline and wraps, which in
     a diagnostic reads as a blank first line.  One line is what a
     gutter tooltip and a `flymake' echo want. *)
  fun oneLine str =
      String.concatWith " " (String.tokens Char.isSpace str)

  (* `(hard, code, message)'.  Only the timeout is coded: it is the one
     verdict whose cure is a server setting rather than a change to the
     proof. *)
  fun proofDiagOf status =
    case status of
        LSPExtension.Failed msg =>
        SOME (true, NONE, "proof failed: " ^ oneLine msg)
      (* Not a diagnostic.  Suspending is how a long proof is meant
         to be split up, and the verdict is not a report that our
         model is wrong but the thing that *corrects* it: it puts the
         proof in the no-cheat set, and the pass that follows stashes
         the theorem exactly as a build would.  By the time a reader
         saw the warning its claim had stopped being true, and what it
         marked was a file doing the right thing.  The subgoal names
         still travel, on the pool's `suspended' status. *)
      | LSPExtension.Suspended _ => NONE
      | LSPExtension.Diverged detail =>
        SOME (false, NONE,
              "proof produced " ^ detail ^
              ", so what elaboration stood in for this theorem was \
              \not what the proof gives")
      | LSPExtension.TimedOut t =>
        SOME (false, SOME "hol.proofTimeout",
              "proof not checked: still running after " ^ Time.fmt 0 t ^
              "s, so the server stopped waiting for it")
      | _ => NONE

  (* The squiggles for one located failure.  A walk that stops at a
     combinator reports the combinator and, separately, the paren
     closing what it brackets -- so the branch is marked at its two
     ends and the text between them, which is what is being written,
     is left clean.  The closing marker carries a message of its own:
     a client shows it on its own, away from the first. *)
  fun failReports (pos, close, msg) = let
    (* A blown budget is the one walker failure a reader can be offered
       an action on, and the action raises the budget rather than
       touching the file -- so it, and not a tactic that genuinely
       failed, carries the code.  Decided here because this is the only
       place walker failures become diagnostics, so there is nowhere
       else for the two to be told apart inconsistently.

       The closing marker is deliberately uncoded: it is the second
       half of one failure, and offering the same action twice on the
       same proof reads as two separate things to fix. *)
    val code = if LSPExtension.isWalkBudgetReport msg
               then SOME "hol.walkBudget" else NONE
  in
    Error {hard = true, pos = pos, msg = encString msg, code = code,
           segs = []} ::
    (case close of
         NONE => []
       | SOME p =>
         [Error {hard = true, pos = p, code = NONE,
                 msg = encString "end of the failing branch", segs = []}])
  end

  (* Emit publishDiagnostics for `uri` combining the last-completed
     compile's diagnostics and any walker-observed runtime squiggles. *)
  fun publishAllDiagnostics uri
                            ({lastTrees, walkerDiags, proofDiags,
                              publishLock, ...}:file_data) =
    Sref.update publishLock (fn held => let
    val {text, parse} = Sref.value lastTrees
    val {lines, version, ...} = text
    val compileDiags = #diags parse
    val wd = Sref.value walkerDiags
    val pd = Sref.value proofDiags
    val total = DArray.size compileDiags + nReports wd + nReports pd
    val snapshot = DArray.clone (compileDiags, total)
    val _ = pushReports (snapshot, wd)
    val _ = pushReports (snapshot, pd)
    val snapshot = dedupReports snapshot
    val encDiag = encDiagAt lines
  in
    send (mkNotif "textDocument/publishDiagnostics" (fn print => (
      print "{\"uri\":"; encString uri print;
      print ",\"version\":"; encInt version print;
      print ",\"diagnostics\":"; encDArray encDiag snapshot print;
      print "}")));
    held
  end)

  (* Filled in once `goalStateAtPos` exists, which is below the compile
     that installs the hook calling this.  Given a failed proof's
     declaration offset and the pool's message, it finds the step the
     proof stops at and records the message there. *)
  val localiseFailure :
      (string -> file_data -> {site: string, offset: int, msg: string}
       -> unit) ref =
    ref (fn _ => fn _ => fn _ => ())
  val drainFailures : (string -> file_data -> unit) ref =
    ref (fn _ => fn _ => ())

  (* Fold one proof-state transition into this file's diagnostics and
     re-publish if that changed anything.  Runs on the worker that
     settled the proof, so it must not raise; the caller wraps it. *)
  fun updateProofDiag uri (v as {proofDiags, lastTrees, compile,
                                 ...}: file_data)
                      {site, offset, status} = let
    val {text = {text, ...}, ...} = Sref.value lastTrees
    (* Publishing from here while a compile is running would undo that
       compile's own publishDiagnostics: it sends its in-progress list,
       this one sends the frozen `lastTrees' prefix -- and during a
       compile `lastTrees' is still the *previous* text's, because it is
       assigned last.  A verdict landing in that window would drop the
       diagnostics the compile had just reported.  So while the compile
       is alive, leave it to `sendDiags', which merges these entries
       too, and to the catch-up publish once `lastTrees' is current. *)
    fun republish () =
        if compileRunning compile then () else publishAllDiagnostics uri v
    val next =
        Option.map (fn (hard, code, msg) =>
                       Error {hard = hard,
                              pos = proofRange v (size text) offset,
                              msg = encString msg, code = code, segs = []})
                   (proofDiagOf status)
    (* One critical section.  Pool workers settle concurrently and every
       one of them lands here, so reading the map, deciding, and writing
       it back as three steps let one worker's entry overwrite another's
       -- and let the `checkProofs: false` handler's clear be undone by
       a worker that had already read the map.  Reports whether anything
       moved, since the publish must not happen under the lock. *)
    val changed =
        Sref.gen_update proofDiags
          (fn pd =>
              (* Nothing goes in once proof checking is off: a worker
                 that settled just before the `checkProofs: false'
                 handler cleared the map is past the cancellation, and
                 its entry would stand with nothing left to remove it.
                 Making the atomic step atomic is not enough on its own
                 -- that stops a stale *map* going back, not a fresh
                 entry. *)
              if not (!LSPExtension.deferProofs) then
                (case Binarymap.peek (pd, site) of
                     NONE => (pd, false)
                   | SOME _ => (#1 (Binarymap.remove (pd, site)), true))
              else
              case (Binarymap.peek (pd, site), next) of
                  (NONE, NONE) => (pd, false)
                | (SOME _, NONE) => (#1 (Binarymap.remove (pd, site)), true)
                (* Re-published even when the entry looks the same: the
                   text it points into may have moved under it. *)
                | (_, SOME d) => (Binarymap.insert (pd, site, [d]), true))
    in
      if changed then republish () else ()
    end

  (* Drop the proof diagnostics of declarations the buffer no longer
     has, given the census of the ones it does.

     `proofDiags' is deliberately not cleared by a compile -- the pool
     owns each entry's lifetime and announces every change, the
     `Cheated' of a dropped proof included, so a compile that reuses
     its entries would wipe squiggles with nothing left to restore
     them.  That argument holds for a proof that still exists.  For one
     whose `Theorem' block has been deleted there is no transition left
     to come: a pass that stops early never reaches it to announce
     anything, and the entry would outlive the text it points into.
     The census is what distinguishes the two.

     Called from `finishPass', where `lastTrees' is current, so the
     publish is the catch-up one that `updateProofDiag' defers to. *)
  fun dropDeadProofDiags uri (v as {proofDiags, ...}: file_data) sites = let
    val live = Binaryset.addList (Binaryset.empty String.compare, sites)
    val changed =
        Sref.gen_update proofDiags
          (fn pd => let
             val dead = Binarymap.foldl
                          (fn (site, _, acc) =>
                              if Binaryset.member (live, site) then acc
                              else site :: acc)
                          [] pd
             in (List.foldl (fn (site, m) => #1 (Binarymap.remove (m, site)))
                            pd dead,
                 not (null dead))
             end)
    in
      if changed then publishAllDiagnostics uri v else ()
    end

  fun startCompile uri (v as {compile, lastTrees, debounce, minEditOffset,
                              walkerDiags, proofDiags, depsBlocked,
                              publishLock,
                              compiledText, reusableFrom, lastProofGen,
                              lastBaseSnap, nsLayer, nsGen, ...}:file_data) =
    (* Every route to a compile comes through here -- didOpen,
       didChange's debounce, didSave, `$/hol/retryCompile', and the
       proof pool's retract -- so this is the one place the binding has
       to be checked. *)
    if not (mayCompile uri) then
      logMessage ("not compiling " ^ uri ^
                  ": this server is bound to another script")
    else (
    (* Invalidate any pending scheduleCompile thread: their epoch
       check will see the new value and self-abort. *)
    Sref.update debounce (fn n => n + 1);
    (* Runtime squiggles from the walker are always stale w.r.t. the
       new compile -- clear them so a fix removes squiggles even
       before the user visits the theorem to re-run the walker. *)
    Sref.update walkerDiags (fn _ => Binarymap.mkDict String.compare);
    let
    (* The dependencies the file declares, and where it names them.
       A failure to load one of these is fatal to the whole file, so
       it is tracked apart from the rest: `getHoldep' reports every
       module the text mentions, basis structures included, and
       "Cannot find file" for one of those is routine and harmless.
       A module the file itself defines is not among them --
       `Holdep_tokens' drops a `structure M = ...' whose every mention
       follows it -- because loading the real one in its place is how
       `bossLib' came to seal `list' out from under `listScript.sml'. *)
    val {bare = hdrBare, header = hdrSeen, theory = hdrTheory,
         mods = declared} =
        headerModules (#text (#text (Sref.value lastTrees)))
    val declaredNames = map #name declared
    (* A file whose declared dependencies did not load gets no compile
       at all until that list changes.  The check is the list itself
       rather than a general "has the file changed": nothing the user
       types in the body can make a missing ancestor appear, so
       recompiling on it would redraw the same diagnostics at the cost
       of a whole elaboration, and the goal-state walker and hover
       would answer from an environment that cannot be right.  Editing
       the header is the one edit that can change the answer -- and it
       is also how a user retries after building the ancestor outside
       the editor, since any change and its undo both land here.

       The record survives an attempt that blocks again, which is what
       tells the second block it is not the first, and so not worth
       another warning; a compile that gets through clears it. *)
    val stillBlocked = case !depsBlocked of
        DepsBlocked (b as {mods, ...}) =>
          if declaredNames = mods then SOME b else NONE
      | _ => NONE
    in
    case stillBlocked of
      SOME b => sendDepsBlocked uri b
    | NONE =>
    let
    (* Take the mark rather than reading it and clearing it at the end:
       a pool worker lowers it when a proof retracts, and between the
       read that chose the resume point and the clear that followed,
       such a retraction was simply dropped -- so the suspending proof
       never caused the re-elaboration it exists to ask for, and every
       declaration below stayed elaborated against a theorem a real
       build would not have saved.  Taken here, a worker's mark lands
       after this pass has read its own and so survives for the next. *)
    val editOff = Sref.gen_update minEditOffset (fn m => (NONE, m))
    (* Taking it means owning it: nothing below re-lowers the mark, and
       between here and the fork there are sends, a cancellation sweep
       and a snapshot search, any of which can raise into the callers'
       `handle _ => ()`.  Losing it there is permanent rather than
       self-healing -- a retraction's `addNoCheatSite` has already
       returned true and will not fire for that site again -- so the
       mark goes back if this pass does not get as far as compiling. *)
    fun putBack () =
        case editOff of
            NONE => ()
          | SOME off => bumpMinEdit minEditOffset off
    in
    (
    (* Nothing to do if the last parse ran to completion and nothing has
       marked a point needing re-elaboration.  An edit always arrives via
       `carryOverSnapshots`, which clears `done`, so the second condition
       is what lets a *non*-edit ask for a recompile of unchanged text --
       which is how discovering that a proof suspends gets acted on. *)
    if #done (#parse (Sref.value lastTrees)) andalso not (isSome editOff) then
      (!LSPExtension.notifyCompileStart editOff;
       invalidateProofs {resumeStart = NONE, inProofBody = NONE};
       (* A rewind like any other, so it needs the claim -- but this
          branch runs inline on the message loop (`didOpen`, `didSave`
          and `$/hol/retryCompile` are dispatched there), which must
          not block behind a walk.  The reset is housekeeping for a
          pass that is not going to run, so a walk holding the state
          means skip it, not wait for it. *)
       (* Released on the raise path too.  `resetForCompile' is
          `Context.restore', `Meta.snapshotLoaded''s thunk and
          `clearFileLayer', any of which can raise; leaving the claim
          behind would not lose this reset but the process.  Nothing
          ever sets the owner back, so every later walk answers
          `pending' for ever and every later pass logs "still held
          after 30s" and reschedules itself, for ever -- a wedge whose
          only symptom is a log line every thirty seconds.  The walks
          get this from `withWalkState'; this is the one claim that
          cannot, since it takes no snapshot and claims for a
          compile. *)
       if claimCompileState ByCompile
       then (let val () = !LSPExtension.resetForCompile ()
                          handle e => (releaseCompileState (); raise e)
             in releaseCompileState () end)
       else logMessage "compile state held; skipped the reset";
       ())
    else let
    val _ = stopCompile compile
    (* Before `invalidateProofs` below, which for an edit outside any
       proof body is itself a wide cancellation. *)
    val proofGenAtEntry = !LSPExtension.proofGeneration
    val {text as {lines, ...}, parse = lastParse} = Sref.value lastTrees
    val {declSnapshots = lastSnaps, declBindings = lastBindings,
         diags = oldDiags, ...} = lastParse
    (* Which declaration's proof body the edit is in, for deciding how
       much of the pool to invalidate.

       Asked of the parser first.  While a tactic is being edited the
       answer is very often NONE for a cursor that is plainly inside a
       `Proof ... QED`: a `;` in the body leaves `parseHolKeyword` with
       no column-0 `QED` to close the declaration on, so the whole
       declaration fails to parse.  `invalidateProofs` then takes its
       wide branch and cancels every proof below the edit, which is
       why a half-typed tactic greyed out the rest of the file until
       some pass ran to the end of it.

       So fall back to the column-0 keywords, which is the same thing
       the parser anchors on (`HOLSourceParser`'s `colZero`) and the
       one piece of structure a broken tactic body cannot disturb:
       whatever the user has typed between `Proof` and `QED`, those
       two are still in column 0 and still say where the declaration
       begins and ends.  The `Theorem` line that opens it is the
       offset the pool keys the proof on -- `onDecStarted` reports
       `decSpan`'s start, and that is the keyword itself.

       Deliberately conservative: any column-0 keyword found out of
       order gives up and lets the wide branch run.  Getting it wrong
       the other way keeps verdicts that are out of date rather than
       blanking ones that are right, and the next pass to reach the
       end of the file re-enqueues them all anyway.  `tacticOnlyEdit`
       does not use this -- the tail is reused on the strength of what
       the parser says, not of what the keywords suggest. *)
    fun tacticBodyDecl off = let
      val str = #text text
      val n = size str
      (* Walked rather than read off `lines`, the buffer's line table.
         The table is indexed by line and answers in one lookup, but
         it has no answer for a position past the last line, and this
         scans until it runs out of file -- where the walk simply
         stops.  Bounded by line length either way, and the whole
         scan costs under a millisecond on a 180KB file, once per
         compile pass behind a 300 ms debounce. *)
      fun lineStart i = let
        fun go j = if j <= 0 then 0
                   else if String.sub (str, j - 1) = #"\n" then j
                   else go (j - 1)
        in go (Int.min (i, n)) end
      fun nextLine i = let
        fun go j = if j >= n then n
                   else if String.sub (str, j) = #"\n" then j + 1
                   else go (j + 1)
        in go i end
      (* A HOL keyword opening the line at `i`, if any.  Compared
         without copying: the same test per candidate, one substring
         view instead of eleven fresh strings per line scanned. *)
      fun keywordAt i = let
        val rest = Substring.extract (str, i, NONE)
        fun match s = Substring.isPrefix s rest
                      andalso (i + size s >= n
                               orelse not (isIdentChar
                                             (String.sub (str, i + size s))))
        in List.find match holKeywords end
      (* Walk `step` from `i` until a column-0 keyword turns up; NONE
         at the end of the walk.  Every keyword that is not the one
         being looked for is a barrier: the scan stops there and the
         caller falls back to the wide branch, so the list needs to be
         complete rather than short. *)
      fun scan step i =
          if i < 0 orelse i >= n then NONE
          else case keywordAt i of
                   SOME k => SOME (i, k)
                 | NONE => scan step (step i)
      fun back i = if i <= 0 then ~1 else lineStart (i - 1)
      fun up i = scan back (back i)
      fun down i = scan nextLine (nextLine i)
      val here = lineStart off
      in
        (* `QED` must come next going down, `Proof` going up, and a
           `Theorem` or `Triviality` above that. *)
        case (down here, up here) of
            (SOME (_, "QED"), SOME (p, "Proof")) =>
            (case up p of
                 SOME (t, "Theorem") => SOME t
               | SOME (t, "Triviality") => SOME t
               | _ => NONE)
          | _ => NONE
      end
    fun editedProofBody () =
        case proofBodyAt (#text text) editOff of
            SOME d => SOME d
          | NONE => Option.mapPartial tacticBodyDecl editOff
    (* Resume decision: pick the largest snapshot with `endByte <=
       the edit mark.  If none, recompile the whole file. *)
    val resumeSnap =
      case editOff of
        NONE => NONE
      | SOME at =>
        (* `declSnapshots` is newest-first, so the first match walking
           the list is the largest `endByte <= at`. *)
        List.find (fn (s:declSnapshot) => #endByte s <= at) lastSnaps
    (* Recompiling the whole file starts from the state the file's
       first dec -- its header -- left behind, not from the boot state.
       The boot state is not a legitimate starting point once a compile
       has run in this process: `resetForCompile` rewinds
       `Meta.loadedMods`, so the holdep preload re-`quse`s the
       ancestors' generated `.sml` files.  Each of those ends in
       `Theory.load_complete`, which seals the theory in
       `KernelSig.sealed_ref` -- process-global, and deliberately
       outside `Context`, being a soundness gate rather than a cache.
       `TheoryReader` refuses the re-read, every ancestor behind it
       fails "not in ancestry", and the session stops answering
       goal-state and hover requests for good.

       Resuming from the header instead leaves the ancestors both
       loaded and in the theory graph, which makes re-running the
       header idempotent: its `open`s resolve against structures that
       are still present, and `new_theory` on the name it already holds
       restarts that segment.  An ancestor the user has *added* is
       still absent from `loadedMods`, so the preload loads it for the
       first time and `link_parents` puts it in the graph.  One the
       user has *removed* stays loaded: nothing can withdraw its
       constants, grammar and DB entries, so that case needs a fresh
       process.

       `lastSnaps` is newest-first, so its last element is the oldest
       dec captured.  That is the header unless the header itself
       drew a diagnostic, which suppresses its capture.

       When this pass's predecessor captured nothing at all,
       `lastSnaps` is empty and the base comes from `lastBaseSnap`,
       which no pass clears.  A buffer that momentarily holds no
       compilable declaration is an ordinary thing to type -- deleting
       the closer of a comment above an `Ancestors' block turns the
       whole file into one comment -- and is not a reason to go back
       to the boot
       state, which the paragraphs above say there is no coming back
       from.  Restoring a header snapshot from a pass or two ago is
       sound for the same reason restoring the previous pass's is: it
       is the ancestors and the file's own fresh theory segment, and
       the preload still runs over whatever the header says *now*.

       Genuinely empty -- a buffer no pass has ever got a declaration
       out of -- is the first compile, where the boot state is the
       right answer and nothing has been loaded to clash with. *)
    val baseSnap = case lastSnaps of
        [] => !lastBaseSnap
      | _ => SOME (#compileSnap (List.last lastSnaps))
    (* `restoreSnap` is run by the compile thread, not here -- whichever
       snapshot it is restoring.  Part of what a compile snapshot holds
       is the file's namespace layer -- `Theory foo` expands to
       `open HolKernel Parse boolLib bossLib`, whose bindings land there
       -- and that layer is thread-local (lsp_namespace.ML: a thread
       inherits nothing, so `snapshotLayer` captures on one thread for a
       thunk to install on another).  Installing it here would populate
       *this* thread and leave the compile with an empty layer, so the
       recompile could not see `ACCEPT_TAC`.

       The boot-state path is a thunk for the same reason and one
       more: `resetForCompile` ends in `LSPNameSpace.clearFileLayer`,
       and the layer is thread-local, so run here it would clear this
       thread's and leave the compile's standing.  It is the first
       compile of a buffer, and only that: `lastBaseSnap` answers for
       every later pass. *)
    val (restoreSnap, initialTrees, resumeStart, oldDiags) =
      case resumeSnap of
        NONE => (
          !LSPExtension.notifyCompileStart editOff;
          invalidateProofs {resumeStart = NONE,
                            inProofBody = editedProofBody ()};
          ((case baseSnap of
              NONE => (fn () => !LSPExtension.resetForCompile ())
            | SOME s => (fn () => !LSPExtension.restoreCompileSnap s)),
           emptyParseData 8, 0, oldDiags))
      | SOME snap => let
          val _ = !LSPExtension.notifyCompileStart editOff
          val _ = invalidateProofs
                    {resumeStart = SOME (#endByte snap),
                     inProofBody = editedProofBody ()}
          val {endByte, builtTrees, diags = snapDiags, plugins,
               ...} = snap
          (* Seed `diags` with the frozen snapshot; leave `oldDiags`
             empty so no post-`endByte` stale diagnostics from the
             previous compile leak into the LSP publish stream. *)
          val seededDiags = DArray.clone (snapDiags, DArray.size snapDiags)
          val trees : parse_data = {
            done = false, pos = endByte, builtTrees = builtTrees,
            diags = seededDiags, plugins = plugins,
            declSnapshots =
              List.filter (fn (s':declSnapshot) => #endByte s' <= endByte)
                          lastSnaps,
            (* The decs this pass is about to skip bound what they
               bound; the ones below `endByte` are about to be
               re-entered, and would otherwise be recorded twice with
               the stale copy found first. *)
            declBindings =
              List.filter (fn (b:declBinding) => #endByte b <= endByte)
                          lastBindings}
          val emptyDiags = DArray.new (0, Completed)
        in (fn () => !LSPExtension.restoreCompileSnap (#compileSnap snap),
            trees, endByte, emptyDiags) end
    (* Is every byte that changed since the last compile inside one
       declaration's `Proof ... QED` body?

       If so, nothing below that declaration can tell: a compile
       stands a proof in as an oracle over its goal, so a theorem's
       value depends on its statement alone, and the statement has not
       moved.  The tail's elaboration from the last pass is therefore
       still good, and only its byte offsets have changed -- which is
       what lets a compile stop after the edited declaration instead of
       running to the end of the file.

       Bracketed from both ends against the text the last compile
       elaborated, so it does not matter how many `didChange`s
       delivered the edit or what each one claimed to touch. *)
    (* Paired with why it was not available, for `$/compileScope`:
       with `tacticOnly` false and nothing else said, the only way to
       tell these apart was to instrument the server. *)
    val (tacticOnlyWhy, tacticOnlyEdit) = let
      val prev = !compiledText
      val cur = #text text
      in
        if prev = "" then ("no previous pass", NONE)
        else if prev = cur then
          (* The buffer is back on the text the last pass compiled: an
             undo of everything typed since, a revert, a reformat that
             changed nothing.  Something still asked for a compile --
             the edits that cancelled the pass in between left their
             mark -- but the file below the mark elaborates to exactly
             what the last pass recorded, so this is the fast path's
             case with a width of zero, not a reason to re-elaborate
             the rest of the file.

             That it was not is how a stray keystroke and its undo
             came to re-elaborate everything below them. *)
          (case proofBodySpan cur editOff of
               SOME (a, aEnd) =>
                 ("taken",
                  SOME {decStart = a, decEnd = aEnd, delta = 0, lines = 0})
             | NONE => ("text unchanged, mark outside a proof body", NONE))
        else let
          val pre = commonPrefixLen (prev, cur)
          val suf = commonSuffixLen (prev, cur, pre)
          val lastChanged = Int.max (pre, size cur - suf - 1)
          fun newlines (str, i, stop) = let
            fun go (i, n) =
              if i >= stop then n
              else go (i + 1, if String.sub (str, i) = #"\n" then n + 1 else n)
            in go (i, 0) end
          in
            case (proofBodySpan cur (SOME pre),
                  proofBodySpan cur (SOME lastChanged)) of
                (SOME (a, aEnd), SOME (b, _)) =>
                  if a = b
                  then ("taken",
                        SOME {decStart = a,
                              decEnd = aEnd,
                              delta = size cur - size prev,
                              lines = newlines (cur, pre, size cur - suf)
                                      - newlines (prev, pre, size prev - suf)})
                  else ("edit spans two declarations", NONE)
              | _ => ("edit is not inside one Proof-QED body", NONE)
          end
      end
    (* Take the fast path only when all of: the change is confined to
       one proof body; the last pass left a usable record; there is a
       snapshot to resume from at or before the edited declaration; the
       last pass reported nothing below that declaration, which is what
       the splice would drop (see `reusableFrom`); and the state that
       pass ended in is from at or below the edited declaration.
       `prev`, the newest snapshot, is that state -- still the right
       state, the edited declaration having produced the same value it
       did before.  A declaration that drew a diagnostic captures no
       snapshot, which is what the last of those guards against: were
       the newest snapshot from *above* the edit, restoring it would
       undo the declaration just compiled.

       Note what is deliberately *not* disqualifying: a diagnostic
       inside the edited declaration itself.  A tactic name in
       mid-type does not compile -- `alL_tac` on the way to `all_tac`
       -- and this pass re-elaborates that declaration anyway, so it
       reports the state of it afresh.  Requiring the whole file to be
       diagnostic-free made most keystrokes in a proof re-elaborate
       every declaration below it.

       What *is* disqualifying is the tail's proofs having been
       cancelled since.  Reusing the tail keeps them rather than
       re-enqueueing them, so it assumes they are still there -- and
       while the declaration is mid-edit its `Proof … QED` often does
       not parse at all, which sends `invalidateProofs` down the wide
       branch and takes every proof below the edit with it.  Those
       passes are abandoned by the next keystroke, so they update
       neither `compiledText` nor `reusableFrom`, and the generation
       count is the only mark they leave.  Reuse the tail then and the
       file keeps the verdicts of a buffer that no longer exists: the
       ones that were cancelled never come back, and stale items left
       in the deferred queue are forked in their place and fail on
       names the edit had removed.

       Anything else, and the whole file is re-elaborated as before. *)
    (* Reported beside `why` in `$/compileScope`: with the edit
       confined to one proof body and the tail still declined, the two
       answers are about different questions and only one of them was
       visible. *)
    val (tailWhy, reuseTail) =
      case (tacticOnlyEdit, resumeSnap, lastSnaps) of
          (SOME {decStart, decEnd, delta, lines}, SOME rs, prev :: _) =>
            let val oldDecEnd = decEnd - delta in
              if !reusableFrom < 0
              then ("last pass left no usable record", NONE)
              else if oldDecEnd < !reusableFrom
              then ("last pass reported below the declaration", NONE)
              else if proofGenAtEntry <> !lastProofGen
              then ("proofs cancelled since the last completed pass", NONE)
              else if #endByte rs > decStart
              then ("resuming below the declaration", NONE)
              else if #endByte prev < oldDecEnd
              then ("no snapshot covering the tail", NONE)
              else ("taken",
                    SOME {decStart = decStart, delta = delta, lines = lines,
                          prev = prev})
            end
        | _ => ("no tactic-only edit to reuse a tail for", NONE)
    val stopAfter = Option.map (fn {decStart, ...} => decStart + 1) reuseTail
    val _ = if dbg then
              send (mkNotif "$/compileScope" (fn print => (
                print "{\"uri\":"; encString uri print;
                print ",\"tacticOnly\":";
                print (case tacticOnlyEdit of NONE => "false" | _ => "true");
                print ",\"reuseTail\":";
                print (case reuseTail of NONE => "false" | _ => "true");
                print ",\"why\":"; encString tacticOnlyWhy print;
                print ",\"tailWhy\":"; encString tailWhy print;
                (case tacticOnlyEdit of
                     NONE => ()
                   | SOME {decStart, decEnd, delta, lines} => (
                       print ",\"decStart\":"; encInt decStart print;
                       print ",\"decEndOld\":"; encInt (decEnd - delta) print;
                       print ",\"delta\":"; encInt delta print;
                       print ",\"lines\":"; encInt lines print;
                       print ",\"reusableFrom\":";
                       encInt (!reusableFrom) print));
                print "}")))
            else ()
    val _ = if dbg andalso resumeStart > 0 then
              send (mkNotif "$/compileResumedAt" (fn print => (
                print "{\"uri\":"; encString uri print;
                print ",\"version\":"; encInt (#version text) print;
                print ",\"pos\":"; encInt resumeStart print;
                print "}")))
            else ()
    val trees = ref initialTrees
    (* How many diagnostics stood when the previous declaration was
       captured, so `captureSnap` can tell which are the current
       declaration's own.  Starts at whatever the resume seeded. *)
    val diagsAtLastSnap = ref (DArray.size (#diags initialTrees))
    (* Drop the resume seed's claims about the declaration this pass is
       about to re-elaborate.

       A resumed pass skips *compiling* everything below its resume
       point, but it re-parses the whole file, so the first declaration
       it does compile can straddle that point.  Completing a
       `Definition ... End` at the end of the file is the case that
       bites: the snapshot resumed from is the one the synthesised
       end-of-theory declaration took at the old EOF, and the
       diagnostics frozen into it include the `unclosed quotation' that
       the half-written body drew.  Appending puts the edit exactly at
       that snapshot's `endByte', so it is chosen, and the warning is
       seeded into a pass whose text no longer deserves it.  Nothing
       else removes a seeded entry, so it stood for the rest of the
       session.

       This pass derives that declaration's diagnostics afresh, so a
       seeded entry anchored inside it is either about to be reported
       again or is no longer true; either way the frozen copy has
       nothing left to say.  Done once, at the first declaration
       compiled: a seed that survives that one starts above it, and so
       above every declaration after it too.

       Seeds are picked out by index and not by position alone.
       `fetchDec' reports a declaration's parse errors before
       `onDecStarted' fires, so by the time this runs the fresh copy is
       already in the array -- and a filter that went by position would
       take it down with the stale one, leaving a quotation that is
       still open with no squiggle at all.  The seed is exactly the
       prefix the resume cloned in; everything this pass reports lands
       after it.

       `diagsAtLastSnap' goes back to the seeds that were kept, not to
       the new total, so `captureSnap' still reads anything reported
       from here on as the current declaration's own.  Counting the
       total instead would let a `Definition' that is *still*
       unterminated capture a snapshot -- its own warning would read as
       something that stood before it -- which is the bug again. *)
    val seedSize = DArray.size (#diags initialTrees)
    val seedPruned = ref (seedSize = 0)
    fun pruneSeedAt decStart =
      if !seedPruned then () else let
        val () = seedPruned := true
        val diags = #diags (!trees)
        val out = DArray.new (DArray.size diags, Completed)
        val kept = ref 0
        fun step (i, r) =
            if i >= seedSize then DArray.push (out, r)
            else case r of
                     Error {pos = (s, _), ...} =>
                       if s >= decStart then ()
                       else (kept := !kept + 1; DArray.push (out, r))
                   | _ => (kept := !kept + 1; DArray.push (out, r))
      in
        DArray.appi step diags;
        DArray.replace (diags, out);
        diagsAtLastSnap := !kept
      end
    val cancelled = ref false

    (* This pass's hold on `compileStateOwner`, released exactly once
       -- see the walk in `goalStateAtPos` for why that matters. *)
    val ownsState = ref false
    fun releaseState () =
        if !ownsState then (ownsState := false; releaseCompileState ())
        else ()
    (* Wait for whatever is rewinding the process to finish before
       rewinding it ourselves.  A walk is short and a predecessor pass
       ends at its next declaration, so this waits rather than gives
       up -- but only while this pass is still the current one, which
       is why `cancelled` is read before `Free` and not after: a
       superseded pass has nothing left to do, and the pass that
       replaced it is waiting on the same variable.

       The deadline is for neither of those.  A request thread is
       interruptible (`$/cancelRequest` calls `Thread.interrupt`), so
       a walk killed between claiming the state and installing its
       handler leaves the claim behind, and an unbounded wait would
       make that the end of compiling in this process.  Timing out
       puts the edit mark back and reschedules, so the pass returns
       rather than is dropped: a genuinely slow predecessor is
       retried, and a leaked claim shows up as a log line every 30s
       instead of as silence.

       `sync_interrupts` keeps this thread's `InterruptDefer` while it
       waits, so waiting here does not make a compile interruptible
       where running one is not. *)
    fun awaitState () = let
      (* Once, not per wake: `timed_access` re-evaluates the limit
         each time round, so a fresh `Time.now ()` here would start
         the thirty seconds again on every release it loses. *)
      val deadline = Time.now () + Time.fromSeconds 30
      in
        case Synchronized.timed_access compileStateOwner
               (fn _ => SOME deadline)
               (fn owner =>
                   if !cancelled then SOME (false, owner)
                   else case owner of
                            Free => SOME (true, ByCompile)
                          | _ => NONE) of
            SOME got => (if got then ownsState := true else (); got)
          | NONE => (
              logMessage "compile state still held after 30s; retrying";
              putBack (); scheduleCompile uri v; false)
      end

    fun compileThread () = ((if not (awaitState ()) then () else let
      val () = restoreSnap ()
      val encDiag = encDiagAt lines

      val holdepMode = !holdepMode
      val mods = case holdepMode of HoldepNone => [] | _ => getHoldep (#text text)
      (* Each planned file with the dependency that asked for it, so a
         failure while executing the plan is reported against the
         dependency that named the file rather than against the file. *)
      val files = DArray.new (8, ("", ""))
      val errors = DArray.new (1, Bind)
      (* The last byte the header claims, i.e. the end of the last name
         it declares. *)
      val headerEnd =
          foldl (fn ({pos = (_, e), ...}, m) => Int.max (e, m)) 0 declared
      val depFails = ref ([]: (string * (int * int) * exn) list)
      (* The theory this file declares, when the session has not
         already got it.  Sampled before the preload so that a seal
         found afterwards is this pass's own doing: a file recompiled
         in a process that was poisoned earlier must not be told the
         same news twice, and a theory sealed for some other reason is
         not what this is about. *)
      val thyAtRisk =
          case hdrTheory of
              NONE => NONE
            | SOME (nm, pos) =>
              if !LSPExtension.theorySealed nm then NONE else SOME (nm, pos)
      fun noteFail m e = (
        DArray.push (errors, e);
        case List.find (fn {name, ...} => name = m) declared of
          NONE => ()
        | SOME {pos, ...} => depFails := (m, pos, e) :: !depFails)
      val _ = app (fn m =>
        loadPlan (fn f => (noteLoadedFrom f;
                           DArray.push (files, (f, m)))) m
        handle e => noteFail m e) mods
      fun useFiles () = DArray.app (fn (f, m) =>
        qquse f handle e => noteFail m e) files
      (* Theories the plan proposes to read that this session has
         already got, with the module that asked for each.  Reading one
         cannot work: `Theory.load_complete' sealed it in
         `KernelSig.sealed_ref', which is outside `Context' -- a
         soundness gate, not a cache -- so no snapshot restore takes it
         back, `TheoryReader' refuses, and the theory ends up neither
         loaded nor in the graph.  Every ancestor behind it then fails
         "not in ancestry", and nothing the user can type undoes any of
         it.

         Only the from-boot restore puts an already-loaded theory back
         within `loadPlan's reach -- it rewinds `Meta.loadedMods', and
         `loadPlan' skips what is marked there -- so a non-empty list
         here says, in the one place that can see it, that the restore
         `baseSnap' exists to avoid has been taken anyway.

         Collected from the plan rather than from the exceptions the
         preload raises, for the reason `missingDeps' gives about its
         own question: a module left marked in `loadedMods' by a failed
         use raises nothing on the next attempt. *)
      val sealedReloads = let
        fun theoryOf f = let val b = OS.Path.file f in
            if String.isSuffix "Theory.sml" b
            then SOME (String.substring (b, 0, size b - size "Theory.sml"))
            else NONE
          end
        in
          DArray.foldr
            (fn ((f, m), acc) =>
                case theoryOf f of
                    SOME nm =>
                      if !LSPExtension.theorySealed nm andalso
                         not (List.exists (fn (x, _) => x = nm) acc)
                      then (nm, m) :: acc else acc
                  | NONE => acc)
            [] files
        end
      val _ = if DArray.isEmpty files andalso DArray.isEmpty errors
              then () else (
        case holdepMode of
          HoldepList => send (mkNotif "$/holdep" (fn print => (
            print "{\"uri\":"; encString uri print;
            print ",\"version\":"; encInt (#version text) print;
            print ",\"files\":"; encDArray (encString o #1) files print;
            if DArray.isEmpty errors then () else (
              print ",\"errors\":"; encDArray (encDiag o exnToReport 0) errors print;
              DArray.clear errors);
            print "}")))
        | _ => ();
        useFiles ();
        case holdepMode of
          HoldepList => send (mkNotif "$/holdepCompleted" (fn print => (
            print "{\"uri\":"; encString uri print;
            print ",\"version\":"; encInt (#version text) print;
            if DArray.isEmpty errors then () else (
              print ",\"errors\":"; encDArray (encDiag o exnToReport 0) errors print);
            print "}")))
        | _ => ())

      (* Whether the preload has just sealed the theory the header is
         about to create, and the modules it loaded on the way.  Asked
         after the loads have run, not after the plan was built: a
         module already resident seals nothing. *)
      fun sealedByPreload () =
          case thyAtRisk of
              NONE => NONE
            | SOME (nm, pos) =>
              if not (!LSPExtension.theorySealed nm) then NONE
              else SOME (nm, pos,
                         DArray.foldr (fn ((_, m), acc) =>
                                          if List.exists (fn x => x = m) acc
                                          then acc else m :: acc)
                                      [] files)

      fun beforeCompile () = let
        val ls = getPlugins ()
        in app (fn t => #beforeCompile t ()) ls; ls end
      fun afterCompile r ls = let
        val t = !trees
        fun f (t, map) = #afterCompile t (r, map)
        in trees := setPlugins (foldl f (#plugins t) ls) t; ls end

      fun updateDiags pos = let
        val {diags, ...} = !trees
        val n = DArray.size oldDiags
        val newDiags = DArray.clone (diags, DArray.size diags + n)
        fun loop i = if i >= n then () else let
          val x = DArray.sub (oldDiags, i)
          val keep = case x of Error {pos = (start, _), ...} => start >= pos | _ => true
          in if keep then DArray.push (newDiags, x) else (); loop (i+1) end
        in loop 0; DArray.replace (oldDiags, newDiags) end

      (* Only emit publishDiagnostics when what would be published has
         actually changed since the last emit -- Progress events far
         past the point where an error was found still update
         `oldDiags` (by re-merging), and re-sending an identical list
         is pure noise for the client's log.

         Compared by content, not by count.  A count told these apart
         only when their lengths differed: `updateDiags' drops the
         previous pass's entries above the progress point as it adds
         this pass's, so one error giving way to a different error at a
         different place left the total where it was, the send was
         skipped, and the client kept pointing at the old place for the
         rest of the pass.  The list has to be built to compare it
         anyway -- `dedupReports` is what decides what goes out, so it
         is what has to be keyed on -- and it already runs every
         message through `encodeToString', so the key costs a concat
         per diagnostic and no extra formatting.  Walker-detected
         runtime squiggles and proof verdicts go into it too. *)
      val lastSentKey : string list option ref = ref NONE
      (* Snapshot oldDiags for the writer thread.  A live reference
         races updateDiags on the next Progress event: DArray.replace
         mid-encode makes encDArray raise Subscript, which kills the
         writer and jams every subsequent send. *)
      fun sendDiags () = Sref.update publishLock (fn held => let
        val n = DArray.size oldDiags
        val wd = Sref.value walkerDiags
        val pd = Sref.value proofDiags
        val ws = nReports wd + nReports pd
        val snapshot = DArray.clone (oldDiags, n + ws)
        val _ = pushReports (snapshot, wd)
        val _ = pushReports (snapshot, pd)
        val snapshot = dedupReports snapshot
        val key =
            DArray.foldl
              (fn (Error {hard, pos = (s, e), msg, ...}, acc) =>
                  (if hard then "!" else "?") :: Int.toString s :: ":" ::
                  Int.toString e :: ":" :: encodeToString msg :: "\n" :: acc
                | (_, acc) => acc)
              [] snapshot
        in if SOME key = !lastSentKey then () else (
          lastSentKey := SOME key;
          send (mkNotif "textDocument/publishDiagnostics" (fn print => (
            print "{\"uri\":"; encString uri print;
            print ",\"version\":"; encInt (#version text) print;
            print ",\"diagnostics\":"; encDArray encDiag snapshot print;
            print "}"))));
          held
        end)

      (* Standard LSP window/workDoneProgress: gives eglot a
         mode-line spinner + percentage while the compile runs. *)
      val totalSize = size (#text text)
      (* Token is a bare integer; some clients (eglot) concatenate
         title and token when reporting, so we keep the token free of
         label-like text. *)
      val progressToken = allocProgressToken ()
      (* Not sent until we know a compile is actually going to run: a
         file whose dependencies did not load never starts one, and a
         begin without work behind it just flickers the client's
         progress area. *)
      fun sendProgressBegin () = (
        send (Request {
          id = Id (allocRequestId ()),
          method = "window/workDoneProgress/create",
          params = fn print => (
            print "{\"token\":"; encString progressToken print; print "}")});
        send (mkNotif "$/progress" (fn print => (
          print "{\"token\":"; encString progressToken print;
          print ",\"value\":{\"kind\":\"begin\",\"title\":\"HOL compile\",";
          print "\"cancellable\":false,\"percentage\":0,\"message\":";
          encString (OS.Path.file uri) print;
          print "}}"))))
      val lastReportedPct = ref 0
      fun sendProgressReport pos =
        if totalSize <= 0 then () else let
          val pct = FixedInt.toInt (FixedInt.fromInt pos * 100 div FixedInt.fromInt totalSize)
          in if pct <= !lastReportedPct then () else (
            lastReportedPct := pct;
            send (mkNotif "$/progress" (fn print => (
              print "{\"token\":"; encString progressToken print;
              print ",\"value\":{\"kind\":\"report\",\"percentage\":";
              encInt pct print; print "}}"))))
          end
      fun sendProgressEnd () =
        send (mkNotif "$/progress" (fn print => (
          print "{\"token\":"; encString progressToken print;
          print ",\"value\":{\"kind\":\"end\"}}")))
      (* The pass is over, and the state goes back before anyone is
         told so.  A client acts on `$/compileCompleted' by asking --
         the goals pane refreshes on it precisely because there was no
         answer before it -- and a request landing while this pass
         still holds the state is refused by `stateNotReady' with
         "pending".  On a file whose tail is worth splicing that is a
         window of hundreds of milliseconds, so the refresh the
         notification provoked was reliably the one refused, and the
         pane had nothing further to wait for.

         Releasing and announcing are one step so that an edit cannot
         separate them again; the bare `releaseState' at the end of
         the thread is the backstop for the ways out that announce
         nothing. *)
      (* `declared' is the census: what the buffer still declares, under
         the names a proof there would be given, with the `version' of
         the text it was read from.  A client keeping a tally of proofs
         drops any name the list does not mention -- that is how a
         deleted or renamed `Theorem' leaves the count.

         Sent only when proofs are being deferred, because only then is
         there a pool whose entries a client could be holding, and
         because reading the census parses the whole file.  The field
         is then *absent*, which is not the same as present-and-empty:
         absent means this server is not saying, and a client must
         leave its tally alone; empty means the buffer declares nothing
         at all and every entry goes.  An older client that knows
         neither field ignores both and behaves as it did. *)
      fun finishPass () = let
        val census = if !LSPExtension.deferProofs then SOME (proofCensus v)
                     else NONE
        val () = case census of
                     SOME (_, sites) => dropDeadProofDiags uri v sites
                   | NONE => ()
        fun encCensus print =
            case census of
                NONE => ()
              | SOME (version, sites) => (
                  print ",\"version\":"; encInt version print;
                  print ",\"declared\":"; encArray encString sites print)
        in
          releaseState ();
          sendProgressEnd ();
          send (mkNotif "$/compileCompleted" (fn print => (
            print "{\"uri\":"; encString uri print;
            encCensus print;
            print "}")))
        end
      (* The pass gave up instead, and the same order applies for the
         same reason.  No client subscribes to this today, so nothing
         asks on hearing it -- but that is a fact about the clients,
         not about when the notification is true, and the obvious next
         thing a client does with it is stop its spinner and refresh. *)
      fun abandonPass () = (
        releaseState ();
        sendProgressEnd ();
        send (mkNotif "$/compileInterrupted" (fn print => (
          print "{\"uri\":"; encString uri print; print "}"))))

      val ls = ref (beforeCompile ())
      (* Where the last declaration this pass compiled ended.  With
         `stopAfter` that is the edited declaration, and it is how the
         reused tail is found in the previous pass's records. *)
      val lastDecEnd = ref ~1
      val lastPos = ref resumeStart
      (* Armed for as long as this pass runs, and read only if the pass
         never finishes because the file ended the process.  What the
         user would otherwise get is EOF and nothing else -- and from a
         client that restarts on close, another heap loaded to die the
         same way, several times over, still silently.

         Not a promise to survive the exit.  Surviving would mean
         shadowing `OS' beneath the file's own compile, and that covers
         the buffer's source text only: the library code it calls keeps
         the real `exit' either way -- `testutils.die' is one, and
         `Theory' is another when it cannot read the keywords file.
         Saying what happened covers all of them. *)
      fun exitNotice () = let
        (* `lastPos' is where the last declaration that *finished*
           ended, so it lands at the start of the one that exited:
           "from line N onwards", not "after line N", which would point
           past the culprit. *)
        val (ln, _) = getLineCol lines (!lastPos)
        val msg = String.concat [
          "hol lsp is exiting: ", uri, " called OS.Process.exit -- ",
          "directly, or through something that does -- while the ",
          "server was compiling it, somewhere from line ",
          Int.toString (ln + 1), " onwards",
          ".  Compiling a file runs it, and a process exit is not ",
          "something the compile can catch.  Comment the top-level ",
          "exit out while you edit this file."]
        in
          (* stderr first, and unconditionally: it needs no wire and no
             drain, so it survives a client that has already gone. *)
          TextIO.output (TextIO.stdErr, "[hol lsp] " ^ msg ^ "\n");
          TextIO.flushOut TextIO.stdErr;
          logMessage msg;
          warnUser msg;
          (* `$/compileCompleted' is never coming.  Close the pass off
             so a client waiting on one stops waiting. *)
          sendProgressEnd ();
          send (mkNotif "$/compileInterrupted" (fn print => (
            print "{\"uri\":"; encString uri print; print "}")))
        end
      val () = onUnexpectedExit :=
                 SOME (cancelled, Thread.self (), exitNotice)
      (* Abort a doomed dec: if the file's `Libs` / `Ancestors`
         `open`s fail (e.g., a dependency of an external HOL project
         hasn't been built yet, so `open jrhUtils` fails at the top),
         every subsequent name in the same dec-expansion produces a
         "not declared" error.  The user experience is a slow trickle
         of hundreds of diagnostics for what is really one broken
         open.  Count hard errors between successive Progress events
         (each Progress marks a completed outer dec).  If a single
         dec fires `runOfErrorsLimit` hard errors without progressing,
         the file's environment is broken — set the cancel flag and
         raise Thread.Interrupt.  Real files with legitimate isolated
         errors interleave them with progress and won't trigger. *)
      val runOfErrorsLimit = 10
      val runOfErrors = ref 0
      val abortedByRunOfErrors = ref false
      fun process (Progress i) = (
          if !cancelled then raise Thread.Interrupt else ();
          runOfErrors := 0;
          trees := setParsePos i (!trees);
          afterCompile (!lastPos before lastPos := i, i) (!ls);
          send (mkNotif "$/compileProgress" (fn print => (
            print "{\"uri\":"; encString uri print;
            print ",\"pos\":"; encPosLC lines i print;
            print "}")));
          sendProgressReport i;
          updateDiags i;
          sendDiags ();
          ls := beforeCompile ())
        | process (CompilerOut (_, ss)) = logMessage (concat (rev ss))
        | process (ToplevelOut (_, ss)) = logMessage (concat (rev ss))
        | process Completed = raise Bind
        | process Interrupted = raise Bind
        | process (msg as Error {hard = true, ...}) = (
            DArray.push (#diags (!trees), msg);
            runOfErrors := !runOfErrors + 1;
            if !runOfErrors >= runOfErrorsLimit then (
              logMessage ("compile aborted after "
                          ^ Int.toString (!runOfErrors)
                          ^ " errors from a single dec: "
                          ^ "likely a broken `open` in the header");
              abortedByRunOfErrors := true;
              cancelled := true;
              raise Thread.Interrupt)
            else ())
        | process (msg as Error _) = DArray.push (#diags (!trees), msg)
      fun processBuiltTree t = trees := addBuiltTree t (!trees)
      (* After each outer dec finishes, freeze a snapshot for the LSP
         to resume from on a later `didChange` with min-edit-offset >
         endByte.  Cloning `diags` at capture time keeps the resume
         seed independent of subsequent `updateDiags` mutations.

         The seed is this declaration's diagnostic prefix, so a
         declaration below one that drew an error is still worth
         capturing: resuming from it reports the error above it rather
         than losing it.  Which matters most while a tactic is being
         typed -- `alL_tac` does not compile, and if that suppressed
         every snapshot below it, the keystroke fixing the typo would
         have nothing to resume from and no tail to keep, and so would
         re-elaborate the whole file.

         What is skipped is a declaration that added diagnostics of its
         *own*.  A `Theory foo` or an `Ancestors` line still being typed
         raises out of its own expansion, and its byte extent will move
         again once the user finishes the word; snapshotting it would
         freeze both the error and the extent, and a later resume from
         it would carry them forward however the user completed the
         declaration.  Falling back to the previous good snapshot
         re-parses it from scratch instead.

         Its own, and not the pass's: a declaration that compiles
         cleanly is worth capturing whatever happened further up.  That
         is what lets the keystroke fixing a mistyped tactic resume
         from just above it and keep the tail below it, instead of
         re-elaborating the file because something, somewhere, did not
         compile.

         And it must also sit strictly past everything reported so far,
         which is not implied.  A `Theory` declaration expands to
         several SML decs sharing one source position -- `new_theory`
         and then an inert `set_grammar_ancestry` -- so when the first
         fails the second adds nothing of its own and would be captured
         at the very byte the error is at.  A resume there skips text
         the user is still typing and inherits the error for good. *)
      (* Both halves of "this declaration has finished": what it bound,
         which is kept whatever happened, and the resume snapshot,
         which is not.  See `captureSnap`. *)
      fun onDecDone {start, stop, bindings} = (
        (* Only a declaration that has source text of its own.  The
           parser synthesises a zero-width end-of-theory declaration
           at `(size, size)` (`finishTheory`), and `declBindings` is
           keyed by the stop alone, so a file that does not end in a
           newline -- which is every file while its last declaration
           is being typed -- has the synthetic dec land on the last
           real one's stop and, being the newer entry, win.  It binds
           nothing, so the pane walked past the declaration the user
           was looking at and answered about the one above it.

           Recording it is worth nothing even when it collides with
           nothing: a zero-width declaration has no text for a cursor
           to be at the end of.  The resume snapshot below is a
           different matter and is still taken for it -- an append is
           exactly an edit at that byte, and resuming from there is
           what keeps a file being extended off the from-boot path. *)
        if start < stop then
          trees := addDeclBinding {endByte = stop, values = bindings} (!trees)
        else ();
        captureSnap stop)
      and captureSnap endByte = let
        val () = lastDecEnd := endByte
        val {builtTrees, plugins, diags, ...} = !trees
        val n = DArray.size diags
        (* Unconditional, unlike the resume snapshot below: completion
           wants the file's names even when it has errors. *)
        val () = (nsLayer := SOME (LSPNameSpace.snapshotLayer ());
                  nsGen := !nsGen + 1)
        val ownDiags = n > !diagsAtLastSnap
        val () = diagsAtLastSnap := n
        val settledPast =
            DArray.foldl (fn (Error {pos = (_, e), ...}, acc) =>
                             acc andalso endByte > e
                           | (_, _) => false)
                         true diags
        in if ownDiags orelse not settledPast then ()
           else let
             val snap = {
               endByte = endByte,
               builtTrees = builtTrees,
               diags = DArray.clone (diags, n),
               plugins = plugins,
               compileSnap = !LSPExtension.captureCompileSnap ()}
             in trees := addDeclSnapshot snap (!trees)
             end
        end
      (* Flush any diagnostics accumulated since the last Progress.
         Progress events drive `updateDiags` + `sendDiags`, so errors
         from a dec that has been INTERRUPTED before its next Progress
         (typically a `runOfErrorsLimit'-triggered abort in the middle
         of a syntactically-broken tail) are still sitting in
         `trees.diags' and haven't been merged into `oldDiags`.
         Force a merge past end-of-file so those errors reach the
         client. *)
      fun flushDiags () = (updateDiags (size (#text text)); sendDiags ())
      (* What every completed pass records about itself: the trees it
         built, the text they describe, and the proof generation they
         were built against.  What differs between the two ways a pass
         can complete is only how much of the tail is reusable, which
         each of them sets for itself afterwards. *)
      (* Keep the oldest snapshot this pass captured as the buffer's
         base, outside the trees a later pass may replace with none of
         its own.  Written on every pass that captured one, so the base
         tracks the header the user currently has rather than the one
         they opened the file with. *)
      fun rememberBase (p: parse_data) =
          case #declSnapshots p of
              [] => ()
            | ss => lastBaseSnap := SOME (#compileSnap (List.last ss))
      fun commitCompletedPass () = let
        val parse = setParseDone (size (#text text)) (!trees)
        in
          commitTrees lastTrees {text = text, parse = parse};
          rememberBase parse;
          compiledText := #text text;
          lastProofGen := !LSPExtension.proofGeneration
        end
      (* How every block lands: commit what this pass parsed, hand the
         compile state back, publish, and latch the reason so the next
         keystroke does not pay to rediscover it.

         Fenced on `cancelled' because a `didChange' arriving during
         the load has already started a pass that owns `lastTrees';
         blocking on the text it replaced would stop that pass from
         ever running.  The three callers below all need that fence
         and all used to carry their own copy of it. *)
      fun latchBlock message =
        if !cancelled then () else (
          commitTrees lastTrees
            {text = text, parse = setParsePos 0 (!trees)};
          releaseState ();
          publishAllDiagnostics uri v;
          markDepsBlocked uri v {mods = declaredNames, message = message})
      (* A block that editing the header does not undo: sealing lives
         in `KernelSig', outside the Context, and nothing in the
         session takes it back.  Said once, against a position, with
         the only thing that does help. *)
      fun latchUntilRestart (pos, message) = (
        DArray.push (#diags (!trees), Error {
          hard = true, pos = pos, segs = [], code = NONE,
          msg = encString (message ^
            "\n\nrestart the language server to compile this file")});
        latchBlock message)
      (* Report the load failures themselves, against the header text
         that names them, in place of the compile: everything the file
         takes from a failed ancestor is absent, so elaborating would
         report each use of each of those names and pay for the whole
         file to do it. *)
      fun blockOnDeps fails = let
        val diags = #diags (!trees)
        fun describe (m, e) = "cannot load " ^ m ^ ": " ^ depExnMessage e
        fun blockedText (m, e) =
            describe (m, e) ^
            "\n\nnot compiling this file until its Ancestors / Libs change"
        val () = app (fn (m, pos, e) => DArray.push (diags, Error {
                       hard = true, pos = pos, segs = [], code = NONE,
                       msg = encString (blockedText (m, e))})) fails
        val message = String.concatWith "; " (map (fn (m, _, e) =>
                        describe (m, e)) fails)
        (* The state goes back before the block goes out, for the
           reason `finishPass' gives: what a client does with the news
           is ask, and this pass holds the process until it says
           otherwise.  No progress to end -- `sendProgressBegin' is
           inside `runCompile', which this path does not reach. *)
        in latchBlock message end
      (* The preload has brought in the theory this file exists to
         build.  Nothing below the header can work: `new_theory'
         refuses to enter a sealed theory, so there is no current
         theory for any declaration to extend, and elaborating anyway
         buys a "no current theory" diagnostic per declaration -- some
         three thousand of them for `listScript.sml' -- for one cause.
         Say the cause once, against the name in the header.

         Unlike a failed load this is not something editing the header
         undoes: sealing is a soundness gate in `KernelSig', outside
         the Context, and nothing in the session takes it back.  The
         `DepsBlocked' latch is still where it belongs, being what
         stops the next keystroke paying to discover it again. *)
      fun blockOnSealed (nm, pos, loaded) = let
        val via = if null loaded then ""
                  else " (loaded " ^ String.concatWith ", " loaded ^ ")"
        val message =
            "theory \"" ^ nm ^
            "\" is already loaded in this session" ^ via ^
            ", so this file cannot create it"
        in latchUntilRestart (pos, message) end
      (* The preload re-read a theory the session already holds;
         `sealedReloads' says why that cannot work.  The restore that
         got us here has already put `Meta.loadedMods' back to its boot
         value and only a snapshot can undo that, so this file is past
         helping in this process: elaborating on top of what the
         preload left buys a diagnostic per declaration -- some three
         thousand of them for `listScript.sml' -- for one cause.  Say
         the cause once, against the name that asked for the theory,
         and latch it like any other block. *)
      fun blockOnReload reloads = let
        val nms = map #1 reloads
        val pos =
            case List.mapPartial
                   (fn (_, m) =>
                       Option.map #pos
                         (List.find (fn {name, ...} => name = m) declared))
                   reloads of
                p :: _ => p
              | [] => (case hdrTheory of SOME (_, p) => p | NONE => (0, 0))
        val message =
            "the preload had to re-read " ^
            String.concatWith ", "
              (map (fn nm => "theory \"" ^ nm ^ "\"") nms) ^
            ", which this session had already loaded and sealed"
        in latchUntilRestart (pos, message) end
      (* Which of the modules the header declares are not available?
         That question, and not "did some load function raise", is what
         decides the file's fate: every name here is `open'ed by the
         header's expansion, so one with no structure behind it means
         the file cannot compile, and every use of everything it was
         supposed to bring in would be reported instead.

         Asking the namespace rather than collecting exceptions covers
         the cases an exception never reaches us:

           - `loadPlan' skips a module already in `Meta.loadedMods',
             and a module whose *use* failed is left marked there --
             the plan is built and used in two separate steps here --
             so a retry after a failed load plans nothing, raises
             nothing, and would otherwise look fine;
           - a module can load and still not bind the structure the
             header opens.

         A module baked into the running heap is in the namespace
         without ever being in `loadedMods', so it passes, which is the
         property the old exception filter was there to preserve.

         The recorded exception supplies the message when there is one,
         since "Cannot find file X.ui" or the TheoryReader complaint
         from a stale object is the useful thing to say. *)
      (* On the header entry that named it, because that is the line
         the reader has to change something about.  A warning, not an
         error: the file still elaborates, just against an older
         theory.

         Rebuilding is only half the remedy and the other half is not
         discoverable, so the message says it: a dependency is read
         once per process, and `$/hol/retryCompile' re-reads only ones
         that were *missing*.  An already-loaded theory needs the
         server restarted. *)
      fun warnStaleDeps () = let
        val diags = #diags (!trees)
        fun posOf m =
          Option.map #pos (List.find (fn {name, ...} => name = m) declared)
        fun warn (m, src) =
          case posOf m of
            NONE => ()
          | SOME pos =>
            DArray.push (diags, Error {
              hard = false, pos = pos, segs = [], code = NONE,
              msg = encString
                (m ^ " is older than " ^ src ^ ", so this file is being \
                 \elaborated against the theory as it was built.  \
                 \Rebuild it *and restart this server*: a dependency is \
                 \read once per process, so a rebuild on its own does \
                 \not reach the session you are talking to.")})
        val stale = staleAncestors declaredNames
        (* Beside `$/compileScope', and for the same reason: when this
           says nothing the question is which half was empty -- the
           names, the recorded paths, or the comparison. *)
        val () = if not dbg then () else
          send (mkNotif "$/staleCheck" (fn print => (
            print "{\"uri\":"; encString uri print;
            print ",\"declared\":"; encArray encString declaredNames print;
            print ",\"recorded\":";
            encInt (Binarymap.numItems (!loadedFrom)) print;
            print ",\"paths\":";
            encArray encString
              (map (fn m =>
                      case Binarymap.peek (!loadedFrom, m) of
                        NONE => m ^ " => (not recorded)"
                      | SOME a =>
                        m ^ " => " ^
                        (case physicalArtifact a of
                           NONE => a ^ " [no artifact]"
                         | SOME art => art) ^ " | script " ^
                        (case scriptBeside a of
                           NONE => "(none)"
                         | SOME src =>
                           src ^ (if OS.FileSys.access (src, [])
                                  then " [exists]" else " [absent]")))
                   declaredNames) print;
            print ",\"stale\":"; encArray encString (map #1 stale) print;
            print "}")))
        in app warn stale end
        handle _ => ()

      fun missingDeps () = let
        val failed = rev (!depFails)
        fun failure m = List.find (fn (n, _, _) => n = m) failed
        fun why m =
          if List.exists (fn n => n = m) mods
          then Fail "the load produced no structure of that name"
          else Fail "nothing to load, and no structure of that name"
        (* A name the header `open's need not be a module of its own.
           `open Unicode' after `Libs ... Parse ...' means
           `Parse.Unicode' (`src/parse/Parse.sig:299'): there is no
           `Unicode.ui' for the load to find and `globalNameSpace' has
           never heard of the name, yet the file compiles, because by
           the time that `open' runs the structure containing it is in
           scope.  Asking a flat `lookupStruct' for it answers "is
           there a top-level structure called this?", which is not the
           question that decides the file.

           So walk the declared list in the order it is written,
           carrying the structures each entry actually brings into
           scope, and look an unresolved name up in those as well --
           the same walk hover's `lookupDotted' and qualified
           completion do.  A genuinely absent module still has nothing
           to be found in and blocks the file exactly as before. *)
        fun subLookup st m =
            #lookupStruct (PolyML.NameSpace.Structures.contents st) m
            handle _ => NONE
        fun inScope [] _ = NONE
          | inScope (st :: sts) m =
            (case subLookup st m of NONE => inScope sts m | found => found)
        fun resolve scope m =
            case #lookupStruct LSPNameSpace.fileNS m of
                NONE => inScope scope m
              | found => found
        fun scan _ acc [] = rev acc
          | scan scope acc ({name, pos, opens} :: rest) =
            case resolve scope name of
                SOME st => scan (if opens then st :: scope else scope)
                                acc rest
              | NONE =>
                scan scope
                     ((case failure name of
                           SOME f => f
                         | NONE => (name, pos, why name)) :: acc)
                     rest
        (* The prefix a non-`bare' header opens ahead of the declared
           list.  Absent names are dropped rather than reported: they
           are not what the file asked for, and on a heap without
           `bossLib' -- every directory below `src/boss' -- one of them
           is always missing. *)
        val scope0 =
            if hdrSeen andalso not hdrBare
            then List.mapPartial (#lookupStruct LSPNameSpace.fileNS)
                                 implicitHeaderOpens
            else []
        in scan scope0 [] declared end
      fun runCompile () = (
        sendProgressBegin ();
        compileForReport uri (#text text) resumeStart stopAfter lastPos
                         processBuiltTree pruneSeedAt onDecDone process;
        afterCompile (!lastPos, size (#text text)) (!ls);
        (* stopCompile no longer waits for the thread to exit, so
           we might land here on a stale thread whose applyEdit has
           already superseded the buffer we compiled.  Emit the
           completion events only if we're still current; otherwise
           the fresh compile that replaced us owns lastTrees. *)
        if !cancelled then () else (
          (* Elaboration is done, so hand whatever it deferred to the
             worker pool.  Only when we are still the current compile:
             a superseded pass's proofs were queued against text the
             user has already replaced.

             The pool settles proofs asynchronously and announces each
             outcome rather than making us poll; `send` is a
             mutex-guarded handoff to the sender thread, so being called
             from a worker is safe. *)
          LSPExtension.proofStateChanged :=
            (fn sts =>
               let
                 (* The proof did not produce the theorem elaboration
                    stood in for, so the declarations below it were built
                    against the wrong value -- including any proofs of
                    theirs we optimistically left running.  Give up from
                    here and re-elaborate with this proof run for real.

                    A suspension is the common case: a real build stashes
                    such a theorem rather than saving it, so everything
                    below was elaborated against something that would not
                    have been there.  A bare divergence gets the same
                    treatment for the same reason.

                    `offset` is the declaration's start, which is not
                    inside a proof body, so the recompile takes the
                    conservative branch of `invalidateProofs` and gives
                    up on everything below as well -- which is the point.

                    Only on the first sighting of the name, which is what
                    makes this terminate: the re-elaboration runs the
                    proof instead of enqueueing it, so no second report
                    arrives, and if that somehow fails to hold the name is
                    already in the set and we stop anyway. *)
                 fun retract (site, offset) =
                     if LSPExtension.addNoCheatSite site then
                       (bumpMinEdit minEditOffset offset;
                        scheduleCompile uri v)
                     else ()
                 fun one {site, offset, status} = (
                   (* The three verdicts that need attention also become
                      diagnostics, so a failed replay is visible in the
                      editor rather than only to a client that speaks
                      `$/proofStates'.  Anything else clears this
                      proof's entry, the `Cheated' of a dropped proof
                      included. *)
                   (updateProofDiag uri v {site = site, offset = offset,
                                           status = status}
                    handle _ => ());
                   case status of
                       LSPExtension.Suspended _ => retract (site, offset)
                     | LSPExtension.Diverged _ => retract (site, offset)
                       (* The pool says what went wrong; it has no idea
                          where.  Walk the proof to find the step it
                          stops at, on a thread of its own: this runs on
                          the worker that settled the proof, and walking
                          restores a compile snapshot, which is not the
                          business of a thread that is proving. *)
                     | LSPExtension.Failed m =>
                       Sref.update (#pendingFailures v)
                         (fn ps =>
                             (site, offset, "proof failed: " ^ oneLine m)
                             :: ps)
                     | _ => ())
               in
                 (* Runs on the worker that settled the proof, so it must
                    not raise.  One message for the batch, and one drain
                    for it: a pass announces a `Checking` per proof it
                    forks and a new position per proof an edit moved, and
                    a handoff to the writer thread apiece was a message
                    -- and a drain attempt -- for every proof in the
                    file. *)
                 sendProofStates uri (#lines text) sts;
                 List.app one sts;
                 (* Every verdict, not just a failure: what this is
                    waiting for is the last proof to settle. *)
                 !drainFailures uri v
               end
               (* Guarding the whole body, not just the last call:
                  `handle` binds tighter than `;`, so the guard that
                  used to sit on the drain covered the drain twice and
                  `sendProofStates` and `retract` not at all -- and this
                  runs on a pool worker, where an escaping exception is
                  nobody's to catch. *)
               handle _ => ());
          !LSPExtension.checkDeferred
            (case reuseTail of
                 NONE => {resumeFrom = resumeStart, keptFrom = NONE, bytes = 0}
               | SOME {delta, ...} =>
                 {resumeFrom = resumeStart,
                  keptFrom = SOME (!lastDecEnd - delta), bytes = delta});
          (* Checked again, and not for tidiness.  Handing the pool
             its work above is not instantaneous, so a `didChange` can
             land inside this tail -- and then the text this pass
             compiled is no longer the buffer.  Publishing anyway puts
             diagnostics for text the user has already changed on top
             of whatever the pass that replaced us published: the
             superseded pass publishes last, so its stale squiggles are
             the ones that stick, and they stay stuck because the
             `lastTrees` commit below hands the next pass a base it had
             already moved past.  Leave all of it to the pass that now
             owns the buffer. *)
          if !cancelled then abandonPass ()
          else (
          flushDiags ();
          (* Completion is announced at the end of this branch, not
             here: everything from this point down is state the answer
             it provokes reads. *)
          (* This pass stopped after the edited declaration, so put the
             rest of the file back: what the previous pass recorded
             about it is still true, only moved.  The trees and the
             snapshots move by the edit's width; each plugin is asked
             to carry its own records forward, since the server cannot
             read them.  Finally the process is put back into the state
             that pass ended in, which is what keeps goal-state and
             hover answering for declarations below the edit. *)
          (case reuseTail of
               NONE => ()
             | SOME {delta, lines, prev, ...} => let
                 val oldDecEnd = !lastDecEnd - delta
                 val reuse = {fromByte = oldDecEnd, bytes = delta,
                              lines = lines}
                 fun spanStart (HOL_IDE.Built ((a, _), _, _)) =
                     FixedInt.toInt a
                 val fresh = !trees
                 (* How many trees at the head of a cumulative list
                    are below the edit.  `#builtTrees' is cumulative
                    and newest-first, so they are a prefix. *)
                 fun tailLen [] = 0
                   | tailLen (t :: ts) =
                     if spanStart t >= oldDecEnd then 1 + tailLen ts else 0
                 (* The shifted tail of a cumulative list, ending in
                    the trees this pass built -- which is what every
                    record below the edit wants in front of them.

                    Shared between the records that want the same
                    trees, and that is the point.  Every snapshot
                    below the edit carries every declaration below the
                    edit, so shifting each one's tail on its own
                    copies the whole tail once per snapshot in it, and
                    `shiftBuilt' is a deep copy of a declaration's
                    AST.  Sharing makes it one shift per declaration.

                    Measured on a file of trivial theorems, a space
                    typed into the second one, `didChange' to
                    `$/compileCompleted' -- which is what the user
                    waits for, the pass holding the state until it is
                    done.  With declarations below the edit numbering
                    60 / 120 / 240 / 480: 358 / 461 / 783 / 3172ms
                    before, 315 / 312 / 361 / 367ms after, i.e. flat
                    in the size of the tail rather than quadratic.

                    Keyed on the count: two lists with the same
                    count have the same trees below the edit,
                    cumulative lists agreeing on a suffix.  Not on the
                    tree the list starts at, which is the obvious
                    cheaper key and is wrong -- `Theory foo' expands
                    to several SML declarations sharing one source
                    position, so two different lists can start at the
                    same span, and the collision would hand one of
                    them the other's tail.  Counting costs a walk per
                    record, which is the whole of what this is still
                    quadratic in: 14ms at 1920 declarations below the
                    edit against a 424ms pass, 57ms at 3840.  The
                    longest script in the tree has about 1700
                    declarations in total. *)
                 val tails = ref (Binarymap.mkDict Int.compare)
                 fun sharedTail (0, _) = #builtTrees fresh
                   (* Unreachable -- `tailOf' is the only caller and
                      counts the list it passes -- but the match has
                      to be exhaustive, and the answer is the one the
                      clause above would give. *)
                   | sharedTail (_, []) = #builtTrees fresh
                   | sharedTail (n, t :: ts) =
                     (case Binarymap.peek (!tails, n) of
                          SOME l => l
                        | NONE => let
                            val l = HOL_IDE.shiftBuilt delta t
                                    :: sharedTail (n - 1, ts)
                          in tails := Binarymap.insert (!tails, n, l); l end)
                 fun tailOf ts = sharedTail (tailLen ts, ts)
                 (* Frozen, and from this pass: a snapshot below the
                    edit is preceded by exactly the diagnostics this
                    pass reported, there being none between the edited
                    declaration and it. *)
                 val freshDiags = DArray.clone (#diags fresh,
                                                DArray.size (#diags fresh))
                 fun carry (s : declSnapshot) : declSnapshot = {
                   endByte = #endByte s + delta,
                   builtTrees = tailOf (#builtTrees s),
                   diags = freshDiags,
                   plugins = LSPExtension.reusePluginData
                               reuse (#plugins s) (#plugins fresh),
                   compileSnap = #compileSnap s}
                 val carried =
                     List.map carry
                       (List.filter (fn s => #endByte s >= oldDecEnd) lastSnaps)
                 (* Strictly below the edited declaration, where the
                    snapshots above take it from `>=': this pass re-ran
                    that declaration and recorded what it bound, and a
                    carried copy would shift onto the same `endByte'
                    and be found first -- answering about the text the
                    user has just replaced. *)
                 val carriedBindings =
                     List.map (fn (b:declBinding) =>
                                  {endByte = #endByte b + delta,
                                   values = #values b})
                       (List.filter (fn (b:declBinding) =>
                                        #endByte b > oldDecEnd)
                                    lastBindings)
               in
                 trees := {
                   done = #done fresh, pos = #pos fresh,
                   builtTrees = tailOf (#builtTrees prev),
                   diags = #diags fresh,
                   plugins = LSPExtension.reusePluginData
                               reuse (#plugins prev) (#plugins fresh),
                   declSnapshots = carried @ #declSnapshots fresh,
                   declBindings = carriedBindings @ #declBindings fresh};
                 !LSPExtension.restoreCompileSnap (#compileSnap prev)
               end);
          commitCompletedPass ();
          (* One past the last diagnostic this pass reported, or 0 if
             it reported none; a report that could not be placed bounds
             everything, since we cannot say what it describes. *)
          reusableFrom :=
            DArray.foldl (fn (Error {pos = (s, _), ...}, acc) =>
                             Int.max (s + 1, acc)
                           | (_, _) => size (#text text) + 1)
                         0 (#diags (!trees));
          (* A verdict that settled while this pass was finishing did
             not publish -- see `updateProofDiag' -- and `lastTrees' is
             only now current.  Catch up, so a lone proof's diagnostic
             does not wait for the next event. *)
          if Binarymap.numItems (Sref.value proofDiags) > 0
          then publishAllDiagnostics uri v else ();
          (* A verdict that arrived while this pass was running left
             its failure queued, the compile being the thing it had to
             wait for.  Which is now over: elaboration has finished and
             the tail has been put back, so say so before draining --
             otherwise this call asks whether a compile is running from
             inside the compile, answers itself yes, and the failure
             stays queued with nothing left to trigger it.  What
             localised it in the end was the user happening to ask for
             a goal state. *)
          (* And the state itself goes back before draining, for the
             same reason: the walk the drain forks claims it, and
             `drainFailures` refuses while a compile holds it -- which
             would be this one asking about itself.  `finishPass'
             releases before it announces. *)
          finishPass ();
          (!drainFailures uri v handle _ => ()))))
      in (
        (* `missingDeps ()' empty *is* `DepsLoaded': it asks whether
           every module the header declares resolves in the namespace,
           which is the whole of what the flag claims.  Said here, once,
           rather than by each way out of the pass that happens to know
           it -- and the ways out that did not say it left a file at
           `DepsUnchecked' for the life of the process, which
           `stateNotReady' answers "pending" to for ever.  A header
           that turns out not to compile is still put back to
           `DepsBlocked' by `markDepsBlocked'. *)
        (case missingDeps () of
          fails as (_::_) => blockOnDeps fails
        | [] =>
          (* Asked after `missingDeps', which is the more informative
             answer when both hold: a module that failed to load names
             itself, where a sealed theory can only name what the
             preload got through. *)
          (case sealedByPreload () of
               SOME sealed => blockOnSealed sealed
             | NONE =>
               (* Last of the three, because it is the least specific:
                  it reports the state the session is in rather than
                  anything about this file, and both questions above
                  name something the user can act on.  A stale ancestor
                  whose own parent the previous attempt loaded and
                  sealed answers both, and "your ancestor is stale" is
                  the one worth printing. *)
               (case sealedReloads of
                    reloads as (_::_) => blockOnReload reloads
                  (* Nothing blocks, so the last thing to say is the
                     one that does not: an ancestor older than its
                     own script elaborates perfectly well and is
                     simply about an older theory. *)
                  | [] => (depsBlocked := DepsLoaded; warnStaleDeps ();
                           runCompile ()))))
      ) handle Thread.Interrupt => (
        (* When the compile aborted because a single dec produced a
           runaway cascade of errors, the diagnostics are complete
           (up to the abort) and clients should treat the compile as
           done, not interrupted.  A user-initiated cancel or a
           didChange-driven stop remain compileInterrupted. *)
        if !abortedByRunOfErrors then let
          (* Elaboration never got past the header: an ancestor that
             loads but whose `open' fails is the case holdep cannot
             see, so treat it exactly like a load failure and stop
             compiling until the header changes.  `lastPos' is the end
             of the last dec that completed, and the header dec runs
             past the last name it declares, so it not having reached
             `headerEnd' is precisely "the header did not compile". *)
          val headerFailed =
              !lastPos <= headerEnd andalso not (null declaredNames)
        in
          flushDiags ();
          commitCompletedPass ();
          (* Whatever this pass captured, it stopped at the header, so
             there is no tail to carry forward from it. *)
          reusableFrom := ~1;
          (* The block goes out after the completion, not before it: a
             client clears whatever it was blocked on when it hears a
             compile finished, so a block announced first is a block
             thrown away. *)
          if headerFailed then
            (finishPass ();
             markDepsBlocked uri v
               {mods = declaredNames,
                message = "the theory header did not compile"})
          else finishPass ()
        end
        else abandonPass ())
           | e => (
        logMessage ("compile aborted: " ^ exnMessage e);
        abandonPass ())
      end)
      (* The block above has its own catch-all, so this one is for
         what raises out of the declarations before it -- `restoreSnap`
         and the holdep preload.  Reported rather than swallowed: it
         would otherwise be a compile that produced nothing and said
         nothing. *)
      handle e => logMessage ("compile thread died: " ^ exnMessage e);
      (* Reached however the pass ended, so the exit notice is disarmed
         on every path a pass can leave by -- and an exit after this
         point is the server's own.  Only if the notice is still this
         pass's: see where it is armed. *)
      (case !onUnexpectedExit of
           SOME (pass, _, _) =>
             if pass = cancelled then onUnexpectedExit := NONE else ()
         | NONE => ());
      (* Whatever happened, this pass is no longer rewinding the
         process.  Ordinarily released before the drain above; this is
         the backstop for every other way out. *)
      releaseState ();
      (* Don't clobber `compile` here — stopCompile may have moved on
         and started another compile that installed a fresh SOME.
         The `cancelled` flag already fences correctness. *)
      ())
    val thread = Thread.fork (compileThread, [Thread.InterruptState Thread.InterruptDefer])
    in compile := SOME {parse = trees, text = text, thread = thread,
                        cancelled = cancelled} end
    ) handle e => (putBack (); raise e)
    end
    end)

  (* Fire a compile after a debounce delay: rapid didChange bursts
     collapse to one compile. *)
  and scheduleCompile uri (v as {debounce, ...}: file_data) = let
    (* Bump and read in one step.  As two, two schedulers racing take
       the same epoch, both still match at wake time, and both
       compile. *)
    val myEpoch = Sref.gen_update debounce (fn n => (n + 1, n + 1))
    val debounce_ms = Time.fromMilliseconds 300
    in Thread.fork (fn () =>
        ((OS.Process.sleep debounce_ms;
          if Sref.value debounce = myEpoch then startCompile uri v else ())
         handle _ => ()),
        []); ()
    end

  fun getState {compile, lastTrees, ...} endTarget = let
    fun getIfValid {parse as {pos, ...}, text} =
      if pos > 0 then let
        val offset = fromLineCol (#lines text) endTarget
        in if offset <= pos then SOME (parse, text, offset) else NONE end
      else NONE
    val state = case !compile of
      SOME {parse, text, ...} => getIfValid {parse = !parse, text = text}
    | NONE => NONE
    in case state of
         NONE => getIfValid (Sref.value lastTrees)
       | state => state
    end

  fun hover uri v (startTarget, endTarget) = let
    val ({plugins, builtTrees, ...}, text, endOffset) =
      case getState v endTarget of NONE => raise Empty | SOME s => s
    (* Once per hover, so a `$/setConfig' landing mid-hover cannot lay
       out half of one answer at each width. *)
    val width = !hoverWidth
    (* Every binding the buffer makes -- and everything it `open'ed --
       lives in the compile thread's file layer, which is thread-local.
       A hover runs on its own `spawnJob' thread, which starts with an
       empty layer, so without this it can only see what the LSP boot
       session left in `globalNameSpace' -- and that session opens
       nothing on purpose.  Hence no value for anything the user wrote,
       nor for `DECIDE_TAC' and friends.  Install the captured layer,
       exactly as `completionsAt' does. *)
    val () = case !(#nsLayer v) of SOME restore => restore () | NONE => ()
    val startOffset = fromLineCol (#lines text) startTarget
    fun ppToString pp = let
      val mds = DArray.new (8, "")
      val _ = PolyML.prettyPrint (fn s => DArray.push (mds, s), width) pp
      in concat (DArray.toList mds) end
    val ctx = {uri = uri, lines = #lines text, plugins = plugins,
               ppToString = ppToString, width = width}
    val out = !LSPExtension.hover (ctx, (startOffset, endOffset))
    fun locToRange {startPosition, endPosition, ...} = (
      getLineCol (#lines text) (FixedInt.toInt startPosition),
      getLineCol (#lines text) (FixedInt.toInt endPosition))
    (* Hover contents travel as markdown, where a single newline is not
       a line break and the font is proportional -- so unfenced, every
       break the pretty printer just chose is thrown away and the text
       is reflowed.  Fence it.  The fence is one backtick longer than
       the longest run in the content, so a term or string containing
       backticks cannot close the block early. *)
    fun fenced str = let
      fun longest (i, best, cur) =
          if i >= size str then Int.max (best, cur)
          else if String.sub (str, i) = #"`"
          then longest (i + 1, best, cur + 1)
          else longest (i + 1, Int.max (best, cur), 0)
      val n = Int.max (3, longest (0, 0, 0) + 1)
      val fence = CharVector.tabulate (n, fn _ => #"`")
      (* The pretty printer leaves a trailing newline, which inside a
         fence is a blank line the reader can see. *)
      fun rtrim s = let
        fun k i = if i > 0 andalso
                     Char.contains "\n\r \t" (String.sub (s, i-1))
                  then k (i-1) else i
        in String.substring (s, 0, k (size s)) end
      in fence ^ "\n" ^ rtrim str ^ "\n" ^ fence end
    fun typeHover (loc, pp) =
      {range = SOME (locToRange loc), markdown = fenced (ppToString pp)}
    fun process loc props = let
      fun fromProps [] out = out
        | fromProps (HOL_IDE.PType ty :: props) (isId, _) = fromProps props (isId, SOME ty)
        | fromProps (HOL_IDE.PRefId i :: props) (_, ty) = fromProps props (SOME i, ty)
        | fromProps (HOL_IDE.PDefId i :: props) (_, ty) = fromProps props (SOME i, ty)
        | fromProps (_ :: props) out = fromProps props out
      val (isId, ty) = fromProps props (NONE, NONE)
      val thyHov = case HOL_IDE.builtGetThy props of
        NONE => []
      | SOME name => [{range = SOME (locToRange loc), markdown = "Theory " ^ name}]
      val (id, value, help) = case isId of
        NONE => (NONE, NONE, [])
      | SOME i => let
        val {startPosition, endPosition, ...} = loc
        val startPos = FixedInt.toInt startPosition
        val endPos = FixedInt.toInt endPosition
        val id = String.substring (#text text, startPos, endPos - startPos)
        val help =
          if lastIndexOf #"." id < 0 then let
            fun validate str = let
              fun look [] = false
                | look (HOL_IDE.PStructureAt file :: props) = let
                  val basename =
                      String.extract (file, lastIndexOf #"/" file + 1, NONE)
                  val stem = fileStem basename
                  in str = stem orelse look props end
                | look (_ :: props) = look props
              in look props end
            in !LSPExtension.helpLookup (id, validate) end
          else let
            val components = splitOn #"." id
            val fst = List.hd components
            in !LSPExtension.helpLookup (List.last components, fn s => s = fst) end
          handle _ => []
        val range = SOME (getLineCol (#lines text) startPos, getLineCol (#lines text) endPos)
        val help = map (fn d => {range = range, markdown = d}) help
        (* Lookup via the LSP file layer, not `globalNameSpace`, so
           hovers on a deleted `val foo = …` return NONE instead of
           the retained Poly/ML binding.  The layer falls through to
           `globalNameSpace` for bindings from the LSP-boot session
           (bossLib etc.). *)
        (* Poly/ML's value tables are flat, so a dotted name has to be
           walked: every component but the last names a structure, and
           the last is looked up in that structure's own namespace.
           Without this `numSyntax.plus_tm' has no value to print, and
           only theorems had any fallback at all (DB, by name). *)
        fun lookupDotted ns [] = NONE
          | lookupDotted ns [nm] = #lookupVal ns nm
          | lookupDotted ns (c :: cs) =
            (case #lookupStruct ns c of
               NONE => NONE
             | SOME st =>
               lookupDotted (PolyML.NameSpace.Structures.contents st) cs)
        (* Which binding does this occurrence denote?

           `i' is Poly/ML's answer.  `holide.ML' compiles with
           `CPBindingSeq', so every binding the pass makes is given a
           serial number, carried on the declaring node as `PTdefId'
           and on each reference as `PTrefId' -- and, crucially, on
           the entered value itself, which is how the two are matched
           up here.  Zero is everything the pass did not bind: names
           from `globalNameSpace', and the ones a `Theory foo' header
           `open's into the layer, which keep the id of wherever they
           were originally bound.  Those resolve by name, and must,
           since the file layer is where the `open'ed ones live.

           For anything the file bound, the name alone will not do.
           `lookupVal' is keyed on it and a file is free to bind one
           twice -- `val foo = …' and a later `Theorem foo' -- so it
           answers both occurrences with the second; the type beside
           it comes from this node and is per-occurrence, so the
           earlier `foo' rendered one binding's type against the
           other's value.  `valuesNamed' keeps every entry under the
           name and `i' picks the one meant.

           It also subsumes the test this used to make -- comparing
           `PDeclaredAt' against the outline's `selSpan' to tell a
           top-level declaration from a `let'-bound name or a
           function parameter.  Only top-level bindings are entered
           into the layer, so a local name's id is simply not there
           to be found, and the outline scan (a list walk per hover,
           and a `symbolsOf' to build it) is gone with it. *)
        fun valBindingId value = let
          fun look [] = NONE
            | look (PolyML.PTrefId j :: _) = SOME j
            | look (_ :: rest) = look rest
          in look (PolyML.NameSpace.Values.properties value) end
        val value =
          if i = 0 then lookupDotted LSPNameSpace.fileNS (splitOn #"." id)
          else case splitOn #"." id of
                 [nm] => List.find (fn v => valBindingId v = SOME i)
                                   (LSPNameSpace.valuesNamed nm)
               | _ => NONE
        in (SOME id, value, help) end
      open PolyML
      val ty = Option.map (fn ty =>
        NameSpace.Values.printType (ty, printDepth, SOME globalNameSpace)) ty
      val value = case value of
          NONE => NONE
        | SOME value =>
          case NameSpace.Values.print (value, printDepth) of
            PrettyString "" => NONE
          | otherwise => SOME otherwise
      (* A name with no value in scope may still be a theorem DB knows
         about -- in practice a dotted reference, which Poly/ML's flat
         value tables cannot resolve.  Ask DB for those, and take its
         answer as the value.

         A real value wins over a same-named DB entry, because it is
         what the identifier actually denotes: a file that rebinds
         `ADD_COMM' should hover as its own theorem, not arithmetic's.
         In-scope theorems -- `[local]' ones included -- print from
         their values now that `pretty_printers_init.ML' gives Poly/ML
         a printer for `thm'; before that they showed only a type,
         which is what this DB lookup was standing in for. *)
      val value =
        case (value, id) of
            (SOME _, _) => value
          | (NONE, NONE) => NONE
          | (NONE, SOME id) => (!LSPExtension.thmLookup id handle _ => NONE)
      val out = case (id, ty, value) of
          (_, NONE, NONE) => []
        (* Type without an identifier is the walked-up enclosing
           expression's type (`Conv.conv`, `Thm.thm -> Thm.thm`, …).
           Never informative — the user's cursor missed a specific
           name and we've fallen up.  Return nothing. *)
        | (NONE, SOME _, NONE) => []
        | (SOME id, SOME ty, NONE) =>
          [typeHover (loc, PrettyBlock(0, true, [],
            [PrettyString ("val " ^ id ^ ":"), PrettyBreak(1, 2), ty]))]
        | (id, ty, SOME value) =>
          [typeHover (loc, PrettyBlock(2, true, [], [
            PrettyBlock(0, false, [],
              (case ty of
                 NONE => [PrettyString ("val " ^ Option.getOpt (id, "_"))]
                | SOME ty => [
                  PrettyString ("val " ^ Option.getOpt (id, "_") ^ ":"),
                  PrettyBreak(1, 2), ty])
              @ [PrettyBreak(1, 2), PrettyString "="]),
             PrettyBreak(1, 0), value]))]
      (* Documentation last.  An entry runs to tens of lines, and what
         the reader came for -- the type, and the value where there is
         one -- would sit off the top of the box behind it. *)
      in thyHov @ out @ help end
    (* Bounded by the text as well as by the span: a built tree is a
       record of the last compile, and the buffer has moved on.  A
       declaration the user has not finished -- no `QED`, no closing
       bracket -- expands to a node whose span runs past the end of
       what is there, and walking to it read off the end of the string.
       That killed the request with `Subscript`, and since the text
       stays malformed while they are still typing it, it killed the
       next one too: the file looked like it had hung. *)
    fun crossesNewline (s, e) = let
      val txt = #text text
      val stop = Int.min (e, size txt)
      fun loop i = i < stop andalso
                   (String.sub (txt, i) = #"\n" orelse loop (i + 1))
      in loop (Int.max (0, s)) end
    (* Suppress hover on any Built node whose span crosses a newline —
       these are enclosing expressions (e.g. a whole `Proof … QED`
       tactic body typing as `tactic`) whose SML type is uninformative.
       Per-identifier / per-token nodes are single-line and unaffected. *)
    fun fromTree NONE = []
      | fromTree (pt as (SOME (HOL_IDE.Built ((s, e), props, _), _))) =
        if crossesNewline (FixedInt.toInt s, FixedInt.toInt e) then []
        else case process {startPosition = s, endPosition = e} props of
          [] => fromTree (HOL_IDE.builtMoveUp pt)
        | out => out
    val offset' = {startOffset = FixedInt.fromInt startOffset,
                   endOffset = FixedInt.fromInt endOffset}
    val innermost = HOL_IDE.builtNavigateTo' builtTrees offset'
    (* If the cursor sits on raw HOL-quotation text — the innermost
       built-tree node has PQuote — the SML tree hover would walk up
       to the enclosing expansion and return misleading info (e.g.
       "string" for the QUOTE-wrapped body).  Dispatch to the
       HOL-side Preterm hover instead; and if it can't produce a
       hover, return nothing rather than bogus SML type info. *)
    val inQuoteSpan =
      case innermost of
        SOME (HOL_IDE.Built (sp, props, _), _) =>
          if List.exists (fn HOL_IDE.PQuote => true | _ => false) props
          then SOME sp else NONE
      | _ => NONE
    fun fq (s, e) = let
      val qs = FixedInt.toInt s
      val qe = FixedInt.toInt e
      val quote = String.substring (#text text, qs, qe - qs)
      in !LSPExtension.hoverQuotation
           ({uri = uri, lines = #lines text, plugins = plugins,
             ppToString = ppToString, width = width},
            {quote = quote, quoteStart = qs, target = startOffset}) end
    fun f () = fromTree innermost
    (* A `Diagnostic.message' is a plain string -- the protocol has no
       richer field, and no way to hang a tooltip off a word inside
       one -- so the types of the terms an error talks about have to
       reach the reader by another route.  Both editors consult the
       hover provider at the position they are already showing a
       squiggle at, and show hover and diagnostic together, which
       makes this the one place the information can land with no
       protocol extension at all.

       A legend, not a repeat: the message is already on screen beside
       this, and saying it again would push the part that is new off
       the end.  Hence `thy$name' and the type, keyed by the text as
       it appears in the message. *)
    fun segLine ({text, kind, name, ty}: LSPExtension.pp_segment) =
      case kind of
          "const" =>
            SOME ("`" ^ text ^ "` \226\128\148 constant `" ^ name ^
                  "` : `" ^ ty ^ "`")
        | "fv" =>
            SOME ("`" ^ text ^ "` \226\128\148 free variable : `" ^ ty ^ "`")
        | "bv" =>
            SOME ("`" ^ text ^ "` \226\128\148 bound variable : `" ^ ty ^ "`")
        | "tyop" =>
            SOME ("`" ^ text ^ "` \226\128\148 type operator `" ^ name ^ "`")
        | "tysyn" =>
            SOME ("`" ^ text ^ "` \226\128\148 type abbreviation `" ^
                  name ^ "`")
        | _ => NONE
    val errorHover =
      case richReportAt v startOffset of
          NONE => []
        | SOME (s, e, segs, _) => let
            (* One entry per distinct thing, in the order the message
               mentions them.  A message names the same variable many
               times over, and eglot shows only the first rendered
               line in the echo area, so both the de-duplication and
               the order matter more than they look. *)
            fun dedup ([], _, acc) = List.rev acc
              | dedup (l :: rest, seen, acc) =
                  if List.exists (fn x => x = l) seen then
                    dedup (rest, seen, acc)
                  else dedup (rest, l :: seen, l :: acc)
            val entries = dedup (List.mapPartial segLine segs, [], [])
            val entries = List.take (entries, Int.min (12, length entries))
          in
            if List.null entries then []
            else [{markdown = String.concatWith "\n\n" entries,
                   range = SOME (getLineCol (#lines text) s,
                                 getLineCol (#lines text) e)}]
          end
      handle Interrupt => raise Interrupt | _ => []
    val out =
      case (out, inQuoteSpan) of
        (_::_, _)     => out
      | ([], SOME sp) => fq sp
      | ([], NONE)    => f ()
    val out = out @ errorHover
    val _ = case out of [] => raise Empty | _ => ()
    fun merge ({range = NONE, ...}, a) = a
      | merge ({range = a, ...}, NONE) = a
      | merge ({range = SOME (lo1, hi1), ...}, SOME (lo2, hi2)) =
        SOME (if leLC lo1 lo2 then lo1 else lo2, if leLC hi1 hi2 then hi2 else hi1)
    val markdown = String.concatWith "\n\n---\n\n" (map #markdown out)
    in SOME {markdown = markdown, range = foldl merge NONE out} end
    handle Empty => NONE

  fun gotoDefinition uri v target = let
    fun fromFileLine {origin, file, line} = let
      val range = ((line, 0), (line+1, 0))
      (* NONE means the current document below, so discard unresolved paths. *)
      val uri = case pathToUri file of
          NONE => raise Empty
        | SOME u => u
      in {origin = origin, uri = SOME uri,
          range = range, selRange = range} end
    val ({plugins, builtTrees, ...}, text, offset) =
      case getState v target of NONE => raise Empty | SOME s => s
    val ctx = {uri = uri, lines = #lines text, plugins = plugins, fromFileLine = fromFileLine}
    val out = !LSPExtension.gotoDefinition (ctx, offset)
    fun f () = let
      fun fromProps [] r = r
        | fromProps (HOL_IDE.PDeclaredAt loc :: _) (file, ty, _) = (file, ty, SOME loc)
        | fromProps (HOL_IDE.PStructureAt file :: props) (_, ty, df) =
          fromProps props (SOME file, ty, df)
        | fromProps (HOL_IDE.PType ty :: props) (file, _, df) = fromProps props (file, SOME ty, df)
        | fromProps (_ :: props) r = fromProps props r
      val offset' = {startOffset = FixedInt.fromInt offset, endOffset = FixedInt.fromInt offset}
      val (HOL_IDE.Built ((startPosition, endPosition), props, _), _) =
        case HOL_IDE.builtNavigateTo' builtTrees offset' of NONE => raise Empty | SOME pt => pt
      val start = FixedInt.toInt startPosition
      val stop = FixedInt.toInt endPosition
      val origin = SOME (getLineCol (#lines text) start, getLineCol (#lines text) stop)
      val (file, ty, loc) = case fromProps props (NONE, NONE, NONE) of
        (_, _, NONE) => raise Empty
      | (file, ty, SOME loc) => (file, ty, loc)
      fun fromPolyLoc {file, startLine, startPosition, endPosition, ...} =
        if file = "" then let
          val range = (getLineCol (#lines text) startPosition, getLineCol (#lines text) endPosition)
          in {origin = origin, uri = NONE, range = range, selRange = range} end
        else fromFileLine {origin = origin, file = file, line = startLine - 1}
      val newLoc = case (file, ty) of
        (SOME file, SOME _) =>
        !LSPExtension.fixupTheoremLink {uri = file, text = #text text, start = start, stop = stop}
      | _ => NONE
      val newLoc = case newLoc of
        NONE => fromPolyLoc loc
      | SOME {file, line} => fromFileLine {origin = origin, file = file, line = line}
      in [newLoc] end
    in case out of [] => f () | _ => out end
    handle Empty => []

  (* Unlike `getState', goalStateAtPos doesn't gate on the compile
     having reached the *cursor* -- the walker uses `declSnapshots'
     (which survive `carryOverSnapshots') for Context and parses
     the Proof body directly from the current buffer text.
     Requiring `pos >= offset' would stall the auto-follow-cursor
     pane for the ~300 ms debounce after every keystroke.  It does
     gate on a compile being in flight at all; see `stateNotReady'. *)
  (* Refused for a reason that will pass on its own: the ancestors are
     not resolved yet, or a compile owns the state.  Distinct from there
     being no theorem at the position, which is an answer, and from
     `DepsBlocked', which will not change until the header does.  The
     caller needs the difference to say "pending" rather than "no goal
     state here", which reads as a fault in the proof.

     Asked of the state rather than of this file's compile record --
     not because a second file's compile could be the one running
     (`mayCompile' binds the process to one script), but because the
     record goes false too early for its own pass: `stopCompile'
     clears it on every `didChange', while the thread it belonged to
     is still elaborating. *)
  fun stateNotReady ({depsBlocked, ...}:file_data) =
      (case !depsBlocked of DepsUnchecked => true | _ => false)
      orelse compileUsingState ()

  (* The reply both goal-state requests send.  `$/hol/goalState' and
     `$/hol/tryTactic' differ in what they ask the walk to do and not
     at all in how the answer travels, so this is the whole of what
     they share.

     `null' says "no goal state at this position", which sends a
     reader looking for the fault in their proof.  When the walk was
     refused only because the state is not ready yet, say so in the
     one word the clients already act on: `pending' is what a silent
     failure mid-compile reports, and both mean the same thing to a
     reader -- wait for the compile.  No goals with it, there being
     none to give. *)
  fun goalStateReply (v_opt, resp) = let
    val lines = case v_opt of
                    NONE => mkLineCounter ""
                  | SOME v => #lines (#text (Sref.value (#lastTrees v)))
    val notReady = case (resp, v_opt) of
                       (NONE, SOME v) => stateNotReady v
                     | _ => false
    in Ok (if notReady then (fn print => print "{\"status\":\"pending\"}")
           else encOrNull (encGoalStateResponse (encRangeLC lines)) resp)
    end

  (* `theorem_context' with its cursor moved.  A step-addressed
     request names a step rather than a position, and which byte that
     step ends at is only knowable once the body has been parsed --
     so the move happens after `findEnclosingTheorem', not before. *)
  fun atCursor ({name, quote, quoteStart, tacText, tacStart, compileDone,
                 resumeOf, terminationOf, locate, ...}
                  : LSPExtension.theorem_context) cursor =
    {name = name, quote = quote, quoteStart = quoteStart,
     tacText = tacText, tacStart = tacStart, cursor = cursor,
     compileDone = compileDone, resumeOf = resumeOf,
     terminationOf = terminationOf, locate = locate}
      : LSPExtension.theorem_context

  (* `locate` asks where the proof first goes wrong instead of what the
     state at `target` is; see `locate` in `LSPExtension.theorem_context`
     for why the two cannot be the same walk.  A locating walk ignores
     `target` beyond using it to find the enclosing theorem.

     `run` is what to do once the context and the theorem are in hand:
     the plain goal-state hook, or a probe that applies a candidate at
     the same anchor.  Passed in rather than chosen here so that both
     share this function's snapshot and locking exactly. *)
  fun goalStateAtPos locate uri (v as {lastTrees, depsBlocked,
                                       minEditOffset, ...}:file_data)
                     (target, width, stepReq, run) =
    (* Nothing to walk against unless the ancestors are known to be
       loaded.  `DepsBlocked' is the case that used to be checked here:
       the walker would compile each tactic against a namespace missing
       whatever the failed ancestor was to supply.  `DepsUnchecked' is
       the same answer for a stronger reason -- the preload is running
       right now, and the walk below rewinds the very Context it is
       building.  Answering NONE also stops an auto-following goals
       pane from asking on every cursor move.

       The compile that a `didOpen' starts and the goals pane that the
       same `didOpen' opens are concurrent, so this is the ordinary
       case, not a corner: without it the pane's first request lands
       mid-preload and takes the ancestors back out of the theory
       graph. *)
    if stateNotReady v then NONE
    else if (case !depsBlocked of DepsLoaded => false | _ => true)
    then NONE else let
    val {parse, text} = Sref.value lastTrees
    val {plugins, declSnapshots, ...} = parse
    val offset = fromLineCol (#lines text) target
    fun ppToString pp = let
      val mds = DArray.new (8, "")
      val _ = PolyML.prettyPrint (fn s => DArray.push (mds, s), textWidth) pp
      in concat (DArray.toList mds) end
    val ctx = {uri = uri, lines = #lines text, plugins = plugins,
               ppToString = ppToString, width = width}
    (* Largest declSnapshot with endByte < theoremStart.  Restoring
       this before invoking the walker means the walker's tactics
       (in particular `simp[]` via `srw_ss()`) see the same Context
       — including srw_ss extensions — that existed when the file
       compile reached the theorem's dec.  Without this, later
       `export_rewrites` in the same file skew simp's normal form
       and slow tactics like METIS_TAC to a crawl. *)
    fun snapBefore ts = List.foldl
      (fn (s, best) =>
        if #endByte s >= ts then best
        else case best of
               NONE => SOME s
             | SOME b => if #endByte s > #endByte b then SOME s else best)
      NONE declSnapshots
    (* Asking for goal state used to hold the proof under the cursor back
       from the pool, on the grounds that the walker below is about to
       replay that very tactic and a worker doing it too is duplicated
       effort.  It also meant the proof the user was working on was the
       one proof never checked: a held proof reads as taken on trust, so
       the tally sat at 60/61 for as long as the cursor stayed there,
       and the release depended on the client going on to ask about
       somewhere else.  One duplicated replay, in a bounded pool that
       can cancel it, is the cheaper of the two. *)
    (* A `Resume' body's goal is whatever its parent suspended, and
       the parent suspends nothing until its tactic has actually run.
       With proof checking off -- the default -- the elaboration stands
       an oracle in for every proof, so the suspension store stays
       empty and the subgoal never exists: `markerLib.resume' takes
       its `fast_shortcut' and hands back `|- T'.  The goal pane would
       then say `pending' for the rest of the session.

       So when the cursor asks for a subgoal that is not there, ask
       for the parent to be run.  This is the route
       `$/proofStates' already takes for a suspension it discovers
       (`retract', in `startCompile'): put the proof in the no-cheat
       set and recompile from its declaration, which makes the next
       pass run it instead of cheating it.

       `addNoCheatSite' answering false -- the name was already there
       -- is what stops this repeating.  A goals pane that follows the
       cursor asks on every keystroke, and without the guard every one
       of them would schedule a compile.

       A parent that is not declared in this buffer is a cross-file
       suspension: its store entry came in with the ancestor and is
       already there, so there is nothing to re-run. *)
    fun demandParentProof (resumeOf: {suspension: string,
                                      label: string} option)
                          (resp: LSPExtension.goal_state_response option) =
      case (resumeOf, resp) of
          (SOME {suspension, ...}, SOME {status = "pending", ...}) =>
          if not (LSPExtension.addNoCheatSite suspension) then ()
          else (case theoremDeclStart (#text text) suspension of
                    NONE => ()
                  | SOME off => (bumpMinEdit minEditOffset off;
                                 scheduleCompile uri v))
        | _ => ()
    in case findEnclosingTheorem locate (#done parse) (#text text) offset of
         NONE => NONE
       | SOME (_, thm as {quoteStart, resumeOf, ...}) =>
         (* One at a time.  Everything between the capture and the
            restore below runs against the process's single compile
            state, and a second walker in that window sees a Context
            rewound for somebody else's theorem -- reported as a proof
            failing on a constant it cannot find, which is the failure
            this whole area exists to stop.  Two goal-state requests
            can genuinely overlap: the server forks a thread per
            request, and the drain's walk comes through here too, so
            `draining` alone did not cover it.

            Serialising costs a queued request the length of the one
            ahead of it.  A walk is measured in tens of milliseconds;
            replaying a long tactic is slower, but the alternative was
            a wrong answer.

            A compile is excluded separately, and not by queueing:
            `compileStateOwner` is claimed here and waited for there,
            so a request that reaches the front of this queue while a
            compile holds the process answers "pending" rather than
            blocking a request thread for the length of a compile.
            `stateNotReady` says the same thing earlier and more
            cheaply; this is the check that is actually atomic with
            the rewind below. *)
         (* `demandParentProof' runs on the result, deliberately
            *outside* the `Sref.gen_update' below: that is a held
            mutex, and `scheduleCompile' forks a thread that goes for
            the compile state.  Asking for it from under the lock
            stalls, or deadlocks against the compile it just asked
            for. *)
         let val resp =
         withWalkState {busy = fn () => NONE, cleanup = fn () => ()}
           (fn () => let
              val () = case snapBefore quoteStart of
                  NONE => ()
                | SOME s =>
                  !LSPExtension.restoreCompileSnap (#compileSnap s)
              (* A step the caller named wins over the position it came
                 in with; the position only had to pick out the
                 theorem. *)
              val thm = case stepReq of
                  NONE => thm
                | SOME k =>
                  (case !LSPExtension.stepCursor (thm, k) of
                     NONE => thm
                   | SOME c => atCursor thm c)
              val r = run (ctx, thm)
            in holdForTests (); r end)
         in demandParentProof resumeOf resp; resp end
    end handle Empty => NONE

  (* How many declarations `$/hol/declResults' will render, and how
     many bindings one of them may have before it is taken to be an
     `open' rather than something a reader asked about.

     The second cap is not a display limit: `open bossLib' enters every
     name in the structure, and a `Theory' header expands to four of
     them, so without it a cursor after the header would answer with a
     few thousand lines of library.  Nothing a user writes by hand
     binds a dozen values in one declaration. *)
  val maxDeclResults = 10
  val maxDeclValues = 12

  (* `$/hol/declResults': what a REPL would have printed for the
     declarations the client's range covers.

     Why this is not part of `$/hol/goalState': a goal state is what a
     position is inside, and this is what a *range* contains, which the
     goal-state params cannot express.  The two answer the same pane
     and the client picks between them, so a server that has one and
     not the other keeps working.

     Printing happens here rather than at compile time because a
     theorem's `val' line is a term print, and making every compile pay
     for one per declaration -- for an answer almost no declaration is
     ever asked for -- is the wrong trade.  What the compile keeps is
     the values; see `declBinding'. *)
  fun declResultsAt ({lastTrees, ...}:file_data) (rng, width) = let
    val {parse, text} = Sref.value lastTrees
    val {declBindings, declSnapshots, ...} = parse
    val lines = #lines text
    val src = #text text
    val a0 = fromLineCol lines (#1 rng)
    val b0 = fromLineCol lines (#2 rng)
    val (a, b) = if a0 <= b0 then (a0, b0) else (b0, a0)
    (* Every declaration's span, in source order.  From the buffer and
       not from the last compile: a declaration the user has typed
       since is still a declaration, and saying nothing about the one
       above it because of that would make the pane blink out on a
       keystroke.

       A declaration with no source text of its own is dropped, for
       the same reason `onDecDone' declines to record one.  The parser
       synthesises an end-of-theory declaration at `(size, size)', so
       in a file that does not end in a newline it shares the last
       real declaration's stop -- and the stop is the whole of the
       binding match, so the two spans find the same values.  Left in,
       a selection reaching the end of such a file answers *twice*
       about the last declaration, and a cursor there answers about it
       under a zero-width range rather than the declaration's own.
       There is nothing a range can contain, or a cursor can sit at
       the end of, in a span with no text in it. *)
    val decs = let
      val parseDec = bufferDecs src
      fun loop acc =
        case parseDec () of
            NONE => List.rev acc
          | SOME d => let val span as (st, sp) = HOLSourceAST.decSpan d
                      in loop (if st < sp then span :: acc else acc) end
      in loop [] handle _ => [] end
    (* The compile keyed its bindings by the same `decSpan' stop this
       parse computes, so equality is the whole of the match.  An edit
       since the compile moves the declarations below it and they stop
       matching -- which is the right answer, those bindings having
       been made from text the user has since replaced.

       Indexed rather than searched: a pane that follows the cursor
       asks on every movement, and the longest script in the tree has
       about 1700 declarations, so a linear search per declaration is
       a walk of three million entries for one cursor move.
       `declBindings' is newest-first, so the fold runs from the right
       and the newest entry at a byte is the one inserted last --
       which is the one a search down the list would have found. *)
    val bindingTbl = List.foldr
      (fn (bd:declBinding, m) =>
          Binarymap.insert (m, #endByte bd, #values bd))
      (Binarymap.mkDict Int.compare) declBindings
    fun bindingsAt stop = getOpt (Binarymap.peek (bindingTbl, stop), [])
    (* A declaration worth printing: one that bound something, and not
       so much that it is an `open' in disguise. *)
    fun shown (span as (_, stop)) =
      case bindingsAt stop of
          [] => NONE
        | vs => if List.length vs > maxDeclValues then NONE
                else SOME (span, vs)
    fun strictlyInside p = List.exists (fn (st, sp) => st < p andalso p < sp)
                                       decs
    (* A cursor is "between declarations" when it is in no declaration's
       interior.  Sitting exactly on a declaration's last byte counts as
       between -- that is a cursor just after `QED', which is the whole
       point of the cursor case. *)
    val (candidates, tornStart, tornEnd) =
      if a = b then
        (if strictlyInside a then []
         else
           (* The last declaration that has anything to say.  Walking
              past the ones that have nothing is what makes a cursor
              after `val y = 5;' answer about `y' rather than about the
              semicolon -- and after a `Theory' header's `open's,
              about nothing at all rather than about the library. *)
           case List.find (fn d => isSome (shown d))
                  (List.rev (List.filter (fn (_, sp) => sp <= a) decs)) of
               NONE => []
             | SOME d => [d],
         false, false)
      else let
        (* A selection inside one declaration -- a subexpression, say --
           is not a question about declarations, so it gets no answer
           at all rather than a torn-at-both-ends message. *)
        val within = List.exists
              (fn (st, sp) => st <= a andalso b <= sp andalso
                              not (st = a andalso b = sp)) decs
      in if within then ([], false, false)
         else (List.filter (fn (st, sp) => a <= st andalso sp <= b) decs,
               strictlyInside a, strictlyInside b)
      end
    val chosen = List.mapPartial shown candidates
    val n = List.length chosen
    (* Later declarations win the cap: a reader who selected a page of
       script is asking what it ended up with. *)
    val keep = if n <= maxDeclResults then chosen
               else List.drop (chosen, n - maxDeclResults)
    val omitted = n - List.length keep
    (* Largest snapshot at or before the last declaration shown, which
       is the state the compile had just after it ran -- the state a
       REPL would have printed its value in.  The same fold as
       `snapBefore' above, with the bound inclusive because a
       snapshot's `endByte' *is* a declaration's stop. *)
    fun snapAt stop = List.foldl
      (fn (s, best) =>
        if #endByte s > stop then best
        else case best of
               NONE => SOME s
             | SOME bst => if #endByte s > #endByte bst then SOME s else best)
      NONE declSnapshots
    fun render vs = let
      val out = DArray.new (8, "")
      fun pr s = DArray.push (out, s)
      (* `printWithType' renders the whole `val name = value : type'
         line and `prettyPrint' ends it with a newline, exactly as
         `$/eval' gets it -- see `codeFn' in holide.ML.  A printer that
         raises costs one line, not the answer. *)
      fun one (nm, value) =
        PolyML.prettyPrint (pr, width)
          (PolyML.NameSpace.Values.printWithType
             (value, HOL_IDE.printDepth, SOME LSPNameSpace.fileNS))
        handle Thread.Interrupt => raise Thread.Interrupt
             | _ => pr ("val " ^ nm ^ " = <could not print>\n")
      in List.app one vs; String.concat (DArray.toList out) end
    fun answer status results = SOME {
      status = status, results = results, omitted = omitted,
      tornStart = tornStart, tornEnd = tornEnd} : decl_results option
    in
      if List.null keep andalso not tornStart andalso not tornEnd
      then NONE
      else if List.null keep then answer "ok" []
      else
        (* The same bracket as the walk above, and for the same reason:
           rendering a theorem reads the Context and the grammars, and
           this rewinds them to the declaration it is printing.  A
           compile holding the state is told about rather than waited
           for -- a pane following the cursor asks again anyway. *)
        withWalkState
          {busy = fn () => answer "pending" [], cleanup = fn () => ()}
          (fn () => let
             val () = case snapAt (#2 (#1 (List.last keep))) of
                 NONE => ()
               | SOME sn => !LSPExtension.restoreCompileSnap (#compileSnap sn)
           in answer "ok" (List.map (fn (span, vs) => (span, render vs)) keep)
           end)
    end handle Empty => NONE

  (* Walk a failed proof to the end of its tactic and record the pool's
     message where the walk stopped, rather than against the theorem's
     name where the pool's own verdict lands.  The walker's message
     says only that a tactic failed to apply; the pool's says what it
     raised, and this puts that where it happened.

     Nothing to do when the walk cannot say -- a proof that merely
     leaves goals unproved has no failing tactic, and a leaf whose SML
     did not compile is already reported against that very text by the
     compile.  `updateProofDiag`'s entry then stands, on the
     declaration, which is all anyone knows. *)
  (* Locate every failure that has been waiting, once nothing in the
     pool is still running.  One thread at a time, and only while the
     pool is idle: the walk restores a compile snapshot, which every
     replaying worker would see.

     Idleness is sampled, so a compile starting right afterwards can
     still overlap -- the same window a goal-state request driven by
     the cursor has always had.  What this avoids is the certainty of
     overlapping, a verdict arriving precisely when its neighbours are
     still being proved. *)
  (* Process-global, not per file: what it guards is a walk that
     restores the process's compile state, so two files draining at
     once is the same corruption as two walks on one file. *)
  val draining : bool Sref.t = Sref.new false
  (* Claim it, or find it already claimed -- in one step.  Read then
     set, two workers settling together both saw `false` and both
     forked a walk; and the gap was not a couple of instructions but a
     `compiling ()` call and a full traversal of the pool. *)
  fun claimDrain () = Sref.gen_update draining (fn d => (true, not d))
  fun releaseDrain () = Sref.update draining (fn _ => false)
  val () = drainFailures :=
    (fn uri => fn (v as {pendingFailures, ...}: file_data) => let
        (* The compile may not be using the compile state.  That is
           the exclusion that was shown to matter: missing it had a
           dozen sound proofs reporting failures that varied from run
           to run, because a pass elaborating and enqueueing proofs
           rewinds the very cell this walk restores.

           A worker still replaying is *not* excluded, and used to be.
           Waiting for the pool to go idle means waiting for its
           slowest proof, so one proof that never returns held up the
           localisation of every failure in the file -- for as long as
           the process lived, before there was a budget, and for the
           length of the budget after.  A failure the pool has already
           reported is a fact, and placing it should not be hostage to
           an unrelated proof somewhere else in the file.

           What makes that safe is that a replaying worker does not
           read what this walk rewinds.  `replay' pins its own
           `Context' for the whole replay precisely so a pass resuming
           part-way down the file is invisible to it, and that pin
           covers this walk's rewind for the same reason.  The rest of
           the snapshot is the loaded-module set and the file's
           namespace layer, and a worker needs neither: its tactic was
           elaborated during the pass, and only compiling tactic *text*
           wants the layer. *)
        (* See `compileStateOwner': not `compileRunning', which asks a
           different question.  This is a cheap early-out; the walk it
           forks claims the state itself and gives up if refused. *)
        fun compiling () = compileUsingState ()
     in
        if null (Sref.value pendingFailures) orelse compiling ()
        then ()
        else if not (claimDrain ()) then ()
        else let
          val todo = Sref.gen_update pendingFailures (fn ps => ([], ps))
        in
          (* Released here on any failure between the claim and the
             fork.  This runs on a pool worker, which `Future`
             interrupts asynchronously when its group is cancelled --
             on every keystroke -- and the callers' `handle _ => ()`
             would otherwise swallow that with the claim still held.
             Nothing else releases it, so no failed proof would ever be
             localised again for the life of the process. *)
          (if null todo then releaseDrain () else
          (Thread.fork
             (fn () => (List.app (fn (site, offset, msg) =>
                                     !localiseFailure uri v
                                       {site = site, offset = offset,
                                        msg = msg})
                                 (List.rev todo)
                        handle _ => ();
                        releaseDrain ();
                        (* A failure that settled while this walk was
                           running was refused for that reason alone,
                           and the thing it was waiting for is over.
                           Returns at once when there is nothing
                           queued. *)
                        (!drainFailures uri v handle _ => ())),
              []); ()))
          handle e => (releaseDrain (); raise e)
        end
     end)

  val () = localiseFailure :=
    (fn uri => fn (v as {lastTrees, proofDiags, ...}: file_data) =>
     fn {site, offset, msg} => let
       val {text = {text, lines, ...}, ...} = Sref.value lastTrees
     in
       if not (proofStillDeclared v site) then () else
       case theoremTacEnd text offset of
           NONE => ()
         | SOME tacEnd =>
           (case goalStateAtPos true uri v
                   (getLineCol lines tacEnd, !hoverWidth, NONE,
                    !LSPExtension.goalStateAtPos) of
                SOME {failedRange = SOME pos, failedCloseRange, ...} =>
                  (* Written *beside* the entry `updateProofDiag' made
                     under the same key, not over it.  The two say the
                     same thing in two places, and both are worth
                     having, because they are not equally certain.  The
                     pool's verdict is a fact about the theorem: its
                     replay ran the whole tactic and raised.  The
                     position is the walker's, and the walker is a
                     different execution -- it cheats past a branch
                     that fails so it can carry on, so where it stops
                     need not be where the replay raised.  Dropping the
                     theorem's own squiggle for the located one traded
                     the certain claim for the uncertain one.

                     Both rebuilt here rather than appended to what is
                     there, so that running twice for one proof leaves
                     one of each.  The theorem's is reconstructed
                     exactly as `updateProofDiag' writes it -- `msg'
                     arrives already carrying its "proof failed: "
                     prefix, which is why the two agree.

                     Not written at all once proof checking is off.
                     This runs on a thread of its own and takes as long
                     as the proof is long, so the `checkProofs: false'
                     handler can cancel the pool, clear the map and
                     publish while the walk is still going: this thread
                     is already past the cancellation, and the insert
                     would put the entry back with nothing left to take
                     it away again.  Checked inside the update, since
                     checking it outside is the same race one step
                     further out. *)
                  (if Sref.gen_update proofDiags
                        (fn pd =>
                            if !LSPExtension.deferProofs then
                              (Binarymap.insert
                                 (pd, site,
                                  Error {hard = true,
                                         pos = proofRange v (size text)
                                                         offset,
                                         msg = encString msg, code = NONE,
                                         segs = []} ::
                                  failReports
                                    (pos, failedCloseRange, msg)), true)
                            else (pd, false))
                   then publishAllDiagnostics uri v
                   else ())
              | _ => ())
     end handle _ => ())

  (* `workspace/symbol'.  Answers from what HOL knows exists -- see
     `LSPExtension.ideSymbols' -- unioned with the declarations of the
     buffers this process has open, so a theorem written a minute ago in
     a file that does not compile is still findable.

     A very short query is refused: the underlying search matches
     substrings, so one or two characters asks for most of the
     database. *)
  val maxWorkspaceSymbols = 200
  fun workspaceSymbols query =
    if size query < 2 then []
    else let
      val q = CharVector.map Char.toLower query
      val hits = !LSPExtension.ideSymbols
                   {query = query, prefixOnly = false,
                    limit = maxWorkspaceSymbols}
      (* A recorded path that no longer exists would give the user a
         dead link, which is worse than one missing entry. *)
      fun accessible f = OS.FileSys.access (f, []) handle _ => false
      fun located ({file, line, name, theory, class, visible}
                     : LSPExtension.ide_symbol) =
          case file of
            NONE => NONE
          | SOME f =>
            if not (accessible f) then NONE
            else SOME {name = name,
                       container = theory ^ "Theory" ^
                                   (if visible then ""
                                    else " (not an ancestor)"),
                       kind = if class = "Def" then symFunction
                              else symConstant,
                       uri = "file://" ^ f,
                       line = Int.max (0, line - 1)}
      val fromHol = List.mapPartial located hits
      (* The open buffers, by their own text rather than by anything
         built.  A record whose buffer has been closed is still in the
         map -- see `closeFile' -- and its text is no longer on screen,
         so it does not answer "this file". *)
      val open_ = List.filter (fn (_, v: file_data) => not (!(#closed v)))
                    (withFileInfo (fn fi => (fi, Binarymap.listItems fi)))
      fun ofBuffer (uri, v) = let
        val {text = {lines, ...}, ...} = Sref.value (#lastTrees (v: file_data))
        fun keep (Sym {name, span, ...}) =
            if String.isSubstring q (CharVector.map Char.toLower name)
            then SOME {name = name, container = "this file",
                       kind = symConstant, uri = uri,
                       line = #1 (LSPExtension.getLineCol lines (#1 span))}
            else NONE
        in List.mapPartial keep (symbolsOf v) end
        handle _ => []
      val fromBuffers = List.concat (map ofBuffer open_)
      (* A buffer hit points at editable text, so it wins over the
         built record of the same name. *)
      fun step (h, (acc, seen)) =
          if Binaryset.member (seen, #name h) then (acc, seen)
          else (h :: acc, Binaryset.add (seen, #name h))
      val all = rev (#1 (List.foldl step ([], Binaryset.empty String.compare)
                                    (fromBuffers @ fromHol)))
      in List.take (all, maxWorkspaceSymbols) handle Subscript => all end

  (* What width to lay a search result out at.  A client that measures
     the pane it is going to show these in sends that width; one that
     does not gets `hoverWidth', which is the width it has told us
     about elsewhere and so the best guess available.

     Checked against the same bounds `$/setConfig' puts on
     `hoverWidth', and a width outside them falls back rather than
     being clamped into range: a client asking to render at 3 columns
     has a bug, and one character per line is not a kinder answer than
     the default. *)
  fun searchWidth NONE = !hoverWidth
    | searchWidth (SOME w) =
      if w >= 20 andalso w <= 500 then w else !hoverWidth

  (* What a search found is nearly always on its way into the script the
     search was made from, so each hit is told how it would have to be
     written there, and what about writing it there would go wrong.

     `reference' is the text to insert.  `later' is a theorem this very
     script proves, further down than the point it would be written at
     -- legal SML, and an unbound identifier at build time.  `maskedBy'
     is the theory whose theorem the bare name means here instead, and
     `alsoIn' the other theories in scope binding that name, whether or
     not one of them wins. *)
  type search_advice = {
    reference: string,
    later: bool,
    maskedBy: string option,
    alsoIn: string list}

  (* `fooTheory.BAR': what to write for a theorem whose theory is not
     open here.  It wants the theory on the load path rather than an
     `open', which makes it the answer whenever nothing better is known
     -- and the one answer that is wrong inside `fooScript.sml' itself,
     where there is no `fooTheory' structure yet. *)
  fun qualified ({theory, name, ...}: LSPExtension.search_result) =
      theory ^ "Theory." ^ name

  fun noAdvice r = {reference = qualified r, later = false,
                    maskedBy = NONE, alsoIn = []} : search_advice

  (* The theory a module brings into scope unqualified: `fooTheory' is
     theory `foo', and `boolLib' is `bool' -- an unconstrained
     structure that opens `boolTheory' (`src/1/boolLib.sml'), so every
     `bool' theorem is bound bare by it.  Anything else is a library
     whose bindings are arbitrary SML, and is dropped rather than
     guessed at: `DB' knows what an ancestor exports and nothing knows
     what a `Libs' entry does, so a name masked by one of those goes
     unreported.

     `boolLib' is named here rather than in the implicit-opens list
     below so that a script writing `open boolLib' for itself -- which
     is how old-style scripts, with no `Theory' header at all, get
     `bool' -- is told the same thing as one that gets it implicitly. *)
  fun theoryOpened nm =
      if nm = "boolLib" then SOME "bool"
      else if String.isSuffix "Theory" nm andalso size nm > 6
      then SOME (String.substring (nm, 0, size nm - 6)) else NONE

  (* The theories a non-`bare' `Theory' header has in scope ahead of
     everything it declares: `bool' through `boolLib' and `hol' through
     `holTheory', read off `implicitHeaderOpens' by the same rule the
     header's own entries go through. *)
  val implicitOpenTheories = List.mapPartial theoryOpened implicitHeaderOpens

  (* The theory a script builds when its header does not say: from the
     file name, `fooScript.sml' building `foo'.  Old-style scripts name
     theirs in a `new_theory' call `headerModules' does not read, and
     the file name is what Holmake goes by in any case. *)
  fun uriScriptTheory uri = let
    val base = case uriToPath uri of
                   NONE => uri
                 | SOME p => OS.Path.file p
    val n = size base - size "Script.sml"
    in if String.isSuffix "Script.sml" base andalso n > 0
       then SOME (String.substring (base, 0, n)) else NONE
    end

  fun lastOf [] = NONE
    | lastOf [x] = SOME x
    | lastOf (_ :: xs) = lastOf xs

  fun dedup ([], _) = []
    | dedup (x :: xs, seen) =
      if List.exists (fn s => s = x) seen then dedup (xs, seen)
      else x :: dedup (xs, x :: seen)

  (* How each hit would have to be written in the script the search came
     from, and what about writing it there would surprise.

     The theories in scope are the header's, in the order their `open's
     run, because which of several theorems of one name a bare name
     reaches is decided by which `open' ran last; the script's own
     theory goes on the end, its declarations coming after the whole
     header.  A `[qualified]' entry contributes nothing, which
     `headerModules' has already said in `opens'.

     Without an origin, or for a uri the server holds no buffer for,
     every hit gets the qualified form and no flags: the safe answer,
     and the one each client worked out for itself before this. *)
  fun searchAdvice NONE = noAdvice
    | searchAdvice (SOME {uri, pos}) =
      (case withFileInfo (fn fi => (fi, Binarymap.peek (fi, uri))) of
         NONE => noAdvice
       | SOME v => let
           val text = #text (Sref.value (#lastTrees v))
           val {bare, header, theory = hdrTheory, mods} =
               headerModules (#text text)
           val own = case hdrTheory of
                         SOME (nm, _) => SOME nm
                       | NONE => uriScriptTheory uri
           val implicit = if header andalso not bare then implicitOpenTheories
                          else []
           val opened =
               implicit @
               List.mapPartial (theoryOpened o #name) (List.filter #opens mods)
           (* `DB' records a 1-based line and a client sends a 0-based
              one, so the cursor is on one more than it says.  A hit on
              the cursor's own line is the declaration being written
              rather than one below it, and is not `later'. *)
           val cursorLine = Option.map (fn (l, _) => l + 1) pos
           val scope = opened @ (case own of NONE => [] | SOME t => [t])
           fun advise (r as {theory, name, line, ...}
                         : LSPExtension.search_result) = let
             val binds = !LSPExtension.boundIn {name = name, theories = scope}
             val winner = lastOf binds
             val isWinner = winner = SOME theory
             in
               {reference = if isWinner then name else qualified r,
                later = own = SOME theory andalso line > 0 andalso
                        (case cursorLine of
                           NONE => false
                         | SOME cl => line > cl),
                maskedBy = if isWinner then NONE else winner,
                alsoIn = dedup (List.filter (fn t => t <> theory) binds, [])}
             end
           in advise end)

  (* One theorem the search found.  `statement` is laid out here, at the
     width the client asked for, because the client wanted a string and
     the printer wanted to break the lines.

     A flag is written only when it holds, so a hit with nothing wrong
     with it carries none: a client reading an absent `later' or
     `maskedBy' as "no" needs no case for them, and the usual answer
     stays the small one. *)
  fun encSearchResult width advise
                      (r as {name, theory, class, statement, file, line}
                         : LSPExtension.search_result) print = let
      val {reference, later, maskedBy, alsoIn} = advise r
      in
        print "{\"name\":"; encString name print;
        print ",\"theory\":"; encString theory print;
        print ",\"class\":"; encString class print;
        print ",\"statement\":"; encPretty width statement print;
        (case Option.mapPartial pathToUri file of
           NONE => ()
         | SOME u => (print ",\"uri\":"; encString u print));
        print ",\"line\":"; encInt line print;
        print ",\"reference\":"; encString reference print;
        (if later then print ",\"later\":true" else ());
        (case maskedBy of
           NONE => ()
         | SOME t => (print ",\"maskedBy\":"; encString t print));
        (case alsoIn of
           [] => ()
         | ts => (print ",\"alsoIn\":"; encArray encString ts print));
        print "}"
      end

  fun encWorkspaceSymbol {name, container, kind, uri, line} print = (
      print "{\"name\":"; encString name print;
      print ",\"kind\":"; encInt kind print;
      print ",\"containerName\":"; encString container print;
      print ",\"location\":{\"uri\":"; encString uri print;
      print ",\"range\":{\"start\":{\"line\":"; encInt line print;
      print ",\"character\":0},\"end\":{\"line\":"; encInt line print;
      print ",\"character\":0}}}}")

  (* `textDocument/completion'.  Two sources: the SML names in scope for
     this file, and the theorem names HOL knows.

     The namespace layer is thread-local (lsp_namespace.ML), so a
     request thread sees globals only until the compile thread's layer
     is installed on it -- which is what `nsLayer' carries.  Installing
     just the layer is deliberate: restoring a whole compile snapshot
     here, as the goal-state handler does, would rewind the Context out
     from under a compile that is very likely running, and completion
     fires on every keystroke. *)
  val maxCompletions = 200
  fun identPrefixAt text offset = let
    val n = size text
    fun back i = if i > 0 andalso isIdentChar (String.sub (text, i - 1))
                 then back (i - 1) else i
    val st = back (Int.min (offset, n))
    val prefix = String.substring (text, st, Int.min (offset, n) - st)
    val qual =
      if st > 0 andalso String.sub (text, st - 1) = #"." then let
        val qs = back (st - 1)
        in SOME (String.substring (text, qs, st - 1 - qs)) end
      else NONE
    in {prefix = prefix, qual = qual, start = st} end

  (* Every name in scope for the file, with its CompletionItemKind,
     computed once per `nsLayer' generation.  `#allVal' and friends
     merge the file layer with the whole global namespace and filter
     the shadowed globals out, which is thousands of entries -- far too
     much to redo on each keystroke, and it only changes when a
     declaration finishes compiling. *)
  fun scopeNames ({nsGen, nsNames, ...}: file_data) = let
    val gen = !nsGen
    fun collect () = let
      val ns = LSPNameSpace.fileNS
      fun tagged kind names = map (fn (nm, _) => (nm, kind)) names
      val all = tagged 6 (#allVal ns ()) @
                tagged 9 (#allStruct ns ()) @
                tagged 22 (#allType ns ())
      in nsNames := SOME (gen, all); all end
    in
      case !nsNames of
        SOME (g, names) => if g = gen then names else collect ()
      | NONE => collect ()
    end

  fun completionsAt uri (v as {lastTrees, nsLayer, ...}: file_data) pos = let
    val {text = {text, lines, ...}, ...} = Sref.value lastTrees
    val offset = fromLineCol lines pos
    val {prefix, qual, start} = identPrefixAt text offset
    in
      (* Nothing typed yet: the answer would be the whole namespace, and
         the client re-asks as soon as there is a character. *)
      if prefix = "" andalso qual = NONE then {items = [], incomplete = true}
      else let
        val () = case !nsLayer of SOME restore => restore () | NONE => ()
        val items = ref ([]: {label: string, kind: int,
                              sortText: string option,
                              detail: string option} list)
        val count = ref 0
        fun add it = if !count >= maxCompletions then ()
                     else (items := it :: !items; count := !count + 1)
        fun addNames kind names =
            app (fn (nm, _) => if String.isPrefix prefix nm
                               then add {label = nm, kind = kind,
                                         sortText = NONE, detail = NONE}
                               else ()) names
        (* HOL's block keywords open a line and nothing else -- that is
           what `colZero' means in `HOLSourceParser', and what
           `tacticBodyDecl' leans on when it reads the structure of a
           file it cannot parse.  The namespace has no binding for any
           of them, so until now the only candidate for a half-typed
           `Proof' was whatever structure happened to share the prefix:
           `ProofStepPlan', which `poly-init2.ML' bakes into every heap,
           and which the client would then accept on the Enter that
           always follows a `Proof' line.

           First, so the `maxCompletions' cap -- which `add' applies
           first-come -- cannot starve them; they cost at most as many
           slots as there are keywords. *)
        val atColZero = start = 0 orelse String.sub (text, start - 1) = #"\n"
        val () =
          if qual = NONE andalso atColZero then
            app (fn k =>
                    if String.isPrefix prefix k
                    then add {label = k, kind = 14,
                              sortText = SOME ("0" ^ k), detail = NONE}
                    else ())
                holKeywords
          else ()
        val ns = LSPNameSpace.fileNS
        val () = case qual of
            NONE =>
            app (fn (nm, kind) =>
                    if String.isPrefix prefix nm
                    then add {label = nm, kind = kind,
                              sortText = NONE, detail = NONE}
                    else ())
                (scopeNames v)
          | SOME q =>
            (case #lookupStruct ns q of
               NONE => ()
             | SOME st => let
                 val sub = PolyML.NameSpace.Structures.contents st
                 in addNames 6 (#allVal sub ());
                    addNames 22 (#allType sub ())
                 end handle _ => ())
        (* Theorem names.  A qualified `fooTheory.' asks that theory. *)
        val dbq = case qual of
            SOME q => if String.isSuffix "Theory" q
                      then String.substring (q, 0, size q - 6) ^ "$" ^ prefix
                      else prefix
          | NONE => prefix
        val () =
          if prefix = "" then ()
          else app (fn ({name, theory, class, visible, ...}
                          : LSPExtension.ide_symbol) =>
                       add {label = name, kind = 21, sortText = NONE,
                            detail = SOME (theory ^ "Theory" ^
                                           (if visible then ""
                                            else " (not an ancestor)"))})
                   (!LSPExtension.ideSymbols
                      {query = dbq, prefixOnly = true, limit = 100})
        in {items = rev (!items), incomplete = !count >= maxCompletions}
        end
    end handle _ => {items = [], incomplete = true}

  (* `sortText' is sent only where it has to be.  Absent, the client
     sorts on `label', and "0" sorts ahead of any letter -- so the one
     on a keyword is enough to float `Proof' above `ProofStepPlan'
     without rearranging the thousands of namespace and theorem
     entries, whose order would otherwise go from the order they were
     collected in to alphabetical. *)
  fun encCompletionItem {label, kind, sortText, detail} print = (
      print "{\"label\":"; encString label print;
      print ",\"kind\":"; encInt kind print;
      (case sortText of
         NONE => ()
       | SOME s => (print ",\"sortText\":"; encString s print));
      (case detail of
         NONE => ()
       | SOME d => (print ",\"detail\":"; encString d print));
      print "}")

  fun encCompletionList {items, incomplete} print = (
      print "{\"isIncomplete\":"; print (if incomplete then "true" else "false");
      print ",\"items\":"; encArray encCompletionItem items print;
      print "}")

  (* What a previous `$/eval' left bound, and where it was bound: the
     file's `nsGen' and the `endByte' of the snapshot it was layered
     on.  Keeping those bindings is most of what makes this a REPL --
     a `val x = ...' that is gone by the next request is not one --
     but they only mean anything over the state they were built
     against, so they are carried when the generation and the snapshot
     both match and dropped otherwise.  A `thm' whose theory a rewind
     has taken back is the case that argument is about.

     Not kept in `file_data': `nsLayer' there is reassigned after every
     declaration of every compile (`captureSnap'), so bindings written
     into it would not outlive the next keystroke. *)
  val evalLayer : (unit -> unit) option ref = ref NONE
  val evalLayerAt : (int * int) ref = ref (~1, ~1)

  val busyReport = Error {
    hard = true, pos = (0, 0), segs = [], code = NONE,
    msg = encString "$/eval: a compile holds the state; try again"}

  fun eval id args =
    case evalRefusal (#code args) of
      SOME why => mkErr InvalidParams why
    | NONE => evalChunk id args

  (* Logged whole, to the client's own log.  The prompt a chunk is
     typed into need not keep a transcript -- the point of holding
     `$/eval' to questions is that none of them has to be recoverable
     afterwards, but a reader still deserves to see what was asked. *)
  and evalChunk id {uri, code, incr, holdep, position} = let
    val () = logMessage ("eval: " ^ code)
    val lines = mkLineCounter code

    val mods = case holdep of HoldepNone => [] | _ => getHoldep code
    val files = DArray.new (8, "")
    val _ = app (fn m =>
      loadPlan (fn f => DArray.push (files, f)) m
      handle e => logMessage ("ignoring load error: " ^ exnMessage e)) mods
    val _ = case holdep of
      HoldepList => send (mkNotif "$/eval/holdep" (fn print => (
        print "{\"uri\":"; encString uri print;
        print ",\"id\":"; encReqId id print;
        print ",\"files\":"; encDArray encString files print; print "}")))
    | _ => ()
    val _ = DArray.app (fn f =>
      qquse f handle e => logMessage ("ignoring load error: " ^ exnMessage e)) files
    val _ = case holdep of
      HoldepList => send (mkNotif "$/eval/holdepCompleted" (fn print => (
        print "{\"uri\":"; encString uri print;
        print ",\"id\":"; encReqId id print; print "}")))
    | _ => ()

    fun encReport (Error {hard, pos, msg, ...}) print = (
        print "{\"kind\":\"error\"";
        print ",\"hard\":"; print (if hard then "true" else "false");
        print ",\"pos\":"; encRangeLC lines pos print;
        print ",\"msg\":"; msg print; print "}")
      | encReport (CompilerOut (pos, s)) print = (
        print "{\"kind\":\"compilerOut\"";
        print ",\"pos\":"; encPosLC lines pos print;
        print ",\"body\":"; encString (concat (rev s)) print; print "}")
      | encReport (ToplevelOut (pos, s)) print = (
        print "{\"kind\":\"toplevelOut\"";
        print ",\"pos\":"; encPosLC lines pos print;
        print ",\"body\":"; encString (concat (rev s)) print; print "}")
      | encReport (Progress i) print = (
        print "{\"kind\":\"compileProgress\"";
        print ",\"pos\":"; encPosLC lines i print; print "}")
      | encReport Completed print = print "{\"kind\":\"compileCompleted\"}"
      | encReport Interrupted print = print "{\"kind\":\"interrupted\"}"

    val compile = compileForReport uri code 0 NONE (ref 0) (fn _ => ())
                                   (fn _ => ()) (fn _ => ())

    (* Evaluate where the cursor is, not where the last compile
       stopped.  A file's declarations run in order, so a name is in
       scope from the point the pass reached it and not before: an
       eval that ignored the position would answer about the end of
       the file, where a theorem proved *below* the cursor is in scope
       and the answer is quietly wrong.  Hovering a `val' typed into
       blank space -- the trick this request is meant to replace --
       gets that right for free, because the compiler runs that text
       where it sits.

       The bracket is the walk's in `goalStateAtPos', for its reasons.
       `restoreCompileSnap' carries the file's namespace layer as well
       as its `Context', and that layer is thread-local, so this has to
       run on the thread that compiles: inside the fork for the
       streaming modes, not around them.

       A claim that fails is reported rather than waited for, again as
       in the walk.  A compile holds the state for a whole pass, and a
       REPL that blocks for one is worse than a REPL that says to ask
       again -- the pass it loses to being the 300ms-debounced one
       behind the user's own last keystroke. *)
    fun inEvalContext run busy = let
      val v = withFileInfo (fn fi => (fi, Binarymap.peek (fi, uri)))
      val (snap, key) = case v of
          NONE => (NONE, (~1, ~1))
        | SOME ({lastTrees, nsGen, ...}: file_data) => let
            val {parse, text} = Sref.value lastTrees
            val {declSnapshots, ...} = parse
            val at = case position of
                SOME p => fromLineCol (#lines text) p
              | NONE => size (#text text) + 1
            (* Largest snapshot strictly before the cursor; the same
               fold as `snapBefore' there. *)
            val s = List.foldl
              (fn (s, best) =>
                if #endByte s >= at then best
                else case best of
                       NONE => SOME s
                     | SOME b => if #endByte s > #endByte b then SOME s
                                 else best)
              NONE declSnapshots
            in (s, (!nsGen, case s of SOME s => #endByte s | NONE => ~1)) end
      in
        withWalkState
          {busy = busy, cleanup = fn () => HOL_IDE.printBindings := false}
          (fn () => let
             val () = case snap of
                 NONE => ()
               | SOME s => !LSPExtension.restoreCompileSnap (#compileSnap s)
             val () = if !evalLayerAt = key then
                        (case !evalLayer of
                             SOME install => install ()
                           | NONE => ())
                      else ()
             (* What a chunk bound is the answer here, where in a
                buffer elaboration it would be noise; see `codeFn'. *)
             val () = HOL_IDE.printBindings := true
             val () = run ()
           in evalLayer := SOME (LSPNameSpace.snapshotLayer ());
              evalLayerAt := key
           end)
      end
    in
      case incr of
        IncrNone => let
        val buf = DArray.new (8, Completed)
        val _ = inEvalContext
          (fn () =>
            compile (fn Progress _ => () | msg => mergeInto msg buf) handle
              Thread.Interrupt => DArray.push (buf, Interrupted))
          (fn () => DArray.push (buf, busyReport))
        in Ok (encDArray encReport buf) end
      | IncrChunk => (
        spawnJobCore id (fn () => let
          val buf = DArray.new (8, Completed)
          val prev = ref 0
          fun clearBuf complete i = let
            fun params print = (
              print "{\"id\":"; encReqId id print;
              print ",\"pos\":"; encRangeLC lines (!prev before prev := i, i) print;
              print ",\"out\":"; encDArray encReport buf print;
              if complete then print ",\"complete\":true" else (); print "}")
            in send (mkNotif "$/eval/P" params); DArray.clear buf end
          val _ = inEvalContext
            (fn () =>
              compile (fn Progress i => clearBuf false i
                        | msg => mergeInto msg buf)
                handle Thread.Interrupt => DArray.push (buf, Interrupted))
            (fn () => DArray.push (buf, busyReport))
          in clearBuf true (size code) end);
        Ok encNull)
      | IncrStream => (
        spawnJobCore id (fn () => let
          fun send1 msg = send (mkNotif "$/eval/1" (fn print => (
            print "{\"id\":"; encReqId id print;
            print ",\"out\":"; encReport msg print; print "}")))
          (* Whole lines, not the pretty printer's own tokens; see
             `lineBuffer'. *)
          val {msg = sendMsg, flush} = lineBuffer send1
          val ok = ref false
          val _ = inEvalContext
            (fn () => (compile sendMsg; ok := true) handle
              Thread.Interrupt => (sendMsg Interrupted; ok := false))
            (fn () => sendMsg busyReport)
          in flush (); if !ok then sendMsg Completed else () end);
        Ok encNull)
    end

  (* Where an exception came from decides whether it is fatal, and
     enumerating exception names is the wrong way to ask.  The reader
     thread latches its outcome into the channel -- EOF as
     `Channel.Disconnected`, a frame it could not parse as
     `MalformedData` -- and `recv` then raises that same thing for ever.
     So a failure of `recv` is the end of the session, while a failure to
     *handle* a message is not, and the two must not share a handler: the
     old catch-all swallowed the first kind and re-entered the loop,
     which is how a client closing its window left an idle `bin/hol`
     holding a whole heap until the machine ran out of them.

     This also catches `Thread.Interrupt`, which is safe here: the main
     thread is never an interrupt target.  Job threads are (see
     `$/cancelRequest`) and the compile thread is cancelled
     cooperatively through its `cancelled` flag. *)
  datatype input = Msg of JSON.value message | Closed of exn
  fun nextMsg () = Msg (recv ()) handle e => Closed e

  fun recvExit () =
    case nextMsg () of
      (* The client asked to shut down and then died without saying
         `exit` -- which is what a client does when its own two-second
         timeout beats us. *)
      Closed _ => ()
    | Msg (Notification {method = "exit", ...}) => ()
    | Msg _ => (diag "ignoring message after shutdown"; recvExit ())

  exception Shutdown
  fun main () =
    case nextMsg () of
      (* `diag`, not `logMessage`: there is no client left to tell. *)
      Closed e => diag ("input closed (" ^ exnMessage e ^ "); exiting")
    | Msg msg => (
    (case msg of
      Request {method = "shutdown", id, ...} => (
        diag "received shutdown request";
        send (mkResponse id (Ok encNull));
        recvExit ();
        raise Shutdown)
    | Request {method = "textDocument/hover", id, params} =>
      spawnJob id params textDocumentPositionParams (fn {uri, pos} => let
        val hov = case withFileInfo (fn fileInfo => (fileInfo, Binarymap.peek (fileInfo, uri))) of
          NONE => NONE
        | SOME v => hover uri v (pos, pos)
        in Ok (encOrNull encHover hov) end)
    | Request {method = "textDocument/definition", id, params} =>
      spawnJob id params textDocumentPositionParams (fn {uri, pos} => let
        val ls = case withFileInfo (fn fileInfo => (fileInfo, Binarymap.peek (fileInfo, uri))) of
          NONE => []
        | SOME v => gotoDefinition uri v pos
        in Ok (encArray (encLocationLink uri) ls) end)
    | Request {method = "textDocument/documentSymbol", id, params} =>
      spawnJob id params textDocumentId (fn uri =>
        case withFileInfo (fn fileInfo =>
               (fileInfo, Binarymap.peek (fileInfo, uri))) of
          NONE => Ok (fn print => print "[]")
        | SOME v => let
            val {text = {lines, ...}, ...} =
                Sref.value (#lastTrees (v: file_data))
            val syms = symbolsOf v
          in
            Ok (if !hierarchicalSymbols
                then encArray (encDocumentSymbol lines) syms
                else encArray
                       (fn (c, sym) => encSymbolInformation uri lines c sym)
                       (flatSymbols syms))
          end)
    (* `$/hol/message': the diagnostic at a position, with the terms
       and types its message talks about marked out.

       A `Diagnostic.message' can only be a string, and nothing in the
       protocol lets a tooltip carry tooltips of its own, so a client
       that wants a message the reader can point *into* has to render
       it itself.  This hands over what that needs: the same text the
       diagnostic carries, plus the spans of it that are constants,
       free variables and type operators.  Concatenating `segments'
       gives `message' exactly, so a client lays the text down once
       and decorates by arithmetic rather than by searching it.

       `null' when nothing at that position has anything to add --
       including a perfectly good plain diagnostic, whose text the
       client already has. *)
    | Request {method = "$/hol/message", id, params} =>
      spawnJob id params textDocumentPositionParams (fn {uri, pos} =>
        case withFileInfo (fn fileInfo =>
               (fileInfo, Binarymap.peek (fileInfo, uri))) of
          NONE => Ok encNull
        | SOME v => let
            val {text = {lines, ...}, ...} =
                Sref.value (#lastTrees (v: file_data))
            val offset = fromLineCol lines pos
          in
            case richReportAt v offset of
                NONE => Ok encNull
              | SOME (s, e, segs, msg) =>
                Ok (fn print => (
                      print "{\"range\":"; encRangeLC lines (s, e) print;
                      print ",\"message\":"; msg print;
                      print ",\"segments\":"; encArray encSegment segs print;
                      print "}"))
          end)
    | Request {method = "$/hol/search", id, params} =>
      spawnJob id params searchParams (fn {selectors, limit, width, origin} =>
        Ok (encArray (encSearchResult (searchWidth width)
                                      (searchAdvice origin))
                     (!LSPExtension.dbSearch {selectors = selectors,
                                              limit = limit})))
    | Request {method = "workspace/symbol", id, params} =>
      spawnJob id params workspaceSymbolParams (fn query =>
        Ok (encArray encWorkspaceSymbol (workspaceSymbols query)))
    | Request {method = "textDocument/completion", id, params} =>
      spawnJob id params textDocumentPositionParams (fn {uri, pos} =>
        case withFileInfo (fn fileInfo =>
               (fileInfo, Binarymap.peek (fileInfo, uri))) of
          NONE => Ok (encCompletionList {items = [], incomplete = true})
        | SOME v => Ok (encCompletionList (completionsAt uri v pos)))
    | Request {method = "$/setConfig", id, params} => ((
      case JSONDecode.decode (JSONDecode.fieldO "elabOn" elabOn) params of
        NONE => ()
      | SOME v => elabOnRef := v;
      (* Ignore a nonsense width rather than rendering everything one
         character per line. *)
      case JSONDecode.decode
             (JSONDecode.fieldO "hoverWidth" JSONDecode.int) params of
        NONE => ()
      | SOME w =>
        if w >= 20 andalso w <= 500
        then (hoverWidth := w;
              (* Logged so a client can confirm the width arrived: a
                 client that never sends one leaves hovers rendered at
                 the default, which looks like the width being
                 ignored. *)
              logMessage ("hoverWidth = " ^ Int.toString w))
        else logMessage ("ignoring hoverWidth " ^ Int.toString w);
      (* How long a deferred proof may run before the pool settles it as
         `timedout' and stops waiting.  Takes effect for proofs forked
         after this arrives; one already running keeps the budget it was
         forked under, there being no way to move a deadline a sleeping
         watchdog is already holding.  `0' asks for no limit.

         Negative is nonsense rather than a shorthand, and is ignored:
         read as a duration it is a deadline already past, which would
         time out every proof the instant it started. *)
      case JSONDecode.decode
             (JSONDecode.fieldO "proofTimeoutMs" JSONDecode.int) params of
        NONE => ()
      | SOME ms => ignore (setProofTimeout ms);
      (* What one goal-state walk may spend.  The default is a
         keystroke's worth, because the shipped clients follow a
         cursor; a caller replaying a whole proof to measure it needs
         orders of magnitude more, and before this was settable could
         only be told that the budget blew -- a fact about the budget,
         not about the proof. *)
      case JSONDecode.decode
             (JSONDecode.fieldO "walkBudgetMs" JSONDecode.int) params of
        NONE => ()
      | SOME ms => ignore (setWalkBudget ms);
      (* Proof checking, switchable without a restart -- the CLI flag
         `--lsp-check-proofs' only sets the initial value.  Turning it
         on recompiles, because the proofs of a pass that has already
         run were cheated and never enqueued, so nothing would happen
         until the next edit.  Turning it off stops the workers and
         drops their diagnostics, which would otherwise sit there
         describing proofs no longer being checked. *)
      case JSONDecode.decode
             (JSONDecode.fieldO "checkProofs" JSONDecode.bool) params of
        NONE => ()
      | SOME b =>
        if b = !LSPExtension.deferProofs then ()
        else let
          (* Listed under the lock, acted on outside it: `startCompile'
             takes the same lock. *)
          val files = withFileInfo (fn fileInfo =>
                        (fileInfo, Binarymap.listItems fileInfo))
        in
          LSPExtension.deferProofs := b;
          logMessage ("checkProofs = " ^ Bool.toString b);
          if b then
            (* The proofs of a pass that already ran were cheated and
               never enqueued, so switching on has to re-elaborate --
               but only a file that is not being compiled right now, and
               only from the end of its header.

               A compile in flight already sees the new setting: the
               prover hook reads `deferProofs' per proof, so everything
               it has yet to reach is queued.  Restarting it instead
               tears down a pass mid-theory, and the state it comes back
               to is not a legitimate resume point: with a shallow
               ancestry that surfaces as `No merge for grammars!', and
               with a deep one as re-`quse' of an already-sealed
               ancestor and every ancestor behind it failing "not in
               ancestry" for the rest of the session.

               From the header's snapshot rather than byte 0 for the
               same reason `startCompile' does it that way: byte 0 has
               no snapshot to resume from, and the boot state would
               rewind `Meta.loadedMods' and re-read those sealed
               theories. *)
            List.app
              (fn (uri, v as {compile, lastTrees, minEditOffset,
                              closed, ...}: file_data) =>
                  let
                    (* A closed buffer is not re-elaborated: the setting
                       applies to what the user is looking at, and
                       compiling takes the process-global HOL state
                       away from the file that is. *)
                    val skip = !closed orelse compileRunning compile
                    (* `declSnapshots' is newest-first, so the last one
                       is the header's. *)
                    val headerEnd =
                        case rev (#declSnapshots
                                    (#parse (Sref.value lastTrees))) of
                            [] => NONE
                          | snap :: _ => SOME (#endByte snap)
                  in
                    case (skip, headerEnd) of
                        (true, _) => ()
                      | (_, NONE) => ()
                      | (_, SOME off) => (bumpMinEdit minEditOffset off;
                                          startCompile uri v)
                  end)
              files
          else (
            (!LSPExtension.cancelAllProofs () handle _ => ());
            List.app (fn (uri, v: file_data) =>
                         (Sref.update (#proofDiags v)
                            (fn _ => Binarymap.mkDict String.compare);
                          publishAllDiagnostics uri v))
                     files)
        end;
      send (mkResponse id (Ok encNull)))
      handle JSONDecode.JSONError _ =>
        send (mkResponse id (mkErr InvalidParams "json decode failed")))
    (* The lightbulb on a budget diagnostic.  Both budgets report a
       ceiling rather than a fault, so neither has a fix that edits the
       file; what they have is a setting to raise, and this is how a
       reader raises it without leaving the buffer.

       Doubling, rather than a jump to some generous constant, because
       what a walk needs cannot be read off a walk that did not finish
       -- and the reader is the one who knows whether this particular
       proof is worth waiting another N seconds for. *)
    | Request {method = "textDocument/codeAction", id, params} =>
      spawnJob id params codeActionParams (fn {codes, ...} => let
        fun has c = List.exists (fn c' => c' = c) codes
        (* A ceiling on the doubling: an `Int' that has been doubled
           often enough wraps negative, and a budget read as negative
           is a deadline already past, which would time out every walk
           the instant it started. *)
        val capMs = 3600000
        fun double n = if n >= capMs then capMs else Int.min (n * 2, capMs)
        val walkNow = LargeInt.toInt (!LSPExtension.walkBudgetMs)
        val proofNow = LargeInt.toInt
                         (Time.toMilliseconds (!LSPExtension.proofTimeout))
        fun ms n = Int.toString n ^ "ms"
        fun secs n = Int.toString (n div 1000) ^ "s"
        fun encAction (title, cmd, arg) print = (
          print "{\"title\":"; encString title print;
          print ",\"kind\":\"quickfix\",\"command\":{\"title\":";
          encString title print;
          print ",\"command\":"; encString cmd print;
          print ",\"arguments\":["; encInt arg print; print "]}}")
        val walkActions =
            if not (has "hol.walkBudget") orelse walkNow >= capMs then []
            else let val next = double walkNow in
              [("Double the goal-state walk budget (" ^ ms walkNow ^
                " \226\134\146 " ^ ms next ^ ")", "hol.setWalkBudget", next)]
            end
        (* Nothing to offer when the timeout is already off: `0' means
           no limit, and doubling it would still mean no limit while
           reading as though it had changed something. *)
        val proofActions =
            if not (has "hol.proofTimeout") orelse proofNow <= 0
               orelse proofNow >= capMs then []
            else let val next = double proofNow in
              [("Double the proof-checking timeout (" ^ secs proofNow ^
                " \226\134\146 " ^ secs next ^ ")", "hol.setProofTimeout",
                next)]
            end
        in Ok (encArray encAction (walkActions @ proofActions)) end)
    (* The other half of the lightbulb.  Also usable on its own: a
       client with its own "set the budget" UI sends the command
       directly rather than going via a diagnostic. *)
    | Request {method = "workspace/executeCommand", id, params} =>
      spawnJob id params executeCommandParams (fn {command, arguments} => let
        (* A JSON number reaches us as `INT' or `FLOAT' depending on
           how the client's serialiser felt about it; both mean the
           same thing here. *)
        fun intArg () =
            case arguments of
                JSON.INT n :: _ => SOME (Int.fromLarge n)
              | JSON.FLOAT r :: _ => SOME (Real.round r)
              | _ => NONE
        fun apply set =
            case intArg () of
                NONE => mkErr InvalidParams
                          (command ^ " wants one integer argument")
              | SOME n => if set n then Ok encNull
                          else mkErr InvalidParams
                                 (command ^ ": " ^ Int.toString n ^
                                  " is out of range")
        in case command of
               "hol.setWalkBudget" => apply setWalkBudget
             | "hol.setProofTimeout" => apply setProofTimeout
             | _ => mkErr InvalidParams ("unknown command: " ^ command)
        end)
    | Request {method = "$/eval", id, params} =>
      spawnJob id params evalParams (eval id)
    | Request {method = "$/hol/goalState", id, params} =>
      spawnJob id params goalStateParams (fn {uri, pos, width, step} => let
        val (v_opt, resp) = case withFileInfo (fn fileInfo =>
              (fileInfo, Binarymap.peek (fileInfo, uri))) of
            NONE => (NONE, NONE)
          | SOME v => (SOME v, goalStateAtPos false uri v
                                 (pos, width, step,
                                  !LSPExtension.goalStateAtPos))
        (* Fold the walker's failure/success into per-file walker
           diagnostics keyed by theorem name so a user-fix removes
           the squiggle without waiting for the next compile.  Emit
           publishDiagnostics whenever the walker's slot changes.

           Only ever added to.  A walk reporting no failure withdraws
           nothing, for the reasons at `walkerDiags': such a walk is
           the ordinary outcome for a proof whose branches are
           unfinished, and says nothing about the tactics it cheated
           past or never replayed.  The event that withdraws these is
           an edit, by way of `startCompile'. *)
        val () = case (v_opt, resp) of
            (SOME (v: file_data),
             SOME {theorem, failedRange, failedCloseRange, error, ...}) => let
              val next = case (failedRange, error) of
                  (SOME pos, SOME msg) =>
                    failReports (pos, failedCloseRange, msg)
                | _ => []
              (* Decide and write in one step.  A request thread is
                 forked per `$/hol/goalState`, so two can be here at
                 once, and `startCompile` clears this map from a third:
                 read-decide-write as three steps loses one thread's
                 entry, or writes a stale map back over the clear and
                 leaves a squiggle no recompile removes. *)
              val changed =
                  if null next then false
                  else
                  Sref.gen_update (#walkerDiags v)
                    (fn wd => let
                        val had = getOpt (Binarymap.peek (wd, theorem), [])
                        val keys = List.mapPartial reportKey had
                        fun known r =
                            case reportKey r of
                                NONE => false
                              | SOME k => List.exists (fn k' => k' = k) keys
                        val fresh = List.filter (not o known) next
                      in
                        if null fresh then (wd, false)
                        else (Binarymap.insert (wd, theorem, had @ fresh),
                              true)
                      end)
            in if changed then publishAllDiagnostics uri v else () end
          | _ => ()
        in goalStateReply (v_opt, resp) end)
    | Request {method = "$/hol/declResults", id, params} =>
      spawnJob id params declResultsParams (fn {uri, range, width} =>
        case withFileInfo (fn fileInfo =>
               (fileInfo, Binarymap.peek (fileInfo, uri))) of
            NONE => Ok encNull
          | SOME (v: file_data) => let
              val lines = #lines (#text (Sref.value (#lastTrees v)))
            in Ok (encOrNull (encDeclResults (encRangeLC lines))
                             (declResultsAt v (range, width)))
            end)
    | Request {method = "$/hol/tryTactic", id, params} =>
      spawnJob id params tryTacticParams
        (fn {uri, pos, width, step, tactic, budgetMs} => let
          val (v_opt, resp) = case withFileInfo (fn fileInfo =>
                (fileInfo, Binarymap.peek (fileInfo, uri))) of
              NONE => (NONE, NONE)
            | SOME v =>
              (SOME v,
               (* Not a locating walk: the anchor is a place the caller
                  named, and reaching it means carrying on past a
                  branch that is not finished yet, exactly as a cursor
                  request does. *)
               goalStateAtPos false uri v
                 (pos, width, step,
                  fn (c, t) =>
                     !LSPExtension.tryTacticAt
                       (c, t, {tactic = tactic, budgetMs = budgetMs})))
        (* Deliberately no `walkerDiags' fold, unlike `$/hol/goalState'.
           The candidate is not in the file, so a failure of it is not a
           fault in what the user wrote and must not squiggle anything;
           the probe's answer is the whole report. *)
        in goalStateReply (v_opt, resp) end)
    | Request {method, id, ...} =>
      send (mkResponse id (mkErr InvalidRequest ("unknown method: " ^ method)))
    | Notification {method = "$/cancelRequest", params} => let
      val id = JSONDecode.decode cancelParams params
      in app (fn (j,th) => if j = id then Thread.interrupt th else ()) (jobs I) end
    | Notification {method = "textDocument/didOpen", params} => let
      val {uri, text, version} = JSONDecode.decode textDocumentParams params
      val () = checkSingleFile uri
      val (v, existed) = withFileInfo (fn fileInfo =>
        case Binarymap.peek (fileInfo, uri) of
          SOME v => (fileInfo, (v, true))
        | NONE => let val v = newFile text version
                  in (Binarymap.insert (fileInfo, uri, v), (v, false)) end)
      val () = #closed v := false
      val () = if existed
               then applyEdit uri v version
                              [{range = NONE, text = text}]
               else augmentLoadPathForUri uri
      in if !elabOnRef = ElabOnChange then startCompile uri v else () end
    | Notification {method = "textDocument/didChange", params} => let
      val {uri, version, changes} = JSONDecode.decode didChangeParams params
      val _ = case withFileInfo (fn fileInfo => (fileInfo, Binarymap.peek (fileInfo, uri))) of
        NONE => ()
      | SOME v => (
        applyEdit uri v version changes;
        (* Debounce so keystroke bursts don't kick off a compile per
           character; only the last edit in a 300 ms window fires. *)
        if !elabOnRef = ElabOnChange then scheduleCompile uri v else ())
      in () end
    (* Escape hatch for a block cleared outside the editor: the user
       has built the missing ancestor and wants the file compiled
       without having to touch its header. *)
    | Notification {method = "$/hol/retryCompile", params} => let
      val uri = JSONDecode.decode textDocumentId params
      val _ = case withFileInfo (fn fileInfo =>
                     (fileInfo, Binarymap.peek (fileInfo, uri))) of
        NONE => ()
      | SOME (v: file_data) => (#depsBlocked v := DepsUnchecked;
                               startCompile uri v)
      in () end
    | Notification {method = "textDocument/didClose", params} => let
      val uri = JSONDecode.decode textDocumentId params
      val _ = withFileInfo (fn fileInfo => (
        case Binarymap.peek (fileInfo, uri) of
          NONE => (fileInfo, ())
        | SOME v => (closeFile v; (fileInfo, ()))))
      in () end
    | Notification {method = "textDocument/didSave", params} =>
      if !elabOnRef <> ElabOnSave then () else let
        val uri = JSONDecode.decode textDocumentId params
        val _ = case withFileInfo (fn fileInfo => (fileInfo, Binarymap.peek (fileInfo, uri))) of
          NONE => ()
        | SOME v => startCompile uri v
        in () end
    | Response _ => diag "response to unknown request"
      (* Without `shutdown` in front of it this is out of order, but the
         client is telling us to go and the alternative is to become an
         orphan out of pedantry. *)
    | Notification {method = "exit", ...} => raise Shutdown
    | Notification {method, ...} => diag ("unknown method: " ^ method))
    handle
      e as Shutdown => PolyML.Exception.reraise e
    | e => logMessage ("ignored exception " ^ exnMessage e);
    main ())
  in
    (* `Channel.Disconnected` can now only reach here from a *send*, the
       writer channel never being closed.  Kept because it costs
       nothing. *)
    main () handle
      Shutdown => ()
    | Channel.Disconnected => diag "early abort"
  end

end (* struct *)
