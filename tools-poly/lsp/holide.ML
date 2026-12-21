structure HOL_IDE = struct
  val noCompile: PolyML.Compiler.compilerParameters list = []
end;
(*
let (* autoconf-like hack *)
  val s = "structure HOL_IDE = struct\nval noCompile = [PolyML.Compiler.CPNoCompile true]\nend"
  val i = ref 0
  fun read () = (SOME (String.sub (s, !i)) before i := !i + 1) handle Subscript => NONE
  in PolyML.compiler (read, []) () handle _ => () end; (* <- important semicolon *)
*)

structure HOL_IDE: sig

type error =
  {context: PolyML.pretty option, hard: bool, location: PolyML.location, message: PolyML.pretty}

type subtree = PolyML.parseTree option
type trees = PolyML.parseTree list

val prelude: unit -> unit
val postPrelude: unit -> unit

val compile: bool ref
(* Whether a compiled declaration reports what it bound, the way a
   REPL does.  Off for buffer elaboration, which binds the whole
   file; `$/eval' turns it on.  See `codeFn'. *)
val printBindings: bool ref
(* How deep a value prints before it is elided, for every renderer
   that shows a binding the way a REPL would -- `printBindings' here
   and `$/hol/declResults' in the server.  The width is the caller's;
   the depth is a property of the rendering and the same either way. *)
val printDepth: FixedInt.int

datatype props =
  PQuote
| PPrint of string
| PThy of string
| PIdContent of string
| PDeclaredAt of {file: string, startLine: int, endLine: int, startPosition: int, endPosition: int}
| PType of PolyML.NameSpace.Values.typeExpression
| PRefId of FixedInt.int
| PDefId of FixedInt.int
| PStructureAt of string
| PReferences of bool
| POther of PolyML.ptProperties

datatype built = Built of (FixedInt.int * FixedInt.int) * props list * built list

val initialize:
  { text: string,
    filename: string,
    parseError: int * int -> string -> unit,
    compilerOut: string -> unit,
    toplevelOut: string -> unit,
    progress: int -> unit,
    error: error -> unit,
    runtimeExn: exn -> unit,
    builtTree: built -> unit,
    (* Called before each outer dec is compiled, with the byte offset
       its original-source span starts at.  A deferred proof records
       this as the declaration it belongs to, which is the identity the
       pool cancels and reports against: an edit is attributed to the
       declaration containing it, not to a raw offset. *)
    onDecStarted: int -> unit,
    (* Called after each outer dec finishes compilation.  `stop` is the
       byte offset just past the dec's original-source span (from
       `HOLSourceAST.decSpan`); used by the LSP to take mid-file
       snapshots for incremental recompile.

       `bindings` is what the dec entered at the SML top level, in the
       order the compiler reported it -- the same list `printBindings`
       renders, and so the raw material for showing what a REPL would
       have printed for this declaration.  Empty for a dec that binds
       no value (`open`, a bare `;`, a pragma), and for one that failed
       before it got that far.

       `start` is the other end of that same span, and is there so a
       reader can tell a declaration with source text of its own from
       a synthetic one: the parser's end-of-theory dec is zero-width
       at the very end of the file, so anything keyed by `stop` alone
       collides with the last real declaration whenever the file does
       not end in a newline. *)
    onDecCompleted: {start: int, stop: int,
                     bindings: (string * PolyML.NameSpace.Values.value) list}
                    -> unit,
    (* Skip `finish` / `emitBuilt` / `onDecCompleted` for decs whose
       source span stops at or before this offset — they're presumed
       already compiled and preserved via a snapshot restored before
       this call.  The parser still walks every dec so its stateful
       infix-scope tracking stays consistent. *)
    startByte: int,
    (* Stop once a declaration ending at or after this byte has been
       compiled, rather than running to the end of the text.  For a
       compile that only needs one declaration re-run. *)
    stopAfter: int option
  } -> unit

val moveUp: subtree -> subtree
val moveDown: subtree -> subtree
val moveLeft: subtree -> subtree
val moveRight: subtree -> subtree
val printTree: FixedInt.int -> subtree -> PolyML.pretty option
val navigateTo: subtree -> {startOffset: FixedInt.int, endOffset: FixedInt.int} -> subtree
val navigateTo': trees -> {startOffset: FixedInt.int, endOffset: FixedInt.int} -> subtree

val at: PolyML.parseTree list -> int list -> subtree

val build: PolyML.parseTree -> built
val buildList: PolyML.parseTree option -> built list
(* Move a built tree `delta` bytes down the file, for a compile that
   reuses a declaration's elaboration without re-running it while an
   edit above has moved the text. *)
val shiftBuilt: int -> built -> built

type built_subtree = (built * built list) option
type built_trees = built list

val builtMoveUp: built_subtree -> built_subtree
val builtNavigateTo: built_subtree -> {startOffset: FixedInt.int, endOffset: FixedInt.int} -> built_subtree
val builtNavigateTo': built_trees -> {startOffset: FixedInt.int, endOffset: FixedInt.int} -> built_subtree

val builtGetThy: props list -> string option

end =
struct
open HOL_IDE

type error =
  {context: PolyML.pretty option, hard: bool, location: PolyML.location, message: PolyML.pretty}

type subtree = PolyML.parseTree option
type trees = PolyML.parseTree list

fun prelude () = let
  val _ = PolyML.Compiler.reportUnreferencedIds := true
  val _ = PolyML.Compiler.printInAlphabeticalOrder := false
  val _ = PolyML.Compiler.maxInlineSize := 80
  (* The following sets up fast (oracle-based) proving for IDE use.
     These symbols are only available after the HOL kernel is loaded,
     so prelude() must not be called until then. *)
  val s = String.concat [
    "let fun f _ (t, _) = mk_oracle_thm \"fast_proof\" t\n",
    "    fun f2 ctxt g = (\n",
    "      if current_theory () = \"scratch\"\n",
    "      then HOL_WARNING \"HOL_IDE\" \"prove\" \"calling prove before new_theory\"\n",
    "      else Tactical.set_prover f;\n",
    "      f ctxt g)\n",
    "in Tactical.set_prover f2 end"]
  val i = ref 0
  fun read () = (SOME (String.sub (s, !i)) before i := !i + 1) handle Subscript => NONE
  in PolyML.compiler (read, []) () end

fun postPrelude () = ()

val compile = ref true
val printBindings = ref false
(* What `printBindings' renders at.  The width is a plain default --
   unlike hover, an eval's output goes to a transcript the client
   scrolls, not into a box whose width only the client knows. *)
val printWidth = 77
val printDepth = 100

datatype props =
  PQuote
| PPrint of string
| PThy of string
| PIdContent of string
| PDeclaredAt of {file: string, startLine: int, endLine: int, startPosition: int, endPosition: int}
| PType of PolyML.NameSpace.Values.typeExpression
| PRefId of FixedInt.int
| PDefId of FixedInt.int
| PStructureAt of string
| PReferences of bool
| POther of PolyML.ptProperties

datatype built = Built of (FixedInt.int * FixedInt.int) * props list * built list

fun moveUp NONE = NONE
  | moveUp (SOME (_, props)) = let
    fun find [] = NONE
      | find (PolyML.PTparent p :: _) = SOME (p ())
      | find (_ :: tl) = find tl
    in find props end

fun moveDown NONE = NONE
  | moveDown (SOME (_, props)) = let
    fun find [] = NONE
      | find (PolyML.PTfirstChild p :: _) = SOME (p ())
      | find (_ :: tl) = find tl
    in find props end

fun moveLeft NONE = NONE
  | moveLeft (SOME (_, props)) = let
    fun find [] = NONE
      | find (PolyML.PTpreviousSibling p :: _) = SOME (p ())
      | find (_ :: tl) = find tl
    in find props end

fun moveRight NONE = NONE
  | moveRight (SOME (_, props)) = let
    fun find [] = NONE
      | find (PolyML.PTnextSibling p :: _) = SOME (p ())
      | find (_ :: tl) = find tl
    in find props end

fun printTree _ NONE = NONE
  | printTree n (SOME (_, props)) = let
    fun find [] = NONE
      | find (PolyML.PTprint p :: _) = SOME (p n)
      | find (_ :: tl) = find tl
    in find props end

fun at ls (n::rest) =
    let fun id x = x
        fun funpow 0 _ x = x
          | funpow n f x = funpow (n-1) f (f x)
        fun at' [] = id
          | at' (i::rest) = at' rest o funpow i moveRight o moveDown
    in at' rest (SOME (List.nth (ls, n))) end
  | at _ _ = raise Match

fun prettyToString pp = let
  val ss = ref []
  val _ = PolyML.prettyPrint (fn s => ss := s :: !ss, 100) pp
  in concat (rev (!ss)) end

fun trProps [] = []
  | trProps (PolyML.PTprint p :: ls) = PPrint (prettyToString (p 5)) :: trProps ls
  | trProps (PolyML.PTdeclaredAt {file, startLine, endLine, startPosition, endPosition} :: ls) =
    PDeclaredAt {file = file, startLine = FixedInt.toInt startLine, endLine = FixedInt.toInt endLine,
                 startPosition = FixedInt.toInt startPosition, endPosition = FixedInt.toInt endPosition} :: trProps ls
  | trProps (PolyML.PTtype t :: ls) = PType t :: trProps ls
  | trProps (PolyML.PTrefId i :: ls) = PRefId i :: trProps ls
  | trProps (PolyML.PTdefId i :: ls) = PDefId i :: trProps ls
  | trProps (PolyML.PTstructureAt {file,...} :: ls) = PStructureAt file :: trProps ls
  | trProps (PolyML.PTreferences (exp, _) :: ls) = PReferences exp :: trProps ls
  | trProps (PolyML.PTparent _ :: ls) = trProps ls
  | trProps (PolyML.PTfirstChild _ :: ls) = trProps ls
  | trProps (PolyML.PTpreviousSibling _ :: ls) = trProps ls
  | trProps (PolyML.PTnextSibling _ :: ls) = trProps ls
  | trProps (_ :: ls) = trProps ls

fun addProps pr (Built (p, pr', ls)) = Built (p, pr @ pr', ls)

fun build (tree as ({startPosition, endPosition, ...}, props)) =
  Built ((startPosition, endPosition), trProps props, buildList (moveDown (SOME tree)))

and buildList NONE = []
  | buildList (tree as SOME t) = build t :: buildList (moveRight tree)

fun build0 ({startPosition, endPosition, ...}, props) =
  Built ((startPosition, endPosition), trProps props, [])

datatype toppt = PTTop of PolyML.parseTree option list | PTInner of PolyML.parseTree option

fun topHead (PTInner pt) = pt
  | topHead (PTTop []) = NONE
  | topHead (PTTop (pt::_)) = pt

fun topAsInner (PTInner pt) = pt
  | topAsInner _ = raise Bind

fun moveTopDown (PTInner pt) = moveDown pt
  | moveTopDown (PTTop []) = NONE
  | moveTopDown (PTTop (pt::_)) = moveDown pt

fun moveTopRight (PTInner pt) = PTInner (moveRight pt)
  | moveTopRight (PTTop []) = PTTop []
  | moveTopRight (PTTop (pt::pts)) = PTTop (moveRight pt :: pts)

fun moveTopSemi (PTInner pt) = PTInner pt
  | moveTopSemi (PTTop []) = PTTop []
  | moveTopSemi (PTTop (_::pts)) = PTTop pts

local open HOLSourceAST in

fun fiSpan (a, b) = (FixedInt.fromInt a, FixedInt.fromInt b)

fun overspan sp (b as Built (sp', props, _)) =
  if sp = sp' then b else Built (sp, props, [b])

fun mkList [a] = a
  | mkList ls = let
    (* Compute the enclosing span as (min-start, max-end).  Simply
       using hd's start and List.last's end assumes source-ordered
       elements, which synthetic constructs (e.g. HOLSourceExpand's
       wrapTac dummy positioned at expStop tac) can violate. *)
    fun loop [] a b = (a, b)
      | loop (Built ((s, e), _, _) :: rest) a b =
        loop rest (FixedInt.min (a, s)) (FixedInt.max (b, e))
    val Built ((a0, b0), _, _) = hd ls
    val (a, b) = loop ls a0 b0
    in Built ((a, b), [], ls) end

fun respan sp (Built (_, props, ls)) = Built (sp, props, ls)

fun withSpan sp NONE = Built (sp, [], [])
  | withSpan sp (SOME pt) = respan sp (build0 pt)

fun withProps sp NONE ls = Built (sp, [], ls)
  | withProps sp (SOME tree) ls = Built (sp, trProps (#2 tree), ls)

fun onList _ [] pt acc = (acc, pt)
  | onList f (x::xs) pt acc = onList f xs (moveRight pt) (f (x, pt, acc))

(* A single-clause `fun' group is itself the clause; multi-clause groups
   have an additional clause level. *)
fun funClauses [_] pt = pt
  | funClauses _ pt = moveDown pt

fun skipDecs [] pt = pt
  | skipDecs (DecExpansion {result, ...} :: ds) pt = skipDecs ds (skipDecs result pt)
  | skipDecs (DecSemi _ :: ds) pt = skipDecs ds (moveTopSemi pt)
  | skipDecs (_ :: ds) pt = skipDecs ds (moveTopRight pt)

fun annotateId id pt = addProps [PIdContent (#2 id)] (withProps (fiSpan (idSpan id)) pt [])

fun annotateTy ty pt = withProps (fiSpan (tySpan ty)) pt (case ty of
    TyVar _ => []
  | TyRecord {elems = {args, ...}, ...} =>
    rev (#1 (onList (fn ({lab,ty,...},pt,acc) => let
      val pt = moveDown pt
      val lab = case lab of NONE => [] | SOME id => [annotateId id pt]
      val ty = annotateTy ty (moveRight pt)
      in mkList (lab @ [ty]) :: acc end) args (moveDown pt) []))
  | TyTuple {args, ...} => rev (#1 (onList (fn (ty,pt,acc) =>
    annotateTy ty pt :: acc) args (moveDown pt) []))
  | TyCon {args = Empty, ...} => []
  | TyCon {args = One t1, id} =>
    (case moveDown pt of pt => [annotateTy t1 pt, annotateId id (moveRight pt)])
  | TyCon {args = Many {elems = {args, ...}, ...}, id} =>
    (case moveDown pt of pt =>
      rev (annotateId id (moveRight pt) ::
        #1 (onList (fn (ty, pt, acc) => annotateTy ty pt :: acc) args (moveDown pt) [])))
  | TyArrow {from, to, ...} =>
    (case moveDown pt of pt => [annotateTy from pt, annotateTy to (moveRight pt)])
  | TyParens {ty, ...} => [annotateTy ty pt]
  | BadTy _ => [])

fun annotateTybind {tycon, bind, ...} pt = let
  val pt = moveDown pt
  val bind = case bind of NONE => [] | SOME {ty, ...} => [annotateTy ty (moveRight pt)]
  in mkList (annotateId tycon pt :: bind) end

fun annotateTybinds {args, ...} =
  onList (fn (tybind, pt, acc) => annotateTybind tybind pt :: acc) args

fun annotateDatatype {args, ...} withtype_ pt = let
    val (acc, pt) = onList (fn ({tycon, rhs, ...}, pt, acc) => let
      val pt = moveDown pt
      val tycon = annotateId tycon pt
      val rhs = case rhs of
        DatvalElems ls =>
        mkList (rev (#1 (onList (fn ({id, arg, ...}, pt, acc) => let
          val pt = moveDown pt
          val id = annotateId id pt
          val ty = case arg of
            NONE => []
          | SOME {ty, ...} => [annotateTy ty NONE] (* FIXME: PolyML bug *)
          in mkList (id :: ty) :: acc end) ls (moveDown (moveRight pt)) [])))
      | DatvalDatatype {id, ...} => annotateId id (moveRight pt) (* FIXME: PolyML bug *)
      in mkList [tycon, rhs] :: acc end) args pt []
    in
      case withtype_ of
        NONE => (acc, pt)
      | SOME {tybind, ...} => annotateTybinds tybind pt acc
    end

fun annotateExp _ (ExpExpansion {orig, result}) pt =
    overspan (fiSpan (expSpan orig)) (annotateExp (SOME orig) result pt)
  | annotateExp (SOME (IfThenElse {else_ = NONE, ...})) (e as IfThenElse {exp1, exp2, ...}) pt =
    withProps (fiSpan (expSpan e)) pt (case moveDown pt of pt =>
      [annotateExp NONE exp1 pt, annotateExp NONE exp2 (moveRight pt)])
  | annotateExp (SOME (HOLFullQuote _)) (App (_, e)) pt =
    addProps [PQuote] (withProps (fiSpan (expSpan e)) pt (
      rev (annotateQuote e (moveRight (moveDown pt)) [])))
  | annotateExp (SOME (HOLQuote _)) e pt =
    addProps [PQuote] (withProps (fiSpan (expSpan e)) pt (rev (annotateQuote e pt [])))
  | annotateExp _ (Ident {op_ = NONE, id}) pt = annotateId id pt
  | annotateExp _ e pt =
    withProps (fiSpan (expSpan e)) pt (case e of
      Wild _ => []
    | IntegerConstant _ => []
    | WordConstant _ => []
    | StringConstant _ => []
    | CharConstant _ => []
    | RealConstant _ => []
    | Unit _ => []
    | Ident {op_ = NONE, ...} => raise Fail "unreachable"
    | Ident {op_ = SOME _, id} => [annotateId id pt]
    | List {elems = {args, ...}, ...} =>
      rev (#1 (onList (fn (e, pt, acc) => annotateExp NONE e pt :: acc) args (moveDown pt) []))
    | Tuple {elems = {args, ...}, ...} =>
      rev (#1 (onList (fn (e, pt, acc) => annotateExp NONE e pt :: acc) args (moveDown pt) []))
    | Record {elems = {args, ...}, ...} =>
      rev (#1 (onList (annotateRow NONE) args (moveDown pt) []))
    | Parens {exp, ...} => [annotateExp NONE exp pt]
    | Infix {left, id, right} => let
      val pt = moveDown pt
      val left = annotateExp NONE left pt; val pt = moveRight pt
      in [left, annotateId id pt, annotateExp NONE right (moveRight pt)] end
    | Typed {exp, ty, ...} => let
      val pt = moveDown pt
      in [annotateExp NONE exp pt, annotateTy ty (moveRight pt)] end
    | Layered {op_, id, ty, pat, ...} => let
      val pt = moveDown pt
      fun var pt = let
        val sp = fiSpan (idSpan id)
        val e = addProps [PIdContent (#2 id)] (withSpan sp pt)
        in case op_ of NONE => e | SOME p => withProps (FixedInt.fromInt p, #2 sp) pt [e] end
      val e = case ty of
        NONE => var pt
      | SOME {ty, ...} => let
        val pt1 = moveDown pt
        val v as Built ((a,_),_,_) = var pt1
        val ty as Built ((_,b),_,_) = annotateTy ty (moveRight pt1)
        in withProps (a, b) pt [v, ty] end
      in [e, annotateExp NONE pat (moveRight pt)] end
    | Or _ => raise Fail "unexpanded or pattern"
    | Select _ => []
    | Sequence {elems = {args, ...}, ...} =>
      rev (#1 (onList (fn (e, pt, acc) => annotateExp NONE e pt :: acc) args (moveDown pt) []))
    | LetInEnd {dec, exps = {args, ...}, ...} => let
      val (acc, pt) = annotateDecs dec (PTInner (moveDown pt)) []
      fun f (e, pt, acc) = annotateExp NONE e pt :: acc
      in rev (#1 (onList f args (topAsInner pt) acc)) end
    | App (f, x) => let
      val pt = moveDown pt
      in [annotateExp NONE f pt, annotateExp NONE x (moveRight pt)] end
    | AndAlso {left, right, ...} => let
      val pt = moveDown pt
      in [annotateExp NONE left pt, annotateExp NONE right (moveRight pt)] end
    | OrElse {left, right, ...} => let
      val pt = moveDown pt
      in [annotateExp NONE left pt, annotateExp NONE right (moveRight pt)] end
    | Handle {exp, elems, ...} => let
      val pt = moveDown pt
      in [annotateExp NONE exp pt, mkList (annotateArms elems (moveRight pt))] end
    | Raise {exp, ...} => [annotateExp NONE exp (moveDown pt)]
    | IfThenElse {exp1, exp2, else_, ...} => let
      val pt = moveDown pt; val exp1 = annotateExp NONE exp1 pt
      val pt = moveRight pt; val exp2 = annotateExp NONE exp2 pt
      val r = case else_ of
        NONE => [exp1, exp2]
      | SOME {exp3, ...} => [exp1, exp2, annotateExp NONE exp3 (moveRight pt)]
      in r end
    | While {exp1, exp2, ...} => let
      val pt = moveDown pt
      in [annotateExp NONE exp1 pt, annotateExp NONE exp2 (moveRight pt)] end
    | Case {exp, elems, ...} => let
      val pt = moveDown pt
      in [annotateExp NONE exp pt, mkList (annotateArms elems (moveRight pt))] end
    | Fn {elems, ...} => annotateArms elems pt
    | HOLFullQuote _      => raise Fail "unexpanded HOL syntax"
    | HOLQuote _          => raise Fail "unexpanded HOL syntax"
    | HOLLinePragma _     => raise Fail "unexpanded HOL syntax"
    | HOLFilePragma _     => raise Fail "unexpanded HOL syntax"
    | ExpExpansion _      => raise Fail "unreachable"
    | ExpEmpty _          => []
    | ExpBad _            => [])

and annotateRow (x as SOME (LabAs {ty, aspat, ...})) (y as LabEq {lab, exp, ...}, pt, acc) = let
    val pt = moveDown pt
    val pt1 = moveRight pt
    val (exp, ty) = case (ty, exp) of
      (SOME _, Typed {exp, ty, ...}) => let
      val pt1 = moveDown pt1
      in (annotateExp NONE exp pt1, fn e => mkList [e, annotateTy ty (moveRight pt1)]) end
    | _ => (annotateExp NONE exp pt1, fn e => e)
    val r = case aspat of
      NONE => ty exp
    | SOME _ => mkList [ty (annotateId lab pt), exp]
    in r :: acc end
  | annotateRow _ (r, pt, acc) = case r of
      DotDotDot _ => acc
    | LabEq {lab, exp, ...} => let
      val pt = moveDown pt
      in mkList [annotateId lab pt, annotateExp NONE exp (moveRight pt)] :: acc end
    | LabAs {id, ty = NONE, aspat = NONE} => annotateId id pt :: acc
    | LabAs {id, ty, aspat} => let
      fun eid pt = annotateId id pt
      fun ety pt = case ty of
        NONE => eid pt
      | SOME {ty, ...} => case moveDown pt of pt =>
        mkList [eid pt, annotateTy ty (moveRight pt)]
      val e = case aspat of
        NONE => ety pt
      | SOME {exp, ...} => case moveDown pt of pt =>
        mkList [ety pt, annotateExp NONE exp (moveRight pt)]
      in e :: acc end
    | LabExpansion {orig, result} => annotateRow (SOME orig) (result, pt, acc)

and annotateArms arms pt =
  rev (#1 (onList (fn ({pat, exp, ...}, pt, acc) =>
    case moveDown pt of pt =>
    mkList [annotateExp NONE pat pt, annotateExp NONE exp (moveRight pt)] :: acc
  ) arms (moveDown pt) []))

and annotateQuote (List {elems = {args, ...}, ...}) pt acc = let
    fun go [] _ acc = acc
      | go (e :: es) pt acc =
        go es (moveRight pt) (case e of
          App (Ident {id = (_, "ANTIQUOTE"), ...}, e) =>
          annotateExp NONE e (moveRight (moveDown pt)) :: acc
        | _ => acc)
    in go args (moveDown pt) acc end
  | annotateQuote (ExpExpansion {result, ...}) pt acc =
    (* expandQuote now wraps its returned List in an ExpExpansion
       for quotation-hover.  Descend through it transparently. *)
    annotateQuote result pt acc
  | annotateQuote _ _ acc = acc

and annotateFunPat (App (f, x)) pt = let
    val (pt, f) = annotateFunPat f pt
    val x = annotateExp NONE x pt
    in (moveRight pt, mkList [f, x]) end
  | annotateFunPat (e as Parens {exp, ...}) pt = let
    val (pt, e') = annotateFunPat exp pt
    in (pt, overspan (fiSpan (expSpan e)) e') end
  | annotateFunPat (Infix {left, id, right}) pt = let
    val f = annotateId id pt
    val pt = moveRight pt
    val pt1 = moveDown pt
    val left = annotateExp NONE left pt1
    val right = annotateExp NONE right (moveRight pt1)
    in (moveRight pt, mkList [left, f, right]) end
  | annotateFunPat e pt = (moveRight pt, annotateExp NONE e pt)

(* A clause's result constraint -- `fun f x : ty = e' -- gets a Poly/ML
   sibling between the last parameter and the body, so the body moves
   one further right.  One inside a parameter's parentheses does not:
   that parameter's node carries pattern and type as its two children,
   which `annotateExp's `Typed' case walks.  Hence not a case of
   `annotateFunPat', which recurses through `Parens'. *)
and annotateClausePat (e as Typed {exp, ty, ...}) pt = let
    val (pt, e') = annotateFunPat exp pt
    in (moveRight pt, overspan (fiSpan (expSpan e))
                               (mkList [e', annotateTy ty pt])) end
  | annotateClausePat pat pt = annotateFunPat pat pt

and annotateDecs [] pt acc = (acc, pt)
  | annotateDecs (DecExpansion {result = [], ...} :: ds) pt acc = annotateDecs ds pt acc
  | annotateDecs (d::ds) pt acc = case annotateDec d pt of (d, pt) => annotateDecs ds pt (d::acc)

and annotateDec (DecExpansion {orig = DecExp _,
      result = [DecVal {elems = {args = [{eq = SOME {exp,...},...}],...},...}]}) pt =
    (annotateExp NONE exp (moveRight (moveDown (moveTopDown pt))), moveTopRight pt)
  | annotateDec (DecExpansion {orig as HOLTheory {id, attrs, elems, ...}, result}) pt = let
    val acc = [addProps [PThy (#2 id)] (annotateId id NONE)]
    val bare = List.exists (fn {key = (_, "bare"), bind = NONE} => true | _ => false)
      (case attrs of NONE => [] | SOME v => #args (#attrs v))
    fun collect [] pt acc = (acc, pt)
      | collect (DecOpen {elems, ...} :: decs) pt (opens, strs) = let
        val (opens, _) = onList (fn (id, pt, acc) => (id, pt) :: acc) elems (moveTopDown pt) opens
        in collect decs (moveTopRight pt) (opens, strs) end
      | collect (DecLocal {dec1, dec2, ...} :: decs) pt acc = let
        val (acc, pt) = collect dec1 (PTInner (moveTopDown pt)) acc
        in collect decs (moveTopRight pt) (#1 (collect dec2 pt acc)) end
      | collect (DecSemi _ :: decs) pt acc = collect decs (moveTopSemi pt) acc
      | collect (DecStructure {elems = {args = [{id, ...}], ...}, ...} :: decs)
          pt (opens, strs) =
        collect decs (moveTopRight pt) (opens, (id, moveDown (moveTopDown pt)) :: strs)
      | collect (_ :: decs) pt acc = collect decs (moveTopRight pt) acc
    val ((opens, strs), pt) = collect result pt ([], [])
    val opens = if bare then opens else let
      fun skipN (s1 :: opens) (skip as (s2 :: rest)) =
          if #2 (#1 s1) = s2 then skipN opens rest else s1 :: skipN opens skip
        | skipN opens [] = opens
        | skipN [] _ = []
      in skipN opens ["Parse", "bossLib", "boolLib", "HolKernel"] end
    fun annot _ [] acc = acc
      | annot isThy ({id, attrs} :: rest) {opens, strs, acc} = let
        val (opens, acc) = case opens of
          (str, pt) :: opens => let
          val t = annotateId str pt
          val t = if isThy then addProps [PThy (#2 id)] t else t
          in (opens, t :: acc) end
        | _ => (opens, acc)
        fun f ({key = (_, "alias"), bind = SOME {vals = [_], ...}}, ((id,pt) :: strs, acc)) =
            (strs, annotateId id pt :: acc)
          | f (_, acc) = acc
        val (strs, acc) = List.foldl f (strs, acc)
          (case attrs of NONE => [] | SOME v => #args (#attrs v))
        in annot isThy rest {opens = opens, strs = strs, acc = acc} end
    fun annotList [] {acc, ...} = acc
      | annotList (HOLAncestors {elems, ...} :: ls) acc = annotList ls (annot true elems acc)
      | annotList (HOLLibs {elems, ...} :: ls) acc = annotList ls (annot false elems acc)
    val acc = annotList elems {opens = rev opens, strs = rev strs, acc = acc}
    in (withProps (fiSpan (decSpan orig)) NONE (rev acc), pt) end
  | annotateDec (DecExpansion {orig, result}) pt = let
    val (acc, pt) = annotateDecs result pt []
    in (withProps (fiSpan (decSpan orig)) NONE (rev acc), pt) end
  | annotateDec (d as DecSemi _) pt = (withProps (fiSpan (decSpan d)) (topHead pt) [], moveTopSemi pt)
  | annotateDec d pt = let
    val children = case d of
      DecSemi _ => raise Fail "unreachable"
    | DecVal {elems = {args, ...}, ...} =>
      #1 (onList (fn ({pat, eq, ...}, pt, acc) => let
        val pt = moveDown pt
        val pat = annotateExp NONE pat pt
        in case eq of
          NONE => pat :: acc
        | SOME {exp, ...} => mkList [pat, annotateExp NONE exp (moveRight pt)] :: acc
        end) args (moveTopDown pt) [])
    | DecFun {fvalbind = {args, ...}, ...} =>
      #1 (onList (fn (ls, pt, acc) =>
        mkList (rev (#1 (onList (fn ({pat, exp, ...}, pt, acc) => let
          val pt = moveDown pt
          val (pt, pat) = annotateClausePat pat pt
          in mkList [pat, annotateExp NONE exp pt] :: acc end
          ) ls (funClauses ls pt) []))) :: acc
        ) args (moveTopDown pt) [])
    | DecType {tybind, ...} => #1 (annotateTybinds tybind (moveTopDown pt) [])
    | DecDatatype {datbind, withtype_, ...} =>
      #1 (annotateDatatype datbind withtype_ (moveTopDown pt))
    | DecAbstype {datbind, withtype_, dec, ...} => let
      val (acc, pt) = annotateDatatype datbind withtype_ (moveTopDown pt)
      in #1 (annotateDecs dec (PTInner pt) acc) end
    | DecException {elems = {args, ...}, ...} =>
      #1 (onList (fn (ex, pt, acc) => (case ex of
          ExnNew {id, arg = NONE, ...} => annotateId id pt
        | ExnNew {id, arg = SOME {ty, ...}, ...} => (case moveDown pt of pt =>
          mkList [annotateId id pt, annotateTy ty (moveRight pt)])
        | ExnReplicate {id, tgt, ...} => (case moveDown pt of pt =>
          mkList [annotateId id pt, annotateId tgt (moveRight pt)]))
        :: acc) args (moveTopDown pt) [])
    | DecLocal {dec1, dec2, ...} => let
      val (acc, pt) = annotateDecs dec1 (PTInner (moveTopDown pt)) []
      in #1 (annotateDecs dec2 pt acc) end
    | DecOpen {elems, ...} =>
      #1 (onList (fn (id, pt, acc) => annotateId id pt :: acc) elems (moveTopDown pt) [])
    | DecInfix _ => []
    | DecInfixr _ => []
    | DecNonfix _ => []
    | DecStructure {elems = {args, ...}, ...} =>
      #1 (onList (fn ({id, constraint, bind, ...}, pt, acc) => let
        val pt = moveDown pt
        val (acc1, pt) = annotateConstraint constraint (moveRight pt) [annotateId id pt]
        val r = case bind of
          NONE => acc1
        | SOME {strexp, ...} => annotateStrexp strexp pt :: acc1
        in mkList r :: acc end) args (moveTopDown pt) [])
    | DecSignature {elems = {args, ...}, ...} =>
      #1 (onList (fn ({id, bind, ...}, pt, acc) => let
        val pt = moveDown pt
        val bind = case bind of
          NONE => []
        | SOME {sigexp, ...} => [annotateSigexp sigexp (moveRight pt)]
        in mkList (annotateId id pt :: bind) :: acc end) args (moveTopDown pt) [])
    | DecInclude {sigexps, ...} =>
      #1 (onList (fn (e, pt, acc) => annotateSigexp e pt :: acc) sigexps (moveTopDown pt) [])
    | Sharing {elems = {args, ...}, ...} =>
      #1 (onList (fn (id, pt, acc) => (* FIXME: PolyML bug (pt is missing) *)
        annotateId id pt :: acc) args (moveTopDown pt) [])
    | DecFunctor {elems = {args, ...}, ...} =>
      #1 (onList (fn ({id, funarg, constraint, bind, ...}, pt, acc) => let
        val pt = moveDown pt
        val id = annotateId id pt
        val pt = moveRight pt
        val (acc1, pt) = case funarg of
          ArgIdent {strid, ty} => (
          case annotateId strid NONE of strid =>
          case ty of
            NONE => ([strid, id], pt)
          | SOME {sigexp, ...} => ([annotateSigexp sigexp pt, strid, id], moveRight pt))
        | ArgSpec dec => case annotateDecs dec (PTInner pt) [id] of
          (acc, pt) => (acc, topAsInner pt)
        val (acc1, pt) = annotateConstraint constraint pt acc1
        val r = case bind of
          NONE => acc1
        | SOME {strexp, ...} => annotateStrexp strexp pt :: acc1
        in mkList r :: acc end) args (moveTopDown pt) [])
    | DecExp _             => raise Fail "unexpanded top-level expression"
    | HOLTheory _          => raise Fail "unexpanded HOL syntax"
    | HOLTheoryEnd _       => raise Fail "unexpanded HOL syntax"
    | HOLDefinition _      => raise Fail "unexpanded HOL syntax"
    | HOLDatatype _        => raise Fail "unexpanded HOL syntax"
    | HOLQuoteDecl _       => raise Fail "unexpanded HOL syntax"
    | HOLInductiveDecl _   => raise Fail "unexpanded HOL syntax"
    | HOLType _            => raise Fail "unexpanded HOL syntax"
    | HOLSimpleThm _       => raise Fail "unexpanded HOL syntax"
    | HOLTheoremDecl _     => raise Fail "unexpanded HOL syntax"
    | HOLResume _          => raise Fail "unexpanded HOL syntax"
    | HOLFinalise _        => raise Fail "unexpanded HOL syntax"
    | HOLLinePragmaWith _  => raise Fail "unexpanded HOL syntax"
    | HOLFilePragmaWith _  => raise Fail "unexpanded HOL syntax"
    | DecMosmlPrimVal _    => []
    | DecBad _             => []
    | DecExpansion _       => raise Fail "unreachable"
    in (withProps (fiSpan (decSpan d)) (topHead pt) (rev children), moveTopRight pt) end

and annotateConstraint NONE pt acc = (acc, pt)
  | annotateConstraint (SOME {sigexp, ...}) pt acc =
    (annotateSigexp sigexp pt :: acc, moveRight pt)

and annotateSigexp (SigIdent id) pt = annotateId id pt
  | annotateSigexp sigexp pt =
    withProps (fiSpan (sigexpSpan sigexp)) pt (case sigexp of
      SigIdent _ => raise Fail "unreachable"
    | Spec {spec, ...} => rev (#1 (annotateDecs spec (PTInner (moveDown pt)) []))
    | WhereType {sigexp, elems = {args, ...}, ...} =>
      case moveDown pt of pt => (* FIXME: PolyML bug (pt is missing) *)
      rev (#1 (onList (fn ({tybind, ...}, pt, acc) =>
        annotateTybind tybind pt :: acc) args (moveRight pt) [annotateSigexp sigexp pt])))

and annotateStrexp (StrIdent id) pt = annotateId id pt
  | annotateStrexp strexp pt =
    withProps (fiSpan (strexpSpan strexp)) pt (case strexp of
      StrIdent _ => raise Fail "unreachable"
    | StrStruct {strdec, ...} => rev (#1 (annotateDecs strdec (PTInner (moveDown pt)) []))
    | StrConstraint {strexp, kind = {sigexp, ...}, ...} =>
      (case moveDown pt of pt => [annotateStrexp strexp pt, annotateSigexp sigexp (moveRight pt)])
    | FunAppExp {funid, strexp, ...} => (case moveDown pt of pt =>
      [annotateId funid pt, annotateStrexp strexp (moveRight pt)])
    | FunAppDec {funid, strdec, ...} => (case moveDown pt of pt =>
      annotateId funid pt :: rev (#1 (
        annotateDecs strdec (PTInner (moveDown (moveRight pt))) [])))
    | StrLetInEnd {strdec, strexp, ...} => let
      val (acc, pt) = annotateDecs strdec (PTInner (moveDown pt)) []
      in rev (annotateStrexp strexp (topAsInner pt) :: acc) end)

(* ----------------------------------------------------------------------
    Blaming one operand of an infix chain

    A tactic is one long left-associative chain of `>>' and `>-', and
    Poly/ML blames a failed application on the application node --
    whose extent, for the root of that chain, is the whole tactic.  So
    a `simp' left without its `thm list' on the last line paints every
    line of the proof red, and the well-formed prefix is what the
    reader is told to look at.

    Poly/ML reports the *innermost* application that failed to unify,
    which is what makes narrowing possible: a mid-chain operand that
    is wrong gets its own `A >> B' blamed, not the whole chain, so the
    node in hand is always one whose left operand already typechecked.

    Typechecking is not enough on its own, though.  `Q.SPEC `x'' is a
    perfectly good expression and is not a tactic, so "the left operand
    is compound" would blame the right one for the left one's fault.
    What settles it is the two operators, each asked its own question:
    the blamed one has to take a tactic on its *left*, and the left
    operand's own has to *give* one.  Together those say the left
    operand has exactly the type the slot it sits in wants -- so the
    operand at fault has to be the right one.

    Asking one question of both is what used to make `>~' opaque.  Its
    right operand is a `tmquote list' rather than a tactic, so a chain
    that renamed a subgoal on its way past narrowed nowhere; but what
    `>~' gives back is a tactic, which is all the slot above it cares
    about.

    Anything else is left alone.  Where both operands are leaves the
    failure could be either, and the range is a token or two wide
    anyway; `narrowBlame' only ever shrinks a range it positively
    recognises, and answers NONE for everything else.
   ---------------------------------------------------------------------- *)

(* Operators that take a tactic on their left.  `??' is absent because
   it is fully generic -- `('a -> 'b) * 'a -> 'b' constrains neither
   operand. *)
val tacticLeftInfixes =
  ["THEN", ">>", "\\\\", "THEN1", ">-", "ORELSE",
   "THENL", ">|", "THEN_LT", ">>>", ">>-", ">~", ">>~", ">>~-"]

(* What each of those takes on its *right*, in words, for the message
   below.  Types from `src/1/Tactical.sig' and `src/boss/bossLib.sig':
   `THEN' and its spellings take a tactic, `THENL' a tactic list,
   `THEN_LT' a list-tactic, the `>~' family term quotations, and
   `>>-' a number (`tactic * int -> tactic -> tactic', which is why
   it gives no tactic back).  A combinator missing from here simply
   gets no message of its own. *)
fun rightOperandOf id = case id of
    "THEN" => SOME "a tactic"
  | ">>" => SOME "a tactic"
  | "\\\\" => SOME "a tactic"
  | "THEN1" => SOME "a tactic"
  | ">-" => SOME "a tactic"
  | "ORELSE" => SOME "a tactic"
  | "THENL" => SOME "a list of tactics"
  | ">|" => SOME "a list of tactics"
  | "THEN_LT" => SOME "a list-tactic"
  | ">>>" => SOME "a list-tactic"
  | ">~" => SOME "a list of term quotations"
  | ">>~" => SOME "a list of term quotations"
  | ">>~-" => SOME "a list of term quotations and a tactic"
  | ">>-" => SOME "a number"
  | _ => NONE

(* Operators whose result is a tactic, whatever their operands are:
   `THENL' takes a tactic list, `>~' a `tmquote list', `by' a term
   quotation on its left.  A typechecked application of one of these
   has the type the slot above it wants.  `>>-' is deliberately
   missing -- `tactic * int -> tactic -> tactic' makes `A >>- 3' a
   function rather than a tactic, so it fills no such slot. *)
val tacticValuedInfixes =
  ["THEN", ">>", "\\\\", "THEN1", ">-", "ORELSE",
   "THENL", ">|", "THEN_LT", ">>>", ">~", ">>~", ">>~-",
   "by", "suffices_by", "via"]

(* Immediate sub-expressions, for the search below.  A constructor
   missing from here simply ends the descent, which costs a narrowing
   and never makes a wrong one. *)
fun expKids e = case e of
    List {elems = {args, ...}, ...} => args
  | Tuple {elems = {args, ...}, ...} => args
  | Record {elems = {args, ...}, ...} =>
    List.mapPartial (fn LabEq {exp, ...} => SOME exp | _ => NONE) args
  | Parens {exp, ...} => [exp]
  | Infix {left, right, ...} => [left, right]
  | Typed {exp, ...} => [exp]
  | Sequence {elems = {args, ...}, ...} => args
  | LetInEnd {exps = {args, ...}, ...} => args
  | App (f, x) => [f, x]
  | AndAlso {left, right, ...} => [left, right]
  | OrElse {left, right, ...} => [left, right]
  | Handle {exp, elems, ...} => exp :: List.map #exp elems
  | Raise {exp, ...} => [exp]
  | IfThenElse {exp1, exp2, else_, ...} =>
    exp1 :: exp2 :: (case else_ of SOME {exp3, ...} => [exp3] | NONE => [])
  | While {exp1, exp2, ...} => [exp1, exp2]
  | Case {exp, elems, ...} => exp :: List.map #exp elems
  | Fn {elems, ...} => List.map #exp elems
  | ExpExpansion {orig, ...} => [orig]
  | _ => []

(* The smallest sub-expression whose extent still covers `span'.
   Compared inclusively: the printer's spans are what Poly/ML was
   given, so the blamed node's own extent is the one being looked
   for, not something strictly inside it. *)
fun smallestCovering e (span as (s, t)) = let
  fun covers e' = case expSpan e' of (a, b) => a <= s andalso t <= b
  fun go e = let
    fun first [] = e
      | first (k :: ks) = if covers k then go k else first ks
    in first (expKids e) end
  in if covers e then SOME (go e) else NONE end

(* An operand the parser invented to repair a missing one.  There is
   no source text behind it, so it cannot be pointed at. *)
fun repairedExp e = case e of
    ExpEmpty _ => true
  | ExpExpansion {orig, ...} => repairedExp orig
  | _ => false

(* The infix operator an operand was built with, through whatever
   parentheses and expansions wrap it. *)
fun infixOp e = case e of
    Infix {id, ...} => SOME (#2 id)
  | Parens {exp, ...} => infixOp exp
  | ExpExpansion {orig, ...} => infixOp orig
  | _ => NONE

(* What becomes of Poly/ML's own wording once the blame has moved.
   `Replace' is for a complaint about text the reader cannot see --
   the `()' an expansion stood in with -- where Poly/ML's message is
   about the stand-in and ours is about the source.  `Lead' keeps the
   message and puts one line in front of it: everything Poly/ML says
   there is worth reading, but only the first line of a diagnostic
   reaches a reader in Emacs, where flymake cuts every one of them at
   its first newline for the echo area, the mouse tooltip and the
   end-of-line summary alike.  So the first line has to carry the
   point, and `Type error in function application.' does not. *)
datatype blame = Replace of string | Lead of string

(* The declaration's tactic and the range Poly/ML blamed, in; either a
   narrower range and what to do with the message, or NONE to leave
   the report exactly as it came. *)
fun narrowBlame tac span =
  case smallestCovering tac span of
    SOME (Infix {left, id, right}) => let
      fun mem s l = List.exists (fn t => t = s) l
      (* The left operand was built with something that gives a
         tactic, so it fits the slot the blamed operator has for it. *)
      fun gives e = case infixOp e of
          SOME s => mem s tacticValuedInfixes
        | NONE => false
      (* Nothing was written on that side, so Poly/ML's complaint is
         about the `()' the expansion stood in with rather than about
         anything the reader can see.  Name the operator that is
         missing an argument instead; which side is missing is not in
         doubt, so this does not need the test below. *)
      fun missing side =
        SOME (idSpan id,
              SOME (Replace ("`" ^ #2 id ^ "` has no " ^ side ^
                             "-hand argument")))
      (* The operand is there and is the one at fault, so what the
         slot wanted is worth saying -- the reader is looking at the
         expression, not at the combinator's type. *)
      fun wanted () =
        SOME (expSpan right,
              Option.map
                (fn d => Lead ("`" ^ #2 id ^ "` needs " ^ d ^
                               " on its right"))
                (rightOperandOf (#2 id)))
      in
        if repairedExp right then missing "right"
        else if repairedExp left then missing "left"
        else if mem (#2 id) tacticLeftInfixes andalso gives left then
          wanted ()
        else NONE
      end
  | _ => NONE

(* The tactic of a declaration that has one, taken from the original
   rather than the expansion: the spans are the same either way, but
   a repaired operand is still an `ExpEmpty' here instead of the
   `Unit' the expansion puts in its place. *)
fun decTactic dec = case dec of
    DecExpansion {orig, ...} => decTactic orig
  | HOLTheoremDecl {tac, ...} => SOME tac
  | HOLResume {tac, ...} => SOME tac
  | HOLDefinition {termination = SOME {tac, ...}, ...} => SOME tac
  | _ => NONE

(* LEAD, then what the compiler said, laid out at the reader's width
   as before.  A `PrettyLineBreak' is the one break the layout cannot
   decline, which is what makes the lead a line of its own however
   much room the client has. *)
fun leadWith lead message =
  PolyML.PrettyBlock (0, false, [],
    [PolyML.PrettyString lead, PolyML.PrettyLineBreak, message])

(* `(*In Basis*)' and its like say where a type was declared.  Useful
   in a compiler's transcript, noise in a line that has to say what
   went wrong before it runs out of echo area. *)
fun stripComments s = let
  fun at (i, t) =
      i + size t <= size s andalso String.substring (s, i, size t) = t
  fun go (i, depth, acc) =
    if i >= size s then String.implode (rev acc)
    else if at (i, "(*") then go (i + 2, depth + 1, acc)
    else if at (i, "*)") andalso depth > 0 then go (i + 2, depth - 1, acc)
    else go (i + 1, depth, if depth = 0 then String.sub (s, i) :: acc else acc)
  in go (0, 0, []) end

(* Poly/ML expands a type abbreviation when it reports a unification
   it could not make, so `tactic' reaches the reader as the three
   arrows it stands for and the word they are looking for is not in
   the line at all.  Fold those two back; the rest of the same message
   already says `tactic', because only the unification expands.
   Definitions from `src/1/Abbrev.sig' -- one that changes there stops
   matching here, and the reason then reads as the compiler wrote
   it. *)
val typeAbbrevs = [
  ("goal list -> Context.t -> goal list * list_validation", "list_tactic"),
  ("goal -> Context.t -> goal list * validation", "tactic")]

fun foldAbbrevs s = let
  fun replace (pat, rep) str = let
    fun go acc ss = let
      val (before', rest) = Substring.position pat ss
      in
        if Substring.isEmpty rest then
          String.concat (rev (Substring.string before' :: acc))
        else go (rep :: Substring.string before' :: acc)
                (Substring.triml (size pat) rest)
      end
    in go [] (Substring.full str) end
  in List.foldl (fn (ab, str) => replace ab str) s typeAbbrevs end

(* Why the compiler refused, in Poly/ML's own words, or NONE where it
   gave no reason -- `Value or constructor (foo) has not been
   declared' says everything on its first line already.

   Rendering wide is the point: Poly/ML lays a message out to the
   width it is handed, so with room to spare `Reason:' and the reason
   keep each other company on one line, and reading the part wanted
   needs no assumption about the shape of the tree the compiler
   built. *)
fun reasonOf message = let
  val buf = ref ([]: string list)
  val () = PolyML.prettyPrint (fn s => buf := s :: !buf, 10000) message
  val flat = String.concat (rev (!buf))
  val (_, rest) = Substring.position "Reason:" (Substring.full flat)
  in
    if Substring.isEmpty rest then NONE
    else let
      val tail = Substring.takel (fn c => c <> #"\n")
                                 (Substring.triml (size "Reason:") rest)
      val reason = foldAbbrevs (String.concatWith " "
        (String.tokens Char.isSpace (stripComments (Substring.string tail))))
      in if reason = "" then NONE else SOME reason end
  end

end

fun initialize {
  text, filename, parseError, compilerOut, toplevelOut, progress, error,
  runtimeExn, builtTree, onDecStarted, onDecCompleted, startByte,
  stopAfter
} = let
  datatype chunk
    = Chunk of string
    | PushSpan of (int * int) * bool ref
    | PopSpan of bool ref

  val sr = ref text
  val dummy = ref false
  val queue = DArray.new (100, PopSpan dummy)
  fun push chunk = DArray.push (queue, chunk)
  fun read _ = !sr before sr := ""
  val {parseDec, body, events, parseError = parseError', ...} =
    HOLSourceParser.parseSML filename read (fn _ => parseError)
      HOLSourceParser.initialScope
  val fileline = HOLSourceAST.mkFileline body events
  val expandDec = HOLSourceExpand.expandDec
    {parseError = parseError', quietOpen = true, fileline = fileline}
  val lastPush = ref dummy
  val pr' = HOLSourcePrinter.mkPrinter (#line o fileline) {
    str = push o Chunk,
    startSpan = fn i => (!lastPush := true; lastPush := ref false; push (PushSpan (i, !lastPush))),
    stopSpan = fn _ => (lastPush := ref false; push (PopSpan (!lastPush))) }
  (* Whether the declaration in hand produced a hard compile error, and
     whether to keep quiet.  The first drives the cheat retry below; the
     second silences the retry itself, whose job is to bind the theorem,
     not to offer a second opinion on a tactic already reported on. *)
  val hardError = ref false
  val muffled = ref false
  val decsRef = ref []
  (* Poly/ML blames a failed application on the application node, and
     for the root of a tactic's `>>' chain that is the whole tactic.
     Name the operand instead where `narrowBlame' can tell which one it
     is; it declines otherwise, and the report keeps the range it came
     with.  Only hard reports are touched -- the soft ones are the
     parser's own and are already placed where they belong.

     Whether or not the range moves, the message gets a first line
     that says something: the slot's own requirement where the blamed
     operand is one `narrowBlame' recognised, and otherwise the reason
     the compiler gave, which it would otherwise bury three lines
     down.  See `blame'. *)
  fun narrowed (e as {context, hard, location, message} : error) =
    if not hard then e else let
      val {file, startLine, endLine, startPosition, endPosition} = location
      val span = (FixedInt.toInt startPosition, FixedInt.toInt endPosition)
      val tac = case !decsRef of [dec] => decTactic dec | _ => NONE
      fun narrow t = narrowBlame t span
      (* Nothing to add in front of a message that is already one
         line, which is every message with no `Reason:' in it. *)
      fun led () = case reasonOf message of
          NONE => message
        | SOME reason => leadWith reason message
      in case Option.mapPartial narrow tac of
           NONE => {hard = hard, context = context, location = location,
                    message = led ()}
         | SOME ((s, t), msg) =>
           {hard = hard,
            context = (case msg of SOME (Replace _) => NONE | _ => context),
            location = {file = file, startLine = startLine,
                        endLine = endLine,
                        startPosition = FixedInt.fromInt s,
                        endPosition = FixedInt.fromInt t},
            message = (case msg of
                NONE => led ()
              | SOME (Lead m) => leadWith m message
              | SOME (Replace m) => PolyML.PrettyString m)}
      end
  fun error' (e as {hard, ...} : error) =
      if !muffled then ()
      else (if hard then hardError := true else (); error (narrowed e))
  val ptRef = ref []
  fun fetchDec () =
    case parseDec () of
      NONE => true
    | SOME dec => (
      case expandDec dec of
        HOLSourceAST.DecExpansion {result = [], ...} => fetchDec ()
      | dec => (
        decsRef := [dec];
        HOLSourcePrinter.printDecs parseError'
          (rev (HOLSourceExpand.mkSemi [dec])) pr';
        false))
  val idx = ref 0
  val spans = ref []
  val pos = ref 0
  val tokidx = ref 0
  fun readChunk () = let
    val s = DArray.sub (queue, !idx)
    in idx := !idx+1; SOME s end
    handle Subscript => NONE
  fun toState () = case readChunk () of
      NONE => (tokidx := !tokidx + 2; (0, ""))
    | SOME (Chunk s) => (tokidx := !tokidx + 2; (0, s))
    | SOME (PushSpan (s, r)) => (
      spans := s :: !spans; lastPush := r; pos := #1 s; toState ())
    | SOME (PopSpan r) => (
      lastPush := r;
      case !spans of [] => () | s :: ss => (spans := ss; pos := #2 s);
      toState ())
  val curToken = ref (0, "")
  fun read2 () =
    case !curToken of
      (_, "") => NONE
    | (0, " ") => (curToken := toState (); SOME #" ")
    | (i, s) =>
      if i < size s then
        (curToken := (i+1, s); SOME (String.sub (s, i)))
      else (curToken := toState (); read2 ())
  val serial = ref 1
  (* What the declaration being compiled has entered at the SML top
     level, newest first.  Accumulated across every chunk of one
     declaration -- a `Theory foo' expands to several -- and handed to
     `onDecCompleted' when the declaration finishes.  Cleared by the
     loop, not here, so that the cheat retry's binding joins the failed
     attempt's rather than replacing a list the loop never saw. *)
  val decValues = ref ([]: (string * PolyML.NameSpace.Values.value) list)
  fun ptFn NONE = ()
    | ptFn (SOME pt) = ptRef := moveDown (SOME pt) :: !ptRef
  fun codeFn NONE () = ()
    | codeFn (SOME code) () = let
      val {fixes, values, structures, signatures, functors, types} = code ()
      (* Route compile-produced bindings through the interposed file
         layer instead of `PolyML.globalNameSpace`.  See
         `lsp_namespace.ML` — this lets us drop stale bindings on the
         next `resetForCompile` when the user deletes a `val` from
         the file. *)
      fun enter f = app (f LSPNameSpace.fileNS)
      (* Supplying `CPCompilerResultFun' takes the compiler's own
         result handling away, and saying what a declaration bound is
         part of what it took: Poly's default result function runs the
         code *and* prints the bindings.  Elaborating a buffer does
         not want that -- it would print the whole file, declaration
         by declaration -- so it stays off and `$/eval' turns it on.
         Without it an eval can say that its code failed but never
         what it computed, which is most of the reason to send it one.

         Values only.  A chunk that declares a structure or a type is
         not what this is for, and Poly's own rendering of those is a
         signature, which is not what a REPL line should expand to.

         `printWithType' renders the whole `val name = value: type'
         line, name included, so there is nothing to put in front of
         it, and `prettyPrint' ends the block with its own newline. *)
      val () = decValues := List.revAppend (values, !decValues)
      val () = if not (!printBindings) then () else
        app (fn (_, v) =>
              PolyML.prettyPrint (toplevelOut, printWidth)
                (PolyML.NameSpace.Values.printWithType
                   (v, printDepth, SOME LSPNameSpace.fileNS)))
            values
      in enter #enterFix fixes; enter #enterType types; enter #enterSig signatures;
        enter #enterStruct structures; enter #enterFunct functors; enter #enterVal values end
  fun getOffset () =
    if #1 (!curToken) = 0 then !pos else
    case (!lastPush, !spans) of
      (ref false, s :: _) => #2 s
    | _ => !pos
  (* This is a hack to cause PolyML to not collapse nodes with the same offset.
     We will not use line numbers from PolyML. *)
  fun getTokIdx () = if #1 (!curToken) = 0 then !tokidx else !tokidx + 1
  open PolyML.Compiler
  val parameters = (if !compile then [] else noCompile) @ [
    CPOutStream compilerOut,
    CPPrintStream toplevelOut,
    CPErrorMessageProc error',
    CPCompilerResultFun (fn (pt, code) => (ptFn pt; codeFn code)),
    CPLineNo getTokIdx,
    CPLineOffset getOffset,
    CPPrintInAlphabeticalOrder false,
    (* The interposed file layer so the compiler resolves references
       to file-local bindings via `LSPNameSpace.fileNS`, and future
       compiles see whatever the current one entered until we clear.
       Together with `codeFn`'s enter through the same layer, this
       makes it possible to drop stale bindings between compiles. *)
    CPNameSpace LSPNameSpace.fileNS,
    CPBindingSeq (fn () => (fn n => n before serial := n + 1) (!serial))];
  (* Optional stack-trace on runtime exceptions from the compiled unit.
     PolyML.Exception.exception_trace prints a backtrace to stdErr and
     then re-raises, so it must wrap the raising call directly (not run
     on an already-caught exn).  Gated on HOL_LSP_DEBUG_TRACE to avoid
     spamming stderr in normal use.  exception_trace's backtrace is only
     populated when the compiled unit carries debug info, so we add
     CPDebug true to the compiler parameters in that mode. *)
  val traceExn = case OS.Process.getEnv "HOL_LSP_DEBUG_TRACE" of
      SOME s => s <> "" andalso s <> "0"
    | NONE => false
  val parameters =
    if traceExn then CPDebug true :: parameters else parameters
  fun dbgOut s = (TextIO.output (TextIO.stdErr, s);
                  TextIO.flushOut TextIO.stdErr)
  fun runCompiler () =
    if traceExn then let
      val () = dbgOut ("[LSP-trace] enter compile @pos=" ^ Int.toString (!pos) ^ "\n")
      in
        PolyML.Exception.exception_trace (fn () =>
          PolyML.compiler (read2, parameters) ())
        handle e => (
          dbgOut ("[LSP-trace] caught " ^ exnMessage e ^ "\n"
                  ^ (case PolyML.Exception.exceptionLocation e of
                       NONE => "  (no location)\n"
                     | SOME {file, startLine, endLine, startPosition, endPosition} =>
                       "  location: " ^ file ^ ":" ^ FixedInt.toString startLine
                       ^ "-" ^ FixedInt.toString endLine ^ " ("
                       ^ FixedInt.toString startPosition ^ ".."
                       ^ FixedInt.toString endPosition ^ ")\n"));
          raise e)
      end
    else PolyML.compiler (read2, parameters) ()
  (* PolyML.compiler may return without consuming any input when
     rejecting a malformed decl (e.g., a `Theorem foo:` whose expansion
     type-checks to `() g`).  Detect no-progress and drain to avoid
     infinite recursion. *)
  fun finish () = let
    val startIdx = !idx
    val startTok = !curToken
    in
      (* Advance `pos` to the current dec's start position before
         reporting progress.  `toState` only updates `pos` on
         PushSpan chunks, so a dec that begins with a leading Chunk
         (e.g. filler newlines advancing to the dec's source line)
         would leave `pos` at 0 — causing a runtime exception from
         HOL kernel code (no `PolyML.Exception.exceptionLocation`
         in the user file) to be pinned at byte 0 of the file
         rather than at the dec it arose from. *)
      (case !decsRef of
         [] => ()
       | dec :: _ =>
         let val (s, _) = HOLSourceAST.decSpan dec
         in if !pos < s then pos := s else () end);
      progress (!pos);
      case !curToken of
        (_, "") => ()
      | _ => (
        (runCompiler ()
          handle Thread.Thread.Interrupt => raise Thread.Thread.Interrupt
               | e => runtimeExn e);
        (if !idx = startIdx andalso !curToken = startTok
         then curToken := (0, "")
         else ());
        finish ())
    end
  (* A complete `Theorem foo: ... Proof tac QED` expands to a *single*
     `val foo = ...`, so a tactic that will not compile takes the
     theorem's binding down with it and every consumer below fails too.
     Someone iterating on a proof leaves the tactic in that state
     routinely, and the statement is usually still fine.

     So: retry the declaration with the proof body replaced by `cheat`.
     The statement binds, the rest of the file carries on consuming it,
     and the errors already reported against the tactic stand as the
     diagnostic.  `cheat` only has to *compile* -- under the LSP the
     tactic is never run -- and the substituted proof is deliberately
     kept out of the checking pool, since replaying `cheat` would report
     `Proved` for a proof that does not compile.

     `Tactical.cheat` rather than `bossLib.cheat`: every directory
     below `src/boss` runs on `bin/hol.state0`, which has no bossLib,
     and a `Theory foo[bare]` header opens none either -- so the retry
     did not compile there, and the errors it exists to contain ran on
     down the file instead.

     `ExpExpansion` rather than a bare `Ident` so the built tree keeps
     the original tactic's span: nothing then claims the opening bytes
     of the user's tactic are an identifier.  This only decides what
     the fallback in `recompileAsCheat` looks like -- normally the
     failed compile's own tree is the one kept.

     An in-progress block (`qed_ = NONE`) needs none of this: it already
     expands to a separate binding plus a standalone tac. *)
  fun cheatDec (HOLSourceAST.DecExpansion {orig = HOLSourceAST.HOLTheoremDecl
                    {triv, theorem_, id, attrs, colon, quote,
                     proof_ = SOME p, tac, qed_ = SOME q, stop}, ...}) =
      SOME (HOLSourceAST.HOLTheoremDecl
              {triv = triv, theorem_ = theorem_, id = id, attrs = attrs,
               colon = colon, quote = quote, proof_ = SOME p,
               tac = HOLSourceAST.ExpExpansion
                       {orig = tac,
                        result = HOLSourceAST.Ident
                                   {op_ = NONE,
                                    id = (#1 (HOLSourceAST.expSpan tac),
                                          "Tactical.cheat")}},
               qed_ = SOME q, stop = stop})
    | cheatDec _ = NONE

  fun recompileAsCheat dec =
      let
        val expanded = expandDec dec
        (* Hover and go-to-definition read the tree `emitBuilt' hands
           out, and the retry's is a single `Tactical.cheat' node
           carrying the whole proof's span -- so every identifier the
           user wrote inside the tactic loses both.  Poly/ML hands back
           a typed tree for a declaration that failed to typecheck
           (which is why a proof block still without its `QED', where
           this retry does not fire, keeps its hovers), so put the
           failed compile's tree back once the retry has bound the
           theorem.  If it produced none, the retry's stands. *)
        val failedDecs = !decsRef
        val failedPts = !ptRef
        fun keepFailedTree () =
          case failedPts of
            [] => ()
          | _ => (decsRef := failedDecs; ptRef := failedPts)
        fun restore () = (muffled := false;
                          LSPExtension.cheatSubstituted := false;
                          keepFailedTree ())
      in
        DArray.clear queue;
        HOLSourcePrinter.printDecs parseError'
          (rev (HOLSourceExpand.mkSemi [expanded])) pr';
        decsRef := [expanded];
        ptRef := [];
        idx := 0; spans := []; curToken := toState ();
        muffled := true;
        LSPExtension.cheatSubstituted := true;
        (finish () handle e => (restore (); raise e));
        restore ()
      end

  fun retryAsCheat () =
      case !decsRef of
        [d] => (case cheatDec d of
                  NONE => ()
                | SOME dec => recompileAsCheat dec)
      | _ => ()

  (* A synthesized identifier -- `Parse.type_abbrev' standing in for a
     `Type' declaration, `boolLib.save_thm_at' for a `Theorem id = exp'
     -- is anchored at the declaration's keyword and spanned by the
     width of its own name, so the bytes it claims are whatever the
     user happens to have written there.  Harmless while the nodes
     above it were zero-width, because navigation never got that far;
     once they span the declaration it reaches them, and hovering
     inside a `Type' quotation answers with the source text under
     `Parse.type_abbrev' and that function's type beside it.

     An identifier the user wrote has its own text under its span.
     Collapse the ones that do not, so `findChild' passes them by and
     the real arguments beside them are reached instead. *)
  fun unclaimSynthetic (Built (sp as (s, e), props, children)) = let
    val children = map unclaimSynthetic children
    fun written [] = true
      | written (PIdContent nm :: _) = let
        val s = FixedInt.toInt s and e = FixedInt.toInt e
        in s >= 0 andalso e >= s andalso e <= size text andalso
           String.substring (text, s, e - s) = nm end
      | written (_ :: props) = written props
    in Built (if written props then sp else (s, s), props, children) end

  fun emitBuilt () = let
    val decs = !decsRef
    val pts = rev (!ptRef)
    val (acc, _) = annotateDecs decs (PTTop pts) []
    in app (builtTree o unclaimSynthetic) (rev acc) end
    handle Thread.Thread.Interrupt => raise Thread.Thread.Interrupt
         | _ => () (* annotation can fail if trees are out of sync *)
  fun loop () = (
    DArray.clear queue;
    if fetchDec () then () else let
      val (decStart, stopByte) =
        case !decsRef of
          [] => (0, 0)
        | dec :: _ => HOLSourceAST.decSpan dec
    in
      if stopByte <= startByte then
        (* Skip compilation for pre-`startByte` decs — a resume
           snapshot has already installed the state they'd produce.
           Parser state (infix scope, etc.) was still updated by
           `fetchDec` above, so downstream decs see a correct
           context. *)
        (ptRef := []; loop ())
      else (
        idx := 0; spans := []; curToken := toState ();
        onDecStarted decStart;
        hardError := false;
        decValues := [];
        finish ();
        if !hardError then retryAsCheat () else ();
        emitBuilt ();
        ptRef := [];
        onDecCompleted {start = decStart, stop = stopByte,
                        bindings = rev (!decValues)};
        case stopAfter of
            SOME b => if stopByte >= b then () else loop ()
          | NONE => loop ())
    end)
  in loop () end;

(* `PDeclaredAt` with an empty file names a location in this same text
   and moves with it; one naming another file does not.  Its line
   numbers are read only in the latter case (see `fromPolyLoc` in the
   server), so they are left alone. *)
fun shiftBuilt 0 = (fn t => t)
  | shiftBuilt delta = let
      val d = FixedInt.fromInt delta
      fun prop (PDeclaredAt {file = "", startLine, endLine,
                             startPosition, endPosition}) =
          PDeclaredAt {file = "", startLine = startLine, endLine = endLine,
                       startPosition = startPosition + delta,
                       endPosition = endPosition + delta}
        | prop p = p
      fun go (Built ((s, e), props, kids)) =
          Built ((s + d, e + d), List.map prop props, List.map go kids)
    in go end;

fun navigateTo NONE _ = NONE
  | navigateTo (tree as (SOME ({ startPosition, endPosition, ... }, _)))
               (target as {startOffset, endOffset}) =
    if startOffset >= startPosition andalso endOffset <= endPosition
    then (* It's this node or a child. *)
      case moveDown tree of
        NONE => tree (* No children. *)
      | SOME child => let
        (* See which child it is. *)
        fun findChild (result as ({startPosition, endPosition, ...}, _)) =
          if startOffset >= startPosition andalso endOffset <= endPosition
          then SOME result
          else
            case moveRight (SOME result) of
              NONE => NONE
            | SOME next => findChild next
        in
          case findChild child of
            NONE => tree (* In this *)
          | SOME child => navigateTo (SOME child) target
        end
    else (* Must go out. *)
      navigateTo (moveUp tree) target

fun navigateTo' [] _ = NONE
  | navigateTo' ((tree as ({ startPosition, ... }, _)) :: trees)
                (target as {startOffset, ...}) =
    if startOffset < startPosition
    then navigateTo' trees target
    else navigateTo (SOME tree) target

type built_subtree = (built * built list) option
type built_trees = built list

fun builtMoveUp NONE = NONE
  | builtMoveUp (SOME (_, [])) = NONE
  | builtMoveUp (SOME (_, parent :: rest)) = SOME (parent, rest)

fun builtNavigateTo NONE _ = NONE
  | builtNavigateTo (tree as SOME (Built (sp as (startPosition, endPosition), props, children), parents))
               (target as {startOffset, endOffset}) =
    (* Endpoint convention: nodes carry half-open [startPosition,
       endPosition) spans (idStop = p + size s, mkLocPragma-driven
       PolyML positions, etc.).  Use strict `<` on the endpoint so
       a POINT cursor at the seam between two adjacent siblings
       lands on the RIGHT sibling — otherwise a cursor exactly at
       the start of a quote body gets claimed by the preceding
       string arg. *)
    if startOffset >= startPosition andalso endOffset < endPosition
    then (* It's this node or a child. *)
      case children of
        [] => tree (* No children. *)
      | first :: rest => let
        fun findChild [] = NONE
          | findChild (c :: cs) = let
            val Built ((s, e), _, _) = c
            in
              if startOffset >= s andalso endOffset < e
              then SOME c
              else findChild cs
            end
        in
          case findChild (first :: rest) of
            NONE => tree (* In this *)
          | SOME child => builtNavigateTo (SOME (child, Built (sp, props, children) :: parents)) target
        end
    else (* Must go out. *)
      builtNavigateTo (builtMoveUp tree) target

fun builtNavigateTo' [] _ = NONE
  | builtNavigateTo' ((tree as Built ((startPosition, _), _, _)) :: trees)
                (target as {startOffset, ...}) =
    if startOffset < startPosition
    then builtNavigateTo' trees target
    else builtNavigateTo (SOME (tree, [])) target

fun builtGetThy [] = NONE
  | builtGetThy (PThy s :: _) = SOME s
  | builtGetThy (_ :: ps) = builtGetThy ps

end;
