structure HOLSourceExpand :> HOLSourceExpand = struct
open HOLSourceAST

exception Unreachable

fun pluck _ [] = NONE
  | pluck p (h::t) =
    if p h then SOME(h,t)
    else case pluck p t of NONE => NONE | SOME (e,t) => SOME(e,h::t)

fun mkHandleHolErr (p, e) = let
  val pat = App (mkIdent (p, "Feedback.HOL_ERR"), Wild p)
  val h = mkIdent (p, "boolTheory.TRUTH")
  val arm = {bar = NONE, pat = pat, arrow = NONE, exp = h}
  in Handle {exp = e, handle_ = p, elems = [arm], stop = expStop e} end

fun mkKval ({key, bind = NONE}: kvals) = #2 key
  | mkKval {key, bind = SOME {vals, ...}} =
    concat [#2 key, " = ", String.concatWith " " (map #2 vals)]

fun mkNameAttrs _ (p, name) NONE = mkString (p, name)
  | mkNameAttrs f (p, name) (SOME {attrs = {args, ...}, ...}: 'a attrs) =
    mkString (p, concat [name, "[", String.concatWith ", " (map f args), "]"])

fun expandRecord f pat {left, elems = {args, seps, stop = stop1}, right, stop} = let
  fun reord [] NONE acc = rev acc
    | reord [] (SOME p) acc = rev (DotDotDot p :: acc)
    | reord (DotDotDot p :: ls) _ acc = reord ls (SOME p) acc
    | reord (LabEq {lab, eq, exp} :: ls) dot acc =
      reord ls dot (LabEq {lab = lab, eq = eq, exp = f exp} :: acc)
    | reord ((lab as LabAs {id, ty, aspat}) :: ls) dot acc = let
      val aspat = Option.map (fn {as_, exp} => {as_ = as_, exp = f exp}) aspat
      fun typed exp NONE = exp
        | typed exp (SOME {colon, ty}) = Typed {exp = exp, colon = colon, ty = ty}
      val lab = if pat then LabAs {id = id, ty = ty, aspat = aspat} else let
        val pat' = case aspat of
          NONE => LabEq {lab = id, eq = #1 id, exp = typed (mkIdent id) ty}
        | SOME {as_, exp} => LabEq {lab = id, eq = as_, exp = typed exp ty}
        in LabExpansion {orig = lab, result = pat'} end
      in reord ls dot (lab :: acc) end
    | reord (LabExpansion _ :: _) _ _ = raise Fail "double row expansion"
  val elems = {args = reord args NONE [], seps = seps, stop = stop1}
  in {left = left, elems = elems, right = right, stop = stop} end

(* The context a surface form is elaborated against.  It goes on as a
   curried argument anchored past the preceding one, so the enclosing
   App's span still covers its children and hover navigation inside the
   form keeps resolving to the user's own identifiers. *)
fun mkSnapshot p =
    App (mkIdent (p, "Context.snapshot"), Unit {left = p, right = p})

(* `fn () => e', with every synthetic field at p *)
fun mkThunk p e =
    Fn {fn_ = p,
        elems = [{bar = NONE, pat = Unit {left = p, right = p},
                  arrow = NONE, exp = e}],
        stop = p}

fun mkLocPragma line col s =
  concat [" (*#loc ", Int.toString (line + 1), " ", Int.toString (col + 1), "*)", s]

fun mkLocString (p, noloc, _) ({file = "", ...}: fileline) = mkIdent (p, noloc)
  | mkLocString (p, _, loc) {file, line, ...} =
    App (mkIdent (p, loc), App (mkIdent (p, "DB_dtype.mkloc"),
      mkTuple (p, [mkString (p, file), mkInt (p, line+1), mkIdent (p, "true")])))

fun mkLocString' (p, loc) ({file = "", ...}: fileline) = App (mkIdent (p, loc), mkIdent (p, "DB_dtype.Unknown"))
  | mkLocString' (p, loc) {file, line, ...} =
    App (mkIdent (p, loc), App (mkIdent (p, "DB_dtype.mkloc"),
      mkTuple (p, [mkString (p, file), mkInt (p, line+1), mkIdent (p, "true")])))

(* The composed simpset transformation a Proof's attributes ask for,
   or NONE when it carries none.  Anchored wholly at `p' so a caller
   that wants it inside a synthetic declaration can collapse that
   declaration's span without leaving real-span children behind. *)
fun simpsetUpd _ [] = NONE
  | simpsetUpd p (kv::kvs) = let
  fun mktm1 {key = (_, key), bind} = let
    val args = case bind of NONE => [] | SOME {vals, eq_=_} => map mkString vals
    val key = case key of
      "exclude_simps" => "simpLib.remove_simps"
    | "exclude_frags" => "simpLib.exclude_ssfrags"
    | _ => key
    in App (mkIdent (p, key), mkList (p, args)) end
  fun mktm (kv, e) = Infix {left = e, id = (p, "o"), right = mktm1 kv}
  in SOME (foldl mktm (mktm1 kv) kvs) end

fun proofKvals (SOME {attrs = {args, ...}, ...} : kvals attrs) = args
  | proofKvals _ = []

fun doProofKvals _ [] tac = tac
  | doProofKvals p (kv::kvs) tac = let
  val e = mkIdent (p, "BasicProvers.with_simpset_updates_tac")
  fun mktm1 {key = (p, key), bind} = let
    val args = case bind of NONE => [] | SOME {vals, eq_=_} => map mkString vals
    val key = case key of
      "exclude_simps" => "simpLib.remove_simps"
    | "exclude_frags" => "simpLib.exclude_ssfrags"
    | _ => key
    in App (mkIdent (p, key), mkList (p, args)) end
  fun mktm (kv, e) = Infix {left = e, id = (p, "o"), right = mktm1 kv}
  in App (App (e, foldl mktm (mktm1 kv) kvs), tac) end

fun doProofAttrs p (SOME {attrs = {args = kvs, seps=_, stop=_}, left=_, right=_, stop=_}) tac = doProofKvals p kvs tac
  | doProofAttrs _ _ tac = tac

fun wrapTac (p, tac) = let
  (* Both dummies sit at expStop tac (just past the tac body).  The
     dummy name is a single character so its synthetic span is only
     one byte wide — it doesn't overlap with any real source token
     the user might hover.  A 14-character name would extend into
     the tac's own source range and intercept navigation on tactic
     identifiers.

     Only the goal is abstracted: this defers evaluation of the tactic
     expression itself, which is what the wrapper is for.  Whoever needs
     the tactic's *execution* bracketed has to span the context
     application too, since that is when a tactic does its work --- see
     BasicProvers.with_simpset_updates_tac. *)
  val tacEnd = expStop tac
  val patDummy = mkIdent (tacEnd, "g")
  val expDummy = mkIdent (tacEnd, "g")
  in Fn {fn_ = p,
       elems = [{bar = NONE, pat = patDummy, arrow = NONE,
                 exp = App (tac, expDummy)}],
       stop = expStop expDummy} end

fun valPat pos pat e = let
  val s = {rec_ = NONE, pat = pat, eq = SOME {eq = pos, exp = e}}
  in DecVal {val_ = pos, tyvars = Empty, elems = {args = [s], seps = [], stop = expStop e}} end

fun valWild pos = valPat pos (Wild pos)

fun mapArms g f1 f2 elems = let
  fun list [] _ f = f []
    | list (x :: xs) g f =
      g x (fn x => list xs g (fn xs => f (x :: xs)))

  fun seps {args, seps, stop} g f =
    list args g (fn args => f {args = args, seps = seps, stop = stop})

  fun onPat (List {left, elems, right, stop}) f =
      seps elems onPat
        (fn elems => f (List {left = left, elems = elems, right = right, stop = stop}))
    | onPat (Tuple {left, elems, right, stop}) f =
      seps elems onPat
        (fn elems => f (Tuple {left = left, elems = elems, right = right, stop = stop}))
    | onPat (Record r) f = let
      val {left, elems, right, stop} = expandRecord (fn x => x) true r
      in seps elems onRow (fn elems =>
        f (Record {left = left, elems = elems, right = right, stop = stop}))
      end
    | onPat (Parens {left, exp, right, stop}) f =
      onPat exp (fn exp => f (Parens {left = left, exp = exp, right = right, stop = stop}))
    | onPat (Typed {exp, colon, ty}) f =
      onPat exp (fn exp => f (Typed {exp = exp, colon = colon, ty = ty}))
    | onPat (Layered {op_, id, ty, as_, pat}) f =
      onPat pat (fn pat => f (Layered {op_ = op_, id = id, ty = ty, as_ = as_, pat = pat}))
    | onPat (App (e1, e2)) f = onPat e1 (fn e1 => onPat e2 (fn e2 => f (App (e1, e2))))
    | onPat (Or {args, ...}) f = orList args f
    | onPat e f = f (g e)

  and onRow (LabEq {lab, eq, exp}) f =
      onPat exp (fn exp => f (LabEq {lab = lab, eq = eq, exp = exp}))
    | onRow (LabAs {id, ty, aspat = SOME {as_, exp}}) f =
      onPat exp (fn exp => f (LabAs {id = id, ty = ty, aspat = SOME {as_ = as_, exp = exp}}))
    | onRow e f = f e

  and orList [] _ = (fn x => x)
    | orList (e :: es) f = onPat e f o orList es f

  fun arms [] = (fn x => x)
    | arms (x :: ls) = onPat (f1 x) (fn pat => fn l => f2 (x, pat) :: l) o arms ls
  in arms elems [] end

fun mkFail (p, err) = Raise {raise_ = p, exp = App (mkIdent (p, "Fail"), mkString (p, err))}
fun mkSemi acc = DecSemi (case acc of [] => 0 | d::_ => decStop d) :: acc

fun withLocalAttrs _ false attrs = attrs
  | withLocalAttrs p true attrs = let
    val local_ = {key = (p, "local"), bind = NONE}
    in case attrs of
      NONE => SOME {
      left = p, attrs = {args = [local_], seps = [], stop = p},
      right = NONE, stop = p}
    | SOME {left, attrs = {args, seps, stop = stop1}, right, stop} => SOME {
      left = left, attrs = {args = args @ [local_], seps = seps, stop = stop1},
      right = right, stop = stop}
    end

exception HasOrPat
fun mapSep f {args, seps, stop} = {args = map f args, seps = seps, stop = stop}

(* The stem of a HOL script file name: `SOME ("foo", "fooScript.sml")`
   for a path or URI ending in `fooScript.sml`, and NONE for anything
   else -- an ordinary .sml file, and the callers that supply no file
   name at all (`HOLSource.fromString`, the REPL), and a script name
   whose stem could not be a theory name.  Only a script file names a
   theory after itself, so only a script file is checked.
   Spelled out rather than built on `OS.Path`, because the LSP passes a
   `file://` URI here rather than a path. *)
val scriptSuffix = "Script.sml"
fun scriptStem file = let
  fun sep c = c = #"/" orelse c = #"\\"
  fun start i =
    if i < 0 then 0
    else if sep (String.sub (file, i)) then i + 1
    else start (i - 1)
  val base = String.extract (file, start (size file - 1), NONE)
  (* A theory name is parsed as an alphanumeric identifier, so a stem
     that is not one names no theory and its file is the authority on
     nothing.  Holmake synthesises such names: an article build
     hard-links `fooScript.sml` to `foo.artScript.sml` and compiles
     that, and the stem `foo.art` must not be read as demanding a
     header to match it. *)
  fun idChar c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"
  fun isIdent s =
    s <> "" andalso Char.isAlpha (String.sub (s, 0)) andalso
    CharVector.all idChar s
  in
    if String.isSuffix scriptSuffix base andalso
       size base > size scriptSuffix
    then let
      val stem = String.substring (base, 0, size base - size scriptSuffix)
      in
        if isIdent stem then SOME (stem, base) else NONE
      end
    else NONE
  end

fun expandDec {parseError, quietOpen, fileline} = let

(* Whether a srw_ss rebind can be compiled in this file.  The shim names
   BasicProvers, which does not exist for the scripts that build before
   src/basicProof -- combinScript is one, and it uses Theorem.  The
   theory header says whether it is available: a non-bare theory opens
   bossLib, and a bare one has to ask for BasicProvers among its Libs.
   Set by the Theory declaration, which precedes every proof in the
   file; a file with no Theory header gets no shim. *)
val srwShimOK = ref false

(* Whether a TypeBase rebind can be compiled in this file.  The shim
   names TypeBase qualified, so it needs no open -- only the structure,
   which src/1 defines.  Everything with a Script builds after src/1
   except src/bool, so the theory name is the whole test.  Set by the
   Theory declaration, as srwShimOK is. *)
val caseEqShimOK = ref false

(* The definitions in this file with a Termination proof, each with the
   name its induction theorem is bound to; Finalise of one binds that name
   too.  Reset by the Theory declaration. *)
val terminationInds = ref ([] : (string * (int * string)) list)

(* wrapTac, plus a rebinding of srw_ss to the simpset carried by the
   context the tactic is run against:

     fn g => fn c =>
       let val srw_ss = fn () => BasicProvers.srw_ss_of c in <tac> end g c

   A tactic that names srw_ss() itself -- SIMP_TAC (srw_ss()) ths, of
   which the tree has many -- otherwise reads the live simpset, which is
   both a read of ambient state during a proof and the reason
   Proof[exclude_simps=...] still needs a global window: the attribute
   reaches the context, but those readers do not look there.  Binding it
   here makes them answer from the context, which by then already
   carries whatever with_simpset_updates_tac put in it, so the shim
   applies no updates of its own and cannot double-apply them.

   Only the bare name is rebound.  Rebinding *and opening* the structure
   would cover a qualified BasicProvers.srw_ss() too -- which
   src/boss/theory_tests/exclArithBug writes, and which the bare name
   cannot shadow -- but a structure is a strdec, and SML's `let dec in
   exp end' takes core declarations only, so it cannot go here.  The one
   place it fits is a declaration-level `local', where the only context
   in hand is the declaration's own snapshot, taken before the tactic
   runs and so missing whatever with_simpset_updates_tac put in the
   context it passes down: that would shadow the ambient window with the
   *un*-excluded simpset and turn exclArithBug's blocked case into a
   solved one.  Qualified readers stay the window's business until the
   live context is thread-local and srw_ss can answer from it directly.

   The tactic expression stays under both binders, so it is still
   evaluated per run rather than closed over early. *)
(* The scope a declaration is elaborated in.  It binds the context the
   declaration is checked against, applies whatever simpset transformation
   the Proof attributes ask for, and rebinds BasicProvers so srw_ss() --
   bare or qualified -- answers from that context.  Because the
   transformation is applied here, the tactic runs in the transformed
   context and with_simpset_updates_tac's ambient window has nothing left
   to do.

   The structure is rebound but NOT opened.  Opening it would shadow all
   of BasicProvers across the declaration, and the names collide with
   ones scripts already use: listScript's FOLDR_CONG proof calls Induct,
   BasicProvers exports a different Induct, and the proof stops going
   through.  Rebinding covers a qualified BasicProvers.srw_ss(), and one
   further val -- taken from the rebound structure -- covers the bare
   name, which between them is what an open would have reached without
   touching anything else.  The parsing shim does the same: the quotation
   expansion emits a qualified Parse.Term, so rebinding Parse suffices
   there too.

   Everything synthetic is anchored at `stop', the declaration's end,
   because builtNavigateTo picks the FIRST child whose span covers the
   cursor.  A DecVal's span can be collapsed to a point, but a DecOpen's
   is derived from its identifier and cannot be.  At `stop' these
   declarations sit past everything a cursor inside the declaration can
   reach, so hover still descends to the user's own identifiers. *)
fun ctxtLocal {anchor, stop, kvs, body} = let
  val ctxtName = "HOLctxt"
  val snap = mkSnapshot stop
  val rhs = case simpsetUpd stop kvs of
      NONE => snap
    | SOME f => App (App (mkIdent (stop, "BasicProvers.map_simpset"), f), snap)
  val bind = valPat stop (mkIdent (stop, ctxtName)) rhs
  val ctxtId = mkIdent (stop, ctxtName)
  fun shadow (nm, e) = valPat stop (mkIdent (stop, nm)) e
  fun inCtxt f = App (mkIdent (stop, f), ctxtId)
  (* Parse is available wherever the Theorem syntax is, so unlike the
     BasicProvers rebind this needs no guard.  Term and Type are taken
     from the rebound structure so a bare `Term q' is covered too --
     listScript writes PAT_X_ASSUM (Term`x = y`) and the expansion of a
     doublequoted quotation emits a qualified Parse.Term. *)
  val parseRebind = [
    DecStructure {structure_ = stop,
      elems = {args = [{id = (stop, "Parse"), constraint = NONE,
        bind = SOME {eq = stop, strexp = StrStruct {struct_ = stop,
          strdec = [DecOpen {open_ = stop, elems = [(stop, "Parse")]},
                    shadow ("Term", inCtxt "Parse.Term_in"),
                    shadow ("Type", inCtxt "Parse.Type_in")],
          end_ = SOME stop, stop = stop}}}],
        seps = [], stop = stop}},
    shadow ("Term", mkIdent (stop, "Parse.Term")),
    shadow ("Type", mkIdent (stop, "Parse.Type"))]
  val bp = (stop, "BasicProvers")
  val rebind =
    if not (!srwShimOK) then []
    else let
      val ss = App (mkIdent (stop, "BasicProvers.srw_ss_of"),
                    mkIdent (stop, ctxtName))
      val thunk = mkThunk stop ss
      val strexp = StrStruct {struct_ = stop,
        strdec = [DecOpen {open_ = stop, elems = [bp]},
                  valPat stop (mkIdent (stop, "srw_ss")) thunk],
        end_ = SOME stop, stop = stop}
      in [DecStructure {structure_ = stop,
            elems = {args = [{id = bp, constraint = NONE,
                              bind = SOME {eq = stop, strexp = strexp}}],
                     seps = [], stop = stop}},
          shadow ("srw_ss", mkIdent (stop, "BasicProvers.srw_ss"))] end
  (* The case-theorem family reads the TypeBase, so a proof naming
     AllCaseEqs() gets the types its context knows rather than whatever
     the ambient TypeBase has grown since.  AllCaseEqs and AllCasePreds
     stay thunks so the theorem is built per run, not per declaration;
     the other four are partial applications that do no work until the
     proof names a type.  Only the bare names are rebound: a qualified
     TypeBase.AllCaseEqs() still reads the ambient TypeBase, and a
     structure rebind to cover it costs more per declaration than all
     six of these vals together.  No script writes one. *)
  val caseRebind =
    if not (!caseEqShimOK) then []
    else let
      fun ofCtxt nm = inCtxt ("TypeBase." ^ nm ^ "_of")
      fun thunked nm = shadow (nm, mkThunk stop (ofCtxt nm))
      fun applied nm = shadow (nm, ofCtxt nm)
      in
        [thunked "AllCaseEqs", thunked "AllCasePreds",
         applied "CaseEq", applied "CaseEqs",
         applied "CasePred", applied "CasePreds"]
      end
  in DecLocal {local_ = anchor,
               dec1 = bind :: parseRebind @ rebind @ caseRebind,
               in_ = SOME stop,
               dec2 = [body], end_ = SOME stop, stop = stop} end

fun srwWrapTac (p, tac) =
  if not (!srwShimOK) then wrapTac (p, tac)
  else let
    val stop = expStop tac
    (* The whole binding collapses to a point at p.  builtNavigateTo
       picks the FIRST child whose span covers the cursor, so a synthetic
       declaration carrying the tactic's own stop would span the tactic
       body and swallow every hover inside it -- lsp_tests'
       hover_inside_proof_qed is exactly that.  With start = stop = p the
       `endOffset < endPosition' test can never select it, and the tac,
       which keeps its real span, is found instead. *)
    val ss = App (mkIdent (p, "BasicProvers.srw_ss_of"), mkIdent (p, "c"))
    val thunk = mkThunk p ss
    val body = LetInEnd {let_ = p,
      dec = [valPat p (mkIdent (p, "srw_ss")) thunk], in_ = SOME p,
      exps = {args = [tac], seps = [], stop = stop},
      end_ = SOME stop, stop = stop}
    val applied = App (App (body, mkIdent (stop, "g")), mkIdent (stop, "c"))
    fun lam v e = Fn {fn_ = p,
      elems = [{bar = NONE, pat = mkIdent (stop, v), arrow = NONE, exp = e}],
      stop = stop}
    in lam "g" (lam "c" applied) end

fun magicBind (p, name) acc =
  if Systeml.canBindStr then let
    val code = mkString (p, concat ["val ", name, " = DB.fetch \"-\" \"", name,
      "\" handle Feedback.HOL_ERR _ => boolTheory.TRUTH;"])
    in valWild p (App (mkIdent (p, "CompilerSpecific.quietbind"), code)) :: acc end
  else let
    val fetchExp = mkApp (mkIdent (p, "DB.fetch"))
      [mkString (p, "-"), mkString (p, name)]
    val handleExp = Handle {
      exp = fetchExp, handle_ = p,
      elems = [{bar = NONE,
                pat = App (mkIdent (p, "Feedback.HOL_ERR"), Wild p),
                arrow = SOME p,
                exp = mkIdent (p, "boolTheory.TRUTH")}],
      stop = p}
    val bind = DecVal {val_ = p, tyvars = Empty,
      elems = {args = [{rec_ = NONE, pat = mkIdent (p, name),
                         eq = SOME {eq = p, exp = handleExp}}],
               seps = [], stop = p}}
    in bind :: acc end

fun expandExp true (e as Wild _) = e
  | expandExp false (Wild p) = mkFail (p, "_")
  | expandExp _ (e as IntegerConstant _) = e
  | expandExp _ (e as WordConstant _) = e
  | expandExp _ (StringConstant (p, s)) = mkString (p, decodeStr parseError s 1 (size s - 1))
  | expandExp _ (CharConstant (p, s)) = let
    val s = decodeStr parseError s 2 (size s - 1)
    in CharConstant (p, encodeStr (Substring.full s) "#\"" "\"") end
  | expandExp _ (e as RealConstant _) = e
  | expandExp _ (e as Unit _) = e
  | expandExp _ (e as Ident _) = e
  | expandExp pat (List {left, elems, right, stop}) =
    List {left = left, elems = mapSep (expandExp pat) elems, right = right, stop = stop}
  | expandExp pat (Tuple {left, elems, right, stop}) =
    Tuple {left = left, elems = mapSep (expandExp pat) elems, right = right, stop = stop}
  | expandExp pat (Record r) = Record (expandRecord (expandExp pat) pat r)
  | expandExp pat (Parens {left, exp, right, stop}) =
    Parens {left = left, exp = expandExp pat exp, right = right, stop = stop}
  | expandExp pat (Infix {left, id, right}) =
    Infix {left = expandExp pat left, id = id, right = expandExp pat right}
  | expandExp pat (Typed {exp, colon, ty}) = Typed {exp = expandExp pat exp, colon = colon, ty = ty}
  | expandExp pat' (Layered {op_, id, ty, as_, pat}) =
    Layered {op_ = op_, id = id, ty = ty, as_ = as_, pat = expandExp pat' pat}
  | expandExp _ (Or _) = raise HasOrPat
  | expandExp _ (e as Select _) = e
  | expandExp pat (Sequence {left, elems, right, stop}) =
    Sequence {left = left, elems = mapSep (expandExp pat) elems, right = right, stop = stop}
  | expandExp _ (LetInEnd {let_, dec, in_, exps, end_, stop}) =
    LetInEnd {let_ = let_, dec = map (expandDec false) dec, in_ = in_,
      exps = mapSep (expandExp false) exps, end_ = end_, stop = stop}
  | expandExp pat (App (e1, e2)) = App (expandExp pat e1, expandExp pat e2)
  | expandExp _ (AndAlso {left, andalso_, right}) =
    AndAlso {left = expandExp false left, andalso_ = andalso_, right = expandExp false right}
  | expandExp _ (OrElse {left, orelse_, right}) =
    OrElse {left = expandExp false left, orelse_ = orelse_, right = expandExp false right}
  | expandExp _ (Handle {exp, handle_, elems, stop}) = let
    val exp = expandExp false exp
    in Handle {exp = exp, handle_ = handle_, elems = expandArms handle_ elems, stop = stop} end
  | expandExp _ (Raise {raise_, exp}) = Raise {raise_ = raise_, exp = expandExp false exp}
  | expandExp _ (e as IfThenElse {if_, exp1, then_, exp2, else_}) = let
    val exp1 = expandExp false exp1
    val exp2 = expandExp false exp2
    val exp3 = case else_ of
      NONE => SOME {else_ = if_, exp3 = Unit {left = if_, right = if_}}
    | SOME {else_, exp3} => SOME {else_ = else_, exp3 = expandExp false exp3}
    val e' = IfThenElse {if_ = if_, exp1 = exp1, then_ = then_, exp2 = exp2, else_ = exp3}
    in case else_ of NONE => ExpExpansion {orig = e, result = e'} | _ => e' end
  | expandExp _ (While {while_, exp1, do_, exp2}) =
    While {while_ = while_, exp1 = expandExp false exp1, do_ = do_, exp2 = expandExp false exp2}
  | expandExp _ (Case {case_, exp, of_, elems, stop}) = let
    val exp = expandExp false exp
    val p = Option.getOpt (of_, case_)
    in Case {case_ = case_, exp = exp, of_ = of_, elems = expandArms p elems, stop = stop} end
  | expandExp _ (Fn {fn_, elems, stop}) = Fn {fn_ = fn_, elems = expandArms fn_ elems, stop = stop}

  | expandExp _ (e as HOLFullQuote {head, type_q, quote, stop, ...}) = let
    val id = (#1 head, case type_q of NONE => "Parse.Term" | SOME _ => "Parse.Type")
    val e' = App (mkIdent id, expandQuote (#1 head) stop quote)
    in ExpExpansion {orig = e, result = e'} end
  | expandExp _ (e as HOLQuote {head, quote, stop, ...}) =
    ExpExpansion {orig = e, result = expandQuote (#1 head) stop quote}
  | expandExp _ (e as HOLLinePragma {hash_, ...}) = let
    val e' = IntegerConstant (hash_, Int.toString (#line (fileline hash_) + 1))
    in ExpExpansion {orig = e, result = e'} end
  | expandExp _ (e as HOLFilePragma {hash_, ...}) =
    ExpExpansion {orig = e, result = mkString (hash_, #file (fileline hash_))}
  | expandExp _ (e as ExpEmpty p) = ExpExpansion {orig = e, result = Unit {left = p, right = p}}
  | expandExp _ (e as ExpBad {start = p, ...}) =
    ExpExpansion {orig = e, result = mkFail (p, "malformed")}
  | expandExp pat (ExpExpansion {orig, result}) =
    ExpExpansion {orig = orig, result = expandExp pat result}

and expandArms p [] =
    [{bar = NONE, pat = Wild p, arrow = NONE, exp = Raise {raise_ = p, exp = mkIdent (p, "Bind")}}]
  | expandArms _ elems =
    map (fn {bar, pat, arrow, exp} =>
      {bar = bar, pat = expandExp true pat, arrow = arrow, exp = expandExp false exp}) elems
    handle HasOrPat => mapArms (expandExp true) #pat
      (fn ({bar, arrow, exp, ...}, pat) => {bar = bar, pat = pat, arrow = arrow, exp = exp}) elems

and expandFunBranches p [] =
    [{bar = NONE, pat = Wild p, eq = NONE, exp = Raise {raise_ = p, exp = mkIdent (p, "Bind")}}]
  | expandFunBranches _ elems = let
    val elems = map (fn {bar, pat, eq, exp} =>
      {bar = bar, pat = pat, eq = eq, exp = expandExp false exp}) elems
    in
      map (fn {bar, pat, eq, exp} =>
        {bar = bar, pat = expandExp true pat, eq = eq, exp = exp}) elems
      handle HasOrPat => mapArms (expandExp true) #pat
        (fn ({bar, eq, exp, ...}, pat) => {bar = bar, pat = pat, eq = eq, exp = exp}) elems
    end

and expandQuoteCore start toks = let
  fun go [] acc = rev acc
    | go (QuoteLiteral (pos, value) :: rest) acc = let
      val {line, col, file = _} = fileline pos
      val s = mkLocPragma line col value
      in go rest (App (mkIdent (start, "QUOTE"), mkString (start, s)) :: acc) end
    | go (QuoteAntiq {exp, ...} :: rest) acc =
      go rest (App (mkIdent (start, "ANTIQUOTE"), expandExp false exp) :: acc)
    | go (DefinitionLabel _ :: _) _ = raise Unreachable
  in go toks [] end

(* Byte-precise positions of a qdecl in the source file.  Used by
   expandQuote to give the synthesized quotation List and its
   ExpExpansion wrapper a span that covers the ACTUAL body text, so
   the LSP annotator can tag the body with PQuote and quotation
   hover works on Theorem-QED / Definition / Datatype / etc. bodies
   (not just explicit `‘...’` / `‘‘...’’` quotations). *)
and qdStart (QuoteLiteral (p, _)) = p
  | qdStart (QuoteAntiq {caret_, ...}) = caret_
  | qdStart (DefinitionLabel {left, ...}) = left
and qdStop (QuoteLiteral (p, s)) = p + String.size s
  | qdStop (QuoteAntiq {exp, ...}) = expStop exp
  | qdStop (DefinitionLabel {stop, ...}) = stop

and expandQuote start stop toks = let
  val (bodyStart, bodyEnd) = case toks of
      [] => (start, stop)
    | _ => (qdStart (hd toks), qdStop (List.last toks))
  val elems = {args = expandQuoteCore start toks, seps = [], stop = bodyEnd}
  val list = List {left = bodyStart, elems = elems, right = NONE, stop = bodyEnd}
  (* Wrap the synthesized List in an ExpExpansion whose orig is a
     synthetic HOLQuote pointing at the body span.  The LSP's
     annotateExp fires its HOLQuote case on this List and adds a
     PQuote-tagged Built node — the same mechanism used for explicit
     source quotations.  For quotations that WERE explicit in source
     (HOLFullQuote / HOLQuote), expandExp wraps expandQuote's result
     in ANOTHER ExpExpansion carrying the original AST node; that
     outer wrap keeps its own wider span (including delimiters) via
     overspan. *)
  val orig = HOLQuote {head = (bodyStart, ""), quote = toks,
                       end_tok = NONE, stop = bodyEnd}
  in ExpExpansion {orig = orig, result = list} end

and expandDec _ (dec as DecSemi _) = DecExpansion {orig = dec, result = []}
  | expandDec _ (DecVal {val_, tyvars, elems}) = let
    fun f {rec_, pat, eq} = let
      val pat = expandExp true pat handle HasOrPat => let
        val (start, stop) = expSpan pat
        val _ = parseError (start, stop) "or patterns not supported here"
        in ExpBad {start = start, stop = stop} end
      val eq = Option.map (fn {eq, exp} => {eq = eq, exp = expandExp false exp}) eq
      in {rec_ = rec_, pat = pat, eq = eq} end
    in DecVal {val_ = val_, tyvars = tyvars, elems = mapSep f elems} end
  | expandDec _ (dec as DecMosmlPrimVal {prim_val_, tyvars, elems}) = let
    fun f {ty, eq, ...} = Option.isSome ty andalso Option.isSome eq
    fun g {op_, id, ty, ...} = let
      val pat = Ident {op_ = op_, id = id}
      val pat = case ty of
        SOME {colon, ty} => Typed {exp = pat, colon = colon, ty = ty}
      | NONE => pat
      in {rec_ = NONE, pat = pat, eq = NONE} end
    val r = if List.all f (#args elems) then
      DecMosmlPrimVal {prim_val_ = prim_val_, tyvars = tyvars, elems = elems}
    else DecExpansion {orig = dec, result = [
      DecVal {val_ = prim_val_, tyvars = tyvars, elems = mapSep g elems}]}
    in r end
  | expandDec _ (DecFun {fun_, tyvars, fvalbind}) = let
    val fvalbind = mapSep (expandFunBranches fun_) fvalbind
    in DecFun {fun_ = fun_, tyvars = tyvars, fvalbind = fvalbind} end
  | expandDec _ (dec as DecType _) = dec
  | expandDec _ (dec as DecDatatype _) = dec
  | expandDec _ (dec as DecAbstype _) = dec
  | expandDec _ (dec as DecException _) = dec
  | expandDec top (DecLocal {local_, dec1, in_, dec2, end_, stop}) =
    DecLocal {local_ = local_, dec1 = map (expandDec false) dec1, in_ = in_,
      dec2 = map (expandDec top) dec2, end_ = end_, stop = stop}
  | expandDec top (dec as DecOpen {open_, ...}) =
    if top andalso quietOpen then let
      val unit = Unit {left = open_, right = open_}
      fun f x acc = mkSemi (valWild open_ (App (mkIdent (open_, x), unit)) :: acc)
      val acc = mkSemi (dec :: f "HOL_Interactive.start_open" [])
      in DecExpansion {orig = dec, result = rev (f "HOL_Interactive.end_open" acc)} end
    else dec
  | expandDec _ (dec as DecInfix _) = dec
  | expandDec _ (dec as DecInfixr _) = dec
  | expandDec _ (dec as DecNonfix _) = dec
  | expandDec _ (DecStructure {structure_, elems}) = let
    fun f {id, constraint, bind} = let
      val bind = Option.map (fn {eq, strexp} => {eq = eq, strexp = expandStrExp strexp}) bind
      in {id = id, constraint = constraint, bind = bind} end
    in DecStructure {structure_ = structure_, elems = mapSep f elems} end
  | expandDec _ (DecSignature {signature_, elems}) = let
    fun f {eq, sigexp} = {eq = eq, sigexp = expandSigExp sigexp}
    fun g {id, bind} = {id = id, bind = Option.map f bind}
    in DecSignature {signature_ = signature_, elems = mapSep g elems} end
  | expandDec _ (DecInclude {include_, sigexps}) =
    DecInclude {include_ = include_, sigexps = map expandSigExp sigexps}
  | expandDec _ (dec as Sharing _) = dec
  | expandDec _ (DecFunctor {functor_, elems}) = let
    fun f {id, lparen, funarg, rparen, constraint, bind} = let
      val funarg = expandFunArg funarg
      val bind = Option.map (fn {eq, strexp} => {eq = eq, strexp = expandStrExp strexp}) bind
      in {id = id, lparen = lparen, funarg = funarg,
          rparen = rparen, constraint = constraint, bind = bind} end
    in DecFunctor {functor_ = functor_, elems = mapSep f elems} end
  | expandDec top (dec as DecExp e) = let
    val p = expStart e
    val dec' = valPat p (if top then mkIdent (p, "it") else Wild p) (expandExp false e)
    in DecExpansion {orig = dec, result = [dec']} end

  | expandDec _ (dec as HOLLinePragmaWith _) = DecExpansion {orig = dec, result = []}
  | expandDec _ (dec as HOLFilePragmaWith _) = DecExpansion {orig = dec, result = []}
  | expandDec _ (dec as HOLTheory {theory_, id, attrs, elems, ...}) = let
    val bare = ref false
    val loadedRules = ref false
    val libBasicProvers = ref false
    val _ = app (fn
        {key = (_, "bare"), bind = NONE} => bare := true
      | {key = (_, "loaded_rules"), bind = NONE} => loadedRules := true
      | {key = (_, "no_sig_docs"), bind = NONE} => ()  (* considered in HOLTheoryEnd *)
      | {key = (p, s), ...} => parseError (p, p + size s) "unknown theory attribute"
      ) (case attrs of NONE => [] | SOME v => #args (#attrs v))
    (* An empty name is a header mid-keystroke; the parser has already
       reported `expected identifier` for it, and `new_theory ""` would
       only add a kernel exception saying the same thing less clearly. *)
    val named = #2 id <> ""
    (* The file name is the authority on a script's theory name: Holmake
       derives the products it demands from the file (`fooScript.sml`
       must yield `fooTheory.*`), so a header naming a different theory
       builds something nobody asked for.  Reporting it here serves both
       consumers -- the editor squiggles the name as it is typed, and a
       batch build stops at the header rather than at a missing
       product. *)
    val _ =
      if not named then ()
      else case scriptStem (#file (fileline theory_)) of
          NONE => ()
        | SOME (stem, base) =>
          if stem = #2 id then ()
          else parseError (idSpan id)
                 ("theory name \"" ^ #2 id ^ "\" does not match file \"" ^
                  base ^ "\"")
    val grammar = ref (if !bare then [] else [mkString (theory_, "hol")])
    val ancestors = ref []
    val libs = ref []
    fun finish (NONE, acc) = acc
      | finish (SOME (false, ns), acc) = mkSemi (DecOpen {open_ = theory_, elems = rev ns} :: acc)
      | finish (SOME (true, ns), acc) = let
        val dec = DecOpen {open_ = theory_, elems = rev ns}
        val stop = decStop dec
        in
          mkSemi (DecLocal {
            local_ = theory_, dec1 = [dec],
            in_ = SOME stop, dec2 = [], end_ = SOME stop, stop = stop} :: acc)
        end
    fun push b x (NONE, acc) = (SOME (b, [x]), acc)
      | push b x (p as (SOME (b2, ns), acc)) =
        if b = b2 then (SOME (b2, x :: ns), acc) else (SOME (b, [x]), finish p)
    fun process [] acc = finish acc
      | process (HOLAncestors {attrs, elems, ...} :: ls) acc = processList true attrs elems ls acc
      | process (HOLLibs {attrs, elems, ...} :: ls) acc = processList false attrs elems ls acc
    and processList _ _ [] ls acc = process ls acc
      | processList isThy header_attrs ({id, attrs} :: thys) ls acc = let
        val aliases = ref []
        val qualified = ref false
        val ignoreGrammar = ref false
        (* Process attributes on header *)
        val _ = app (fn x => case (x, isThy) of
            ({key = (_, "qualified"), bind = NONE}, _) => qualified := true
          | ({key = (_, "ignore_grammar"), bind = NONE}, true) => ignoreGrammar := true
          | ({key = (p, s), ...}, _) => parseError (p, p + size s) "unknown header attribute"
          ) (case header_attrs of NONE => [] | SOME v => #args (#attrs v))
        (* Process attributes on theory/library *)
        val _ = app (fn x => case (x, isThy) of
            ({key = (_, "alias"), bind = SOME {vals = [tgt], ...}}, _) => aliases := tgt :: !aliases
          | ({key = (_, "qualified"), bind = NONE}, _) => qualified := true
          | ({key = (_, "ignore_grammar"), bind = NONE}, true) => ignoreGrammar := true
          | ({key = (p, s), ...}, _) => parseError (p, p + size s) "unknown header attribute"
          ) (case attrs of NONE => [] | SOME v => #args (#attrs v))
        val _ = if not isThy andalso #2 id = "BasicProvers" then
                  libBasicProvers := true
                else ()
        val id' = if isThy then (#1 id, #2 id ^ "Theory") else id
        val acc = push (!qualified) id' acc
        val _ =
          if isThy andalso not (!ignoreGrammar) then grammar := mkString id :: !grammar else ()
        val declared = if isThy then ancestors else libs
        val _ = declared := mkString id :: !declared
        val acc = foldl (fn (tgt, acc) => let
          val stop = idStop tgt
          val s = {id = tgt, constraint = NONE, bind = SOME {eq = stop, strexp = StrIdent id'}}
          val elems = {args = [s], seps = [], stop = stop}
          val d = DecStructure {structure_ = #1 tgt, elems = elems}
          in (NONE, d :: finish acc) end) acc (rev (!aliases))
        in processList isThy header_attrs thys ls acc end
    val lhs = if !bare then NONE else SOME (false,
      map (fn s => (theory_, s)) ["Parse", "bossLib", "boolLib", "HolKernel", "holTheory"])
    val acc = []
    val acc = if quietOpen then
      case process elems (lhs, []) of
        [] => acc
      | decs => let
        val unit = Unit {left = theory_, right = theory_}
        fun f x acc = mkSemi (valWild theory_ (App (mkIdent (theory_, x), unit)) :: acc)
        val acc = mkSemi (decs @ f "HOL_Interactive.start_open" acc)
        in f "HOL_Interactive.end_open" acc end
    else process elems (lhs, acc)
    val _ = srwShimOK := (not (!bare) orelse !libBasicProvers)
    val _ = caseEqShimOK := (#2 id <> "bool")
    val _ = terminationInds := []
    (* The `open`s above still stand when the name is missing: they are
       what the editor's completion and hovers read, and they already ran
       ahead of `new_theory` before this guard existed.  What is dropped
       is the pair that needs a theory to act on -- `set_grammar_ancestry`
       included, which would otherwise rewrite the grammar of whichever
       segment happened to be current. *)
    val acc = if not named then acc else
      valWild theory_ (App (mkIdent (theory_, "Theory.new_theory"),
                            mkString id)) :: acc
    fun call f args = valWild theory_ (mkApp (mkIdent (theory_, f)) args)
    val declaredAncestors = mkList (theory_, rev (!ancestors))
    val acc = if !bare orelse not named then acc else
      call "DeclaredTables.record_ancestors" [declaredAncestors] ::
      call "Parse.set_grammar_ancestry" [mkList (theory_, rev (!grammar))] ::
      acc
    val acc = if !bare orelse not named orelse !loadedRules then acc else
      call "DeclaredTables.set_from_declarations"
        [declaredAncestors, mkList (theory_, rev (!libs))] :: acc
    in DecExpansion {orig = dec, result = rev acc} end
  | expandDec _ (dec as HOLTheoryEnd {theory_, noSigDocs, ...}) = let
    val unit = Unit {left = theory_, right = theory_}
    val e = App (mkIdent (theory_, "Theory.export_theory"), unit)
    val e = if not noSigDocs then e else let
      val set_trace = mkIdent (theory_, "HOLFlags.set_trace")
      val include_docs = mkString (theory_, "TheoryPP.include_html_docs")
      val zero = mkInt (theory_, 0)
      val exclude_docs = mkApp set_trace [include_docs, zero]
      in Infix {left = exclude_docs, id = (theory_, "before"), right = e} end
    in DecExpansion {orig = dec, result = [valWild theory_ e]} end
  | expandDec _ (dec as HOLDefinition {
      definition_, id, attrs = _, colon = _, quote = _,
      termination, end_ = NONE, stop = _}) = let
    (* Skip `TotalDefn.qDefine` wrapping so wide type errors from a
       partial body don't fire; still bind the SML name to a `thm`
       placeholder so downstream references type-check. *)
    val bind = valPat definition_ (mkIdent id)
                 (mkIdent (definition_, "boolTheory.TRUTH"))
    val extra = case termination of
        NONE => []
      | SOME {tac = ExpEmpty _, ...} => []
      | SOME {tac, ...} => [valWild definition_ (expandExp false tac)]
    in DecExpansion {orig = dec, result = bind :: extra} end
  | expandDec _ (dec as HOLDefinition {
      definition_, id as (_, name), attrs, colon = _, quote, termination, end_ = _, stop}) = let
    val indThm = ref NONE
    val _ = app (fn
        {key = (p, s as "induction"), bind} =>
        (case bind of
          SOME {vals = [tgt], ...} => indThm := SOME tgt
        | _ => parseError (p, p + size s) "unexpected arguments to [induction] attribute")
      | _ => ()
      ) (case attrs of NONE => [] | SOME v => #args (#attrs v))
    val indThm = case !indThm of
      SOME s => s
    | NONE => (#1 id,
      if String.isSuffix "_def" name then
        String.extract (name, 0, SOME (size name - 4)) ^ "_ind"
      else if String.isSuffix "_DEF" name then
        String.extract (name, 0, SOME (size name - 4)) ^ "_IND"
      else name ^ "_ind")
    val _ = if Option.isSome termination then
              terminationInds := (name, indThm) :: !terminationInds
            else ()
    val fileline = fileline (#1 id)
    val e = mkLocString' (definition_, "TotalDefn.located_qDefine")
                         fileline
    val e = App (e, mkNameAttrs mkKval id attrs)
    val e = App (e, expandQuote definition_ stop quote)
    (* Anchor the synthetic `NONE` past the body so the enclosing
       App's expStop covers the quotation.  Otherwise
       `mkIdent(definition_, "NONE")` at the `Definition` keyword
       position gives the outer App span (definition_, definition_+4)
       and the body's PQuote node — structurally inside this App —
       becomes unreachable via builtNavigateTo.

       For the `SOME tac` case there's nothing to fix: `tac`'s own
       expStop naturally extends past the body, so keep `SOME` at
       `definition_` to preserve input→output line correspondence
       for the tac's SML (moving it to `stop` would push the whole
       `( SOME <tac> )` onto the `End` input line even though the
       tac lives on an earlier line). *)
    val e = App (e, case termination of
      NONE => mkIdent (stop, "NONE")
    | SOME {tac, ...} => App (mkIdent (definition_, "SOME"), expandExp false tac))
    val e = App (e, mkSnapshot (expStop e))
    val dec' = magicBind indThm [valPat definition_ (mkIdent id) e]
    in DecExpansion {orig = dec, result = rev dec'} end
  | expandDec _ (dec as HOLDatatype {datatype_, quote, stop, ...}) = let
    val e = App (mkIdent (datatype_, "Datatype.Datatype"),
                 expandQuote datatype_ stop quote)
    in DecExpansion {orig = dec, result = [valWild datatype_ e]} end
  | expandDec _ (dec as HOLQuoteDecl {quote_, id, bind, colon = _, quote, end_ = _, stop}) = let
    val (pat, e) = case bind of
      NONE => (Wild (#1 id), mkIdent id)
    | SOME {exp, ...} => (mkIdent id, expandExp false exp)
    val dec' = valPat quote_ pat (App (e, expandQuote quote_ stop quote))
    in DecExpansion {orig = dec, result = [dec']} end
  | expandDec _ (dec as HOLInductiveDecl {co, inductive_, id = (id, stem), quote, ...}) = let
    val (entryPoint, indSuffix) =
      if co then ("CoIndDefLib.xHol_coreln", "_coind") else ("IndDefLib.xHol_reln", "_ind")
    fun mkQ s = App (mkIdent (inductive_, "QUOTE"), mkString (inductive_, s))
    val frag = mkQ ") /\\ ("
    fun mk l = frag :: expandQuoteCore inductive_ (rev l)
    fun split olab l [] (qs, labs) = (rev (mk l :: qs), rev (olab :: labs))
      | split olab l (DefinitionLabel lab :: r) (qs, labs) =
        if case olab of
            NONE => List.all
            (fn QuoteLiteral (_, value) => isOnlyComments (Substring.full value) | _ => false) l
          | _ => false
        then split (SOME lab) [] r (qs, labs)
        else split (SOME lab) [] r (mk l :: qs, olab :: labs)
      | split olab l (d :: r) qs = split olab (d :: l) r qs
    val (quotes, conjs) = split NONE [] quote ([], [])
    (* Give the synthesised quote-list a body-precise span and wrap
       in ExpExpansion(HOLQuote, ...) so the LSP annotator adds
       PQuote to the body — same trick as `expandQuote` for the
       other HOL* declarations.  Without this, mkList's default
       left=stop=inductive_ yields a zero-width span and body
       hovers fall through to the SML tree walk. *)
    val (bodyStart, bodyEnd) = case quote of
        [] => (inductive_, inductive_)
      | _ => (qdStart (hd quote), qdStop (List.last quote))
    val elems = {args = mkQ "(" :: tl (List.concat quotes) @ [mkQ ")"],
                 seps = [], stop = bodyEnd}
    val quoteList = List {left = bodyStart, elems = elems,
                          right = NONE, stop = bodyEnd}
    val quoteOrig = HOLQuote {head = (bodyStart, ""), quote = quote,
                              end_tok = NONE, stop = bodyEnd}
    val quote = ExpExpansion {orig = quoteOrig, result = quoteList}
    fun mkStem x = (id, stem ^ x)
    val pat = mkTuple (inductive_, map (mkIdent o mkStem) ["_rules", indSuffix, "_cases"])
    val e = App (App (mkIdent (inductive_, entryPoint), mkString (id, stem)), quote)
    val e = App (e, mkSnapshot (expStop e))
    val acc = magicBind (mkStem "_strongind") [valPat inductive_ pat e]
    fun mkExtra _ [] acc = acc
      | mkExtra i (SOME {label = SOME (HOLLabel {tilde_, id}), attrs, ...} :: conjs) acc = let
        val name = case tilde_ of NONE => id | SOME p => (p, stem ^ "_" ^ #2 id)
        val proof = mkHandleHolErr (inductive_,
          App (App (mkIdent (inductive_, "Drule.cj"), mkInt (inductive_, i)),
            mkIdent (mkStem "_rules")))
        val args = mkTuple (inductive_, [mkNameAttrs #2 name attrs, proof])
        val fileline = fileline (#1 name)
        val e = mkLocString (inductive_, "boolLib.save_thm", "boolLib.save_thm_at") fileline
        in mkExtra (i+1) conjs (valPat inductive_ (mkIdent name) (App (e, args)) :: acc) end
      | mkExtra i (_ :: conjs) acc = mkExtra (i+1) conjs acc
    in DecExpansion {orig = dec, result = rev (mkExtra 1 conjs acc)} end
  | expandDec _ (dec as HOLType {overload, type_, id, attrs, bind}) = let
    val inferior = ref false
    val local_ = ref false
    val pp = ref false
    val by_nametype = ref false
    fun f true (_, "inferior") = inferior := true
      | f _ (_, "local") = local_ := true
      | f false (_, "pp") = pp := true
      | f true (_, "by_nametype") = by_nametype := true
      | f _ (p, sk) = parseError (p, p + size sk) ("unexpected attribute '"^sk^"'")
    val _ = Option.app (app (f overload) o #args o #attrs) attrs
    val name = "Parse." ^
      (if !local_ then "temp_" else "") ^
      (if overload then
        (if !inferior then "inferior_" else "") ^
        "overload_on" ^
        (if !by_nametype then "_by_nametype" else "")
       else "type_abbrev" ^ (if !pp then "_pp" else ""))
    val id = case id of QuotedId s => StringConstant s | UnquotedId s => mkString s
    val rhs = case bind of
      NONE => mkFail (type_, "Type/Overload missing body")
    | SOME {exp, ...} => expandExp false exp
    val args = mkTupleTo (type_, expStop rhs, [id, rhs])
    val dec' = valWild type_ (App (mkIdent (type_, name), args))
    in DecExpansion {orig = dec, result = [dec']} end
  | expandDec _ (dec as HOLSimpleThm {triv, theorem_, id, attrs, bind}) = let
    val fileline = fileline (#1 id)
    val e = mkLocString (theorem_, "boolLib.save_thm", "boolLib.save_thm_at") fileline
    val nameAttrs = mkNameAttrs mkKval id (withLocalAttrs theorem_ triv attrs)
    val rhs = case bind of
      NONE => mkFail (theorem_, "Theorem missing body")
    | SOME {exp, ...} => expandExp false exp
    val args = mkTupleTo (theorem_, expStop rhs, [nameAttrs, rhs])
    val dec' = valPat theorem_ (mkIdent id) (App (e, args))
    in DecExpansion {orig = dec, result = [dec']} end
  | expandDec _ (dec as HOLTheoremDecl {
      triv = _, theorem_, id, attrs = _, colon = _, quote = _,
      proof_, tac, qed_ = NONE, stop = _}) = let
    (* Skip `Q.store_thm` wrapping so a not-yet-`tactic` tac (e.g.
       `Induct_on` still waiting for its argument) doesn't surface
       as a wide wrapping-type error; standalone-compile the tac
       to still catch real SML bugs inside it. *)
    val bind = valPat theorem_ (mkIdent id)
                 (mkIdent (theorem_, "boolTheory.TRUTH"))
    val extra = case (proof_, tac) of
        (NONE, _) => []
      | (SOME _, ExpEmpty _) => []
      | (SOME _, _) => [valWild theorem_ (expandExp false tac)]
    in DecExpansion {orig = dec, result = bind :: extra} end
  (* `Theorem name: ... QED' with no `Proof' between them -- deleted,
     or merely indented, since the parser only stops a statement
     quotation at a `Proof' in column 0.  What it hands us then is a
     quotation holding the statement *and* the tactic text, and a `tac'
     that is empty.  Neither can be stored: the quotation does not
     parse as a term, and `wrapTac' on an empty tactic builds
     `fn g => () g', whose "Function: () : unit, Argument: g" type
     error describes synthesised code and tells the reader nothing
     about their file.

     So bind the name and stop, exactly as the still-being-typed case
     above does and for the same reason: without a binding every later
     use of the theorem reports it undeclared, and a block the user is
     in the middle of repairing takes the rest of the file down with
     it.  The parse error on the `QED' is what says what is wrong. *)
  | expandDec _ (dec as HOLTheoremDecl {
      triv = _, theorem_, id, attrs = _, colon = _, quote = _,
      proof_ = NONE, tac = _, qed_ = _, stop = _}) =
    DecExpansion {orig = dec,
                  result = [valPat theorem_ (mkIdent id)
                              (mkIdent (theorem_, "boolTheory.TRUTH"))]}
  | expandDec _ (dec as HOLTheoremDecl {
      triv, theorem_, id,
      attrs, colon = _, quote, proof_, tac, qed_ = _, stop}) = let
    val fileline = fileline (#1 id)
    val nameAttrs = mkNameAttrs mkKval id (withLocalAttrs theorem_ triv attrs)
    (* Anchor the synthetic quote and tac args at DISTINCT source
       positions so their spans don't overlap.  If they both start at
       theorem_ and both extend past the tactic identifiers, the
       navigator's `findChild` (which picks the FIRST covering child)
       resolves cursor hovers inside Proof-QED to the quote arg and
       reports its `term frag list` SML type instead of descending
       into the tac.  Use the `Proof` keyword position (if present) as
       the boundary; else fall back to the tac's own start. *)
    val tacAnchor = case proof_ of
        SOME {proof_ = p, ...} => p
      | NONE => expStart tac
    val quote = expandQuote theorem_ tacAnchor quote
    val tac = wrapTac (tacAnchor, expandExp false tac)
    (* the Proof attributes are applied to the context in the enclosing
       local, AND wrapped round the tactic: the context reaches readers
       that look there, but a separately-compiled library calling
       srw_ss() reads the ambient simpset, which only the window covers *)
    val kvs = case proof_ of SOME {attrs, ...} => proofKvals attrs | NONE => []
    val tac = doProofKvals tacAnchor kvs tac
    val e = mkLocString' (theorem_, "Q.store_thm_at") fileline
    (* Give the synthetic tuple a real stop so the resulting Built
       parent covers its children.  Anchored at theorem_ at both ends,
       as mkTuple would leave it, it is a zero-width parent over tac's
       identifiers, blocking hover-navigation inside Proof-QED. *)
    val e = App (e, mkTupleTo (theorem_, expStop tac, [nameAttrs, quote, tac]))
    val e = App (e, mkIdent (expStop e, "HOLctxt"))
    val body = valPat theorem_ (mkIdent id) e
    in DecExpansion {orig = dec, result = [
         ctxtLocal {anchor = theorem_, stop = stop, kvs = kvs, body = body}]}
    end
  | expandDec _ (dec as HOLResume {resume_, id, attrs, tac, ...}) = let
    val (label, rest) = case (case attrs of NONE => [] | SOME v => #args (#attrs v)) of
      {key, bind = NONE} :: rest => (key, rest)
    | rest => ((#1 id, ""), rest)
    val subname = pluck (fn {key = (_, "smlname"), ...} => true | _ => false) rest
    val (subname, rest) = case subname of
      NONE =>  (* no smlname attr - return original rest *)
      (Wild (#1 label), rest)
    | SOME ({bind = SOME {vals = [tgt], ...}, ...}, rest) =>  (* ok smlname attr *)
      (mkIdent tgt, rest)
    | SOME ({key = (p, s), ...}, rest)  => (
      (* bad smlname attr: report error, use wildcard and return rest of attributes *)
      parseError (p, p + size s) "unexpected arguments to [smlname] attribute";
      (Wild (#1 label), rest))
    val e = mkIdent (resume_, "markerLib.resume")
    val e = App (e, mkRecord (resume_, [
      mkLabEq (resume_, "label_name", mkString label),
      mkLabEq (resume_, "suspension_name", mkString id)]))
    val e = App (e, doProofKvals resume_ rest
                             (srwWrapTac (resume_, expandExp false tac)))
    val e = App (e, mkSnapshot (expStop e))
    in DecExpansion {orig = dec, result = [valPat resume_ subname e]} end
  | expandDec _ (dec as HOLFinalise {finalise_, id, attrs, ...}) = let
    val fileline = fileline (#1 id)
    val indThm = Option.map (fn (_, (_, ind)) => (#1 id, ind))
                   (List.find (fn (n, _) => n = #2 id) (!terminationInds))
    val e = mkLocString' (finalise_, "markerLib.finalise_suspended_thm")
                         fileline
    val e = App (e, mkNameAttrs mkKval id attrs)
    val dec' = [valPat finalise_ (mkIdent id) e]
    val dec' = case indThm of NONE => dec' | SOME ind => magicBind ind dec'
    in DecExpansion {orig = dec, result = rev dec'} end

  | expandDec _ (dec as DecBad {start, ...}) =
    DecExpansion {orig = dec, result = [valWild start (mkFail (start, "malformed"))]}
  | expandDec top (DecExpansion {orig, result}) =
    DecExpansion {orig = orig, result = map (expandDec top) result}

and expandFunArg (ArgIdent {strid, ty}) = let
    val ty = Option.map (fn {colon, sigexp} => {colon = colon, sigexp = expandSigExp sigexp}) ty
    in ArgIdent {strid = strid, ty = ty} end
  | expandFunArg (ArgSpec spec) = ArgSpec (map (expandDec false) spec)

and expandSigExp (s as SigIdent _) = s
  | expandSigExp (Spec {sig_, spec, end_, stop}) =
    Spec {sig_ = sig_, spec = map (expandDec false) spec, end_ = end_, stop = stop}
  | expandSigExp (WhereType {sigexp, where_, elems}) =
    WhereType {sigexp = expandSigExp sigexp, where_ = where_, elems = elems}

and expandStrExp (s as StrIdent _) = s
  | expandStrExp (StrStruct {struct_, strdec, end_, stop}) =
    StrStruct {struct_ = struct_, strdec = map (expandDec false) strdec, end_ = end_, stop = stop}
  | expandStrExp (StrConstraint {strexp, kind}) =
    StrConstraint {strexp = expandStrExp strexp, kind = kind}
  | expandStrExp (FunAppExp {funid, lparen, strexp, rparen, stop}) =
    FunAppExp {funid = funid, lparen = lparen,
      strexp = expandStrExp strexp, rparen = rparen, stop = stop}
  | expandStrExp (FunAppDec {funid, lparen, strdec, rparen, stop}) =
    FunAppDec {funid = funid, lparen = lparen,
      strdec = map (expandDec false) strdec, rparen = rparen, stop = stop}
  | expandStrExp (StrLetInEnd {let_, strdec, in_, strexp, end_, stop}) =
    StrLetInEnd {let_ = let_, strdec = map (expandDec false) strdec, in_ = in_,
      strexp = expandStrExp strexp, end_ = end_, stop = stop}

in expandDec true end

end;
