open Lib Type PP smpp PPBackEnd testutils

val failcount = ref 0
val _ = diemode := Remember failcount

(* -------------------------------------------------------------------------- *)
(* Test code for terminal styles                                              *)
(* -------------------------------------------------------------------------- *)

val color_name_fw_spaces      = "          ";
fun color_name_fw Black       = "Black     "
  | color_name_fw RedBrown    = "RedBrown  "
  | color_name_fw Green       = "Green     "
  | color_name_fw BrownGreen  = "BrownGreen"
  | color_name_fw DarkBlue    = "DarkBlue  "
  | color_name_fw Purple      = "Purple    "
  | color_name_fw BlueGreen   = "BlueGreen "
  | color_name_fw DarkGrey    = "DarkGrey  "
  | color_name_fw LightGrey   = "LightGrey "
  | color_name_fw OrangeRed   = "OrangeRed "
  | color_name_fw VividGreen  = "VividGreen"
  | color_name_fw Yellow      = "Yellow    "
  | color_name_fw Blue        = "Blue      "
  | color_name_fw PinkPurple  = "PinkPurple"
  | color_name_fw LightBlue   = "LightBlue "
  | color_name_fw White       = "White     ";


val color_list =
  [ Black     , RedBrown   , Green      , BrownGreen,
    DarkBlue  , Purple     , BlueGreen  , DarkGrey,
    LightGrey , OrangeRed  , VividGreen , Yellow,
    Blue      , PinkPurple , LightBlue  , White]

val _ = tprint "Basic vt100 style"
val s = HOLPP.pp_to_string
          70
          (fn s => Parse.mlower
                     (#ustyle vt100_terminal [FG Blue] (smpp.add_string s)))
          "should be blue"
val _ = if s = "\027[0;1;34mshould be blue\027[0m" then OK()
        else die "FAILED!";


fun test_terminal test_bg (terminal:t) =
let
   val {add_string, add_xstring, add_newline, add_break,
        ustyle, ublock, ...} = terminal
   fun add_ann_string (s,ann) = add_xstring {s=s,ann=SOME ann,sz=NONE}

   val fg_styles =
          ((" -            "^color_name_fw_spaces), [])::
     map (fn c =>
          ((" - Foreground "^(color_name_fw c)), [FG c])) color_list
   val bold_fg_styles =
     (map (fn (s, styL) => (" -     "^s, styL)) fg_styles)@
     (map (fn (s, styL) => (" - Bold"^s, Bold::styL)) fg_styles)
   val und_fg_styles =
     (map (fn (s, styL) => ("         "^s, styL)) bold_fg_styles)@
     (map (fn (s, styL) => ("Underline"^s, Underline::styL)) bold_fg_styles)

   val full_styles = if not test_bg then und_fg_styles else
     (flatten (
        (map (fn (s, styL) =>
            ((s^" -            "^color_name_fw_spaces), styL)) und_fg_styles)::
         (map (fn c =>
          map (fn (s, styL) =>
            ((s^" - Background "^(color_name_fw c)), (BG c)::styL)) und_fg_styles)
          color_list)))
   val m =
       ublock INCONSISTENT 0 (
         add_string "Terminal testing" >> add_newline >>
         add_string "================" >> add_newline >> add_newline >>

         add_string "Annotations:" >> add_newline >>
         add_string "------------" >> add_newline >>
         add_ann_string ("Bound variable", BV (bool, fn () => ": bool")) >>
         add_newline >>
         add_ann_string ("Free variable", FV (bool, fn () => ": bool")) >>
         add_newline >>
         add_ann_string ("Type variable", TyV) >>
         add_newline >>
         add_ann_string ("TySyn", TySyn (fn () => "TySyn")) >>
         add_newline >>
         add_ann_string ("TyOp", TyOp (fn () => "TyOp")) >>
         add_newline >>
         add_ann_string ("Const", Const {Name = "test-name", Thy = "test-thy",
                                         Ty = (Type.bool, fn () => "bool")}) >>
         add_newline >>
         add_ann_string ("Note", Note "Some note") >>
         add_newline >>

         add_newline >> add_newline >>

         add_string "Basic styles:" >> add_newline >>
         add_string "-------------" >> add_newline >>
         add_string "default style" >> add_newline >>
         ustyle [Bold] (add_string "Bold") >> add_newline >>
         ustyle [Underline] (add_string "Underline") >> add_newline >>
         mapp (fn c => (
                 add_string "Foreground " >>
                 ustyle [FG c] (add_string (color_name_fw c)) >>
                 add_newline))
              color_list >>
         mapp (fn c => (
                add_string "Background " >>
                ustyle [BG c] (add_string (color_name_fw c)) >>
                add_newline)) color_list >>
         add_newline >> add_newline >>

         (if test_bg then
            add_string "All style combinations:" >> add_newline >>
            add_string "------------------------" >> add_newline
          else
            add_string "All style combinations (without background color):" >>
            add_newline >>
            add_string "--------------------------------------------------" >>
            add_newline) >>
         mapp (fn (s, styL) => ustyle styL (add_string s) >> add_newline)
              full_styles >>
         add_newline >> add_newline
       )
in
  HOLPP.prettyPrint (TextIO.print, 75) (Parse.mlower m)
end;


val _ = print "raw terminal\n";
val _ = print "============\n\n";
val _ = test_terminal false (PPBackEnd.raw_terminal);

val _ = print "emacs terminal\n";
val _ = print "==============\n\n";
val _ = test_terminal false (PPBackEnd.emacs_terminal);

val _ = print "vt100 terminal\n";
val _ = print "==============\n\n";
val _ = test_terminal false (PPBackEnd.vt100_terminal);

(* `lsp_terminal` says in data what the others say in colour, for a
   consumer that wants to act on it rather than look at it.  Two things
   have to hold: the annotations come back intact, and the text does
   too -- the markers carrying them are added at zero width, so the
   layout must be the one `raw_terminal` would have produced. *)
local
  (* the printing functions belong to the backend, so the value has to
     be built with the one it is going to be rendered by *)
  fun build (terminal : t) = let
    val {add_string, add_xstring, ublock, ...} = terminal
    fun ann (s, a) = add_xstring {s = s, ann = SOME a, sz = NONE}
  in
    ublock PP.INCONSISTENT 0 (
      add_string "a " >>
      ann ("x", FV (Type.bool, fn () => "x :bool")) >>
      add_string " " >>
      ann ("/\\", Const {Name = "/\\", Thy = "bool",
                         Ty = (Type.bool, fn () => "bool -> bool")}) >>
      add_string " b")
  end
  fun render t = Lib.with_flag (Parse.current_backend, t)
                   (HOLPP.pp_to_string 70 (fn () => Parse.mlower (build t))) ()
in
val _ = tprint "lsp_terminal segments carry the annotations"
val _ =
    let
      val segs = PPBackEnd.lsp_segments (render PPBackEnd.lsp_terminal)
      fun find k = List.find (fn {kind, ...} => kind = k) segs
    in
      case (find "fv", find "const") of
          (SOME fv, SOME co) =>
            if #text fv = "x" andalso #ty fv = "x :bool" andalso
               #text co = "/\\" andalso #name co = "bool$/\\" andalso
               #ty co = "bool -> bool"
            then OK()
            else die ("got " ^ #ty fv ^ " / " ^ #name co ^ " : " ^ #ty co)
        | _ => die "no annotated segments"
    end

val _ = tprint "lsp_terminal leaves the text alone"
val _ =
    let
      val segs = PPBackEnd.lsp_segments (render PPBackEnd.lsp_terminal)
      val rejoined = String.concat (List.map #text segs)
      val plain = render PPBackEnd.raw_terminal
    in
      if rejoined = plain then OK()
      else die ("rejoined " ^ String.toString rejoined ^
                " but raw gives " ^ String.toString plain)
    end
end



(* ----------------------------------------------------------------------
    Tests of the base lexer
   ---------------------------------------------------------------------- *)

val _ = print "** Testing basic lexing functionality\n\n"
open base_tokens

exception InternalDie of string
fun idie s = raise InternalDie s

fun quoteToString [QUOTE s] = "`"^s^"`"
  | quoteToString _ = idie "Bad test quotation"

fun test (q, slist) = let
  val _ = tprint ("Testing " ^ quoteToString q)
  fun prs s = "\"" ^ String.toString s ^ "\""
  fun prsl sl = "[" ^ String.concatWith ", " (map prs sl) ^ "]"
in
  require_msg (check_result (equal slist)) prsl
              (map (base_tokens.toString o #1) o qbuf.lex_to_toklist) q
end handle InternalDie s => die s

val _ = app test [(`abc`, ["abc"]),
                  (`12`, ["12"]),
                  (`3.0`, ["3.0"]),
                  (`3.00`, ["3.00"]),
                  (`0xab`, ["171"]),
                  (`12.1`, ["12.1"]),
                  (`12.01`, ["12.01"]),
                  (`12.010`, ["12.010"]),
                  (`(`, ["("]),
                  (`a(a`, ["a(a"]),
                  (`x+y`, ["x+y"]),
                  (`x +y`, ["x", "+y"]),
                  (`x ++ y`, ["x", "++", "y"]),
                  (`x (* *)y`, ["x", "y"]),
                  (`x(**)y`, ["x", "y"]),
                  (`+(**)y`, ["+", "y"]),
                  (`((*x*)`, ["("]),
                  (`+(%*%((*"*)-*foo`,["+(%*%(", "-*foo"]),
                  (`"(*"`, ["BTStrL(\",\"(*\")"]),
                  (`foo$bar`, ["foo$bar"]),
                  (`+foo$bar`, ["+", "foo$bar"]),
                  (`+foo$bar+`, ["+", "foo$bar", "+"])
                 ]

(* tests of the term lexer *)
local
  open term_tokens
  fun prtoks l =
      "["^ String.concatWith ", " (map (toString (fn _ => "()")) l) ^ "]"
  val testf = lextest ["--b->", "=β=>₁", "(<", ">)", "-->"]

fun test (s, toklist : unit term_token list) = let
  val _ = tprint ("Term token testing " ^ Lib.quote (String.toString s))
in
  require_msg (check_result (equal toklist)) prtoks testf s
end

fun failtest (s, substring) =
    let
      fun pr s = "Testing failing lex of " ^ Lib.quote (String.toString s)
      fun check substring (LEX_ERR(s, _)) =
            String.isSubstring substring s
        | check _ _ = false
    in
      shouldfail {testfn = testf, printresult = prtoks, printarg = pr,
                  checkexn = check substring}
                 s
    end

val ai = Arbnum.fromInt
fun snum i = Numeral(ai i, NONE)
fun stdstr s = StrLit{ldelim = "\"", contents = s}
fun charstr s = StrLit{ldelim = "#\"", contents = s}
fun guillstr s = StrLit{ldelim = "«", contents = s}
fun sguillstr s = StrLit{ldelim = "‹", contents = s}
in
val _ = app (ignore o test) [
      ("abc", [Ident "abc"]),
      ("’", [Ident "\226\128\153"]),
      ("\"\\172\"", [stdstr "\172"]),
      ("#\"c\"", [charstr "c"]),
      ("f#\"c\"", [Ident "f", charstr "c"]),
      ("f(#\"c\"", [Ident "f", Ident "(", charstr "c"]),
      ("(\"ab\\172\"++z)",
       [Ident "(", stdstr "ab\172", Ident "++", Ident "z", Ident ")"]),
      ("f\"ab\\172x\"++", [Ident "f", stdstr "ab\172x", Ident "++"]),
      ("+\"ab\\172\"++", [Ident "+", stdstr "ab\172", Ident "++"]),
      ("$+\"ab\\172\"++", [Ident "$+", stdstr "ab\172", Ident "++"]),
      ("12", [snum 12]),
      ("-12", [Ident "-", snum 12]),
      ("((-12", [Ident "(", Ident "(", Ident "-", snum 12]),
      ("0a", [Numeral(ai 0, SOME #"a")]),
      ("0", [snum 0]),
      ("(0xF", [Ident "(", snum 15]),
      ("01", [snum 1]),
      ("1.2", [Fraction{wholepart = ai 1, fracpart = ai 2, places = 1}]),
      ("-1.2", [Ident "-",
                Fraction{wholepart = ai 1, fracpart = ai 2, places = 1}]),
      ("~1.2", [Ident "~",
                Fraction{wholepart = ai 1, fracpart = ai 2, places = 1}]),
      ("(2n*e", [Ident "(", Numeral (ai 2, SOME #"n"), Ident "*", Ident "e"]),
      ("2_001", [snum 2001]),
      ("2.000_023", [Fraction{wholepart = ai 2, places = 6, fracpart = ai 23}]),
      ("(", [Ident "("]),
      (".", [Ident "."]),
      ("0.", [snum 0, Ident "."]),
      ("a0.", [Ident "a0", Ident "."]),
      ("-0.", [Ident "-", snum 0, Ident "."]),
      ("{2.3",
       [Ident "{", Fraction{wholepart = ai 2, places = 1, fracpart = ai 3}]),
      ("(a+1", [Ident "(", Ident"a", Ident"+", snum 1]),
      ("a--b->c", [Ident "a", Ident"--b->", Ident"c"]),
      ("(+)", [Ident "(", Ident "+", Ident ")"]),
      ("$ $$ $$$ $+ $if $a",
       [Ident "$", Ident "$$", Ident "$$$", Ident "$+", Ident "$if",
        Ident "$a"]),
      ("thy$id", [QIdent("thy", "id")]),
      ("(thy$id", [Ident "(", QIdent("thy", "id")]),
      ("(thy$id +", [Ident "(", QIdent("thy", "id"), Ident "+"]),
      ("(thy$id+", [Ident "(", QIdent("thy", "id"), Ident "+"]),
      ("+thy$id", [Ident "+", QIdent("thy", "id")]),
      ("thy$0", [QIdent("thy", "0")]),
      ("(thy$id\"foo\"", [Ident "(", QIdent ("thy", "id"), stdstr "foo"]),
      ("(thy$id#\"f\"", [Ident "(", QIdent ("thy", "id"), charstr "f"]),
      ("(thy$id«foo b»", [Ident "(", QIdent ("thy", "id"), guillstr "foo b"]),
      ("x+« f»", [Ident "x", Ident "+", guillstr " f"]),
      ("(thy$id‹foo b›", [Ident "(", QIdent ("thy", "id"), sguillstr "foo b"]),
      ("x+‹ f›", [Ident "x", Ident "+", sguillstr " f"]),
      ("foo$bar<foo$baz", [QIdent ("foo", "bar"), Ident "<",
                           QIdent ("foo", "baz")]),
      ("(bool$/\\", [Ident "(", QIdent ("bool", "/\\")]),
      ("*foo$bar<foo$baz", [Ident "*", QIdent ("foo", "bar"), Ident "<",
                            QIdent ("foo", "baz")]),
      ("nm_sub$id", [QIdent ("nm_sub", "id")]),
      ("+nm$id\"bar\"", [Ident "+", QIdent ("nm", "id"), stdstr "bar"]),
      ("+nm$id\"\"", [Ident "+", QIdent ("nm", "id"), stdstr ""]),
      ("nm$**", [QIdent("nm", "**")]),
      ("$+a", [Ident "$+", Ident "a"]),
      ("$==>", [Ident "$==>"]),
      ("bool$~", [QIdent("bool", "~")]),
      ("$~", [Ident "$~"]),
      ("$¬", [Ident "$¬"]),
      ("(<a+b>)", [Ident "(<", Ident "a", Ident "+", Ident "b", Ident ">)"]),
      ("f(<a+b>)", [Ident "f", Ident "(<", Ident "a", Ident "+", Ident "b",
                    Ident ">)"]),
      ("+(<a+b>)", [Ident "+", Ident "(<", Ident "a", Ident "+", Ident "b",
                    Ident ">)"]),
      ("((<a+b>)", [Ident "(", Ident "(<", Ident "a", Ident "+", Ident "b",
                    Ident ">)"]),
      ("::_", [Ident "::", Ident "_"]),             (* case pattern with CONS *)
      ("=\"\"", [Ident "=", stdstr ""]),                (* e.g., stringScript *)
      ("$-->", [Ident "$-->"]),                       (* e.g., quotientScript *)
      ("$var$(ab)", [Ident "ab"]),
      ("$var$(ab\\nc)", [Ident "ab\nc"]),
      ("$var$(ab\\nc\\))", [Ident "ab\nc)"]),
      ("$var$(% foo )", [Ident "% foo "]),
      ("$var$(% foo* )", [Ident "% foo* "]),
      ("$var$(% foo*\\z)", [Ident "% foo*"]),
      ("$var$(((foo)", [Ident "((foo"]),
      ("$var$(foo\"bar)", [Ident "foo\"bar"]),
      ("$var$(foo\\172bar)", [Ident "foo\172bar"]),
      ("($var$(foo\"bar)", [Ident "(", Ident "foo\"bar"]),
      ("$$var$(foo\"bar)", [Ident "$foo\"bar"]),
      ("(')", [Ident "(", Ident "'", Ident ")"]),   (* e.g., finite_mapScript *)
      ("λx.x", [Ident "λ", Ident "x", Ident ".", Ident "x"]),
      ("x'0,y)", [Ident "x'0", Ident ",", Ident "y", Ident ")"]),
      ("x'0)", [Ident "x'0", Ident ")"]),
      ("(x'0)", [Ident "(", Ident "x'0", Ident ")"]),
      ("x'²,y)", [Ident "x'", Ident "²", Ident ",", Ident "y", Ident ")"]),
      ("x'", [Ident "x'"]),
      ("x''", [Ident "x''"]),
      ("x'3'", [Ident "x'''"]),
      ("xa'3'a'", [Ident "xa'3'a'"]),
      ("x'⁴'", [Ident "x''''"]),
      ("map:=λh.", [Ident "map", Ident ":=", Ident "λ", Ident "h", Ident "."]),
      ("map:=\\h.", [Ident "map", Ident ":=\\", Ident "h", Ident "."])
    ]
val _ = List.app (ignore o failtest) [
      ("thy$$$", "qualified ident"),
      ("$var$(ab\n c)", "quoted variable"),
      ("'a", "can't begin with prime"),
      ("thy$1", "qualified ident")
]
end (* local - tests of term lexer *)

(* tests of type lexer *)
val _ = let
  open type_tokens
  fun prtoklist ts =
      "[" ^ String.concatWith ", " (map (token_string (fn _ => "_")) ts) ^ "]"
  fun test (s,toklist) =
      (tprint ("Type-lexing \"" ^ s ^ "\"");
       require_msg (check_result (equal toklist)) prtoklist lextest s)
in
  List.app (ignore o test) [
    ("bool", [TypeIdent "bool"]),
    ("min$bool", [QTypeIdent("min", "bool")]),
    ("α", [TypeVar "α"]),
    ("'a", [TypeVar "'a"]),
    ("bool->'a", [TypeIdent "bool", TypeSymbol "->", TypeVar "'a"]),
    ("min$bool1->min$bool2", [QTypeIdent("min", "bool1"), TypeSymbol "->",
                              QTypeIdent("min", "bool2")]),
    ("(α,bool)fun", [LParen, TypeVar "α", Comma, TypeIdent "bool", RParen,
                     TypeIdent "fun"]),
    ("(foo$ty2,foo$ty2) ty1",
     [LParen, QTypeIdent("foo", "ty2"), Comma, QTypeIdent("foo", "ty2"),
      RParen, TypeIdent"ty1"])
  ]
end (* let - tests of type lexer *)

val g0 = term_grammar.stdhol;

val _ = let
  open term_grammar
  val eq = Term.prim_mk_const {Thy = "min", Name = "="}
  fun add name = fupdate_overload_info (Overload.add_overloading (name, eq))
  fun remove name =
      fupdate_overload_info (#1 o Overload.remove_overloaded_form name)
  val g1 = g0 |> add "~>" |> add "~>?" |> add "plain_name"
  val g2 = remove "~>?" g1
  val g3 = remove "~>" g2
  fun check (g, expected) =
      let
        val a = TermParse.absyn g type_grammar.min_grammar
                                [QUOTE "~>? plain_name"]
        val (f, args) = Absyn.strip_app a
      in
        map Absyn.dest_ident (f :: args) = expected
      end
  val natural = ["~", ">?", "plain_name"]
in
  tprint "Parsing with symbolic and ordinary overload names";
  if List.all check [(g0, natural), (g1, ["~>?", "plain_name"]),
                     (g2, ["~>", "?", "plain_name"]), (g3, natural)]
  then OK() else die "Unexpected parse of ~>? plain_name"
end

fun mTOK s = term_grammar_dtype.RE (HOLgrammars.TOK s)
val mTM = term_grammar_dtype.RE HOLgrammars.TM

local
  open term_grammar term_grammar_dtype
in
val cond_g =
    add_rule {
        term_name   = "COND",
        fixity      = Prefix 70,
        pp_elements = [PPBlock([mTOK "if", BreakSpace(1,2), mTM,
                                BreakSpace(1,0),
                                mTOK "then"], (CONSISTENT, 0)),
                       BreakSpace(1,2), mTM, BreakSpace(1,0),
                       mTOK "else", BreakSpace(1,2)],
        paren_style = OnlyIfNecessary,
        block_style = (AroundEachPhrase, (CONSISTENT, 0))} g0
val let_g =
    add_rule { pp_elements = [mTOK "let",
                              ListForm {
                                 separator = [mTOK ";"],
                                 cons = GrammarSpecials.letcons_special,
                                 nilstr = GrammarSpecials.letnil_special,
                                 block_info = (INCONSISTENT, 0)},
                              mTOK "in"],
               term_name = GrammarSpecials.let_special,
               paren_style = OnlyIfNecessary, fixity = Prefix 8,
               block_style = (AroundEachPhrase, (CONSISTENT, 0))} g0
val lf_g = add_listform g0
            { block_info = (CONSISTENT, 0),
              separator = [mTOK ";", BreakSpace(1,0)],
              leftdelim = [mTOK "["],
              rightdelim= [mTOK "]"],
              nilstr = "NIL", cons = "CONS"}
end;
fun isabsynlist slist a =
  let
    open Absyn
  in
    case slist of
        [] => (case a of IDENT (_, "NIL") => true | _ => false)
      | s1 :: rest =>
        (case a of
             APP(_, APP (_, IDENT(_, "CONS"), IDENT (_, el1)), a_rest) =>
               el1 = s1 andalso isabsynlist rest a_rest
           | _ => false)
  end
val _ = PP.prettyPrint
          (print, 75)
          (Parse.mlower
             (term_grammar.prettyprint_grammar
                (fn g =>fn _ => smpp.add_string "<term>")
                lf_g))

fun parsetest sl =
  let
    val s = "["^String.concatWith ";" sl^"]"
    val _ = tprint ("Parsing "^s)
    val a = TermParse.absyn lf_g type_grammar.min_grammar [QUOTE s]
  in
    if isabsynlist sl a then OK() else die "FAILED!"
  end

val _ = parsetest []
val _ = parsetest (map str (explode "ab"))
val _ = parsetest (map str (explode "abcdef"))

fun find_named_rule nm g =
  let
    open term_grammar_dtype term_grammar
  in
    List.map
      (fn PREFIX (STD_prefix rrs) =>
          List.filter (fn rr => #term_name rr = nm) rrs
      | _ => [])
      (grammar_rules g) |> List.concat
  end;

val _ = tprint "term_grammar.grammar_tokens (LET)"
val _ =
    let val result = term_grammar.grammar_tokens let_g
    in
      if Lib.set_eq result
                    ["\\", "|>", "<|", ")", "(", ".", ":", "updated_by",
                     ":=", "with", "let", "in", ";", "$"]
      then OK()
      else die ("\nFAILED ["^
                String.concatWith "," (map (fn s => "\""^s^"\"") result) ^ "]")
    end;

val _ = tprint "term_grammar.rule_elements (COND)"
val cond_rule = hd (find_named_rule "COND" cond_g)
val cond_rels = term_grammar.rule_elements (#elements cond_rule)
val _ = let
  open HOLgrammars
in
  if cond_rels = [TOK "if", TM, TOK "then", TM, TOK "else"] then OK()
  else die "FAILED"
end;

val _ = tprint "PrecAnalysis.rule_equalities (COND)"
val cond_eqns = PrecAnalysis.rule_equalities cond_rule
val _ = if Lib.set_eq cond_eqns [("if", true, "then"), ("then", true, "else")]
        then OK()
        else die "FAILED";

val _ = tprint "term_grammar.rule_elements (LET)"
val let_rule = hd (find_named_rule GrammarSpecials.let_special let_g)
val let_rels = term_grammar.rule_elements (#elements let_rule)
val _ = let
  open HOLgrammars GrammarSpecials
in
  if let_rels =
     [TOK"let", ListTM{nilstr=letnil_special, cons=letcons_special, sep=";"},
      TOK "in"]
  then OK ()
  else die "FAILED"
end;

fun prlist eqns =
  "[" ^ String.concatWith ", "
         (map (fn (s1,b,s2) => "(\"" ^ s1 ^ "\"," ^ Bool.toString b ^ ",\"" ^
                               s2 ^"\")")
              eqns) ^ "]";

val _ = tprint "PrecAnalysis.rule_equalities (LET)"
val let_eqns = PrecAnalysis.rule_equalities let_rule
val _ = if Lib.set_eq let_eqns
                      [("let", true, ";"), (";", true, ";"), (";", true, "in"),
                       ("let", false, "in"), ("let", true, "in"),
                       (";", false, "in")]
        then OK()
        else die ("FAILED\n  got: "^prlist let_eqns);

val _ = tprint "term_grammar.rules_for (LET)"
val let_rules = term_grammar.rules_for let_g GrammarSpecials.let_special
val _ = if length let_rules = 1 then OK() else die "FAILED"

val lsp1 = {nilstr="lnil",cons="lcons",sep=";"}
val lsp2 = {nilstr="lnil2",cons="lcons2",sep=";;"}
fun check (s1,s2) =
  case (s1,s2) of
      ("let", "in") => SOME lsp1
    | ("in", "end") => SOME lsp2
    | _ => NONE

val f = PrecAnalysis.check_for_listreductions check

open term_grammar_dtype GrammarSpecials
val S = HOLPP.add_string
fun prmsp {nilstr,cons,sep} = "{" ^ nilstr ^ "," ^ cons ^ "," ^ sep ^ "}"
fun prlr (s1,s2,sp) = "(" ^ s1 ^ ", " ^ s2 ^ ", " ^ prmsp sp ^ ")"
fun prlist p l = "[" ^ String.concatWith ", " (map p l) ^ "]"
fun prlrs lrs = prlist prlr lrs
fun prrel (TOK s) = "TOK \""^s^"\""
  | prrel TM = "TM"
  | prrel _ = "<Unexpected rule-element>"
fun prlspi (lsp,i1,i2) =
    "(" ^ prmsp lsp ^ "," ^ Int.toString i1 ^ "," ^ Int.toString i2 ^ ")"
fun prrm_result (rels,lspis) =
    "(" ^ prlist prrel rels ^ ", " ^ prlist prlspi lspis ^ ")"
fun require_msg_eqk v pr f k x = require_msgk (check_result (equal v)) pr f k x
fun require_msg_eq v pr f x = require_msg_eqk v pr f (fn _ => ()) x
fun require_eq v f x = require (check_result (equal v)) f x
fun rmlistrels r i = PrecAnalysis.remove_listrels (Exn.release r) i

fun listredn_test (nm, input, input', expected1, testseq) =
    let
      val _ = tprint ("check_for_listreductions (" ^ nm ^ ")")
      fun kont result =
          (tprint ("remove_listrels (" ^ nm ^ ")");
           require_msg_eq (input', testseq) (S o prrm_result)
                          (rmlistrels result) input)
    in
      require_msg_eqk expected1 (S o prlrs) f kont input
    end
val bare_let = [TOK "let", TM, TOK "in", TM]
val suffix_let = [TM, TOK "let", TM, TOK "in"]

val _ = List.app listredn_test [
      ("1 element prefix", [TOK "let", TM, TOK "in", TM], bare_let,
       [("let", "in", lsp1)], [(lsp1, 0, 1)]),
      ("0 element prefix", [TOK "let", TOK "in", TM], bare_let,
       [("let", "in", lsp1)], [(lsp1, 0, 0)]),
      ("1 element + ; prefix", [TOK "let", TM, TOK ";", TOK "in", TM], bare_let,
       [("let", "in", lsp1)], [(lsp1, 0, 1)]),
      ("2 element prefix", [TOK "let", TM, TOK ";", TM, TOK "in", TM], bare_let,
       [("let", "in", lsp1)], [(lsp1, 0, 2)]),
      ("1 element suffix", [TM, TOK "let", TM, TOK "in"], suffix_let,
       [("let", "in", lsp1)], [(lsp1, 1, 1)]),
      ("2 element suffix", [TM, TOK "let", TM, TOK ";", TM, TOK "in"],
       suffix_let, [("let", "in", lsp1)], [(lsp1,1,2)]),
      ("2 element + ; suffix",
       [TM, TOK "let", TM, TOK ";", TM, TOK ";", TOK "in"],
       suffix_let, [("let", "in", lsp1)], [(lsp1,1,2)]),
      ("0 element suffix", [TM, TOK "let", TOK "in"], suffix_let,
       [("let", "in", lsp1)], [(lsp1, 1, 0)])
    ]

val mk_var = Term.mk_var
val mk_comb = Term.mk_comb
val bool = Type.bool
val alpha = Type.alpha
val CONS_t = mk_var("CONS", bool --> (bool --> bool))
val NIL_t = mk_var("NIL", bool)
fun mk_list00 elty n c tmlist =
  let
    fun recurse ts =
      case ts of
          [] => Term.inst [alpha |-> elty] n
        | x::xs => mk_comb(mk_comb(Term.inst [alpha |-> elty] c, x),
                           recurse xs)
  in
    recurse tmlist
  end

fun mk_list0 elty n c s =
  mk_list00 elty n c (map (fn c => mk_var(str c, elty)) (String.explode s))

val mk_list = mk_list0 bool NIL_t CONS_t;

fun tmprint g =
  PP.pp_to_string 70
      (fn t =>
          Parse.mlower
            (term_pp.pp_term g
                             type_grammar.min_grammar
                             PPBackEnd.raw_terminal
                             t))

fun tpp msg expected g t =
  let
    val _ = tprint msg
    val result = tmprint g t
  in
    if result = expected then OK()
    else die ("\nFAILED - got >" ^ result ^"<")
  end handle e => die ("EXN-FAILED: "^General.exnMessage e)

val _ = tpp "Printing empty list form (var)" "[]" lf_g NIL_t
val _ = tpp "Printing CONS-list form [x] (var)" "[x]" lf_g (mk_list "x")
val _ = tpp "Printing CONS-list form [x;y] (var)" "[x; y]" lf_g (mk_list "xy")

(* ParoundPrec parenthesises a suffix whose argument is printed by a rule
   at the *same* precedence level (HOL issue #486).  Two distinct suffixes
   at one level show the discriminator is precedence, not name -- the case
   ParoundName cannot express. *)
local
  open term_grammar term_grammar_dtype
  fun suffix_rule (nm, tok) =
      add_rule {term_name = nm, fixity = Suffix 920,
                pp_elements = [mTOK tok], paren_style = ParoundPrec,
                block_style = (AroundEachPhrase, (CONSISTENT, 0))}
  val pp_g = g0 |> suffix_rule ("sufA", "@") |> suffix_rule ("sufB", "#")
  val b2b = bool --> bool
  val xt = mk_var("x", bool)
  fun sufA t = mk_comb(mk_var("sufA", b2b), t)
  fun sufB t = mk_comb(mk_var("sufB", b2b), t)
in
(* term_pp keys its printing rules by term name, keeping the list for each
   name newest-first, and picks the first entry that suits the term being
   printed.  Three rules on one name, with the newest not applicable, is
   what distinguishes a sorted insert from one that only looks at the
   head: the head is right either way, so the mistake only shows once the
   head has been filtered out.  boolLib's own grammar has four rules on
   `case_arg'. *)
local
  open term_grammar term_grammar_dtype
  fun mrule_infix prec tok =
      add_rule {term_name = "mrule", fixity = Infix(LEFT, prec),
                pp_elements = [mTOK tok], paren_style = OnlyIfNecessary,
                block_style = (AroundEachPhrase, (HOLPP.CONSISTENT, 0))}
  fun mrule_suffix prec tok =
      add_rule {term_name = "mrule", fixity = Suffix prec,
                pp_elements = [mTOK tok], paren_style = OnlyIfNecessary,
                block_style = (AroundEachPhrase, (HOLPP.CONSISTENT, 0))}
  (* added oldest first, so the timestamps ascend as the precedences
     descend and the three arrive newest-first *)
  val m_g = g0 |> mrule_infix 700 "<A>"
               |> mrule_infix 600 "<B>"
               |> mrule_suffix 500 "<C>"
  val b2b2b = bool --> bool --> bool
  val mv = mk_var("mrule", b2b2b)
  val applied2 = mk_comb(mk_comb(mv, mk_var("x", bool)), mk_var("y", bool))
in
(* the suffix rule is newest but takes one argument, so it is filtered
   out; of the two infix rules left, <B> is the newer and must win *)
val _ = tpp "term_pp: newest *applicable* rule wins" "x<B>y" m_g applied2
end

val _ = tpp "ParoundPrec: lone suffix is unparenthesised at top"
            "x@" pp_g (sufA xt)
val _ = tpp "ParoundPrec: stacked same-name suffix parenthesises inner"
            "(x@)@" pp_g (sufA (sufA xt))
val _ = tpp "ParoundPrec: stacked same-prec suffixes parenthesise inner"
            "(x@)#" pp_g (sufB (sufA xt))
end

val cCONS_t =
    Term.prim_new_const {Thy = "parseSelftest", Name = "CONS"} (bool --> (bool --> bool))
val cNIL_t = Term.prim_new_const {Thy = "parseSelftest", Name = "NIL"} bool
val cmk_list = mk_list0 bool cNIL_t cCONS_t

val _ = tpp "Printing nil (const, no overload)" "parseSelftest$NIL" lf_g cNIL_t

val lfco_g = lf_g |> term_grammar.fupdate_overload_info
                       (Overload.add_overloading ("NIL", cNIL_t))
                  |> term_grammar.fupdate_overload_info
                       (Overload.add_overloading ("CONS", cCONS_t));

val _ = tpp "Printing nil (const, overload)" "[]" lfco_g cNIL_t
val _ = tpp "Printing CONS-list [x] (const, overload)" "[x]"
            lfco_g (cmk_list "x")

(* listform, const, overload, nil overloaded again (as EMPTY is in pred_set) *)
val lfcono_g =
    lfco_g |> term_grammar.fupdate_overload_info
                 (Overload.add_overloading ("altNIL", cNIL_t))

val _ = tpp "Printing nil (const, double-overload)" "[x]" lfcono_g
            (cmk_list "x")

(* Overload.strip_comb stamps, into the fake constant it builds, the
   "original" constant that a print-map pattern stands for.  That is only
   meaningful when the pattern is its head constant applied to exactly its
   own bound variables -- an eta-expansion of that constant.  The test for
   it compared the bound variables against the arguments with
   ListPair.all, which stops at the shorter list, so a pattern carrying an
   argument that is not one of its bound variables passed too, and the
   fake constant claimed to stand for a constant it does not.
   FCNet.label_of indexes the term net on that field. *)
local
  val fone_t = Term.prim_new_const {Thy = "parseSelftest", Name = "fone"}
                                   (bool --> bool)
  val ftwo_t = Term.prim_new_const {Thy = "parseSelftest", Name = "ftwo"}
                                   (bool --> bool --> bool)
  val xv = mk_var("x", bool)
  val yv = mk_var("y", bool)
  fun oi_for term = Overload.add_overloading ("fakeOne", term)
                                             Overload.null_oinfo
  (* add_overloading keys the print map on the body after strip_abs, so
     the lookup term is that body.  Rendered as a string because
     testutils.die returns unit rather than raising, and so cannot stand
     as a branch producing a value. *)
  fun original_of term =
      case Overload.oi_strip_comb (oi_for term)
                                  (#2 (Term.strip_abs term)) of
          NONE => "no match"
        | SOME (f, _) =>
          case GrammarSpecials.dest_fakeconst_name (#1 (Term.dest_var f)) of
              NONE => "not a fake constant"
            | SOME {original = NONE, fake = _} => "NONE"
            | SOME {original = SOME {Thy,Name}, fake = _} =>
              "SOME " ^ Thy ^ "$" ^ Name
in
(* control: \x. fone x really is fone eta-expanded, so fone is its origin *)
val _ = tprint "Overload: eta pattern keeps its original"
val _ =
    let val r = original_of (Term.mk_abs(xv, mk_comb(fone_t, xv)))
    in
      if r = "SOME parseSelftest$fone" then OK()
      else die ("\nExpected SOME parseSelftest$fone, got " ^ r)
    end

(* \x. ftwo x y applies ftwo to a free y as well as to its bound x, so
   it does not stand for ftwo.  bvs is [x] and the arguments are [x,y];
   ListPair.all stops after x and calls them equal. *)
val _ = tprint "Overload: over-applied pattern claims no original"
val _ =
    let val r = original_of
                  (Term.mk_abs(xv, mk_comb(mk_comb(ftwo_t, xv), yv)))
    in
      if r = "NONE" then OK() else die ("\nExpected NONE, got " ^ r)
    end
end

local
  fun id name = {Thy = "parseSelftest", Name = name}
  val both_id = id "hideBothConst"
  val print_id = id "hidePrintConst"
  val stale_id = id "hideStaleConst"
  val both_tm = Term.prim_new_const both_id bool
  val print_tm = Term.prim_new_const print_id bool
  val stale_tm = Term.prim_new_const stale_id bool
  val old as (tyg, tmg) = Parse.current_grammars ()
  fun setup oi =
    oi |> Overload.add_overloading ("hideBoth", both_tm)
       |> Overload.raw_map_insert "hidePrint" ([], [print_id])
       |> Overload.raw_map_insert "hideParse" ([both_id], [])
       |> Overload.add_overloading ("hideStale", stale_tm)
  fun oinfo () = term_grammar.overload_info (Parse.term_grammar ())
  fun stale_in_net () =
    let
      val net = Overload.raw_print_map (oinfo ())
    in
      List.exists (fn (_, (_, s, _)) => s = "hideStale")
                  (Overload.PrintMap.match (net, stale_tm))
    end
in
  val _ = tprint "Overload: hide absent, two-sided and one-sided names"
  val _ = Parse.temp_set_grammars
            (tyg, term_grammar.fupdate_overload_info setup tmg)
  val _ = Term.prim_delete_const stale_id
  val absent = Parse.hide "hideAbsent"
  val kept_stale = stale_in_net () andalso
                   Overload.overloading_of_term (oinfo ()) stale_tm = NONE
  val both = Parse.hide "hideBoth"
  val swept_stale = not (stale_in_net ())
  val print_only_still_prints =
    Overload.overloading_of_term (oinfo ()) print_tm = SOME "hidePrint"
  val print_only = Parse.hide "hidePrint"
  val parse_only = Parse.hide "hideParse"
  val hidden = oinfo ()
  val removed = Overload.overloading_of_term hidden print_tm = NONE andalso
                not (Overload.is_overloaded hidden "hideBoth" orelse
                     Overload.is_overloaded hidden "hideParse")
  val _ = Parse.temp_set_grammars old
  val _ =
    if absent = ([], []) andalso kept_stale andalso swept_stale andalso
       both = ([both_id], [both_id]) andalso print_only_still_prints andalso
       print_only = ([], [print_id]) andalso parse_only = ([both_id], []) andalso
       removed
    then OK ()
    else die "Unexpected overloads after hiding"
end

val cINS_t = Term.prim_new_const{Thy = "parseSelftest", Name = "INS"}
                       (alpha --> (alpha --> bool) --> (alpha --> bool))
val cEMP_t = Term.prim_new_const{Thy = "parseSelftest", Name = "EMP"} (alpha --> bool)
fun add_setlistform g =
  term_grammar.add_listform g {
      block_info = (CONSISTENT, 0),
      separator = [mTOK ";", BreakSpace(1,0)],
      leftdelim = [mTOK "{"],
      rightdelim= [mTOK "}"],
      nilstr = "EMP", cons = "INS"}
    |> term_grammar.fupdate_overload_info
         (Overload.add_overloading ("EMP", cEMP_t))
    |> term_grammar.fupdate_overload_info
         (Overload.add_overloading ("INS", cINS_t))

val lfcop_g = g0 |> add_setlistform


val pbmk_list = mk_list0 bool cEMP_t cINS_t
fun ptpp msg exp t = tpp msg exp lfcop_g t

val _ = ptpp "Printing INS-list {x} (const, overload, polymorphic inst)" "{x}"
             (pbmk_list "x")

val _ = ptpp "Printing INS-list {x;y} (const, overload, polymorphic inst)"
             "{x; y}"
             (pbmk_list "xy")

val fx = mk_comb(mk_var("f", alpha --> bool), mk_var("x", alpha))
val y = mk_var("y", bool)
val bINS = Term.inst[alpha |-> bool] cINS_t
val bEMP = Term.inst[alpha |-> bool] cEMP_t
val l = mk_comb(mk_comb(bINS, fx), mk_comb(mk_comb(bINS, y), bEMP))
val _ = ptpp "Printing INS-list {f x;y} (const, overload, polymorphic inst)"
             "{f x; y}"

val lfcopuo_g = (* as before + Unicode-ish overload on EMP *)
  lfcop_g
   |> term_grammar.fupdate_overload_info
       (Overload.add_overloading ("∅", cEMP_t))
val _ = tpp "Printing INS-list (Unicode EMP) {x;y}" "{x; y}"
            lfcopuo_g (pbmk_list "xy")



val add_infixINS =
  term_grammar.add_rule {
         block_style = (AroundEachPhrase, (INCONSISTENT, 0)),
         fixity = Parse.Infixr 490,
         term_name = "INS",
         pp_elements = [HardSpace 1, mTOK "INSERT", BreakSpace(1,0)],
         paren_style = OnlyIfNecessary}

val lf_infixfirst_cop = g0 |> add_infixINS |> add_setlistform
val lf_copinfix_g = (* list first + infix INS *)
  g0 |> add_setlistform |> add_infixINS
fun get_stamps g =
  let
    open term_grammar_dtype
    val rules = term_grammar.rules_for g "INS"
    fun stamp fxty =
      Option.map #1
                 (List.find (fn (_, GRULE {fixity,...}) => fixity = fxty
                               | _ => false)
                            rules)
  in
    {c = stamp Closefix, i = stamp (Infix(RIGHT, 490))}
  end
fun optionToString f NONE = "NONE"
  | optionToString f (SOME x) = "SOME("^f x^")"
fun recordic {i,c} = "i="^optionToString Int.toString i^"; "^
                     "c="^optionToString Int.toString c

val _ = tprint "infix INS first grule timestamps"
val ic as {c, i} = get_stamps lf_infixfirst_cop
val _ = case ic of
            {i = SOME i0, c = SOME c0} =>
              if i0 < c0 then OK()
              else die ("\n FAILED: "^recordic ic)
          | _ => die ("\n FAILED: "^recordic ic)

val _ = tprint "infix INS second grule timestamps"
val ic as {c, i} = get_stamps lf_copinfix_g
val _ = case ic of
            {i = SOME i0, c = SOME c0} =>
              if c0 < i0 then OK()
              else die ("\n FAILED: "^recordic ic)
          | _ => die ("\n FAILED: "^recordic ic)

val _ = tpp "Printing INS-list (w/infix INS first) {x}" "{x}"
            lf_infixfirst_cop (pbmk_list "x")


val _ = tpp "Printing INS-list (w/infix INS second) {x}" "x INSERT {}"
            lf_copinfix_g (pbmk_list "x")

val _ = tpp "Printing applied EMPTY: {} x" "{} x" lf_infixfirst_cop
            (mk_comb(cEMP_t, mk_var("x", alpha)))

val _ = tpp "Printing applied non-empty 1: {x} y" "{x} y" lf_infixfirst_cop
            (mk_comb(pbmk_list "x", mk_var("y", bool)))

val _ = tpp "Printing applied non-empty 2: {x; y} z" "{x; y} z"
            lf_infixfirst_cop
            (mk_comb(pbmk_list "xy", mk_var("z", bool)))

open ParseDatatype
val _ = tprint
val ASTL_toString =
    ParseDatatype_dtype.list_toString ParseDatatype_dtype.toString
val mintyg = type_grammar.min_grammar
val vbool = dTyop{Tyop = "bool", Thy = SOME "min", Args = []}
fun pdparse s = parse mintyg [QUOTE s]
fun hdparse s = hparse mintyg [QUOTE s]

fun pdtest0 (nm, s,expected) =
  let
    val _ = tprint (nm ^ ": " ^ s)
    val res = (if nm = "p" then pdparse else hdparse) s
  in
    if res = expected then OK()
    else die ("FAILED:\n  "^ASTL_toString res)
  end
infix -=>
fun nm2parse nm = if nm = "p" then pdparse else hdparse
fun pdtest (nm, s, expected) =
  let
    val _ = tprint (nm ^ ": " ^ s)
  in
    timed (nm2parse nm)
          (exncheck (fn r => if r = expected then OK()
                             else die ("FAILED:\n  "^ASTL_toString r)))
          s
  end
fun pdfail (nm, s) =
  shouldfail {printarg = (fn s => nm ^ ": " ^ s ^ " (should fail)"),
              printresult = ASTL_toString,
              testfn = nm2parse nm,
              checkexn = is_struct_HOL_ERR "ParseDatatype"} s

fun vty1 -=> vty2 = dTyop{Tyop = "fun", Thy = SOME "min", Args = [vty1,vty2]}
fun recop s = dTyop{Thy = NONE, Tyop = s, Args = []}
val expected1 = [("ty", Constructors [("Cons", [vbool])])]
val expected2 = [("ty", Constructors [("Cons1", [vbool]),
                                      ("Cons2", [vbool, vbool -=> vbool])])]
val expected3 = [("ty", Record [("fld1", vbool), ("fld2", vbool -=> vbool)])]
fun listnm nm =
  [(nm, Constructors[("N", []), ("C",[dVartype "'a", recop "ty"])])]
val expected4 = listnm "ty"
val expected5 = [("C", Constructors[("foo", []), ("bar",[])])]
val expected6 = [("C", Constructors[("foo", [vbool, vbool])]),
                 ("D", Constructors[("bar", [vbool]), ("baz", [])])]
val _ = List.app pdtest [
  ("p", "ty = Cons of bool;", expected1),
  ("h", "ty = Cons bool;", expected1),
  ("h", "ty = Cons1 bool | Cons2 bool (bool -> bool);", expected2),
  ("h", "ty = Cons1 bool | Cons2 bool (bool->bool);", expected2),
  ("p", "ty = Cons1 of bool | Cons2 of bool => bool -> bool;", expected2),
  ("h", "ty = <| fld1 : bool ; fld2 : bool -> bool |>;", expected3),
  ("h", "ty = <| fld1 : bool ; fld2 : bool -> bool; |>;", expected3),
  ("h", "ty= <|fld1:bool;fld2:bool->bool; |>;", expected3),
  ("h", "ty = N | C 'a ty;", expected4),
  ("p", "ty = N | C of 'a => ty", expected4),
  ("h", "ty=N|C 'a ty;", expected4),
  ("h", "ty=N|C 'a ty", expected4),
  ("h", "ty= <|fld1:bool;fld2:bool->bool; |>;ty2=N|C 'a ty",
   expected3 @ listnm "ty2"),
  ("h", "C = | foo | bar", expected5),
  ("h", "C = foo bool bool; D = bar bool|baz", expected6)
]

val _ = List.app (ignore o pdfail) [("h", "C = foo bool->bool")]

(* A type the declaration is introducing has no parameters of its own
   to be applied to, so arguments written on an occurrence of one say
   nothing.  Deciding that is the datatype package's business and not
   the parser's -- the parser reports what was written, arguments and
   all, and src/datatype/selftest.sml has the rejection.  Other readers
   of this AST want those arguments: EmitTeX prints them. *)
fun applied s = [("ty", Constructors [("N", []), ("C", [s])])]
val _ = List.app pdtest [
  ("h", "ty = N | C (bool ty)",
   applied (dTyop{Thy = NONE, Tyop = "ty", Args = [vbool]})),
  ("p", "ty = N | C of bool ty",
   applied (dTyop{Thy = NONE, Tyop = "ty", Args = [vbool]})),
  (* and what is not an application: juxtaposition is argument
     sequencing, and a bare occurrence nested inside another operator
     carries no arguments of its own *)
  ("h", "ty = N | C (ty -> ty)",
   applied (recop "ty" -=> recop "ty"))
]

(* the attributes a declaration may carry, which say what the datatype
   package should call the constants it generates *)
fun adparse s = hparse_annotated mintyg [QUOTE s]
fun adtest (s, expected) =
  let
    val _ = tprint ("attrs: " ^ s)
  in
    timed adparse
          (exncheck (fn r =>
             if map #attrs r = expected then OK()
             else die ("FAILED:\n  " ^
                       String.concatWith "\n  "
                         (map ParseDatatype_dtype.annotated_toString r))))
          s
  end
fun A nm = (nm, [] : string list)
val _ = List.app adtest [
  ("ty = N | C 'a ty", [[]]),
  ("ty[] = N | C 'a ty", [[]]),
  ("ty[map=tyMAP] = N | C 'a ty", [[("map", [A"tyMAP"])]]),
  ("ty[map=tyMAP,set=LIST_TO_SET] = N | C 'a ty",
   [[("map", [A"tyMAP"]), ("set", [A"LIST_TO_SET"])]]),
  ("ty[set=fsts snds] = N | C 'a ty", [[("set", [A"fsts", A"snds"])]]),
  ("ty [ map = tyMAP , nocompute ] = N | C 'a ty",
   [[("map", [A"tyMAP"]), ("nocompute", [])]]),
  ("ty[map=tyMAP] = <| fld1 : bool |>", [[("map", [A"tyMAP"])]]),
  ("ty[map=tyMAP] = N | C 'a ty; ty2 = D bool",
   [[("map", [A"tyMAP"])], []]),
  (* an argument may say something about itself *)
  ("ty[set=tySET[nocompute]] = N | C 'a ty",
   [[("set", [("tySET", ["nocompute"])])]]),
  ("ty[set=tySET[]] = N | C 'a ty", [[("set", [A"tySET"])]]),
  ("ty[map=tyMAP[a,b],set=s1 s2[c]] = N | C 'a ty",
   [[("map", [("tyMAP", ["a", "b"])]),
     ("set", [A"s1", ("s2", ["c"])])]])
]

(* and the plain entry points say so rather than dropping them *)
val _ = List.app (ignore o pdfail) [("h", "ty[map=tyMAP] = N | C 'a ty")]


(* string find-replace *)
local
val theta = map (fn (a,b) => {redex = a, residue = b})
                [("a", "xxx"), ("b", "zzzz"), ("abc", "y"), ("c", ""),
                 ("ca", "uu"), ("cb", "vv")]
val f = stringfindreplace.subst theta
fun test (inp,out) =
  let
    val _ = tprint ("String find/replace "^inp^" = "^out)
    val res = f inp
  in
    if res = out then OK()
    else die ("FAILED - Got "^res)
  end
in
val _ = List.app test [("abcd", "yd"), ("ab", "xxxzzzz"), ("c", ""),
                       ("cab", "uuzzzz"), ("", ""), ("xyz", "xyz"),
                       ("ccb", "vv")]
end (* local *)

val _ = tprint "rules_for finds record rule"
val G0 = term_grammar.stdhol
val recrules = term_grammar.rules_for G0 GrammarSpecials.reccons_special
val _ =
    let
      open term_grammar
    in
      case recrules of
          [(_, GRULE {pp_elements = RE (TOK "<|") :: _,...})] => OK()
        | _ => die "Couldn't find it"
    end

val _ = tprint "remove_termtok \"<|\" removes record rule"
val G' =
    term_grammar.remove_form_with_tok G0 {
      term_name = GrammarSpecials.recd_lform_name, tok = "<|"
    }
val _ =
    let
      open term_grammar
    in
      case term_grammar.rules_for G' GrammarSpecials.reccons_special of
          [] => OK()
        | _ => die "Nope - something still there!"
    end

local
  val pr = PP.pp_to_string 77 type_grammar.prettyprint_grammar
  fun testvs(testname, fname, g) =
    let
      val expected0 = let
        val istrm = TextIO.openIn fname
      in
        TextIO.inputAll istrm before TextIO.closeIn istrm
      end
      val expected = if String.sub(expected0, size expected0 - 1) = #"\n" then
                       String.extract(expected0, 0, SOME (size expected0 - 1))
                     else expected0
      val res = delete_trailing_wspace (pr g)
    in
      tprint testname;
      if res = expected then OK() else die ("\nFAILED!\n" ^ res)
    end
  open type_grammar
in
  val _ = app testvs [
        ("Testing ty-grammar p/printing (min_grammar)", "tygrammar.txt",
         min_grammar),
        ("Testing ty-grammar p/printing (min_grammar with non-printing abbrev)",
         "noprint_tygrammar.txt",
         min_grammar |> new_abbreviation {knm = {Name = "set", Thy = "scratch"},
                                          ty = alpha --> bool, print = true}
                     |> disable_abbrev_printing "set")
      ]
end (* tygrammar p/printing local *)

local
  open term_tokens
  fun test (s, expected) =
    let
      val _ = tprint ("Non-aggregating lex-test on "^s)
      fun check (Exn.Res (SOME (r, _))) =
            (case r of Ident s' => s' = expected | _ => false)
        | check _ = false
      fun pr NONE = "NONE"
        | pr (SOME (t, _)) = "SOME(" ^ token_string t ^ ")"
    in
      require_msg check pr (lex []) (qbuf.new_buffer [QUOTE s])
    end
in
val _ = List.app (ignore o test) [
      ("aa(", "aa"), ("((a", "("), ("¬¬", "¬"), ("¬¬p", "¬")
    ]
end (* local open term_tokens *)

val _ = let
  open term_grammar Absyn Portable
  val rTOK = RE o TOK
  datatype sexp = id of string | app of string * sexp list
  fun toString (id s) = s
    | toString (app(f,xs)) =
      "(" ^ f ^
      (case xs of [] => ""
                | _ => " " ^ String.concatWith " " (map toString xs)) ^ ")"
  fun dropA A a =
      case a of
          APP (_, a1, a2) => dropA (dropA [] a2::A) a1
        | IDENT (_, s) => (case A of [] => id s | _ => app(s, A))
        | _ => raise Fail "Unexpected Absyn form"
  val G = min_grammar
            |> add_rule {block_style = (AroundEachPhrase, (PP.CONSISTENT, 0)),
                         fixity = Suffix 2100,
                         paren_style = OnlyIfNecessary,
                         pp_elements = [
                           rTOK "{",
                           ListForm {
                             separator = [rTOK ";", BreakSpace(1,0)],
                             block_info = (PP.CONSISTENT, 1),
                             cons = "icons",
                             nilstr = "inil"
                           },
                           rTOK "}"],
                         term_name = "top"}
  val testfn =
      toString o dropA [] o TermParse.absyn G type_grammar.min_grammar o
      single o QUOTE
  fun test (s,expected) =
      (tprint ("listspec-suffix: " ^ s);
       require_msg_eq expected HOLPP.add_string testfn s)
in
  List.app (ignore o test) [
    ("x {y}", "(top x (icons y inil))"),
    ("x {y;z;}", "(top x (icons y (icons z inil)))"),
    ("x {}", "(top x inil)")
  ]
end;

(* DBSearchParser tests *)
local val dbsptests = [
        ("", "", true),
        ("", "ab", true),
        ("ab", "", false),
        ("a*", "", true),
        ("abc", "ffgabchh", true),
        ("abc", "ffgabhch", false),
        ("left~or", "xor_exists_left_thm", true),
        ("(left~or)_", "xor_exists_left_thm", true),
        ("left|or", "exists_left_thm_or", true),
        ("ab(ab)*", "abababc", true),
        ("abab*", "aba", true),
        ("ab(ab)?", "aba", true),
        ("abab*", "ababb", true),
        ("ababb*", "abab", true),
        ("ababb*", "aba", false),
        ("ab~cd~ef", "efabxcd", true)
]

fun test(p,s,r) =
  (tprint (Lib.quote (String.toString p) ^ "  w/in  " ^
           Lib.quote (String.toString s) ^ " = " ^ Bool.toString r);
   require_msg (check_result (equal r))
               Bool.toString
               (fn (p,s) => DBSearchParser.contains_regexp p s)
               (p,s))
in
  val _ = List.app (with_flag(Feedback.emit_WARNING, false) test) dbsptests
end

(* ----------------------------------------------------------------------
    A grammar carries the precedence matrix built from its rules and its
    specials, so the matrix has to be shared exactly as far as those two
    fields are --- and a matrix that is reused rather than built must
    still be complained about as the "Parse.ambiguous_grammar" trace
    asks, and still count as an unambiguous use when it is one.
   ---------------------------------------------------------------------- *)

local
  open term_grammar term_grammar_dtype
  val mx = parse_term.mk_prec_matrix
  fun infixrule nm tok prec =
    {term_name = nm, fixity = Infix(LEFT, prec),
     pp_elements = [mTOK tok], paren_style = OnlyIfNecessary,
     block_style = (AroundEachPhrase, (HOLPP.CONSISTENT, 0))}
  fun shares s (g1, g2) =
    (tprint ("prec matrix kept: " ^ s);
     if Portable.pointer_eq (mx g1, mx g2) then OK() else die "\nrebuilt")
  fun rebuilds s (g1, g2) =
    (tprint ("prec matrix rebuilt: " ^ s);
     if Portable.pointer_eq (mx g1, mx g2) then die "\nreused" else OK())
  (* one token as an infix at two levels gives ((tok,true),tok) both
     PM_GREATER Ifx and PM_LESS Ifx, which is what insert_bail reports *)
  fun ambiguous tok =
      g0 |> add_rule (infixrule (tok ^ "1") tok 500)
         |> add_rule (infixrule (tok ^ "2") tok 400)
  fun at_level n = HOLFlags.set_trace "Parse.ambiguous_grammar" n
  fun raises g = (ignore (mx g); false) handle Feedback.HOL_ERR _ => true
  (* run f with Globals.interactive set to i, warnings silenced, and the
     trace put back to its default of 1 afterwards *)
  fun in_mode i f =
      let
        val oldi = !Globals.interactive
        val () = Globals.interactive := i
        val r = Exn.capture (with_flag (Feedback.emit_WARNING, false) f) ()
      in
        Globals.interactive := oldi;
        at_level 1;
        Exn.release r
      end
in
val _ = shares "same grammar" (g0, g0)
val _ = shares "overloads cleared" (g0, clear_overloads g0)
val _ = shares "string literal injector"
               (g0, add_strlit_injector {ldelim = "strlitL",
                                         tmnm = "strlitT"} g0)
val _ = rebuilds "rule added" (g0, add_rule (infixrule "SHR" "&&&" 500) g0)
val _ = rebuilds "specials changed"
                 (g0, fupdate_specials (fupd_lambda (cons "LAM")) g0)

val _ = tprint "prec matrix kept: level 2 still raises"
val _ =
    let
      val g = ambiguous "@@"
      (* non-interactive, so level 1 is silent and the matrix is simply
         built and kept *)
      val raised = in_mode false (fn () => (at_level 1; ignore (mx g);
                                            at_level 2; raises g))
    in
      if raised then OK() else die "\nno exception raised"
    end

val _ = tprint "prec matrix kept: unambiguous reuse resets the complaint"
val _ =
    let
      val g1 = ambiguous "@1@"
      val g2 = ambiguous "@2@"
      val () = ignore (mx g0)  (* so that the use below is a reuse *)
      (* interactive, so level 1 warns about g1 and so holds off further
         complaints; the reuse of g0's matrix has to lift that again *)
      val raised = in_mode true (fn () => (at_level 1; ignore (mx g1);
                                           ignore (mx g0);
                                           at_level 2; raises g2))
    in
      if raised then OK() else die "\nno exception raised"
    end
end (* local *)

(* --------------------------------------------------------------------
   `typedTerm_in' keeps the quotation's file positions
   -------------------------------------------------------------------- *)

(* It wraps its argument as `( <q> ):ty', and that `(' is HOL's own.
   When it went in ahead of the fragment's `(*#loc*)' pragma the lexer
   had nothing to rebase it against, so an unclosed paren in the body
   -- which is what leaves this one on the parser's stack at end of
   input -- was reported "at frag 0 row 0 col 1": a position in a
   string no reader ever sees, and one an editor cannot turn into a
   squiggle.  The pragma is now repeated in front of the paren, which
   puts it at the quotation's first character.

   `(*#loc 12 5*)' is 1-origin, as the quote filter writes it, and
   comes back as the 0-origin `LocA (11, 4)' every other consumer
   works in. *)
local
  fun innermost e =
      List.foldl (fn (org, best) =>
                     case #source_location org of
                         l as locn.Loc (locn.LocA _, locn.LocA _) => SOME l
                       | _ => best)
                 NONE (Feedback.origins_of e)
  (* The grammar echoes its complaint through `HOL_INFO' as well as
     raising it; what it raises is what this is about, and a selftest
     log reads better without the copy. *)
  fun locOf q =
      Feedback.quiet_info
        (fn () =>
            (ignore (Parse.typedTerm_in (Context.snapshot()) q Type.bool);
             NONE)
              handle Feedback.HOL_ERR e => innermost e) ()
in
val _ = tprint "typedTerm_in: an unclosed paren gets a file position"
val _ =
    case locOf [QUOTE " (*#loc 12 5*)\n  (x\n"] of
        SOME (locn.Loc (locn.LocA (11, 4), _)) => OK()
      | SOME l => die ("\nwanted line 12 character 4, got " ^
                       locn.toString l)
      | NONE => die "\nno located error raised"
end

(* A type constraint that cannot be met used to report the term, its
   type and the constraint, and stop -- the unification error saying
   which part of the two could not be made to agree was discarded
   (`++' rather than `++?').  For anything bigger than an atomic type
   that reason is the whole content of the report. *)
val _ = tprint "Type constraint failure says why"
val _ =
    case (ignore (Parse.Term [QUOTE "(*#loc 1 1*)((x:bool):'a -> 'a)"]); NONE)
           handle Feedback.HOL_ERR e => SOME (Feedback.message_of e) of
        NONE => die "\nno error raised"
      | SOME msg =>
        if List.all (fn s => String.isSubstring s msg)
                    ["Type constraint failure", "Reason:", "min$fun"]
        then OK()
        else die ("\nBad message:\n  " ^ msg)

(* The argument of an application keeps the blame for a type clash.
   `Pretype' now records where a type was forced on a unification
   variable, and that position is used where there is no argument
   position to use -- but not in preference to one, which would move
   every report of this shape.  `T' is what does not fit here. *)
val _ = tprint "An application's argument keeps the blame"
val _ = let
  fun innermost e =
      List.foldl (fn (org, best) =>
                     case #source_location org of
                         l as locn.Loc (locn.LocA _, locn.LocA _) => SOME l
                       | _ => best)
                 NONE (Feedback.origins_of e)
  (* `num' does not exist yet where this directory sits in the build.
     Applying a boolean to an argument is clash enough: text after the
     pragma starts at line 1, character 0, so the argument `T' that
     does not fit is at character 2.
       T T
       012  *)
  val q = [QUOTE "(*#loc 1 1*)T T"]
in
  case (ignore (Parse.Term q); NONE)
         handle Feedback.HOL_ERR e => SOME (innermost e) of
      NONE => die "\nno error raised"
    | SOME (SOME (locn.Loc (locn.LocA (0, 2), locn.LocA (0, 2)))) => OK()
    | SOME (SOME l) =>
        die ("\nwanted line 1 character 2 (the argument `T'), got " ^
             locn.toString l)
    | SOME NONE => die "\nerror carried no file position"
end


(* ----------------------------------------------------------------------
    Msg -- messages built out of HOL values

    Terms here are made with `Term.mk_var' rather than parsed: this
    directory is built before `boolTheory', so there are no constants
    to be had, and a variable exercises the same path.
   ---------------------------------------------------------------------- *)

local
  val xvar = Term.mk_var ("x", Type.bool)
  val m = Msg.^^ (Msg.txt "not a ", Msg.tm xvar)
in

val _ = tprint "Msg.toString agrees with term_to_string"

(* The compatibility property the migration of existing error sites
   rests on.  `term_to_string' pins a raw back end and lays out at
   `Globals.linewidth'; a message has to do both, or every error
   message that gains a `Msg.tm' silently changes its text.

   Under a colour back end on purpose.  The session this runs in has
   a raw one installed already, so without the `with_flag' the test
   passes whether or not `toString' pins anything and says nothing
   about the interactive case -- which is the only case where the two
   can disagree. *)
val _ =
    let
      fun under b f x = Lib.with_flag (Parse.current_backend, b) f x
      val viaMsg = under PPBackEnd.vt100_terminal
                         (fn () => Msg.toString (Msg.tm xvar)) ()
      val direct = under PPBackEnd.vt100_terminal
                         (fn () => Parse.term_to_string xvar) ()
    in
      if viaMsg = direct then OK()
      else die ("message gives " ^ String.toString viaMsg ^
                " but term_to_string gives " ^ String.toString direct)
    end

val _ = tprint "a message's segments carry the term's annotations"

val _ =
    let
      val segs = Msg.segments m
      val fv = List.find (fn {kind, ...} => kind = "fv") segs
    in
      case fv of
          SOME {text, ty, ...} =>
            if text = "x" andalso ty = "x :bool" then OK()
            else die ("got text " ^ text ^ " ty " ^ ty)
        | NONE => die "no annotated segment for the variable"
    end

val _ = tprint "a message's segments rejoin to its text"

(* Same property the `lsp_terminal' tests above hold the back end to,
   now across a whole message: the annotations ride at zero width, so
   a consumer that ignores them sees exactly `toString'. *)
val _ =
    let
      val rejoined = String.concat (List.map #text (Msg.segments m))
      val plain = Msg.toString m
    in
      if rejoined = plain then OK()
      else die ("rejoined " ^ String.toString rejoined ^
                " but toString gives " ^ String.toString plain)
    end

end

val _ = exit_count0 failcount
