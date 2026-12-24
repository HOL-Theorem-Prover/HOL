open HolKernel Parse boolLib bossLib;
open blastLib testutils

val _ = new_theory "scratch"

(*
  fun die s = (print (s ^ "\n"); raise ERR "" "")
*)

val _ = HOLFlags.set_bflag (Parse.avoid_unicode, true)
val _ = HOLFlags.set_bflag (blastLib.print_counterexamples, false)
val _ = HOLFlags.set_flag (blastLib.trace, 0)

val ERR = mk_HOL_ERR "selftest"

fun parse_n_eval s expected =
    let
      fun checkconv th =
          aconv (rhs (concl th)) expected handle HOL_ERR _ => false
      fun kont (Exn.Res t) =
          (tprint "EVAL result of parse";
           require_msg (check_result checkconv) thm_to_string
                                         EVAL
                                         t)
        | kont _ = raise Fail "Can't happen"
      val _ = tprint ("Parse \"" ^ s ^ "\"")
    in
      require_msgk is_result (K (HOLPP.add_string ""))
                   (fn s => Parse.Term [QUOTE s]) kont s
    end

val _ = parse_n_eval "~2w : word4" “13w : word4”
val _ = parse_n_eval "¬2w : word4" “13w : word4”
val _ = parse_n_eval "(2w : word4) + 11w" “13w : word4”
val _ = parse_n_eval "LOG 2 x" “LOG 2 x”
val _ = parse_n_eval "LOG 2 1023" “9n”

local
  fun warnings n f q = let
    val seen = ref 0
    fun record s =
      if String.isSubstring "Oversized word literal" s then
        seen := !seen + 1
      else ()
    val _ = Lib.with_flag (Feedback.WARNING_outstream, record) f q
  in
    if !seen = n then OK()
    else die ("Expected " ^ Int.toString n ^ " warnings, got " ^
              Int.toString (!seen))
  end
  val too_big = [QUOTE "0x100w : word8"]
  val wildcard_case =
      "case x of SOME T => 0w | _ => (n2w 256 : word8)"
  val term_seq = TermParse.termS (term_grammar()) (type_grammar())
in
  val _ = tprint "Oversized word literal warns in batch"
  val _ = warnings 1 (in_batch_mode Parse.Term) too_big

  val _ = tprint "Word literals warn only for concrete oversized values"
  val _ = warnings 0 Parse.Term
                   [QUOTE "(255w : word8, 256w : 'a word,\
                          \ n2w n : word8, -1w : word8)"]

  val _ = tprint "Oversized word literal warns once in sequential parsing"
  val _ = warnings 1 (seq.hd o term_seq) [QUOTE wildcard_case]

  val _ = tprint "Oversized word literal warns once in Define"
  val _ = warnings 1 Define [QUOTE ("wrap_test x = " ^ wildcard_case)]

  val _ = Parse.temp_overload_on ("square8", Parse.Term `\x : word8. x * x`)

  val _ = tprint "Duplicating overload warns once for its literal argument"
  val _ = warnings 1 Define [QUOTE "wrap_square = square8 256w"]

  val _ = tprint "Equal literals in separate arguments each warn"
  val _ = warnings 2 Parse.Term [QUOTE "(square8 256w, square8 256w)"]

  val _ = Parse.temp_overload_on ("byte_literal", Parse.Term `\n. n2w n : word8`)

  val _ = tprint "Define warns for a literal formed by an overload"
  val _ = warnings 1 Define [QUOTE "wrap_byte = byte_literal 256"]

  val _ = tprint "An overload-created literal copied by another overload warns once"
  val _ = warnings 1 Parse.Term [QUOTE "square8 (byte_literal 256)"]

  val _ = shouldfail {checkexn = is_struct_HOL_ERR "wordspp",
                      printarg = K "Strict mode rejects overload-created literals",
                      printresult = term_to_string,
                      testfn = HOLFlags.trace ("words.oversized_literals", 2)
                                             Parse.Term}
                     [QUOTE "byte_literal 256"]

  val _ = tprint "Oversized word literal warning can be disabled"
  val _ = warnings 0 (HOLFlags.trace ("words.oversized_literals", 0)
                                      Parse.Term) too_big

  val _ = shouldfail {checkexn = is_struct_HOL_ERR "wordspp",
                      printarg = K "Oversized word literal strict mode",
                      printresult = term_to_string,
                      testfn = HOLFlags.trace ("words.oversized_literals", 2)
                                             Parse.Term}
                     too_big

  val _ = HOLFlags.trace ("words.guess_lengths", 1) (fn () =>
    let
      val _ = quietly Define
        `read_part b (w : word32) =
           w2n (case b of F => (7 >< 0) w | T => (15 >< 0) w)`
      fun check label tm =
        (tprint label;
         require_msg (check_result (aconv “256n” o rhs o concl))
                     thm_to_string EVAL tm)
    in
      check "Define guesses word lengths in constructor order"
        “read_part T 0x100w”;
      check "Sequential parser guesses word lengths in constructor order"
        (seq.hd (term_seq
          `w2n (case T of F => (7 >< 0) (0x100w : word32)
                      | T => (15 >< 0) (0x100w : word32))`))
    end) ()
end

val prs = StringCvt.padRight #" "
fun trunc w t = let
  val s = Lib.with_flag (Globals.linewidth, 10000) term_to_string t
in
  if size s >= w then String.extract (s, 0, SOME (w - 5)) ^ " ... "
  else prs w s
end

val _ = tprint "Parsing :bool[32] list"
val ty1 = listSyntax.mk_list_type (wordsSyntax.mk_int_word_type 32)
val ty2 = Parse.Type`:bool[32] list` handle HOL_ERR _ => alpha
val _ = if Type.compare(ty1,ty2) = EQUAL then OK()
        else die "FAILED!"

val _ = tprint "Parsing :('a + 'b)[32]"
val ty1 = fcpSyntax.mk_cart_type
            (sumSyntax.mk_sum(alpha,beta),
             fcpSyntax.mk_int_numeric_type 32);
val ty2 = Parse.Type`:('a + 'b)[32]`
val _ = if Type.compare(ty1,ty2) = EQUAL then OK()
        else die "FAILED"

val _ = tprint "Printing :('a + 'b)[32]"
val _ = if type_to_string ty2 = ":('a + 'b)[32]" then OK()
        else die "FAILED"

val _ = tprint "Parsing abbreviated word types"
val u8 = fcpSyntax.mk_cart_type(bool, fcpSyntax.mk_int_numeric_type 8)
val _ = type_abbrev_pp("u8", u8)
val _ = if Type.compare(Parse.Type`:u8`, u8) <> EQUAL then die "FAILED!"
        else OK()
val _ = tprint "Printing abbreviated word types"
val _ = if type_to_string u8 = ":u8" then OK() else die "FAILED!"

val _ = tprint "Parsing Datatype with bool-array type"
val _ = require is_result (quietly Datatype) `mytype = mytype_con (bool[3])`;

fun test (c:conv) tm =
    (tprint (trunc 65 tm); testutils.require testutils.is_result c tm)

fun test_fail orig (c:conv) tm =
    let
      open testutils
      fun printarg t = "Expecting failure: " ^ trunc 46 tm
    in
      shouldfail {checkexn = check_HOL_ERRexn (fn (_, f, _) => f = orig),
                  printarg = printarg,
                  printresult = thm_to_string,
                  testfn = c}
                 tm
    end

fun test_counter (c:conv) tm = let
  val res = (c tm; SOME "should fail!")
              handle HolSatLib.SAT_cex thm =>
                       if Lib.can Drule.EQF_ELIM thm then
                         NONE
                       else
                         SOME "bad counterexample"
                   | HOL_ERR herr =>
                         SOME ("unexpected exception from " ^ top_function_of herr)
in
  tprint ("Counterexample: " ^ trunc 49 tm);
  case res of
      NONE => OK()
    | SOME s => die s
end

local
  exception InternalDie of string
  fun idie s = raise InternalDie s
  fun test_conv nm (conv: conv) tm =
    let
      val (t, expected) = boolSyntax.dest_eq tm
    in
      testutils.convtest (nm ^ ": " ^ term_to_string tm, conv, t, expected)
    end
  fun getlocpragma s =
      let
        open Substring
        val ss = full s
        val sr = dropl (not o Char.isDigit) ss
        val sc = dropl Char.isDigit sr
      in
        (valOf (Int.fromString (string sr)), valOf (Int.fromString (string sc)))
      end
  fun mkpragma (r,c) = "(*#loc " ^ Int.toString r ^ " " ^ Int.toString c ^ "*)"
  fun quote_to_term_list q =
   let
     val s = case q of [QUOTE s] => s | _ => raise ERR "quote_to_term_list" ""
     val lines = String.tokens (Lib.equal #"\n") s
     val (r, _) = getlocpragma s
     fun foldthis (s, (r,ts)) =
         if CharVector.all Char.isSpace s then (r+1, ts)
         else (r+1, Parse.Term [QUOTE (mkpragma(r,1) ^ s)] :: ts)
   in
     #2 (List.foldl foldthis (r,[]) lines) |> List.rev
   end
in
  fun qtest_conv nm conv q = List.app (test_conv nm conv) (quote_to_term_list q)
end

val c = SIMP_CONV (srw_ss() ++ wordsLib.WORD_CANCEL_ss) []
val _ = qtest_conv "simp+WORD_CANCEL" c
  ‘(x + y + f z:'a word = a + b + y) <=> (x + f z = a + b)
   (x + -1w * y = e) <=> (e + y = x)
   (a + b + c + d:'a word = x + b + y + d + e) <=> (e + x + y = a + c)
   ((rm:word32) << 2 = 4294967288w) <=> (rm << 2 + 8w = 0w)
   (a + 4w:word32 = b + -2w) <=> (a + 6w = b)
  ’

val _ = let
  val _ = tprint "Word factorial termination with good simp"
  val fact_defn =
      HOLFlags.with_bflags [(TotalDefn.auto_tgoal, false)] $
      HOLFlags.with_bflags [(Theory.allow_rebinds, true)] $
      quietly $
      Lib.with_flag(Globals.interactive, true)
        (TotalDefn.qDefine "wfact"
             ‘wfact w = if w = 0w then 1 else w2n w * wfact (w - 1w)’)
in
  require_msg (check_result (K true)) thm_to_string fact_defn NONE;
  TotalDefn.temp_exclude_termsimp "words.WORD_PRED_THM";
  shouldfail {checkexn = is_struct_HOL_ERR "TotalDefn",
              printarg = K "Word factorial fails after exclusion",
              printresult = thm_to_string,
              testfn = fact_defn} NONE
end;

val blast_true = test blastLib.BBLAST_PROVE
val blast_fail = test_fail "BBLAST_PROVE" blastLib.BBLAST_PROVE
val blast_counter = test_counter blastLib.BBLAST_PROVE
val srw_true = test (simpLib.SIMP_PROVE (srw_ss()) [])

(* start tests *)
val _ = print "\nblastLib tests\n\n"
val tt = Timer.startRealTimer ()

(* Fail (false) *)
val _ = blast_fail ``?x. x <+ 0w : word8``
val _ = blast_fail ``?x y. !z. (x + y = 0w : word8) /\ P z``
val _ = blast_fail ``?x: word8. 3w > 4w : word4``
val _ = blast_fail ``x + x = x :'a word``

(* Fail, can't solve *)
val _ = ParseExtras.temp_loose_equality()
val _ = blast_fail ``?x. !y. x <=+ y : word8``
val _ = blast_fail ``!y. ?x. x <=+ y : word8``
val _ = blast_fail ``?x. x <=+ y : word8``
val _ = blast_fail ``(!x:word8 y:word8. word_msb x = word_msb y) ==>
                     (x <+ y = x < y : word8)``

(* Counterexamples *)
val _ = blast_counter ``!x. x <+ 0w : word8``
val _ = blast_counter ``!x. x >=+ 2w : word8``
val _ = blast_counter ``!y. x <=+ y : word8``
val _ = blast_counter ``(x = 1w) \/ (x = 2w : word2)``
val _ = blast_counter ``x = y : word2``
val _ = blast_counter ``x + x = x : word8``
val _ = blast_counter ``x <+ y = x < y : word8``
val _ = blast_counter ``(8w * a + b && 7w) >> 3 = a && (-1w >> 3) : word8``

val _ = blast_true ``!x. x >=+ 2w \/ x <+ 2w : word8``
val _ = blast_true ``?x. x <+ 2w : word8``
val _ = blast_true ``?x. !y:word8. (y <> y + 1w) /\ x <+ 2w : word8``
val _ = blast_true ``?x y. x + y = 12w : word8``
val _ = blast_true ``?x. x + x = x : word8``
val _ = blast_true ``?x y. !z. (x + y = 0w : word8) /\ (z \/ ~z)``
val _ = blast_true ``?x. x <=+ 0w : word8``
val _ = blast_true ``!w:word8. ~word_lsb (w << 2)``
val _ = blast_true ``?w:word8. word_lsb w``
val _ = blast_true ``?x y z. (x + y <+ z + 1w : word8)``
val _ = blast_true ``?z y x. (x + y <+ z + 1w : word8)``
val _ = blast_true ``?z x y. (x + y <+ z + 1w : word8)``
val _ = blast_true ``?x. x``
val _ = blast_true ``?x y. x \/ y``
val _ = blast_true ``?y x. x \/ y``
val _ = blast_true ``!x y. (word_msb x = word_msb y) ==>
                             (x <+ y = x < y : word8)``
val _ = blast_true ``?x y. (word_msb x = word_msb y) ==>
                             (x <+ y = x < y : word8)``
val _ = blast_true ``!x. x <+ 1w ==> (x + x = x : word8)``
val _ = blast_true ``?x. x <+ 1w ==> (x + x = x : word8)``
val _ = blast_true ``?x: word8. 3w < 4w : word4``
val _ = blast_true ``?x y. x + y = y + x : word8``
val _ = blast_true ``?x:word8 y:word8. T``
val _ = blast_true ``?x:word8. !y:word8. T``
val _ = blast_true ``!x:word8. ?y:word8. T``
val _ = blast_true ``((w2w a - w2w b) : 33 word ' 32) = (a <+ b : word32)``

val _ = blast_true
  ``(v ?? w = 0w:word8) = (v = w)``

val _ = blast_true
  ``(1 >< 0) (w2w (x:word30) << 2 + w:word32) : word2 = (1 >< 0) w``

val _ = blast_true
  ``(1 >< 0) ((w2w (x:word30) << 2) : word32) = 0w :word2``

val _ = blast_true
  ``(x && 3w = 0w:word32) ==> ((x + 4w * y) && 3w = 0w)``

val _ = blast_true
  ``(31 >< 2) (w2w (x:word30) << 2 + y:word32) = x + (31 >< 2) y``

val _ = blast_true
  ``(31 >< 2) (w2w (a:word30) << 2 + 0w:word32) = a``

val _ = blast_true
  ``(31 >< 2) (w2w (a:word30) << 2 + 1w:word32) = a``

val _ = blast_true
  ``(31 >< 2) (w2w (a:word30) << 2 + 2w:word32) = a``

val _ = blast_true
  ``(31 >< 2) (w2w (a:word30) << 2 + 3w:word32) = a``

val _ = blast_true
  ``(x && 3w = 0w:word32) ==> (w2w ((31 >< 2) x : word30) << 2 = x)``

val _ = blast_true
  ``w2w (v + w:word30) << 2 = (w2w v << 2 + w2w w << 2) : word32``

val _ = blast_true
  ``w2w (-w : word30) << 2 = -(w2w w << 2) : word32``

val _ = blast_true
  ``w2w (v - w:word30) << 2 = (w2w v << 2 - w2w w << 2) : word32``

val _ = blast_true
  ``w2w (p + 1w:word30) << 2 = w2w p << 2 + 4w:word32``

val _ = blast_true
  ``(w2w a << 2 = 0w:word32) = (a = 0w:word30)``

val _ = blast_true
  ``(w2w (a:word30) << 2 && 1w = 0w:word32)``

val _ = blast_true
  ``(w2w (a:word30) << 2 && 2w = 0w:word32)``

val _ = blast_true
  ``(w2w (a:word30) << 2 && 3w = 0w:word32)``

val _ = blast_true
  ``(w2w (a:word30) << 2 = (w2w b << 2):word32) = (a = b)``

val _ = blast_true
  ``(w2w (a:word30) << 2 + 1w : word32 = w2w b << 2 + 1w) = (a = b)``

val _ = blast_true
  ``(w2w (a:word30) << 2 + 2w : word32 = w2w b << 2 + 2w) = (a = b)``

val _ = blast_true
  ``(w2w (a:word30) << 2 + 3w : word32 = w2w b << 2 + 3w) = (a = b)``

val _ = blast_true
  ``~(w2w (a:word30) << 2 + 1w : word32 = w2w (b:word30) << 2 + 2w)``

val _ = blast_true
  ``~(w2w (a:word30) << 2 + 1w : word32 = w2w (b:word30) << 2 + 3w)``

val _ = blast_true
  ``~(w2w (a:word30) << 2 + 2w : word32 = w2w (b:word30) << 2 + 3w)``

val _ = blast_true
  ``(w2w (x:word30) << 2) + 4w:word32 = w2w (x + 1w) << 2``

val _ = blast_true
  ``(w2w (x:word30) << 2) + 8w:word32 = w2w (x + 2w) << 2``

val _ = blast_true
  ``(w2w (x:word30) << 2) + 40w:word32 = w2w (x + 10w) << 2``

val _ = blast_true
  ``(w2w (x:word30) << 2) - 4w:word32 = w2w (x - 1w) << 2``

val _ = blast_true
  ``(w2w (x:word30) << 2) - 8w:word32 = w2w (x - 2w) << 2``

val _ = blast_true
  ``(w2w (x:word30) << 2) - 40w:word32 = w2w (x - 10w) << 2``

val _ = blast_true
  ``(-x && 3w = 0w:word32) = (x && 3w = 0w)``

val _ = blast_true
  ``(x && 3w = 0w) ==> (x && 1w = 0w:word32)``

val _ = blast_true
  ``(x && 3w = 0w) ==> ~(x + 1w && 1w = 0w:word32)``

val _ = blast_true
  ``(x && 3w = 0w) ==> (x + 1w && 3w = 1w:word32)``

val _ = blast_true
  ``(x && 3w = 0w) ==> (x + 2w && 3w = 2w:word32)``

val _ = blast_true
  ``(x && 3w = 0w) ==> (x + 3w && 3w = 3w:word32)``

val _ = blast_true
  ``(x && 3w = 0w) /\ (y && 3w = 0w) ==> ((x + y) && 3w = 0w:word32)``

val _ = blast_true
  ``(x && 3w = 0w) /\ (y && 3w = 0w) ==> ((x - y) && 3w = 0w:word32)``

val _ = blast_true
  ``((a + 4w * x) && 3w = 0w:word32) = (a && 3w = 0w)``

val _ = blast_true
  ``((4w * x + a) && 3w = 0w:word32) = (a && 3w = 0w)``

val _ = blast_true
  ``((a + x * 4w) && 3w = 0w:word32) = (a && 3w = 0w)``

val _ = blast_true
  ``((x * 4w + a) && 3w = 0w:word32) = (a && 3w = 0w)``

val _ = blast_true
  ``((a + 4w) && 3w = 0w:word32) = (a && 3w = 0w)``

val _ = blast_true
  ``((4w + a) && 3w = 0w:word32) = (a && 3w = 0w)``

val _ = blast_true
  ``(a && 3w = 0w:word32) ==> ~((a + 1w) && 3w = 0w)``

val _ = blast_true
  ``(a && 3w = 0w:word32) ==> ~((a + 2w) && 3w = 0w)``

val _ = blast_true
  ``(a && 3w = 0w:word32) ==> ~((a + 3w) && 3w = 0w)``

val _ = blast_true
  ``(x && 3w = 0w:word32) = ~(x ' 0) /\ ~(x ' 1)``

val _ = blast_true
  ``((x || y) && 3w = 0w:word32) = (x && 3w = 0w) /\ (y && 3w = 0w)``

val _ = blast_true
  ``(w2w (x:word30) << 2) :word32 <=+ (w2w (y:word30) << 2) = x <=+ y``

val _ = blast_true
  ``(w2w (x:word30) << 2) :word32 <+ (w2w (y:word30) << 2) = x <+ y``

val _ = blast_true
  ``((x:word32) && 3w = 0w) /\ ~(x + 4w = 0w) ==> x <+ x + 4w``

val _ = blast_true
  ``((x:word32) && 3w = 0w) ==>
    (((x + y) && 3w = 0w) = ((y:word32) && 3w = 0w))``

val _ = blast_true
  ``((x:word32) && 3w = 0w) ==>
    (((x - y) && 3w = 0w) = ((y:word32) && 3w = 0w))``

val _ = blast_true
  ``((x:word32) && 3w = 0w) ==>
    (((y - x) && 3w = 0w) = ((y:word32) && 3w = 0w))``

val _ = blast_true
  ``((x:word32) && 3w = 0w) ==>
    (((y + x) && 3w = 0w) = ((y:word32) && 3w = 0w))``

val _ = blast_true
  ``((x - 4w:word32) && 3w = 0w) = ((x:word32) && 3w = 0w)``

val _ = blast_true
  ``((x - 4w * a:word32) && 3w = 0w) = ((x:word32) && 3w = 0w)``

val _ = blast_true
  ``((66 >< 0) :bool[67] -> bool[128])
    ((((0 >< 0) :bool[unit] -> bool[67])
     ~(((65 >< 65) :bool[66] -> bool[unit]) w)) << 65 +
      (((64 >< 0) :bool[66] -> bool[67]) w) + 0x40000000000000000w) =
      (((0 >< 0) :bool[unit] -> bool[128])
      ~(((65 >< 65) :bool[66] -> bool[unit]) w)) << 65 +
      (((64 >< 0) :bool[66] -> bool[128]) w) + 0x40000000000000000w``

val _ = blast_true
  ``!w. (sw2sw :bool[32] -> bool[64]) w =
      ((w2w :bool[32] -> bool[64])
        ((w2w :bool[16] -> bool[32])
          (((15 >< 0) :bool[32] -> bool[16]) w))) +
      ((sw2sw :bool[16] -> bool[64])
        ((w2w :bool[32] -> bool[16]) (w >>> 16))) << 16``

val _ = blast_true
  ``!(w: 18 word).
       (sw2sw w): 32 word =
       w2w ((16 >< 0) w: 17 word) + 0xfffe0000w +
       ((0 >< 0) (~(17 >< 17) w:bool [unit]) << 17):32 word``

val _ = blast_true
  ``!w:word32. ~word_lsb (w << 2)``

val _ = blast_true
  ``!w:word32. ~word_msb (w >>> 2)``

val _ = blast_true
  ``!w:word32. word_lsb (w >> 2 #<< 2) = word_msb w``

val _ = blast_true
  ``!w:word32. w ' 3 ==> (word_bit 4 ((3 --- 1) w))``

val _ = blast_true
  ``!w:word16. word_reverse (word_reverse w) = w``

val _ = blast_true
  ``!a b:word8. word_reverse a || word_reverse b = word_reverse (a || b)``

val _ = blast_true
  ``(4 >< 1) (bit_field_insert 4 1 (a:word4) (b:word32) + w2w (-a) << 1) =
    0w:word4``

val _ = blast_true
  ``!a b:word8.
     ~(a ' 3) /\ ~(b ' 3) ==>
     (((7 >< 4) a + ((7 >< 4) b) : word4) @@ (w2w b + w2w a :word4) = a + b)``

val _ = blast_true
  ``~a ' 7 ==>
     ((31 >< 24)
      (word_replicate 4 (a:word8) + word_replicate 4 (a:word8) :word32) =
      2w * a)``

val _ = blast_true
  ``!a:word8. a <+ 4w ==> a <+ 8w``

val _ = blast_true
  ``!a:word8. a <+ 4w ==> (a + a) <+ 8w``

val _ = blast_true
  ``!a:word8. a <+ 4w /\ b <+ a /\ c <=+ 5w ==> (b + c) <=+ 7w``

val _ = blast_true
  ``w ' 3 ==> (reduce_or (w:word8) <> 0w)``

val _ = blast_true
  ``(reduce_or (w:word8) && reduce_or (v:word8)) =
    ~(reduce_and (~w) || reduce_and (~v))``

val _ = blast_true
  ``(0w:word32 = 0xFFFFFFFFw * sw2sw (x :word8)) ==>
    ~(x ' 1 <=> ~(x ' 0))``

val _ = blast_true
  ``if (0w :bool[16]) = (x :bool[16]) && (1024w :bool[16]) then
      ~(if (0w :bool[16]) = x && (1024w :bool[16]) then
          $= (((0 :num) >< (0 :num)) (1w :bool[unit]) :bool[unit])
        else
          $= (((0 :num) >< (0 :num)) (0w :bool[unit]) :bool[unit])) (1w
           :bool[unit]) ==>
      ((1w :bool[unit]) = ~(1w :bool[unit]))
    else
      ~(if (0w :bool[16]) = x && (1024w :bool[16]) then
          $= (((0 :num) >< (0 :num)) (1w :bool[unit]) :bool[unit])
        else
          $= (((0 :num) >< (0 :num)) (0w :bool[unit]) :bool[unit])) (1w
           :bool[unit]) ==>
      ((1w :bool[unit]) = ~(0w :bool[unit]))``

val _ = blast_true
  ``SND (word_rrx (T,v:word32)) = v >>> 1 || 0x80000000w``

val _ = blast_true
  ``(a:word2) <+ b /\ b <+ c /\ c <+ d ==> (3w * d = 1w)``

val _ = blast_true
  ``(m:word8) <+ 4w /\ n <+ 4w ==> (((w <<~ m) <<~ n) = w <<~ (m + n))``

val _ = blast_true
  ``(w #<<~ m) #>>~ n = w #<<~ (m - n) : word8``

val _ = blast_true
  ``w <+ 10w /\ s <+ 3w ==> w <<~ (s + 1w) <+ 73w : word16``

val _ = blast_true
  ``w >>>~ v <=+ w : word16``

val _ = blast_true
  ``~word_msb w ==> w >>~ v <= w : word16``

val _ = blast_true
  ``w2w (a * b : word4) = 0xFw && (w2w a * w2w b) : word8``

val _ = blast_true
  ``(1w <<~ a) * b = b <<~ a : 6 word``

val _ = blast_true
  ``a <+ 10w /\ b <+ 10w ==> (a * b <=+ 81w : word8)``

val _ = blast_true
  ``(a + x + c + d - e + 0w = c + -(g - x)) = (-e = -(g + d + a))``

val _ = blast_true
  ``a << 2 + b = b + a * 4w``

val _ = blast_true
  ``(-a * (b + c) + b = -a * b) = (-a * c = -b)``

val _ = blast_true
  ``(a + 4w = b + 2w) = (a + 2w = b)``

val _ = blast_true
  ``(a + 4w = b - 2w) = (a + 6w = b)``

val _ = blast_true
  ``(-a = -b) = (a = b)``

val _ = blast_true
   ``(a + 4w = b) = (b + 4w = a : word3)``

val _ = blast_true
   ``(x + b * 4w + c * 4w = q + e * 4w - r : word3) =
     (4w * b + 4w * c + 4w * e + x + r = q)``

(* a carry inside the operand of a sum *)
val _ = blast_true
   ``(x >>~ x = 0w) \/ (x >>~ x = 0xFFw : word8)``

(* a wide literal mask *)
val _ = blast_true
   ``!a:word128. a << 8 >>> 8 = a && 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFw``

(* the same literals in a second call: literal bits remembered by one
   call must not be reused by the next *)
val lit_extract_tm =
   ``((15 >< 8)
        (((1w : word1) @@ (((v2w [F] : word1) @@ (((212w : word9) @@
          (((31w : word5) @@ (((5w : word4) @@ (((0w : word1) @@
          (((1w : word1) @@ (((31w : word5) @@ (n2w dst : word5))
          : word10)) : word11)) : word12)) : word16)) : 21 word))
          : word30)) : 31 word)) : word32) : word8) =
     v2w [F; T; F; T; F; T; T; T]``
val _ = blast_true lit_extract_tm
val _ = blast_true lit_extract_tm

val _ = print "\nsimplifier tests\n\n"

val _ = srw_true
  ``0x20000000w || 0w || w : word32 = w || 0x20000000w``

val _ = srw_true
  ``32w && w && 0w = 0w : word32``

val _ = srw_true
  ``15w && a || (a ?? -1w) = word_T: word4``

val () = qtest_conv "WORD_GROUND_CONV" wordsLib.WORD_GROUND_CONV
 `BIT_SET 2 5 = {2; 4}
  add_with_carry (12w:word8, 11w, T) = (24w,F,F)
  bit_count (0b101101w: word8) = 4
  bit_count_upto 3 (0b101101w: word8) = 2
  concat_word_list [1w; 2w: word8] = 513w: word16
  l2w 10 [1; 2] : word16 = 21w
  reduce_and (0xFw: word4) = 1w
  reduce_nand (0xFw: word4) = 0w
  reduce_nor (0xFw: word4) = 0w
  reduce_or (0xFw: word4) = 1w
  reduce_or (0xFw: word4) = 1w
  reduce_or (0xFw: word4) = 1w
  s2w 16 UNHEX "F0" : word8 = 240w
  saturate_add 12w 4w : word4 = 15w
  saturate_mul 12w 4w : word4 = 15w
  saturate_n2w 18 : word4 = 15w
  saturate_sub 3w 10w : word4 = 0w
  saturate_w2w (18w: word8) : word4 = 15w
  sw2sw (15w: word4) : word8 = 255w
  w2l 2 (0b1011w: word4) = [1; 1; 0; 1]
  w2n (3w: word4) = 3
  w2s 16 HEX (0xF0w: word8) = "F0"
  w2w (15w: word4) : word8 = 15w
  word_1comp (14w: word4) = 1w
  word_2comp (14w: word4) = 2w
  word_H: word8 = 127w
  word_L: word8 = 128w
  word_T: word8 = 255w
  word_abs (255w: word8) = 1w
  word_add 3w 4w : word8 = 7w
  word_and 3w 5w : word8 = 1w
  word_asr_bv 254w 1w : word8 = 255w
  word_asr 254w 1 : word8 = 255w
  word_bit 2 (0b101w: word4) = T
  word_bits 3 2 (0b10101w: word8) = 1w
  word_compare 3w (4w: word4) = 0w
  word_concat (3w: word4) (4w: word4) = 52w: word8
  word_div 8w 2w = 4w : word8
  word_extract 7 4 (0xF0w: word8) = 15w : word4
  word_from_bin_list [1; 0; 1; 1] = 0b1101w: word4
  word_from_bin_string "1011" = 0b1011w: word4
  word_from_dec_list [9; 8] = 89w: word8
  word_from_dec_string "89" = 89w: word8
  word_from_hex_list [10; 11] = 0xBAw: word8
  word_from_hex_string "BA" = 0xBAw: word8
  word_from_oct_list [7] = 7w: word8
  word_from_oct_string "7" = 7w: word8
  word_ge (3w: word4) 2w = T
  word_gt (3w: word4) 2w = T
  word_hi (3w: word4) 2w = T
  word_hs (3w: word4) 2w = T
  word_join (3w: word4) (4w: word4) = 52w: (4 + 4) word
  word_le (3w: word4) 2w = F
  word_lo (3w: word4) 2w = F
  word_ls (3w: word4) 2w = F
  word_lt (3w: word4) 2w = F
  word_len (3w: word4) = 4
  word_log2 (3w: word4) = 1w
  word_lsb (3w: word4) = T
  word_lsl_bv 254w 1w : word8 = 252w
  word_lsl 254w 1 : word8 = 252w
  word_lsr_bv 254w 1w : word8 = 127w
  word_lsr 254w 1 : word8 = 127w
  word_max (3w: word4) 2w = 3w
  word_min (3w: word4) 2w = 2w
  word_mod (3w: word4) 2w = 1w
  word_msb (3w: word4) = F
  word_mul (3w: word4) 2w = 6w
  word_nand (3w: word4) 2w = 13w
  word_nor (3w: word4) 2w = 12w
  word_or (3w: word4) 2w = 3w
  word_quot 8w 2w = 4w : word8
  word_replicate 2 (15w: word4) = 0xFFw: word8
  word_rem (3w: word4) 2w = 1w
  word_reverse (0b1011w: word4) = 0b1101w
  word_rol_bv 254w 1w : word8 = 253w
  word_rol 254w 1 : word8 = 253w
  word_ror_bv 254w 1w : word8 = 127w
  word_ror 254w 1 : word8 = 127w
  word_rrx (T, 254w : word8) = (F, 255w)
  word_sign_extend 4 (0xFw: word16) = 0xFFFFw
  word_signed_bits 7 4 (0xE0w: word16) = 0xFFFEw
  word_slice 7 4 (0xEFw: word16) = 0xE0w
  word_smax (3w: word4) 2w = 3w
  word_smin (3w: word4) 2w = 2w
  word_sub 3w 4w : word8 = 255w
  word_to_bin_list (0b1011w: word4) = [1; 1; 0; 1]
  word_to_bin_string (0b1011w: word4) = "1011"
  word_to_dec_list (1234w: word16) = [4; 3; 2; 1]
  word_to_dec_string (1234w: word16) = "1234"
  word_to_hex_list (0x1234w: word16) = [4; 3; 2; 1]
  word_to_hex_string (0x1234w: word16) = "1234"
  word_to_oct_list (34w: word16) = [2; 4]
  word_to_oct_string (34w: word16) = "42"
  word_xnor 3w 5w : word8 = 249w
  word_xor 3w 5w : word8 = 6w
  `

val _ = List.app (test_fail "WORD_GROUND_CONV" wordsLib.WORD_GROUND_CONV)
  [“w2w (1w:'a word) : 'b word”, “(f:'a -> 'b) x”, “f (1w:word8) : word8”,
   “word_from_hex_list [18446744073709551616] : 'a word”,
   “word_from_hex_list [18446744073709551616] : word8”]


val elapsed = Timer.checkRealTimer tt

val _ = print ("\nTotal time: " ^ Lib.time_to_string elapsed ^
               "\n\nbitstringLib tests\n\n");

(* bitstringLib tests *)
val _ = List.app convtest [
      ("v2w_n2w_CONV (v2w [F; F] : bool[2])", bitstringLib.v2w_n2w_CONV,
       “v2w [F; F] : bool[2]”, “0w : bool[2]”),
      ("v2w_n2w_CONV (v2w [T; F] : bool[2])", bitstringLib.v2w_n2w_CONV,
       “v2w [T; F] : bool[2]”, “2w : bool[2]”),
      ("v2w_n2w_CONV (v2w [T; F; T] : bool[3])", bitstringLib.v2w_n2w_CONV,
       “v2w [T; F; T] : bool[3]”, “5w : bool[3]”),
      ("n2w_v2w_CONV (10w : word4)", bitstringLib.n2w_v2w_CONV,
       “10w : word4”, “v2w [T; F; T; F] : word4”),
      ("FIX_CONV (fixwidth 3 [F; T])", bitstringLib.FIX_CONV,
       “fixwidth 3 [F; T]”, “[F;F;T]”),
      ("FIX_CONV (fixwidth 3 [T; F; F; T])", bitstringLib.FIX_CONV,
       “fixwidth 3 [T; F; F; T]”, “[F;F;T]”),
      ("FIX_v2w_CONV (v2w [F;T] : word4)", bitstringLib.FIX_v2w_CONV,
       “v2w [F; T] : word4”, “v2w [F; F; F; T] : word4”)
    ]


val _ = convtest
  ("words_compset ALL_DISTINCT singleton",
   computeLib.CBV_CONV wordsLib.words_compset,
   “ALL_DISTINCT [NONE : num option]”, “T”)

(* WORD_CANCEL_CONV_WITH consults the caller's classifier and, given a
   correct one, agrees with WORD_CANCEL_CONV. *)
local
  fun eval_classify calls tm =
    let
      fun holds t = can EQT_ELIM (wordsLib.WORD_EVAL_CONV t)
      val L = wordsSyntax.mk_word_L (wordsSyntax.dim_of tm)
    in
      calls := !calls + 1;
      SOME {negative = holds (wordsSyntax.mk_word_msb tm),
            minimum = holds (mk_eq (tm, L))}
    end
  fun check tm =
    let
      val calls = ref 0
      val conv = wordsLib.WORD_CANCEL_CONV_WITH (eval_classify calls)
      val expected = concl (wordsLib.WORD_CANCEL_CONV tm)
    in
      tprint ("WORD_CANCEL_CONV_WITH: " ^ term_to_string tm);
      require_msg
        (check_result (fn th => aconv (concl th) expected andalso !calls > 0))
        thm_to_string conv tm
    end
in
  val _ = List.app check
    [“3w * a + b = a + b : word8”, “a + 255w * b = a : word8”,
     “a + b = 128w * a + b : word8”]
end

(* blastLib's parameterised entry points: with stock arguments they agree
   with the plain versions, and the caller's wrapper is used. *)
local
  val stock_simp = WORD_SIMP_CONV_WITH_CANCEL wordsLib.WORD_CANCEL_ss
  val blast_tm = “(a:word4) + b = (a ?? b) + ((a && b) << 1)”
in
  val _ = tprint "BBLAST_CONV_WITH_PROFILES with stock normalizer"
  val _ = let
    val calls = ref 0
    fun wrap c t = (calls := !calls + 1; c t)
    val expected = concl (BBLAST_CONV blast_tm)
  in
    require_msg
      (check_result (fn th => aconv (concl th) expected andalso !calls > 0))
      thm_to_string (BBLAST_CONV_WITH_PROFILES stock_simp wrap) blast_tm
  end

  val _ = tprint "BBLAST_CONV_WITH_STAGES decides with stock stages"
  val _ = require_msg
    (check_result (fn th => null (hyp th) andalso
                            aconv (rhs (concl th)) T))
    thm_to_string
    (BBLAST_CONV_WITH_STAGES
       {word_simp = stock_simp, bit_blast = Lib.mapfilter,
        rewrite = Rewrite.ONCE_REWRITE_CONV, prover = I})
    blast_tm

  val _ = tprint "BIT_BLAST_CONV has no carry hypotheses"
  val _ = require_msg (check_result (null o hyp)) thm_to_string
    BIT_BLAST_CONV “(a:word4) + b = c”

  val _ = tprint "BBLAST_PROVE_WITH_CONVERSION BBLAST_CONV proves"
  val _ = require_msg
    (check_result (aconv “?x:word4. x + 1w = 0w” o concl))
    thm_to_string (BBLAST_PROVE_WITH_CONVERSION BBLAST_CONV)
    “?x:word4. x + 1w = 0w”
end

val _ = OS.Process.exit OS.Process.success
