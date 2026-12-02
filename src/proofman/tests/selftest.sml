open HolKernel Parse goalStack Tactic Tactical
open testutils

val _ = new_theory "scratch"

val _ = HOLFlags.set_bflag (Parse.avoid_unicode, true)

val _ = HOLFlags.set_bflag (goalStack.chatting, false)

val _ = tprint "Itself case-eq properly polymorphic"
val _ =
    let
      open boolLib
      val cthm = TypeBase.case_eq_of ``:'a itself``
      val l = cthm |> concl |> lhs |> lhs
      val (_, args) = strip_comb l
      val xv = hd args
    in
      if xv |> type_of |> Type.polymorphic then OK()
      else die "FAILED!"
    end

val _ = tprint "Type parsing with newlines"
val ty = ``:
   'a
``;
val _ = if Type.compare(ty,Type.alpha) = EQUAL then OK()
        else die ("\nFAILED: got (" ^ type_to_string ty ^ ")")

local
infixr $
fun f $ x = mk_comb(f,x)
val f = mk_var("f", alpha --> alpha)
val gg = mk_var("g", beta --> gamma --> alpha)
val g = mk_var("g", gamma --> alpha)
val x = mk_var("x", gamma)
val b = mk_var("b", beta)
val fgx = f $ g $ x
in

val _ = tprint "Parsing dollar-sign terms (1)"
val res1 = “^f $ ^g $ x”
val _ = if aconv res1 fgx then OK() else die "FAILED"

val _ = tprint "Parsing dollar-sign terms (2)"
val res2 = “^f (^f $ ^g $ ^x)”
val _ = if aconv res2 (mk_comb(f, fgx)) then OK() else die "FAILED"

val _ = tprint "Parsing dollar-sign terms (3)"
val res3 = “^f $ ^gg b $ x”
val _ = if aconv res3 (f $ (gg $ b) $ x) then OK() else die "FAILED"
end (* dollar-sign tests local *)

val _ = tprint "test of flatn"
val _ = let
    val g = ([], ``a ==> b ==> c ==> d ==> e ==> a /\ b /\ c /\ d /\ e``) : goal
    val gstk = new_goal g Lib.I ;
    val gstk = expand (REPEAT DISCH_TAC) gstk ;
    val gstk = expand (REVERSE CONJ_TAC) gstk ;
    val gstk = expand (REVERSE CONJ_TAC) gstk ;
    val gstk = expand (REVERSE CONJ_TAC) gstk ;
    val gstk = expand (REVERSE CONJ_TAC) gstk ;
    val gstk = expand ALL_TAC gstk  ; val 1 = length (top_goals gstk) ;
    val gstk = flatn gstk 2 ; val 3 = length (top_goals gstk) ;
    val gstk = flatn gstk 2 ; val 5 = length (top_goals gstk) ;
    val gstk = flatn gstk 2 ; val 5 = length (top_goals gstk) ;
    val gstk = expand_list (ALLGOALS (FIRST_ASSUM ACCEPT_TAC)) gstk ;
    val th = extract_thm gstk ;
  in if pair_eq (list_eq aconv) aconv (hyp th, concl th) g then OK()
     else die "FAILED"
  end ;

fun mkstk0 t tacopt =
  let
    open goalStack
    val g0 = new_goal ([], t) (fn x => x)
  in
    case tacopt of
        NONE => g0
      | SOME t => expand t g0
  end

fun mkstk t = mkstk0 t (SOME (rpt strip_tac))

val _ = HOLFlags.set_flag (goalStack.other_subgoals_limit, 5)

val _ = current_backend := PPBackEnd.vt100_terminal;

fun blue s = "\027[0;1;34m" ^ s ^ "\027[0m"
fun stksfx n = "\n\n" ^ Int.toString n ^ " subgoals"

fun goalstr slist =
  "\n" ^ String.concatWith "\n\n" (List.rev (map blue slist)) ^
  stksfx (length slist)

fun rawstr slist =
  case slist of
      [] => raise Fail "Can't happen"
    | h::t => "\n" ^ String.concatWith "\n\n" (List.rev t @ [blue h]) ^
              stksfx (length slist)

fun mkgstkstr strings =
  let
    val t = boolSyntax.list_mk_conj (map(fn s => mk_var(s,bool)) strings)
    val gstk = HOLFlags.with_bflags [(goalStack.chatting, false)] mkstk t
  in
    HOLPP.pp_to_string 70 goalStack.pp_gstk gstk
  end

fun test nm pred s =
  let
    val _ = tprint nm
    val strings = map str (explode s)
    val expected = pred strings
    val got = mkgstkstr strings
  in
    if got = expected then OK()
    else die ("\nExpected: " ^ String.toString expected ^
              "\nGot     : " ^ String.toString got)
  end

val _ = test "Stack printing; small stack" goalstr "abcde"
val _ = test "Stack printing; big stack" rawstr "abcdefg"

(* Goalstack.howmany_printed_subgoals is registered with a maximum but no
   minimum, so 0 is a value a user can set.  It reads as "print the count
   and none of the goals"; what it must not do is make a goalstack
   impossible to display at all. *)
val _ = tprint "Stack printing; howmany_printed_subgoals = 0"
val _ =
    let
      open HOLFlags
      val t = boolSyntax.list_mk_conj
                (map (fn s => mk_var(s,bool)) ["a","b","c"])
      val gstk = with_bflags [(goalStack.chatting, false)] mkstk t
      fun pr g = with_flags [(goalStack.subgoal_print_count, 0)]
                            (HOLPP.pp_to_string 70 goalStack.pp_gstk) g
    in
      case Exn.capture pr gstk of
          Exn.Exn Interrupt => raise Interrupt
        | Exn.Exn e => die ("\nRaised " ^ General.exnMessage e)
        | Exn.Res s =>
          if String.isSubstring "3 subgoals elided" s then OK()
          else die ("\nGot: " ^ String.toString s)
    end

fun narrow_uni_off f =
  HOLPP.pp_to_string 50
       (f |> with_flag (Parse.current_backend, PPBackEnd.raw_terminal)
          |> HOLFlags.with_bflags [(Parse.avoid_unicode, true)])

val ppgstk = narrow_uni_off goalStack.pp_gstk

fun mkgstkstr t =
  let
    val gstk = HOLFlags.with_bflags [(goalStack.chatting, false)] mkstk t
  in
    ppgstk gstk
  end

fun mkg0 t = ppgstk (mkstk0 t NONE)

fun mkprfs t =
    let
      open Manager
      val prfs0 = PRFS []
      val p = new_goalstack ([], t) id_tacm (fn x => x)
      val prfs = add p prfs0
    in
      narrow_uni_off pp_proofs prfs
    end

fun testf(nm, t, mk, expected) =
  let
    val _ = tprint nm
    val gstr = mk t
  in
    if expected = gstr then OK()
    else die ("\nFAILED: got:\n\"" ^ String.toString gstr ^ "\"\n" ^
              "Expected:\n\"" ^ String.toString expected ^ "\"\n")
  end

val _ = List.app testf [
("Stack printing; breaks in multiple assumptions",
 ``(P a b ==> !x y z. Q a x /\ R b y (f z) ==> R2 (ggg a b x y)) /\
   P (f a) (hhhh b) ==>
     R2 (ggg (hhhh a) b c dd)``,
 HOLFlags.with_bflags [(goalStack.goal_at_top, true)] mkgstkstr,
 "\n\
 \     R2 (ggg (hhhh a) b c dd)\n\
 \------------------------------------\n\
 \ 0.  P a b ==>\n\
 \     !x y z.\n\
 \       Q a x /\\ R b y (f z) ==> R2 (ggg a b x y)\n\
 \ 1.  P (f a) (hhhh b)\n"),
("Stack printing; more than 10 assumptions",
 ``p1 /\ p2 /\ p3 /\ p4 /\ p5 /\ p6 /\ p7 /\ p8 /\ p9 /\ p10 /\ p11 ==> q``,
 HOLFlags.with_bflags [(goalStack.goal_at_top, true)] mkgstkstr,
 "\n\
 \     q\n\
 \------------------------------------\n\
 \ 0.  p1\n\
 \ 1.  p2\n\
 \ 2.  p3\n\
 \ 3.  p4\n\
 \ 4.  p5\n\
 \ 5.  p6\n\
 \ 6.  p7\n\
 \ 7.  p8\n\
 \ 8.  p9\n\
 \ 9.  p10\n\
 \10.  p11\n"),
("Stack printing; initial goal", ``p /\ q ==> p``, mkg0,
 "Initial goal:\n\
 \\n\
 \p /\\ q ==> p"),
("Proofs printing; initial goal", ``p /\ q``, mkprfs,
 "Proof manager status: 1 proof.\n\
 \1. Incomplete goalstack:\n\
 \     Initial goal:\n\
 \     p /\\ q")
]

val _ = Parse.current_backend := PPBackEnd.raw_terminal

val _ =
 let fun testr (w,s) =
       Portable.with_flag(testutils.linewidth,w) tpp s
 in app testr
            [(20, "f\n  (longterm =\n   longterm)"),
             (20, "f\n  (term001 = term002)"),
             (30, "let\n\
                  \  v =\n\
                  \    if gd then th\n\
                  \    else if gd then th\n\
                  \    else el\n\
                  \in\n\
                  \  v /\\ y"),
             (80, "f\n\
                  \  (let\n\
                  \     x = long expression;\n\
                  \     y = long expression;\n\
                  \     z = long expression\n\
                  \   in\n\
                  \     x /\\ y /\\ z)"),
             (80, ">")
            ]
 end

val _ = List.app tpp ["$var$(*\\))", "$var$((*\\z)"]

val _ = let
  open boolSyntax
  fun parse s =
      HOLFlags.with_bflags [(Parse.notify_on_tyvar_guess, false)] Parse.Term [QUOTE s]
  fun tts t = HOLFlags.with_bflags [(show_types, true)] term_to_string t
  fun roundtrip t =
    (tprint ("Round-tripping "^term_to_string t);
     require_msg (check_result (aconv t)) term_to_string (parse o tts) t)
in
  List.app (ignore o roundtrip) [
    mk_var(" ", alpha),
    mk_conj(mk_var("(*", bool), mk_var("*)", bool)),
    mk_comb(mk_var("(**", bool --> bool),
            mk_disj(mk_var("p", bool), mk_var("**)", bool))),
    mk_comb(mk_var("f", beta-->beta), mk_var("x", beta)),
    list_mk_comb(mk_var("f", alpha-->(beta-->beta)),
                 [mk_var("  ", alpha), mk_var("x", beta)])
  ]
end


val goalprint =
    HOLPP.pp_to_string 75(
      HOLPP.block HOLPP.CONSISTENT 0 o
      HOLPP.pr_list goalStack.pp_goal [HOLPP.NL, HOLPP.NL]
    )

val _ = let
  open boolLib
  val _= tprint "term_tactic.fv_term"
  val b = mk_var("b", bool) and c = mk_var("c", bool)
  fun D p = ([] : term list, mk_disj p)
  val goal = D(b,c)
  val expected = [D(T,T), D(F,T), D(T,F), D(F,F)]
  fun Cases t = STRUCT_CASES_TAC (SPEC t BOOL_CASES_AX)
in
  require_msg (check_result (list_eq goal_eq expected)) goalprint
              (fst o runtac (REPEAT (fv_term Cases))) goal
end

val _ = let
  open boolLib
  val longty = “:('a -> 'b) -> ('c itself -> 'a -> bool) -> 'a -> bool”
  val f = mk_var("f", longty)
  val P = mk_var("P", longty --> bool)
  val _ = new_constant("I", “:'a -> 'a”)
  val Itm = mk_const("I", longty --> longty)
  val _ = new_constant ("EMPTY", “:'a -> bool”)
  val _ = new_constant ("INSERT", “:'a -> ('a -> bool) -> 'a -> bool”)
  val _ = add_listform {leftdelim = [TOK "{"], rightdelim = [TOK "}"],
                        separator = [TOK ";", BreakSpace(1,0)],
                        cons = "INSERT", nilstr = "EMPTY",
                        block_info = (PP.INCONSISTENT, 1)};
(* This looks funky : the invocation of term_to_string is done under a
   different linewidth than the invocation of tpp_expected *)
(*  fun test (wdth, s, t) =
      with_flag(Globals.linewidth,wdth)
               (HOLFlags.with_bflags [(Parse.show_types, true)] tpp_expected)
               {input = HOLFlags.with_bflags [(Parse.show_types, true)] term_to_string t,
                output = s,
                testf = fn s =>
                           "Width=" ^ Int.toString wdth ^
                           " type-annotation of “" ^ s ^ "”"}
*)
fun test (wdth, s, t) =
  let val tstr =
          with_flag (Globals.linewidth,wdth)
                    (HOLFlags.with_bflags [(show_types, true)] term_to_string)
                    t
      val _ = print ("\ntstr:\n\n"^tstr^"\n\n")
  in with_flag(testutils.linewidth,wdth)
       (HOLFlags.with_bflags [(show_types, true)] tpp_expected)
       {input = tstr,
        output = s,
        testf = fn s => "Width=" ^ Int.toString wdth ^
                        " type-annotation of “" ^ s ^ "”"}
  end
in
  List.app test [
    (75,
     "(P :(('a -> 'b) -> ('c itself -> 'a -> bool) -> 'a -> bool) -> bool)\n\
     \  (f :('a -> 'b) -> ('c itself -> 'a -> bool) -> 'a -> bool)",
     mk_comb(P,f)),
    (75, "I (f :('a -> 'b) -> ('c itself -> 'a -> bool) -> 'a -> bool)",
     mk_comb(Itm,f)),
    (55, "I\n\
         \  (f :('a -> 'b) ->\n\
         \      ('c itself -> 'a -> bool) -> 'a -> bool)",
     mk_comb(Itm,f)),
    (55, "({} :(('a -> 'b) ->\n\
         \      ('c itself -> 'a -> bool) -> 'a -> bool) -> bool)",
     mk_const("EMPTY", longty --> bool))
  ]
end

val _ = let
  open boolLib
  val _= tprint "term_tactic.first_fv_term"
  fun G t = ([] : term list, t)
  val f = mk_var("f", bool --> alpha)
  val goal = G “^f x = y”
  val expected = [G “^f T = y”, G “^f F = y”]
  fun Cases t g = STRUCT_CASES_TAC (SPEC t BOOL_CASES_AX) g
in
  require_msg (check_result (list_eq goal_eq expected)) goalprint
              (fst o runtac (first_fv_term Cases)) goal
end

val _ = let
  open boolLib
  val _ = tprint "Trivial resolve_then"
  val ith = AND_CLAUSES |> SPEC_ALL |> CONJUNCTS |> hd |> GEN “t:bool”
  val G = ([] : term list, “T /\ p <=> p”)
  val tac = VALID (goal_assum (resolve_then Any mp_tac ith))
in
  require_msg (check_result null) goalprint (fst o runtac tac) G
end

val _ = let
  open boolLib
  val a = “P (c:'a) (d:'b) : bool”
  val tac = resolve_then (Pos hd) mp_tac boolTheory.EQ_REFL (ASSUME a)
in
  shouldfail {checkexn = is_struct_HOL_ERR "Tactic",
              printarg = K "resolve_then fails with HOL_ERR",
              printresult = goalprint,
              testfn = #1 o runtac (VALID tac)} ([a], “p \/ q”)
end

val _ = let
  open boolLib
  val _ = tprint "PAT_ASSUM with type variables"
  val asl = [“x:'a = y”, “u:'b = v”]
  val p = mk_var("p", bool)
  val G = (asl, p)
  val tac = Tactical.PAT_ASSUM “_ = v:'b” MP_TAC
  fun verdict [(asl',sg)] = tml_eq asl' asl andalso sg ~~ “(u:'b = v) ==> p”
    | verdict _ = false
in
  require_msg (check_result verdict) goalprint (fst o runtac tac) G
end

val _ = let
  open boolLib
  val _ = tprint "POP_LAST_ASSUM succeeds"
  val asl = [“x:'a = y”, “x:'a = z”]
  val g = “(P:'a -> bool) x”
  fun verdict [(asl',sg)] = tml_eq asl' [“x:'a = y”] andalso
                            sg ~~ “(P:'a -> bool) z”
    | verdict _ = false
in
  require_msg (check_result verdict) goalprint
              (fst o runtac (POP_LAST_ASSUM (REWRITE_TAC o single)))
              (asl,g)
end

val _ = let
  open boolLib
in
  shouldfail {checkexn = is_struct_HOL_ERR "Tactical",
              testfn = fst o runtac (POP_LAST_ASSUM (REWRITE_TAC o single)),
              printresult = goalprint,
              printarg = fn _ => "POP_LAST_ASSUM fails (no assums)"}
             ([], “(P:'a -> bool) x”)
end


val _ = new_constant ("foo", bool --> bool --> bool);
val foo1y = "p /\\ (q ~~ r)"
val foo1n = "p /\\ q ~~ r"
val foo2n = "q ~~ r"
val foo2y = "(q ~~ r)"
val foo3y = "if (q ~~ r) then a else b"
val foo3n = "if q ~~ r then a else b"
fun dotests nm psty tests =
    let
      val _ = print (nm ^ "\n")
      val _ = remove_termtok {term_name = "foo", tok = "~~"}
      val _ = temp_add_rule {term_name = "foo",
                             paren_style = psty,
                       block_style = (AroundEachPhrase, (PP.CONSISTENT,0)),
                       pp_elements = [HardSpace 1, TOK "~~", BreakSpace(1,0)],
                       fixity = Infixl 500}
    in
      app tpp tests
    end

val _ = dotests "With IfNotTop{realonly=true}" (IfNotTop{realonly=true})
                [foo1y, foo2n, foo3y]
val _ = dotests "With IfNotTop{realonly=false}" (IfNotTop{realonly=false})
                [foo1y, foo2n, foo3n]
val _ = dotests "With Always" Always [foo1y, foo2y, foo3y]
val _ = dotests "With OnlyIfNecessary" OnlyIfNecessary [foo1n, foo2n, foo3n]

(* A repeat frame closes by replaying its body per goal and assembling
   the validations itself.  It used to hand each goal's subgoal
   theorems to the body's validation in reverse, so a body that splits
   a goal proved the wrong thing -- here `p /\ q' for the goal
   `q /\ p', which typechecks and so went unnoticed. *)
val _ = tprint "select_lt gives the selected goals their own theorems"
val _ =
    let
      (* `>>~-' selects the goals a pattern matches, leaves the rest
         stashed, and runs its tactic on the selection.  The selected
         and stashed counts differ here -- one is taken, two are left
         -- which is what the bug needed: the focus was handed the
         *stashed* goals' validation, so `finish' fed it the wrong
         number of theorems and `Lib.split_after' raised.  Only
         `finish' runs validations, so the goals looked right the whole
         way and a completed proof reported "No subgoals but proof
         incomplete". *)
      val tm = “p ∧ q ∧ r ⇒ p ∧ q ∧ r”
      val ctxt = Context.snapshot()
      fun ex tac st = goalFrag.expand tac ctxt st
      val st = ex (REPEAT STRIP_TAC) (goalFrag.new_goal ([], tm))
      val st = goalFrag.open_select_lt st
      (* Succeeds on the `p' goal and fails on the other two, which is
         how the selection is made. *)
      val st = ex (ACCEPT_TAC (ASSUME “p:bool”)) st
      val st = goalFrag.next_select_lt st
      val st = goalFrag.close_paren (goalFrag.open_paren st)
      val st = goalFrag.close_paren st
      val st = ex (FIRST_ASSUM ACCEPT_TAC) st
      val th = goalFrag.finish st
    in
      if aconv (concl th) tm then OK()
      else die ("proved " ^ term_to_string (concl th))
    end

val _ = tprint "select_lt keeps several selected goals in order"
(* The goals below are built directly rather than by stripping a term:
   `REPEAT STRIP_TAC' splits the conclusion as well as the antecedent,
   which leaves only atoms, and a selection made by `CONJ_TAC' then
   selects nothing at all.  A vacuous selection exercises none of the
   reassembly these three tests are about. *)
val select_asms = [“p:bool”, “q:bool”, “r:bool”, “s:bool”]
fun select_goals ws = map (fn w => (select_asms, w)) ws
fun select_check gs ths =
    if ListPair.allEq (fn ((_, w), th) => aconv (concl th) w) (gs, ths)
    then OK()
    else die ("proved " ^
              String.concatWith ", " (map (term_to_string o concl) ths))
(* Select with `tac', solve every resulting subgoal from the
   assumptions, and hand back the theorems for the original goals. *)
fun select_run tac gs =
    let
      val ctxt = Context.snapshot()
      fun ex tac st = goalFrag.expand tac ctxt st
      val st = goalFrag.open_select_lt (goalFrag.new_goal_list gs)
      val st = goalFrag.next_select_lt (ex tac st)
      val st = goalFrag.open_paren st
      val st = goalFrag.close_paren (ex (FIRST_ASSUM ACCEPT_TAC) st)
      val st = goalFrag.close_paren st
    in
      goalFrag.finish_list (ex (FIRST_ASSUM ACCEPT_TAC) st)
    end

val _ =
    let
      (* Two goals selected, one stashed, and the selected ones are
         told apart by their conclusions -- so a validation that pairs
         them the wrong way round produces the wrong theorem instead of
         quietly working, which is what one selected goal cannot
         show. *)
      val gs = select_goals [“p ∧ q”, “r ∧ s”, “q:bool”]
    in select_check gs (select_run CONJ_TAC gs) end

val _ = tprint "select_lt reassembles an interleaved selection"
val _ =
    let
      (* The selected goals are the 1st and 3rd, so the selection is
         interleaved with what it leaves behind -- which is what a
         pattern like `VAR v' does to the goals of an induction.  A
         contiguous selection cannot tell a validation that reassembles
         in the wrong order from one that does not. *)
      val gs = select_goals [“p ∧ q”, “r:bool”, “s ∧ p”]
    in select_check gs (select_run CONJ_TAC gs) end

val _ = tprint "select_lt runs each selected goal's own validation"
val _ =
    let
      (* The selected goals split into *different numbers* of subgoals
         (two and three), so the validations cannot be swapped without
         also mis-splitting the theorem list.  Selections whose goals
         split alike can survive being paired the wrong way round. *)
      val gs = select_goals [“p ∧ q”, “r ∧ s ∧ p”, “q:bool”]
    in select_check gs (select_run (CONJ_TAC THEN TRY CONJ_TAC) gs) end

val _ = tprint "close_repeat pairs subgoals with their own theorems"
val _ =
    let
      val tm = “∀p q. p ∧ q ⇒ q ∧ p”
      val ctxt = Context.snapshot()
      fun ex tac st = goalFrag.expand tac ctxt st
      val st = goalFrag.open_repeat (goalFrag.new_goal ([], tm))
      val st = goalFrag.close_repeat (ex STRIP_TAC st)
      val th = goalFrag.finish (ex (FIRST_ASSUM ACCEPT_TAC) st)
    in
      if aconv (concl th) tm then OK()
      else die ("proved " ^ term_to_string (concl th))
    end

(* `finish' closes whatever is still open with `close_paren', which
   used to repeat a `Repeat' frame's body over the whole goal list
   until it failed.  Over no goals nothing fails, so a repeat whose
   body had solved everything looped: the failure mode is a hang. *)
val _ = tprint "finish closes an open repeat that solved its goal"
val _ =
    let
      val tm = “p ⇒ p”
      val ctxt = Context.snapshot()
      fun ex tac st = goalFrag.expand tac ctxt st
      val st = goalFrag.open_repeat (goalFrag.new_goal ([], tm))
      val th = goalFrag.finish
                 (ex (STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC) st)
    in
      if aconv (concl th) tm then OK()
      else die ("proved " ^ term_to_string (concl th))
    end

(* And the whole-list version stopped as soon as any one goal failed,
   which REPEAT does not: it carries on with every goal where the
   body still applies. *)
val _ = tprint "close_paren repeats goal by goal, as close_repeat does"
val _ =
    let
      val ctxt = Context.snapshot()
      fun ex tac st = goalFrag.expand tac ctxt st
      val st = goalFrag.open_repeat
                 (goalFrag.new_goal ([], “(a ∧ b) ∧ c”))
      val gs = goalFrag.top_goals (goalFrag.close_paren (ex CONJ_TAC st))
    in
      if length gs = 3 then OK()
      else die (Int.toString (length gs) ^ " goals")
    end

(* FIRST_PROVE runs each alternative as `t THEN NO_TAC', so one that
   makes progress but leaves goals has failed.  Replayed with FIRST's
   `next_first', CONJ_TAC's two goals were kept and the alternative
   that proves the goal never ran. *)
val _ = tprint "next_first_prove skips an alternative that leaves goals"
val _ =
    let
      val tm = “T ∧ T”
      val ctxt = Context.snapshot()
      fun ex tac st = goalFrag.expand tac ctxt st
      val st = goalFrag.open_first (goalFrag.new_goal ([], tm))
      val st = goalFrag.next_first_prove (ex CONJ_TAC st)
      val st = ex (CONJ_TAC THEN ACCEPT_TAC boolTheory.TRUTH) st
      val th = goalFrag.finish (goalFrag.close_first_prove st)
    in
      if aconv (concl th) tm then OK()
      else die ("proved " ^ term_to_string (concl th))
    end

val _ = tprint "close_first_prove fails if no alternative proves the goal"
val _ =
    let
      val ctxt = Context.snapshot()
      val st = goalFrag.open_first (goalFrag.new_goal ([], “T ∧ T”))
      val st = goalFrag.expand CONJ_TAC ctxt st
      (* A HOL_ERR in particular: it is what an enclosing alternative's
         `mapHandled' turns into that alternative's failure. *)
      val st' = goalFrag.close_first_prove st
    in
      die (Int.toString (length (goalFrag.top_goals st')) ^ " goals")
    end handle HOL_ERR e =>
                 if top_function_of e = "FIRST_PROVE" then OK()
                 else die ("raised " ^ format_ERR e)

(* The three things the goal state is made of are also asked for one at
   a time: a client that pins the first two above a scrolling view of
   the third would otherwise show them twice.  See `focus_note' and
   `pp_goals_only'. *)
val _ = tprint "focus_note says what closing the frame will show"
val _ =
    let
      val ctxt = Context.snapshot()
      fun ex tac st = goalFrag.expand tac ctxt st
      (* Two subgoals, the first taken into a `>-' frame and then
         proved: the focus is empty but the frame has not closed, which
         is the state that has something to say above the goals. *)
      val st = ex STRIP_TAC (goalFrag.new_goal ([], “p ⇒ p ∧ p”))
      val st = ex CONJ_TAC st
      val st = goalFrag.open_then1 st
      val st = ex (FIRST_ASSUM ACCEPT_TAC) st
    in
      case (goalFrag.top_goals st, goalFrag.focus_note st) of
        ([], SOME s) =>
          if s = "Focused subgoal(s) solved; remaining after close:"
          then OK() else die ("said " ^ s)
      | ([], NONE) => die "said nothing"
      | (_, _) => die "the focus was not solved"
    end

val _ = tprint "and a goal with goals in it has nothing to add"
val _ =
    let
      val st = goalFrag.new_goal ([], “p ⇒ p”)
    in
      if isSome (goalFrag.focus_note st) then die "spoke up" else OK()
    end

val _ = tprint "pp_goals_only leaves out what is asked for separately"
val _ =
    let
      val ctxt = Context.snapshot()
      fun ex tac st = goalFrag.expand tac ctxt st
      val st = ex STRIP_TAC (goalFrag.new_goal ([], “p ⇒ p ∧ p”))
      val st = ex CONJ_TAC st
      val st = goalFrag.open_then1 st
      val st = ex (FIRST_ASSUM ACCEPT_TAC) st
      fun render pp = PP.pp_to_string 70 pp st
      val full = render goalFrag.pp_goalstate
      val bare = render goalFrag.pp_goals_only
      fun has s t = String.isSubstring s t
    in
      (* The tags and the note are in one and not the other; the goal
         itself is in both, or the bare printer has dropped too much. *)
      if has "inside >-" full andalso has "Focused subgoal(s)" full
         andalso not (has "inside >-" bare)
         andalso not (has "Focused subgoal(s)" bare)
         andalso has "0." bare
      then OK() else die ("\nfull:\n" ^ full ^ "bare:\n" ^ bare)
    end

local
  open HOLFlags
  val slot = Context.Data.new {name = "proofman-selftest.marker",
                               empty = "ambient", pp = fn s => s}
  val ctxt = Context.Data.put slot "explicit" (Context.snapshot())
  val seen = ref ""
  fun record_tac g c = (seen := Context.Data.get slot c; ALL_TAC g c)
  fun record_ltac gs c = (seen := Context.Data.get slot c; ALL_LT gs c)
  val gstk0 = with_bflags [(goalStack.chatting, false)]
                          (new_goal ([], “p ⇒ p”)) Lib.I
  (* The step runs with the live slot set to "live", after `f` has been
     applied to everything but the goalstack, so a context read any
     earlier than the step itself shows up as "ambient". *)
  fun check nm expected f =
      (tprint nm;
       seen := "";
       ignore (with_bflags [(goalStack.chatting, false)]
                 (Context.Data.with_slot_value slot "live" f) gstk0);
       if !seen = expected then OK()
       else die ("saw " ^ String.toString (!seen)))
in
val _ = check "expandf_in runs the tactic in the given context"
              "explicit" (expandf_in ctxt record_tac)
val _ = check "expand_listf_in runs the tactic in the given context"
              "explicit" (expand_listf_in ctxt record_ltac)
val _ = check "expandf runs the tactic in the live context"
              "live" (expandf record_tac)
val _ = check "expand_listf runs the tactic in the live context"
              "live" (expand_listf record_ltac)
end

(* Tactics that run other tactics let an Interrupt through rather than
   turning it into a failure: a timer that interrupts the work once
   must stop it. *)
local
  open boolLib
  fun interrupted f x =
      (ignore (f x); false) handle Interrupt => true | _ => false
  fun check nm f =
      (tprint nm;
       if interrupted f () then OK() else die "Interrupt lost")
  fun raise_interrupt _ _ = raise Interrupt
  val calls = ref 0
  fun first_call_interrupted _ g ctxt =
      (calls := !calls + 1;
       if !calls = 1 then raise Interrupt else ALL_TAC g ctxt)
  val _ = temp_overload_on ("qamb", boolSyntax.T)
  val _ = temp_overload_on ("qamb", boolSyntax.negation)
in
val _ = check "SELECT_LT_THEN lets an Interrupt through"
              (fn () => SELECT_LT_THEN ALL_TAC raise_interrupt
                                       [([], “p:bool”)] (Context.snapshot()))
val _ = check "Q_TAC lets an Interrupt through"
              (fn () => runtac (Q_TAC first_call_interrupted ‘qamb’)
                               ([], “p:bool”))
val _ = tprint "Q_TAC tries no other parse after an Interrupt"
val _ = if !calls = 1 then OK()
        else die ("tactic called " ^ Int.toString (!calls) ^ " times")
val _ = check "TAC_PROOF lets an interrupted validation through"
              (fn () => TAC_PROOF (([], T), fn _ => fn _ =>
                                     ([], fn _ => raise Interrupt)))
val _ = check "resolve_then lets an Interrupt from its position through"
              (fn () => runtac (resolve_then (Pos (fn _ => raise Interrupt))
                                             mp_tac boolTheory.EQ_REFL
                                             (ASSUME “P (c:'a) : bool”))
                               ([], “p:bool”))
end
