open HolKernel Parse boolLib simpLib
open testutils boolSimps

val _ = new_theory "scratch"

val failcount = ref 0
val _ = diemode := Remember failcount

val _ = Portable.catch_SIGINT()

(* earlier versions of the simplifier would go into an infinite loop on
   terms of this form. *)
val const_term = ``(ARB : bool -> bool) ((ARB : bool -> bool) ARB)``
val test_term = ``^const_term /\ x /\ y``

val _ = tprint "AC looping (if test appears to hang, it has failed)"
val _ = let
  fun kont result1 =
      let
        fun test2P th2 =
            aconv (rhs (concl (Exn.release result1))) (rhs (concl th2))
      in
        (tprint "Permuted AC arguments";
         require (check_result test2P)
                 (QCONV (SIMP_CONV bool_ss [AC CONJ_COMM CONJ_ASSOC]))
                 test_term)
      end
in
  require_msgk (check_result (K true)) (fn _ => HOLPP.add_string "")
               (QCONV (SIMP_CONV bool_ss [AC CONJ_ASSOC CONJ_COMM]))
               kont
               test_term
end

val _ = let
  val x = mk_var ("x", bool)
  val y = mk_var ("y", bool)
  val f = mk_var ("f", bool --> bool)
  val fx = mk_comb (f, x)
  fun expect_less message (l, r) =
    (tprint message;
     if Cond_rewr.ac_term_ord (l, r) = LESS andalso
        Cond_rewr.ac_term_ord (r, l) = GREATER
     then OK ()
     else die "unexpected AC term order")
in
  expect_less "AC order distinguishes shared variables under binders"
    (mk_abs (x, fx), mk_abs (y, fx));
  expect_less "AC order compares argument sizes under lambda heads"
    (``(\x. (b : bool -> bool) x) z``,
     ``(\x. x) ((a : bool -> bool) z)``)
end

fun infloop_protect msg check f x =
    (tprint msg; require (check_result check) f x)

(* test bounded simplification *)
fun test3P th = aconv (rhs (concl th)) ``P(f (g (x:'a):'a) : 'a):bool``
val _ =
    infloop_protect
      "Bounded rewrites (if test appears to hang, it has failed)"
      test3P
      (QCONV (SIMP_CONV bool_ss
                        [Once (Q.ASSUME `x:'a = f (y:'a)`),
                         Q.ASSUME `y:'a = g (x:'a)`]))
      ``P (x:'a) : bool``

(* test abbreviations in tactics *)
fun test4P (sgs, vfn) =
    length sgs = 1 andalso
    (let val (asms, gl) = hd sgs
     in
       aconv gl ``Q (f (x:'a) : 'b) : bool`` andalso
       length asms = 1 andalso
       aconv (hd asms) ``P (f (x:'a) : 'b) : bool``
     end)

val _ =
    infloop_protect
      "Abbreviations + ASM_SIMP_TAC"
      test4P
      (runtac (VALID (ASM_SIMP_TAC bool_ss [markerSyntax.Abbr`y`])))
      ([``Abbrev (y:'b = f (x : 'a))``, ``P (y:'b) : bool``],
       ``Q (y:'b) : bool``)

(* test that bounded rewrites get applied to both branches, and also that
   the bound on the rewrite allows it to apply at all (normally it wouldn't)
*)
val goal5 = ``(x:'a = y) <=> (y = x)``
val test5P =
    infloop_protect
        "Bounded rewrites branch, and bypass permutative loop check"
        (fn (sgs, vf) => null sgs andalso let
                           val th = vf []
                         in
                           aconv (concl th) goal5 andalso null (hyp th)
                         end)
        (runtac (EQ_TAC THEN STRIP_TAC THEN
                 SIMP_TAC bool_ss [Once EQ_SYM_EQ] THEN
                 POP_ASSUM ACCEPT_TAC))
        ([], goal5)

(* test that being a bounded rewrite overrides detection of loops in
   mk_rewrites code *)
val _ = let
  open boolSimps
  val rwt_th = ASSUME ``!x:'a. (f:'a -> 'b) x = if P x then z
                                     else let x = g x in f x``
  val Pa_th = ASSUME ``P (a:'a) : bool``
  fun doit t = (QCONV (SIMP_CONV bool_ss [Pa_th, Once rwt_th]) t,
                QCONV (SIMP_CONV bool_ss [Pa_th, rwt_th]) t)
  fun check (th1, th2) =
      aconv (rhs (concl th1)) ``z:'b`` andalso length (hyp th1) = 2 andalso
      aconv (rhs (concl th2)) ``f (a:'a):'b``
in
  infloop_protect
      "Bounded rewrites override mk_rewrites loop check"
      check
      doit
      ``f (a:'a) : 'b``
end

(* test that loop detection doesn't trigger on bound variables *)
val _ =
    convtest ("Loop detection doesn't trigger on bound variable",
              SIMP_CONV boolSimps.bool_ss
                        [ASSUME “a:'a = (\a:'a b:'b. a) x y”],
              “f(a:'a) = z:'c”,
              “f(x:'a) = z:'c”);

(* test that a bounded rewrite on a variable gets a chance to fire at all *)
val _ = let
  open pureSimps
  val rwt_th = ASSUME ``!x:'a. x:'a = f x``
  val t = ``x:'a = z``
  fun doit t = QCONV (SIMP_CONV pure_ss [Once rwt_th]) t
  fun check th = aconv (rhs (concl th)) ``f (x:'a):'a = z``
in
  infloop_protect
      "Bounded rwts on variables don't get decremented prematurely"
      check
      doit
      t
end

(* test that a bound on a rewrite applies to all derived rewrite theorems *)
val _ = let
  open boolSimps
  val rwt_th = ASSUME ``(p:bool = x) /\ (q:bool = x)``
  val t = ``p /\ q``
  fun doit t = QCONV (SIMP_CONV bool_ss [Once rwt_th]) t
  fun check th = not (aconv (rhs (concl th)) ``x:bool``)
in
  infloop_protect
      "Bound on rewrites applies to all derived theorems jointly."
      check
      doit
      t
end

(*
(* test improved loop detection *)
val _ = let
  val rwt_th = ASSUME “!x:'a. FN x = if P x then T else FN (g x)”
in
  shouldfail {checkexn = (fn UNCHANGED => true | _ => false),
              printarg = K "Test internal instance loop detection",
              printresult = thm_to_string,
              testfn = SIMP_CONV bool_ss [rwt_th]}
             “FN (n:'a) : bool”
end;
*)

(* test that congruence rule for conditional expressions is working OK *)
val _ = let
  open boolSimps
  val t = ``if a then f a:'a else g a``
  val result = ``if a then f T:'a else g F``
  fun doit t = QCONV (SIMP_CONV bool_ss []) t
  fun check th = aconv (rhs (concl th)) result
in
  infloop_protect "Congruence for conditional expressions" check doit t
end

val _ = let
  open boolSimps
  val t = ``I (f:'b -> 'c) o I (g:'a -> 'b)``
  val result = ``(f:'b -> 'c) o I (g:'a -> 'b)``
  val doit = QCONV (SIMP_CONV (bool_ss ++ combinSimps.COMBIN_ss)
                              [SimpL ``$o``])
  fun check th = aconv (rhs (concl th)) result
in
  infloop_protect "SimpL on operator returning non-boolean" check doit t
end

val _ = shouldfail {testfn = (fn () => remove_ssfrags ["FOOBAR"] bool_ss),
                    printresult = PP.pp_to_string 65 simpLib.pp_simpset,
                    printarg = fn () => "remove_ssfrags throws UNCHANGED",
                    checkexn = fn Conv.UNCHANGED => true | _ => false} ()

val _ = let
  val ss1 = exclude_ssfrags [""] bool_ss ++ rewrites [AND_CLAUSES]
  val n1 = length (ssfrags_of ss1)
  val ss2 = exclude_ssfrags ["FOOBAR"] ss1
in
  tprint "exclude_ssfrags keeps unnamed frags added after excluding \"\"";
  if length (ssfrags_of ss2) = n1 then OK() else die "unnamed frag dropped"
end

val _ = let
  open boolSimps
  val t = ``(!n:'a. P n n) ==> ?m. P c m``
  val result = ``T``
  val doit = QCONV (SIMP_CONV (bool_ss ++ SatisfySimps.SATISFY_ss) [])
  fun check th = aconv (rhs (concl th)) result
in
  infloop_protect "Satisfy" check doit t
end

val _ = let
  val asm = ``Abbrev(f = (\x. x /\ y))``
  val g = ([asm], ``p /\ y``)
  val doit = runtac (ASM_SIMP_TAC bool_ss [])
  fun geq (asl1, g1) (asl2, g2) =
      aconv g1 g2 andalso
      case (asl1, asl2) of
           ([a1], [a2]) => aconv a1 asm andalso aconv a2 asm
         | _ => false
  fun check (sgs, vfn) = let
    val sgs_ok =
      case sgs of
          [goal] => geq goal ([asm], ``(f:bool -> bool) p``)
        | _ => false
  in
    sgs_ok andalso geq (dest_thm (vfn [mk_thm (hd sgs)])) g
  end
in
  infloop_protect "Abbrev-simplification with abstraction" check doit g
end

(* rewrites on F and T *)
val TF = mk_eq(T,F)
val FT = mk_eq(F,T)

val _ = let
  val t = TF
  val doit = QCONV (SIMP_CONV bool_ss [ASSUME TF, ASSUME FT])
  fun check th = th |> concl |> rhs |> aconv F
in
  infloop_protect "assume T=F and F=T (if hangs, it's failed)" check doit t
end


(* conjunction congruence *)
val _ = let
  val t = list_mk_conj [TF,FT,TF]
  val doit = QCONV (SIMP_CONV (bool_ss ++ CONJ_ss) [])
  fun check th = th |> concl |> rhs |> aconv F
in
  infloop_protect "CONJ_ss with T=F and F=T assumptions (if hangs, it's failed)" check doit t
end

(* ---------------------------------------------------------------------- *)

val _ = let
  val _ = tprint "Cond_rewr.mk_cond_rewrs on ``hyp ==> (T = e)``"
in
  case Lib.total Cond_rewr.mk_cond_rewrs
                 (ASSUME ``P x ==> (T = Q y)``, BoundedRewrites.UNBOUNDED)
   of
      NONE => die "FAILED!"
    | SOME _ => OK()
end

local
  fun die_r l =
    die ("\n  FAILED!  Incorrectly generated rewrites\n  " ^
         String.concatWith "\n  " (map (thm_to_string o #1) l))
fun testb (s, thm, c) =
  let
    val _ = tprint ("Cond_rewr.mk_cond_rewrs on "^s)
  in
    case Lib.total Cond_rewr.mk_cond_rewrs(thm, BoundedRewrites.UNBOUNDED)
     of
        NONE => die "EXN-FAILED!"
      | SOME l => if length l = c then OK() else die_r l
  end
val lem1 = prove(“a <> b ==> (a = ~b)”,
                 ASM_CASES_TAC “a:bool” THEN ASM_REWRITE_TAC[])
val marker = GSYM markerTheory.Abbrev_def
in
val _ = app testb [
  ("“hyp ==> b”", ASSUME “(!b x y. (P x y = b) ==> b)”, 0),
  ("“hyp ==> ~b”", ASSUME “(!b x y. (p x y = b) ==> ~b)”, 0),
  ("“hyp ==> b=e”", ASSUME “(!b:bool x y. (p x y = b) ==> (b = e))”, 2),
  ("“a <> b ==> (a = ~b)", lem1, 2),
  ("x = Abbrev x", marker, 2)
]

val _ = tprint "Cond_rewr.mk_cond_rewrs on bounded x <=> Abbrev x"
val _ = let
  val b = BoundedRewrites.BOUNDED (ref 1)
in
  case Lib.total Cond_rewr.mk_cond_rewrs (marker, b) of
      NONE => die "EXN-FAILED!"
    | SOME (rs as [(th',b')]) =>
        if concl th' ~~ (marker |> concl |> strip_forall |> #2) then OK()
        else die_r rs
    | SOME rs => die_r rs
end
end (* local fun testb ... *);

val _ = let
  open simpLib boolSimps
  fun del ss s = ss -* ("bool_case_thm" :: s)
  val booleta_ss = bool_ss ++ ETA_ss
  val T_t = “if T then (p:'b) else q”
  val F_t = “if F then (p:'b) else q”
  val beta_t = “(\x:'b. f T x : bool) z”
  val eta_t = “f (\x:'a. g (z:'b) x:'c) : 'd”
  val unwind_t = “?x:'a. p x /\ (x = y) /\ q x y”
  val unwind_beta_t = “?x:'a. p x /\ (\y. y /\ z) q /\ (x = a) /\ r x z”
  val ub_beta_applied_t = “?x:'a. p x /\ (q /\ z) /\ x = a /\ r x z”
  fun mkC ss sl = QCONV (SIMP_CONV (del ss sl) [])
  fun mktag s = "rewrite deletion: " ^ s
  fun mkex_tag s = "deletion via Excl: " ^ s
  fun mkexsf_tag s = "deletion via ExclSF: " ^ s
  fun mktest ss (t,dels) = mkC ss dels t
  fun mkexcltest (dels, t) =
      QCONV (SIMP_CONV bool_ss (map Excl ("bool_case_thm" :: dels))) t
  fun mkexclsftest (dels, t) =
      QCONV (SIMP_CONV booleta_ss (map ExclSF dels)) t
  fun test0 (s,l,ss,t1,t2) =
      (tprint s;
       require_msg (check_result (aconv t2 o rhs o concl))
                   (term_to_string o concl)
                   (mktest ss) (t1,l))
  fun test (s,l,t1,t2) = test0(s,l,bool_ss,t1,t2)
  fun excltest (s,l,t1,t2) =
      (tprint s;
       require_msg (check_result (aconv t2 o rhs o concl))
                   (term_to_string o concl)
                   mkexcltest (l, t1))
  fun exclsftest (s,l,t1,t2) =
      (tprint s;
       require_msg (check_result (aconv t2 o rhs o concl))
                   (term_to_string o concl)
                   mkexclsftest(l,t1))
  fun rmsfs (s, ss, rms, t1, t2) =
      (tprint ("Fragment removal: "^s);
       require_msg (check_result (aconv t2 o rhs o concl))
                   (term_to_string o concl)
                   (QCONV (SIMP_CONV (remove_ssfrags rms ss) [])) t1)
in
  List.app (ignore o test) [
    (mktag "bool_ss -* COND_CLAUSES (1)", ["COND_CLAUSES"], T_t, T_t),
    (mktag "bool_ss -* COND_CLAUSES (2)", ["COND_CLAUSES"], F_t, F_t),
    (mktag "bool_ss -* COND_CLAUSES.1", ["COND_CLAUSES.1"], T_t, T_t),
    (mktag "bool_ss -* COND_CLAUSES.2", ["COND_CLAUSES.2"], T_t, “p:'b”),
    (mktag "bool_ss -* BETA_CONV", ["BETA_CONV"], beta_t, beta_t),
    (mktag "bool_ss -* UNWIND_EXISTS_CONV", ["UNWIND_EXISTS_CONV"],
     unwind_t, unwind_t)
  ];
  List.app (ignore o test0) [
    (mktag "rmfrags [\"UNWIND\"] bool_ss -* BETA_CONV", ["BETA_CONV"],
     remove_ssfrags ["UNWIND"] bool_ss, unwind_beta_t, unwind_beta_t)
  ];
  List.app (ignore o test0) [
    (mktag "rmfrags [\"UNWIND\"] (bool_ss -* BETA_CONV)", [],
     remove_ssfrags ["UNWIND"] (bool_ss -* ["BETA_CONV"]),
     unwind_beta_t, unwind_beta_t)
  ];
  List.app (ignore o excltest) [
    (mkex_tag "bool_ss & \"COND_CLAUSES.1\"", ["COND_CLAUSES.1"],
     T_t, T_t),
    (mkex_tag "bool_ss & \"BETA_CONV\"", ["BETA_CONV"], beta_t, beta_t)
  ];
  List.app (ignore o exclsftest) [
    (mkexsf_tag "booleta_ss & ETA_ss", ["ETA"], eta_t, eta_t),
    (mkexsf_tag "booleta_ss & UNWIND_ss", ["UNWIND"], unwind_beta_t,
     ub_beta_applied_t),
    (mkexsf_tag "booleta_ss & UNWIND_ss", ["UNWIND"], unwind_t, unwind_t),
    (mkexsf_tag "booleta_ss & CONG_ss", ["CONG"], “if p /\ q then p else q”,
     “if p /\ q then p else q”)
  ];
  List.app (ignore o rmsfs) [
    ("UNWIND", bool_ss, ["UNWIND"], unwind_t, unwind_t),
    ("UNWIND on (bool_ss -* [\"BETA_CONV\"]) 1", bool_ss -* ["BETA_CONV"],
     ["UNWIND"], beta_t, beta_t),
    ("UNWIND on (bool_ss -* [\"BETA_CONV\"]) 2", bool_ss -* ["BETA_CONV"],
     ["UNWIND"], unwind_beta_t, unwind_beta_t)
  ]
end;

val _ = let
  val x = mk_var ("x",bool)
  val leaves = List.tabulate (100,fn i => mk_var ("p" ^ Int.toString i,bool))
  val duplicates = [“!u:bool. x \/ u”, “!v:bool. x \/ v”]
  val tm = mk_exists (x,list_mk_conj (mk_eq (x,T) :: leaves @ duplicates))
  val th = Unwind.UNWIND_EXISTS_CONV tm
  val names = map (#1 o dest_var o #1 o dest_forall)
                (List.drop (strip_conj (rhs (concl th)), length leaves))
in
  tprint "UNWIND_EXISTS_CONV keeps the first alpha-equivalent binder name";
  if names = ["u","u"] then OK () else die (String.concatWith ", " names)
end

val _ = let
  val keep = mk_var ("keep", bool)
  val remove = List.tabulate (32, fn i => mk_var ("p" ^ Int.toString i, bool))
  val names = map (fst o dest_var) remove
  fun named thy (name, tm) =
      ({Thy = thy, Name = name}, ASSUME (mk_eq (tm, T)))
  val rules = ListPair.map (named "bool") (names, remove)
  val ss = pureSimps.pure_ss ++
           rewrites_with_names (named "combin" (hd names, keep) :: rules)
  val dels = map (fn name => "bool." ^ name) names
  fun reduce ss = map (rhs o concl o QCONV (SIMP_CONV ss [])) (keep :: remove)
  fun check (original, remaining) =
      List.all (aconv T) original andalso list_eq aconv (T :: remove) remaining
in
  tprint "Remove many theory-qualified rewrite names";
  require (check_result check) (fn ss => (reduce ss, reduce (ss -* dels))) ss
end

fun printgoal (asms,w) =
    "([" ^ String.concatWith "," (map term_to_string asms) ^ "], " ^
    term_to_string w ^ ")"
fun printgoals (sgs, _) =
    "[" ^ String.concatWith ",\n" (map printgoal sgs) ^ "]"


(* flavours of Req* *)
val _ = let
  open pureSimps
  val oneone_asm = [“ONE_ONE (f:'a -> 'b)”]
  fun req_test (nm,thl,asms,i,oopt) =
      let
        val _ = tprint nm
        val testresult =
            case oopt of
                NONE => (fn r => case r of Exn.Exn _ => true | _ => false)
              | SOME t => if type_of t = alpha then
                            (fn r => case r of Exn.Res _ => true | _ => false)
                          else
                            (fn r => case r of
                                         Exn.Res (sgs,_) =>
                                           list_eq goal_eq [(asms, t)] sgs
                                       | _ => false)

      in
        require_msg testresult printgoals
                    (runtac (VALID (ASM_SIMP_TAC pure_ss thl)))
                    (asms,i)
      end
  val oneone = Q.prove(‘ONE_ONE f ==> !x y. (f x = f y) <=> (x = y)’,
                       REWRITE_TAC[ONE_ONE_THM] >> rpt strip_tac >> eq_tac >>
                       strip_tac >- (first_x_assum irule >> ASM_REWRITE_TAC[])>>
                       ASM_REWRITE_TAC[])
in
List.app (ignore o req_test) [
  ("req0 fires", [Req0 AND_CLAUSES], [], “p /\ T”, SOME “p:bool”),
  ("req0 fires trivially", [Req0 AND_CLAUSES], [], “p /\ q”, SOME “p /\ q”),
  ("reqD fires", [ReqD AND_CLAUSES], [], “p /\ T”, SOME “p:bool”),
  ("reqD fails", [ReqD AND_CLAUSES], [], “p /\ q”, NONE),
  ("req0 succeeds (cond_rwt)", [Req0 oneone], oneone_asm,
   “(f:'a -> 'b) x = f y”, SOME “x:'a = y”),
  ("req0 fails (cond_rwt)", [Req0 oneone], [], “(f:'a -> 'b) x = f y”, NONE),
  ("req0/Once fails", [Req0 (Once AND_CLAUSES)], [], “p /\ T /\ q /\ T”, NONE),
  ("reqD/Once succeeds", [ReqD (Once AND_CLAUSES)], [] ,
   “p /\ T /\ q /\ T”, SOME “x:α”),
  ("req0/Twice succeeds", [Req0 (Ntimes AND_CLAUSES 2)], [],
   “p /\ T /\ q /\ T”, SOME “p /\ q”),
  ("SF ETA_ss succeeds", [SF boolSimps.ETA_ss], [], “P (\x:'a. f x:'b) /\ T”,
   SOME “P (f:'a -> 'b) /\ T”),
  ("SF ETA_ss & DNF_ss succeeds",
   [SF boolSimps.ETA_ss, AND_CLAUSES, SF boolSimps.DNF_ss], [],
   “p /\ (p \/ R (\x:'a . f x:'b))”,
   SOME “p \/ p /\ R (f : 'a -> 'b)”),
  ("SF DISJ_ss & DNF_ss succeeds",
   [SF boolSimps.DISJ_ss, AND_CLAUSES, SF boolSimps.DNF_ss], [],
   “p /\ (p \/ r)”, SOME “p \/ F”)
]
end;


val _ = let
  fun testresult outgs res =
      case res of
          Exn.Res (sgs, _) => list_eq goal_eq outgs sgs
        | _ => false
  fun test (msg, tac, ing, outgs) =
      (tprint msg;
       require_msg (testresult outgs) printgoals (runtac tac) ing)
  val T_t = “?x:'a. p”
  fun gs c = global_simp_tac c
  val fs = full_simp_tac
  val gsc = {droptrues=true,elimvars=false,strip=true,oldestfirst=true}
  val gsc' = {droptrues=true,elimvars=false,strip=true,oldestfirst=false}
  val bss1 = bool_ss ++ rewrites [ASSUME “x = T”]
  val bss2 = bss1 ++ rewrites [ASSUME “x = F”]
in
  List.app (ignore o test) [
    ("Abbrev var not rewritten",
     rev_full_simp_tac (bool_ss ++ ABBREV_ss) [],
     ([“Abbrev (v <=> q /\ r)”, “v = F”], “P (v:bool):bool”),
     [([“Abbrev (v <=> q /\ r)”, “~v”], “P F:bool”)]),
    ("simp_tac + Excl", simp_tac bool_ss [Excl "EXISTS_SIMP"], ([], T_t),
     [([], T_t)]),
    ("fs + Excl", fs bool_ss [Excl "EXISTS_SIMP"], ([], T_t),
     [([], T_t)]),
    ("gs + Excl", gs gsc bool_ss [Excl "EXISTS_SIMP"], ([], T_t),
     [([], T_t)]),
    ("gs oldestfirst", gs gsc bool_ss [], ([“x:'a = y”, “x:'a = z”], “p:bool”),
     [([“x:'a = z”, “y:'a = z”], “p:bool”)]),
    ("gs oldestfirst", gs gsc' bool_ss [], ([“x:'a = y”, “x:'a = z”], “p:bool”),
     [([“z:'a = y”, “x:'a = y”], “p:bool”)]),
    ("fs + Excl (in assumptions)", fs bool_ss [Excl "EXISTS_SIMP"],
     ([“^T_t = X”], “p /\ q”), [([“^T_t = X”], “p /\ q”)]),
    ("gs + Excl (in assumptions)", gs gsc bool_ss [Excl "EXISTS_SIMP"],
     ([“^T_t = X”], “p /\ q”), [([“^T_t = X”], “p /\ q”)]),
    ("NoAsms",
     asm_simp_tac bool_ss [markerLib.NoAsms],
     ([“x = F”], “p /\ x”), [([“x = F”], “p /\ x”)]),
    ("IgnAsm",
     asm_simp_tac bool_ss [markerLib.IgnAsm ‘x = _’],
     ([“x = F”, “y = T”], “p /\ x /\ y”), [([“x = F”, “y = T”], “p /\ x”)]),
    ("IgnAsm (sub-match)",
     asm_simp_tac bool_ss [markerLib.IgnAsm ‘F (* sa *)’],
     ([“x = F”, “y = T”], “p /\ x /\ y”), [([“x = F”, “y = T”], “p /\ x”)]),
    ("Rewrite competition: ASM vs arg",
     asm_simp_tac bool_ss [ASSUME “x = T”],
     ([“x = F”], “P (x:bool):bool”), [([“x = F”], “P F:bool”)]),
    ("Rewrite competition: ARG1 vs arg2",
     asm_simp_tac bool_ss [ASSUME “x = T”, ASSUME “x = F”],
     ([], “P (x:bool):bool”), [([], “P T:bool”)]),
    ("Rewrite competition: ASM1 vs asm2",
     asm_simp_tac bool_ss [],
     ([“x=T”, “x=F”], “P (x:bool):bool”), [([“x=T”,“x=F”], “P T:bool”)]),
    ("Rewrite competition: ss1 vs SS2",
     asm_simp_tac bss2 [],
     ([], “P(x:bool):bool”), [([], “P F:bool”)]),
    ("Rewrite competition: ARG vs ss",
     asm_simp_tac bss1 [ASSUME “x = F”],
     ([], “P(x:bool):bool”), [([], “P F:bool”)]),
    ("Rewrite competition: ASM vs ss",
     asm_simp_tac bss1 [],
    ([“x = F”], “P(x:bool):bool”), [([“x = F”], “P F:bool”)])
  ]
end

(* global_simp_tac doesn't simplify an assumption again in a context it
   left it unchanged in, and derives each assumption's context rewrites once
   per call; its goals are those of the plain rounds, written out here for
   assumptions that neither strip nor close the goal. *)
val _ = let
  val calls = ref 0
  val derived = ref 0
  val Q_t = “Q (c:'a) : bool”
  val count_ss =
      bool_ss ++ conv_ss {name = "count_Q", trace = 2, key = SOME ([], Q_t),
                          conv = fn _ => fn _ => fn _ =>
                                    (calls := !calls + 1; failwith "count")}
              ++ SSFRAG {name = SOME "count_rewrs", convs = [], rewrs = [],
                         ac = [], dprocs = [], congs = [],
                         filter = SOME (fn th => (derived := !derived + 1;
                                                  [th]))}
  val cfg = {droptrues=true,elimvars=false,strip=true,oldestfirst=true}
  val round : tactic = fn (g as (asl, _)) =>
      ntac (length asl)
           (pop_last_assum (fn th =>
              ASSUM_LIST (fn asms => ASSUME_TAC (SIMP_RULE count_ss asms th))))
           g
  val plain = rpt (CHANGED_TAC round) THEN ASM_SIMP_TAC count_ss []
  fun count tac g =
      (calls := 0; derived := 0; (#1 (runtac tac g), !calls, !derived))
  fun counts (a, b) = Int.toString a ^ " vs " ^ Int.toString b
  fun test (msg, g, fewer) =
      let
        val (want, plain_calls, plain_derived) = count plain g
        val (got, gs_calls, gs_derived) =
            count (global_simp_tac cfg count_ss []) g
      in
        tprint msg;
        if list_eq goal_eq want got andalso
           fewer ((gs_calls, plain_calls), (gs_derived, plain_derived))
        then OK ()
        else die ("goals " ^ printgoals (got, ()) ^ " vs " ^
                  printgoals (want, ()) ^ "; Q simplified " ^
                  counts (gs_calls, plain_calls) ^
                  " times; rewrites derived " ^
                  counts (gs_derived, plain_derived) ^ " times")
      end
in
  test ("global_simp_tac skips assumptions unchanged in the same context",
        ([Q_t, “x:'a = y”, “P (x:'a) : bool”], “p:bool”),
        fn ((a, b), _) => a < b);
  test ("global_simp_tac derives context rewrites once per assumption",
        ([Q_t, “Pd (d:'a) : bool”, “Pe (e:'a) : bool”], “p:bool”),
        fn (_, (a, b)) => a < b)
end

(* global_simp_tac's goals are those of plain rounds of psr, which starts
   afresh on every assumption it pops, for every configuration: through
   variable elimination, stripping, dropped truths, contradictions, a goal
   closed by an assumption, and an assumption a later round must simplify
   because its context changed after a round that left it unchanged. *)
val _ = let
  fun plain cfg ss =
      rpt (CHANGED_TAC
             (fn (g as (asl, _)) => ntac (length asl) (psr cfg ss) g))
      THEN ASM_SIMP_TAC ss []
  fun cfg (ev, old) =
      {droptrues = true, elimvars = ev, strip = true, oldestfirst = old}
  val cfgs = map cfg [(false, true), (false, false), (true, true),
                      (true, false)] @
             [{droptrues = false, elimvars = true, strip = false,
               oldestfirst = true}]
  fun cfg_name {droptrues, elimvars, strip, oldestfirst} =
      String.concat
        (map (fn (b, s) => if b then s else "")
             [(elimvars, " ev"), (oldestfirst, " of"), (strip, " st"),
              (droptrues, " dt")])
  val goals = [
    ("later round",
     ([“(c:'a = e) \/ F”, “P (c:'a) : bool”], “Q (c:'a) : bool”)),
    ("chain",
     ([“(d:'a = c) \/ F”, “(c:'a = e) \/ F”, “P (d:'a) : bool”],
      “Q (d:'a) : bool”)),
    ("strip/truths/elim",
     ([“P (x:'a) /\ U (y:'a)”, “R (x:'a) /\ (z:'a = z)”, “x:'a = f y”],
      “Q (x:'a) : bool”)),
    ("contradiction",
     ([“~((a:'a) = a)”, “P (a:'a) : bool”], “Q (a:'a) : bool”)),
    ("closes goal",
     ([“P (a:'a) \/ F”, “R (a:'a) : bool”], “P (a:'a) : bool”))
  ]
  (* each rewrite derived from the context may be used once *)
  fun once (th, _) = [(th, BoundedRewrites.BOUNDED (ref 1))]
  val bounded_ss =
      bool_ss ++ SSFRAG {name = SOME "bounded", convs = [], rewrs = [],
                         ac = [], dprocs = [], congs = [],
                         filter = SOME once}
  val bounded_goal =
      ([“f (a:'a) = (b:'a)”, “Q (f (a:'a) : 'a) : bool”,
        “P (f (a:'a) : 'a) : bool”], “R (a:'a) : bool”)
  fun test0 ss c (name, g) =
      let
        val want = #1 (runtac (plain c ss) g)
        val got = #1 (runtac (global_simp_tac c ss []) g)
      in
        tprint ("global_simp_tac as plain rounds: " ^ name ^ cfg_name c);
        if list_eq goal_eq want got then OK ()
        else die ("goals " ^ printgoals (got, ()) ^ " vs " ^
                  printgoals (want, ()))
      end
  val test = test0 bool_ss
in
  List.app (fn c => List.app (test c) goals) cfgs;
  List.app (fn c => test0 bounded_ss c ("bounded rewrites", bounded_goal))
           cfgs
end

(* The simpset layer must never use a directive as a rewrite: requirement
   directives are refused (their marker$ hypothesis would otherwise reach
   the result), tactic-only ones are dropped. *)
val _ =
  let
    val q = mk_var("q", bool)
    val th = ASSUME q
    fun refuses (name, d) =
        (tprint ("SIMP_CONV refuses " ^ name);
         shouldfail {testfn = fn l => SIMP_CONV bool_ss l q,
                     printresult = thm_to_string,
                     printarg = fn _ => name,
                     checkexn = check_HOL_ERRexn
                                  (fn (_, f, _) => f = "process_tags")}
                    [d])
    fun drops (name, d, t) =
        (tprint ("SIMP_CONV drops " ^ name);
         require_msg (check_result (fn th => rhs (concl th) ~~ t))
                     thm_to_string (QCONV (SIMP_CONV bool_ss [d])) t)
  in
    List.app refuses [("Req0", Req0 th), ("ReqD", ReqD th)];
    List.app drops [("NoAsms", markerLib.NoAsms, concl markerLib.NoAsms),
                    ("IgnAsm", markerLib.IgnAsm ‘x = _’,
                     concl (markerLib.IgnAsm ‘x = _’))]
  end

(* Configured traversals *)
val _ = let
  open Traverse
  fun child_first charge = {charge = charge, keep_abstraction = K false}
  val f = “f : 'a -> 'a” and g = “g : 'a -> 'a” and h = “h : 'a -> 'a”
  val x = “x : 'a” and a = “a : 'a” and b = “b : 'a”
  val Px = “(P : 'a -> bool) x”
  val fg_rule = ASSUME “!y:'a. ^f (^g y) = ^a”
  val g_rule = ASSUME “!y:'a. ^g y = ^b”
  val h_rule = ASSUME “!y:'a. ^h y = ^g y”
  val cond_rule = ASSUME “!y:'a. (P : 'a -> bool) y ==> (^h y = ^b)”
  fun ss rules = bool_ss ++ rewrites rules
  fun solve_from_context ({context_thms, ...} : simp_prover_ctxt) t =
      case List.find (fn th => concl th ~~ t) context_thms of
          SOME th => th
        | NONE => raise mk_HOL_ERR "selftest" "solve" "not in context"
  val budget = mk_HOL_ERR "selftest" "charge" "budget exhausted"
  fun error_of (HOL_ERR e) = SOME (top_function_of e, message_of e)
    | error_of _ = NONE
  fun escapes msg exn traversal t =
      (tprint msg;
       require_msg
         (check_result
            (fn e => isSome (error_of exn) andalso
                     Option.mapPartial error_of e = error_of exn))
         (fn NONE => "no exception" | SOME e => General.exnMessage e)
         (fn t => (ignore (traversal t); NONE) handle e => SOME e)
         t)
in
  convtest ("Child-first traversal rewrites the argument first",
            QCONV (SIMP_CONV_CHILD_FIRST (child_first (fn () => ()))
                     (ss [fg_rule, g_rule]) []),
            “^f (^g ^x)”, “^f ^b”);
  convtest ("Root-only traversal rewrites the root once",
            QCONV (ROOT_REWRITE_WITH_CONTEXT
                     (xtraversedata_for_ss (ss [h_rule, g_rule]))
                     {reducer_context = [], solver_context = []}),
            “^h (^g ^x)”, “^g (^g ^x)”);
  convtest ("Solvers see solver-only context; reducers don't",
            QCONV (TRAVERSE_WITH_CONTEXT ParentFirst
                     (xtraversedata_for_ss
                        (set_unsafe_solvers
                           [{name = "context", solve = solve_from_context}]
                           (ss [cond_rule])))
                     {reducer_context = [], solver_context = [ASSUME Px]}),
            “^Px /\ (^h ^x = ^a)”, “^Px /\ (^b = ^a)”);
  convtest ("Subgoaler proves a side condition",
            QCONV (SIMP_CONV (set_subgoaler (fn _ => EQT_INTRO o ASSUME)
                                (ss [cond_rule])) []),
            “^h ^x”, b);
  escapes "Child-first charge exception escapes the traversal" budget
          (SIMP_CONV_CHILD_FIRST (child_first (fn () => raise budget))
                                 (ss [g_rule]) [])
          “^f (^g ^x)”;
  (* The check fails once, at the solver call for the side condition *)
  let
    val late = mk_HOL_ERR "selftest" "check" "late abort"
    val seen = ref false and fired = ref false
    fun observe t = if t ~~ Px then seen := true else ()
    fun check () =
        if !seen andalso not (!fired) then (fired := true; raise late)
        else ()
  in
    escapes "An abort check's exception escapes the traversal" late
            (CHILD_FIRST_WITH_ABORT check (SOME observe)
               (child_first (fn () => ()))
               (xtraversedata_for_ss (ss [cond_rule]))
               {reducer_context = [], solver_context = []})
            “^h ^x”
  end
end

(* Solvers, loopers, splits and side-condition settings *)
val _ = let
  val p = mk_var("p", bool) and q = mk_var("q", bool)
  val r = mk_var("r", bool)
  fun goals_to_string (gs, _) =
      String.concatWith "; " (map (term_to_string o snd) gs)
  fun leaves msg tac g want =
      (tprint msg;
       require_msg
         (check_result
            (fn (gs, _) => ListPair.allEq (fn ((_, c), w) => c ~~ w)
                                          (gs, want)))
         goals_to_string (runtac (VALID tac)) g)
  val taut_ss =
      add_safe_solver (mk_tactic_solver ("taut", tautLib.TAUT_TAC)) bool_ss
  val contrapos = “(p ==> q) ==> ~q ==> ~p”
  val cond_rule = ASSUME “!x:'a. P x ==> (f x = (a:'a))”
  val bool_split = splitLib.type_split_of bool
  val cond_goal = “P (if b then x else (y:'a)) : bool”
  val split_goal = “(b ==> P (x:'a)) /\ (~b ==> P y)”
  val threaded = prove(
    “(!x:'a. P x = Q x) ==> (!x:'a. Q x ==> (f x = g x)) ==>
     (!x:'a. (Q x /\ g x) = h x) ==>
     ((?x:'a. P x /\ f x) = (?x:'a. h x))”,
    DISCH_TAC THEN DISCH_TAC THEN
    DISCH_THEN (fn rebuilt => REWRITE_TAC [GSYM rebuilt]) THEN
    AP_TERM_TAC THEN ABS_TAC THEN ASM_REWRITE_TAC [] THEN
    ASM_CASES_TAC “Q (x:'a) : bool” THEN RES_TAC THEN ASM_REWRITE_TAC [])
  fun global concl_in_fixpoint imp_rebuild imp_premises : xsimptac_config =
      {base = {strip = true, elimvars = false, droptrues = true,
               oldestfirst = true},
       concl_in_fixpoint = concl_in_fixpoint, imp_rebuild = imp_rebuild,
       imp_premises = imp_premises}
  val (once_ss, once_ths) =
      prepare_rewrite_arguments pureSimps.pure_ss
                                [Once AND_CLAUSES]
  val bundled_ss =
      install_rewrite_bundle (prepare_rewrite_bundle once_ss once_ths) []
                             once_ss
  val TTp = “T /\ T /\ p”
in
  leaves "Looper splits the simplified goal"
         (SIMP_TAC (add_looper ("conj", K CONJ_TAC) bool_ss) [])
         ([], mk_conj(p, q)) [p, q];
  leaves "ExclX looper: excludes a looper"
         (SIMP_TAC (add_looper ("conj", K CONJ_TAC) bool_ss)
                   [ExclX "looper:conj"])
         ([], mk_conj(p, q)) [mk_conj(p, q)];
  leaves "ExclX rule: excludes a rewrite"
         (SIMP_TAC bool_ss [ExclX "rule:EXISTS_SIMP"])
         ([], “?x:'a. p”) [“?x:'a. p”];
  leaves "A limit bounds the loopers of one call"
         (SIMP_TAC (limit 1 (add_looper ("conj", K CONJ_TAC) bool_ss)) [])
         ([], list_mk_conj [p, q, r]) [p, mk_conj(q, r)];
  tprint "Safe solvers are used only in safe mode";
  require_msg (check_result (equal (0, 1)))
    (fn (m, n) => Int.toString m ^ " and " ^ Int.toString n ^ " goals")
    (fn g => (length (fst (runtac (GEN_SIMP_TAC {safe = true} taut_ss []) g)),
              length (fst (runtac (GEN_SIMP_TAC {safe = false} taut_ss [])
                                  g))))
    ([], contrapos);
  leaves "ExclX solver: excludes a solver"
         (GEN_SIMP_TAC {safe = true} taut_ss [ExclX "solver:taut"])
         ([], contrapos) [contrapos];
  convtest ("Side-condition depth 0 leaves conditional rewrites unused",
            QCONV (SIMP_CONV (set_cond_depth 0 bool_ss)
                             [cond_rule, ASSUME “(P:'a -> bool) b”]),
            “(f:'a -> 'a) b”, “(f:'a -> 'a) b”);
  convtest ("Term order decides permutative rewrites",
            QCONV (SIMP_CONV (set_term_ord (fn (s, t) => Term.compare (t, s))
                                           bool_ss)
                             [CONJ_COMM]),
            mk_conj(p, q), mk_conj(q, p));
  leaves "Split splits a conditional" (SIMP_TAC bool_ss [Split bool_split])
         ([], cond_goal) [split_goal];
  tprint "type_asm_split_of gives an assumption rule";
  require_msg (check_result I) Bool.toString
    (splitLib.is_asm_split o splitLib.type_asm_split_of) bool;
  leaves "SPLIT_TAC splits a conditional"
         (splitLib.SPLIT_TAC [bool_split]) ([], cond_goal) [split_goal];
  tprint "SPLIT_CONV leaves a redex under a rebinding binder in place";
  let
    val t = “P (if b then x else (y:'a)) /\
             !b. Q (if b then x else (y:'a))”
  in
    require_msg (check_result (fn th => lhs (concl th) ~~ t))
                thm_to_string (splitLib.SPLIT_CONV [bool_split]) t
  end;
  tprint "[split] theorems are split rules until excluded";
  require_msg (check_result (equal (["scratch$bool_split"], [])))
    (fn (l1, l2) => String.concatWith "," l1 ^ "; " ^
                    String.concatWith "," l2)
    (fn th =>
        (splitLib.enable_split_attribute ();
         HOLFlags.set_flag (Theory.save_thm_reporting, 0);
         ignore (save_thm ("bool_split[split]", th));
         let val recorded = map #1 (splitLib.named_split_thms ())
         in
           splitLib.exclude_split "bool_split";
           (recorded, map #1 (splitLib.named_split_thms ()))
         end))
    bool_split;
  leaves "ExclX excludes a split rule"
         (SIMP_TAC (add_split bool_split bool_ss)
                   [ExclX ("split:" ^ splitLib.split_thm_name bool_split)])
         ([], cond_goal) [cond_goal];
  leaves "split_ss splits a datatype's case expressions"
         (SIMP_TAC (bool_ss ++ split_ss) []) ([], cond_goal) [split_goal];
  leaves "ExclX case: excludes a datatype from split_ss"
         (SIMP_TAC (bool_ss ++ split_ss) [ExclX "case:bool"])
         ([], cond_goal) [cond_goal];
  leaves "ExclX excludes a case split by its display name"
         (SIMP_TAC (bool_ss ++ split_ss) [ExclX "split.case bool"])
         ([], cond_goal) [cond_goal];
  convtest ("Threaded congruence rule",
            QCONV (SIMP_CONV (bool_ss ++ threaded_cong_ss [threaded])
                             [ASSUME “!y:'a. bnd y ==> (bdy y <=> bdy' y)”]),
            “?x:'a. bnd x /\ bdy x”, “?x:'a. bnd x /\ bdy' x”);
  leaves "imp_premises moves premises to the assumptions"
         (GEN_GLOBAL_SIMP_TAC {safe = false} (global true false true)
                              bool_ss [])
         ([], “(x = (a:'a)) ==> (y = x) ==> P y”) [“(P:'a -> bool) a”];
  tprint "concl_in_fixpoint simplifies assumptions a looper adds";
  require_msg
    (check_result (fn ([(asl, _)], _) => tmem “(Q:'a -> bool) a” asl
                    | _ => false))
    goals_to_string
    (runtac (VALID (GEN_GLOBAL_SIMP_TAC {safe = false}
                      (global true false false)
                      (add_looper ("strip", K STRIP_TAC) bool_ss) [])))
    ([“(Q:'a -> bool) x”], “(x = (a:'a)) ==> P x”);
  leaves "imp_rebuild rewrites an assumption and the conclusion together"
         (GEN_GLOBAL_SIMP_TAC {safe = false} (global false true false)
                              bool_ss [IMP_DISJ_THM])
         ([p], q) [mk_disj(mk_neg p, q)];
  let
    val f = “f : 'a -> 'a” and g = “g : 'a -> 'a”
    val a = “a : 'a” and b = “b : 'a”
    val x = “x : 'a”
    val Qx = “(Q : 'a -> bool) x” and Rx = “(R : 'a -> bool) x”
    (* f (g x) = a only if f (g x) is rewritten before g x *)
    val fg_rule = ASSUME “!y:'a. ^f (^g y) = ^a”
    val g_rule = ASSUME “!y:'a. ^g y = ^b”
    val whole = ASSUME “!y:'a. (^f (^g y) = ^a) ==>
                               (((Q : 'a -> bool) y ==> (R : 'a -> bool) y)
                                = T)”
    val no_charge = mk_HOL_ERR "selftest" "charge" "charged"
    fun child_first_global ths =
        GEN_GLOBAL_SIMP_TAC_CHILD_FIRST
          {charge = fn () => raise no_charge, keep_abstraction = K false}
          {safe = false} (global false false true)
          (bool_ss ++ rewrites [fg_rule, g_rule]) ths
  in
    (* The rules are assumed, so the tactic's theorem has their hypotheses
       and is not checked with VALID *)
    tprint "Child-first global root rewrites solve side conditions \
           \parent-first, without charging";
    require_msg (check_result (null o fst)) goals_to_string
                (runtac (child_first_global [whole])) ([], mk_imp (Qx, Rx))
  end;
  convtest ("A rewrite bundle's bound is shared across calls",
            QCONV (SIMP_CONV bundled_ss [] THENC SIMP_CONV bundled_ss []),
            TTp, “T /\ p”);
  let
    (* The Once allowance of once_ss is shared across its calls *)
    val once_ss =
        install_rewrite_bundle (prepare_rewrite_bundle once_ss once_ths) []
                               once_ss
    val {normalize, arguments, ...} =
        prepare_child_first {charge = K (), keep_abstraction = K false}
                            once_ss
    val fTpTq = “(f:bool -> bool -> bool) (T /\ p) (T /\ q)”
  in
    (* normalize uses the Once rewrite, then restores its one use *)
    convtest ("Prepared conversions restore the Once count afterwards",
              QCONV (normalize [] THENC SIMP_CONV once_ss []), TTp, p);
    (* SIMP_CONV has used up the allowance; normalize starts afresh *)
    convtest ("Each prepared normalize starts with the full Once allowance",
              QCONV (normalize [] THENC normalize []), TTp, p);
    tprint "Prepared arguments share one Once allowance";
    require_msg
      (check_result
         (fn th => tmem (rhs (concl th))
                        [“(f:bool -> bool -> bool) p (T /\ q)”,
                         “(f:bool -> bool -> bool) (T /\ p) q”]))
      thm_to_string (arguments []) fTpTq
  end;
  let
    fun named (name, th) = ({Thy = "bool", Name = name}, Once th)
    val ss = pureSimps.pure_ss ++
             rewrites_with_names (map named [("keep", AND_CLAUSES),
                                             ("drop", ASSUME “(q:bool) = p”)])
    val {normalize, ...} =
        prepare_child_first {charge = K (), keep_abstraction = K false}
                            (ss -* ["drop"])
  in
    (* Two calls need two uses of "keep"; "drop" would rewrite q *)
    convtest ("Each prepared normalize starts with the Once allowance of \
              \a rule a deletion kept",
              QCONV (normalize [] THENC normalize []), “T /\ T /\ q”, q)
  end;
  let
    val tm = “(g : bool -> bool)
                ((f : (bool -> bool) -> bool -> bool) (\x. (h : bool -> bool) x)
                   T)”
    val eta_app = rator (rand tm)
    val seen = ref ([] : term list)
    fun keep t = (seen := t :: !seen; length (!seen) = 1)
    val {may_reduce_arguments, ...} =
        prepare_child_first_observed (fn _ => raise Fail "observed query")
          {charge = fn () => raise Fail "charged query",
           keep_abstraction = keep} empty_ss
    fun check result =
      result andalso
      (case !seen of
           [a,b] => aconv a eta_app andalso aconv b eta_app
         | _ => false)
  in
    tprint "Prepared argument query revisits a stateful eta policy";
    require (check_result check) may_reduce_arguments tm
  end;
  let
    val a = ASSUME “(fa:'a -> 'a) x = y”
    and b = ASSUME “(fb:'a -> 'a) x = z”
    val av = ASSUME “(fv:'a -> 'a) x = y”
    val ab_ss = pureSimps.pure_ss ++ rewrites [CONJ a b]
    fun handle_of th ss =
        valOf (List.find (fn h => concl (#2 (source_rewrite h)) ~~ concl th)
                         (rewrite_source_handles ss))
    val (once_ss, once_ths) =
        prepare_rewrite_arguments pureSimps.pure_ss [Once a]
    val bundle = prepare_rewrite_bundle once_ss once_ths
    val h = hd (#2 (hd (rewrite_bundle_rules bundle)))
    val viewed_ss = install_rewrite_bundle bundle [(h, av)] once_ss
    val faxfvx = “P ((fa:'a -> 'a) x) ((fv:'a -> 'a) x) : bool”
  in
    tprint "A rewrite view shares its handle's uses";
    require_msg
      (check_result
         (fn th => tmem (rhs (concl th))
                        [“P (y:'a) ((fv:'a -> 'a) x) : bool”,
                         “P ((fa:'a -> 'a) x) (y:'a) : bool”]))
      thm_to_string (SIMP_CONV viewed_ss []) faxfvx;
    convtest ("A suspended rewrite source no longer rewrites",
              QCONV (SIMP_CONV (suspend_rewrite_sources [handle_of a ab_ss]
                                                        ab_ss) []),
              “Q ((fa:'a -> 'a) x) ((fb:'a -> 'a) x) : bool”,
              “Q ((fa:'a -> 'a) x) (z:'a) : bool”);
    tprint "Rewrite source handles survive rebuilding the simpset";
    require (check_result I)
      (fn ss =>
          let val rebuilt = remove_ssfrags ["drop"]
                              (ss ++ name_ss "drop" (rewrites [av]))
          in
            ListPair.allEq same_rewrite_source
              (rewrite_source_handles ss, rewrite_source_handles rebuilt)
          end) ab_ss;
    tprint "rewrite_context_changes reports an added conversion's key";
    require (check_result I)
      (fn ss =>
          let
            val fv_ss = std_conv_ss {name = "fv", conv = NO_CONV,
                                     pats = [“(fv:'a -> 'a) x”]}
            val {keys, rebuild, ...} =
                rewrite_context_changes (ss, ss ++ fv_ss)
          in
            not rebuild andalso
            List.exists (fn (_, k) => k ~~ “(fv:'a -> 'a) x”) keys
          end) ab_ss
  end
end

(* A replay compiles a fragment's rewrites again only where the rewrite
   maker reaching the fragment has changed *)
val _ = let
  val calls = ref 0
  fun fb_free (controlled as (th, _)) =
      (calls := !calls + 1;
       if fst (strip_comb (lhs (concl th))) ~~ “fb:'a -> 'a”
       then [] else [controlled])
      handle HOL_ERR _ => [controlled]
  val fa = ASSUME “(fa:'a -> 'a) x = y”
  and fb = ASSUME “(fb:'a -> 'a) x = z”
  and fc = ASSUME “(fc:'a -> 'a) x = w”
  val ss = pureSimps.pure_ss ++
           name_ss "fb_free" (SSFRAG {name = NONE, convs = [], rewrs = [],
                                      ac = [], filter = SOME fb_free,
                                      dprocs = [], congs = []}) ++
           rewrites [fa, fb] ++ rewrites [Once fc]
  fun without th =
      filter_rewrites (fn (_, th') => not (concl th' ~~ concl th))
  val no_fa = without fa ss
  val tm = “P ((fa:'a -> 'a) x) ((fb:'a -> 'a) x) ((fc:'a -> 'a) x) : bool”
  val fcx = “R ((fc:'a -> 'a) x) : bool”
in
  convtest ("Filtering rewrites keeps a fragment's rewrite maker",
            QCONV (SIMP_CONV no_fa []), tm,
            “P ((fa:'a -> 'a) x) ((fb:'a -> 'a) x) (w:'a) : bool”);
  convtest ("A filtered simpset passes the rewrite maker on",
            QCONV (SIMP_CONV
                     (no_fa ++ rewrites [ASSUME “(fb:'a -> 'a) y = x”]) []),
            “Q ((fb:'a -> 'a) y) : bool”, “Q ((fb:'a -> 'a) y) : bool”);
  tprint "Filtering rewrites compiles only the bounded rewrites again";
  require (check_result I)
    (fn () => let val previous = !calls
              in ignore (without fa ss); !calls = previous + 1 end) ();
  convtest ("Removing a rewrite maker compiles later rewrites again",
            QCONV (SIMP_CONV (remove_ssfrags ["fb_free"] no_fa) []), tm,
            “P ((fa:'a -> 'a) x) (z:'a) (w:'a) : bool”);
  tprint "Filtering rewrites restores a spent bounded rewrite";
  require (check_result I)
    (fn () => (ignore (SIMP_CONV ss [] fcx);
               rhs (concl (QCONV (SIMP_CONV ss []) fcx)) ~~ fcx andalso
               rhs (concl (SIMP_CONV (without fa ss) [] fcx)) ~~
                 “R (w:'a) : bool”)) ()
end

(* A replay makes a fragment's traversal rules again only where those it
   is added to have changed *)
val _ = let
  val g = “g:'a -> 'a -> 'a”
  val first_only = DISCH_ALL (AP_THM (AP_TERM g (ASSUME “(x:'a) = x'”))
                                     “y:'a”)
  val ab = ASSUME “(a:'a) = b” and cd = ASSUME “(c:'a) = d”
  val ss = pureSimps.pure_ss ++
           name_ss "first_only" (SSFRAG {name = NONE, convs = [], rewrs = [],
                                         ac = [], filter = NONE, dprocs = [],
                                         congs = [first_only]}) ++
           rewrites [ab] ++ rewrites [cd]
  val no_cd = filter_rewrites (fn (_, th) => not (concl th ~~ concl cd)) ss
  val gaa = “Q ((g:'a -> 'a -> 'a) a a) : bool”
in
  convtest ("Filtering rewrites keeps the congruence rules",
            QCONV (SIMP_CONV no_cd []), gaa,
            “Q ((g:'a -> 'a -> 'a) b a) : bool”);
  convtest ("Removing a congruence rule remakes traversal rules",
            QCONV (SIMP_CONV (remove_ssfrags ["first_only"] no_cd) []), gaa,
            “Q ((g:'a -> 'a -> 'a) b b) : bool”)
end

(* A replay gives the decision procedures added before a fragment that
   fragment's rewrites again, less those filtered out *)
val _ = let
  exception Facts of term list
  val seen = ref ([] : term list)
  val facts = Traverse.REDUCER
    {name = SOME "facts", initial = Facts [],
     addcontext = fn (Facts l, ths) => Facts (map concl ths @ l)
                   | (c, _) => c,
     apply = fn {context = Facts l, ...} => (fn tm => (seen := l; NO_CONV tm))
              | _ => NO_CONV}
  val fa = ASSUME “(fa:'a -> 'a) x = y”
  and fb = ASSUME “(fb:'a -> 'a) x = z”
  and fc = ASSUME “(fc:'a -> 'a) x = w”
  val ss = pureSimps.pure_ss ++ dproc_ss facts ++ rewrites [fa, fb] ++
           rewrites [fc]
  fun without th =
      filter_rewrites (fn (_, th') => not (concl th' ~~ concl th))
  fun gives ths ss =
      (seen := [];
       ignore (QCONV (SIMP_CONV ss []) “Q (x:'a) : bool”);
       length (!seen) = length ths andalso
       List.all (fn th => tmem (concl th) (!seen)) ths)
in
  tprint "Filtering rewrites withholds them from decision procedures";
  require (check_result I)
    (fn () => gives [fa, fb, fc] ss andalso gives [fa, fc] (without fb ss)
              andalso gives [fa] (without fc (without fb ss))) ();
  tprint "Suspending a rewrite withholds it from decision procedures";
  require (check_result I)
    (fn () =>
        let
          val handles =
              List.filter (fn h => concl (#2 (source_rewrite h)) ~~ concl fa)
                          (rewrite_source_handles ss)
        in
          gives [fb, fc] (suspend_rewrite_sources handles ss)
        end) ()
end

(* A replay makes a relation's reducer again where it is given a bounded
   fact, for a fresh count of its uses *)
val _ = let
  val _ = new_constant ("Rrel", “:bool -> bool -> bool”)
  (* The weakening's variables must be free to instantiate *)
  fun axiom t = mk_thm ([], t)
  val rab = Once (ASSUME “Rrel a b”)
  fun rsd rewrs =
      {refl = axiom “!x:bool. Rrel x x”,
       trans = axiom “!x y z:bool. Rrel x y /\ Rrel y z ==> Rrel x z”,
       weakenings = [axiom “Rrel x0 x ==> (~x0 <=> ~x)”],
       subsets = [], rewrs = rewrs}
  val cd = ASSUME “(c:bool) = d”
  fun result ss = rhs (concl (QCONV (SIMP_CONV ss []) “~a”))
  val without_cd = filter_rewrites (fn (_, th) => not (concl th ~~ concl cd))
  fun check name ss =
      (tprint ("Filtering rewrites renews a relation's bounded rewrite: " ^
               name);
       require (check_result I)
         (fn () => result ss ~~ “~b” andalso result ss ~~ “~a” andalso
                   result (without_cd ss) ~~ “~b” andalso
                   result ss ~~ “~a”) ())
in
  check "own" (pureSimps.pure_ss ++ relsimp_ss (rsd [rab]) ++ rewrites [cd]);
  check "later" (pureSimps.pure_ss ++ relsimp_ss (rsd []) ++
                 rewrites [rab] ++ rewrites [cd]);
  (* Specialising this fact renames its Q, free in its hypothesis, to
     the Q' of the subset *)
  convtest ("A relational reducer reads a fact as specialised",
            QCONV (SIMP_CONV
              (pureSimps.pure_ss ++
               relsimp_ss
                 {refl = #refl (rsd []), trans = #trans (rsd []),
                  weakenings = #weakenings (rsd []),
                  subsets = [axiom “!x y. Q' x y ==> Rrel x y”],
                  rewrs = [mk_thm ([“Q (a:bool) (b:bool) : bool”],
                                   “!Q. Q (a:bool) (b:bool) : bool”)]}) []),
            “~a”, “~b”);
  let
    fun makes name subsets rewrs extra =
        convtest ("A relational reducer makes a rule of " ^ name,
                  QCONV (SIMP_CONV
                    (pureSimps.pure_ss ++
                     relsimp_ss
                       {refl = #refl (rsd []), trans = #trans (rsd []),
                        weakenings = #weakenings (rsd []),
                        subsets = subsets, rewrs = rewrs} ++
                     rewrites extra) []),
                  “~a”, “~b”)
  in
    makes "a conditional fact" [] [ASSUME “c ==> Rrel a b”]
          [ASSUME “c:bool”];
    makes "a conjunct" [] [ASSUME “d /\ Rrel a b”] [];
    makes "a subset's fact" [axiom “!x y. Qs x y ==> Rrel x y”]
          [ASSUME “!z:'a. (Qs:bool -> bool -> bool) a b”] [];
    new_constant ("Srel", “:bool -> bool -> bool”);
    makes "a constant subset's fact" [axiom “!x y. Srel x y ==> Rrel x y”]
          [ASSUME “!z:'a. Srel a b”] []
  end;
  convtest ("A relational reducer makes a rule of a variable relation's fact",
            QCONV (SIMP_CONV
              (pureSimps.pure_ss ++
               relsimp_ss
                 {refl = axiom “!x:bool. (r:bool -> bool -> bool) x x”,
                  trans = axiom “!x y z:bool. (r:bool -> bool -> bool) x y /\
                                             r y z ==> r x z”,
                  weakenings = #weakenings (rsd []),
                  subsets = [], rewrs = [ASSUME “!z:'a. Rrel a b”]}) []),
            “~a”, “~b”);
  new_constant ("Prel", “:'a -> 'a -> bool”);
  convtest ("A relational reducer makes a rule of an instance's fact",
            QCONV (SIMP_CONV
              (pureSimps.pure_ss ++
               relsimp_ss
                 {refl = axiom “!x:'a. Prel x x”,
                  trans = axiom “!x y z:'a. Prel x y /\ Prel y z ==> Prel x z”,
                  weakenings = [axiom “Prel x0 x ==> (~x0 <=> ~x)”],
                  subsets = [],
                  rewrs = [ASSUME “!z:'a. Prel (a:bool) b”]}) []),
            “~a”, “~b”)
end

(* A replay installs a fragment's rules, and applies rule exclusions,
   again only where what they are applied to has changed *)
val _ = let
  val seen = ref false
  val facts = Traverse.REDUCER
    {name = SOME "facts", initial = Conv.UNCHANGED,
     addcontext = fn (c, _) => c,
     apply = fn _ => (fn tm => (seen := true; NO_CONV tm))}
  val fa = ASSUME “(fa:'a -> 'a) x = y”
  and fb = ASSUME “(fb:'a -> 'a) x = z”
  and fc = ASSUME “(fc:'a -> 'a) x = w”
  fun without th =
      filter_rewrites (fn (_, th') => not (concl th' ~~ concl th))
  val tm = “P ((fa:'a -> 'a) x) ((fb:'a -> 'a) x) ((fc:'a -> 'a) x) : bool”
  val ss = pureSimps.pure_ss ++ rewrites [fa, fb]
  val with_facts = ss ++ name_ss "facts" (dproc_ss facts) -* ["unknown"]
in
  convtest ("Filtering rewrites installs later rewrites again",
            QCONV (SIMP_CONV (without fb (ss ++ rewrites [fc])) []), tm,
            “P (y:'a) ((fb:'a -> 'a) x) (w:'a) : bool”);
  convtest ("Filtering rewrites applies later exclusions again",
            QCONV (SIMP_CONV (without fb (ss -* ["unknown"])) []), tm,
            “P (y:'a) ((fb:'a -> 'a) x) ((fc:'a -> 'a) x) : bool”);
  tprint "Removing a decision procedure applies later exclusions again";
  require (check_result I)
    (fn () => let
                fun runs ss = (seen := false;
                               ignore (QCONV (SIMP_CONV ss []) tm); !seen)
              in
                runs with_facts andalso
                not (runs (remove_ssfrags ["facts"] with_facts))
              end) ()
end

(* Each deletion of rules is kept in the simpset's history, which must
   not hold a copy of the net, or of the lists of sources, for each.  The
   lists are long enough to show in the size of a simpset with many
   rewrites. *)
val _ = let
  val names = ["NOT_CLAUSES", "AND_CLAUSES", "OR_CLAUSES", "IMP_CLAUSES",
               "EQ_CLAUSES", "COND_CLAUSES", "FORALL_SIMP", "EXISTS_SIMP",
               "REFL_CLAUSE", "COND_ID"]
  val unknown = List.tabulate (20, fn i => "unknown" ^ Int.toString i)
  fun eq i =
      ASSUME (mk_eq (mk_comb (mk_var ("h" ^ Int.toString (i mod 37),
                                      “:'a -> 'a”), “x:'a”),
                     mk_var ("y" ^ Int.toString i, “:'a”)))
  val large = bool_ss ++ rewrites (List.tabulate (2000, eq))
  fun delete_singly names ss = List.foldl (fn (n, ss) => ss -* [n]) ss names
  fun keeps_size names ss =
      let val size = PolyML.objSize ss
      in PolyML.objSize (delete_singly names ss) < size + size div 50 end
in
  tprint "Deleting rules one name at a time keeps the simpset's size";
  require (check_result I)
    (fn () => keeps_size (unknown @ names) bool_ss andalso
              keeps_size unknown large) ()
end

(* A replay of rewrite views, in a fragment of their own or with a
   bundle, rewrites as the simpset replayed *)
val _ = let
  val a = ASSUME “(fa:'a -> 'a) x = y”
  and b = ASSUME “(fb:'a -> 'a) x = z”
  and c = ASSUME “(fc:'a -> 'a) x = w”
  and d = ASSUME “(fd:'a -> 'a) x = u”
  and e = ASSUME “(fe:'a -> 'a) x = v”
  fun alias n th =
      ASSUME (mk_eq (mk_comb (mk_var (n, “:'a -> 'a”), “x:'a”),
                     rhs (concl th)))
  val aliases = [("va", a), ("vb", b), ("vc", c), ("vd", d), ("ve", e)]
  val tm = “P ((fa:'a -> 'a) x) ((va:'a -> 'a) x) ((vb:'a -> 'a) x)
              ((vc:'a -> 'a) x) ((vd:'a -> 'a) x) ((ve:'a -> 'a) x) : bool”
  fun result ss = rhs (concl (QCONV (SIMP_CONV ss []) tm))
  fun later name = name_ss name (rewrites [ASSUME “(fg:'a -> 'a) x = x”])
  fun handle_in handles th =
      valOf (List.find (fn h => concl (#2 (source_rewrite h)) ~~ concl th)
                       handles)
  fun views handles n =
      map (fn (v, th) => (handle_in handles th, alias v th))
          (List.take (aliases, n))
  fun replays name ss =
      let
        val expected = result ss
        val again = remove_ssfrags ["later"] ss
        val twice = remove_ssfrags ["later2"] (again ++ later "later2")
      in
        tprint ("A replay of " ^ name ^ " rewrites as the simpset");
        require (check_result I)
          (fn () => result again ~~ expected andalso
                    result twice ~~ expected) ()
      end
  val ab_ss = pureSimps.pure_ss ++ rewrites [CONJ a b, d, e, c]
  val ab_handles = rewrite_source_handles ab_ss
  val (pss, pths) =
      prepare_rewrite_arguments pureSimps.pure_ss [CONJ a b, c, d, e]
  fun bundled n =
      let
        val bundle = prepare_rewrite_bundle pss pths
        val handles = List.concat (map #2 (rewrite_bundle_rules bundle))
      in install_rewrite_bundle bundle (views handles n) pss ++ later "later"
      end
in
  replays "two rewrite views"
          (ab_ss ++ rewrite_views (views ab_handles 2) ++ later "later");
  replays "five rewrite views"
          (ab_ss ++ rewrite_views (views ab_handles 5) ++ later "later");
  replays "a bundle's view" (bundled 1);
  replays "a bundle's five views" (bundled 5)
end

(* Filtering rewrites leaves a simpset whose net is the one a fresh
   build gives *)
val _ = let
  val fa = ASSUME “(fa:'a -> 'a) x = y”
  and fa' = ASSUME “(fa:'a -> 'a) x = z”
  and fb = ASSUME “(fb:'a -> 'a) x = z”
  and fc = ASSUME “(fc:'a -> 'a) x = w”
  and gv = ASSUME “(gv:'a -> 'a) x = y”
  fun without th =
      filter_rewrites (fn (_, th') => not (concl th' ~~ concl th))
  val tm = “P ((fa:'a -> 'a) x) ((fb:'a -> 'a) x) ((fc:'a -> 'a) x)
              ((gv:'a -> 'a) x) : bool”
  fun same name ss fresh =
      convtest (name, QCONV (SIMP_CONV ss []), tm,
                rhs (concl (QCONV (SIMP_CONV fresh []) tm)))
  val pure = pureSimps.pure_ss
  val fa_ss = pure ++ rewrites [fa]
  fun handle_in handles th =
      valOf (List.find (fn h => concl (#2 (source_rewrite h)) ~~ concl th)
                       handles)
  val handles = [handle_in (rewrite_source_handles fa_ss) fa]
  val fd_ss = name_ss "fd" (rewrites [ASSUME “(fd:'a -> 'a) x = x”])
in
  same "Filtering rewrites keeps the order of the others"
       (without fb (pure ++ rewrites [fa] ++ rewrites [fa'] ++
                    rewrites [fb]))
       (pure ++ rewrites [fa] ++ rewrites [fa']);
  same "Filtering rewrites drops their views"
       (without fa (fa_ss ++ rewrite_views (map (fn h => (h, gv)) handles) ++
                    rewrites [fc]))
       (pure ++ rewrites [fc]);
  same "Filtering rewrites keeps the views of the others"
       (let val ab_ss = pure ++ rewrites [fa, fb]
            fun view th = (handle_in (rewrite_source_handles ab_ss) th, gv)
        in without fb (ab_ss ++ rewrite_views [view fb, view fa] ++
                       rewrites [fc])
        end)
       (fa_ss ++ rewrite_views (map (fn h => (h, gv)) handles) ++
        rewrites [fc]);
  same "A filtered simpset rebuilds as a fresh one"
       (remove_ssfrags ["fd"]
          (without fb (pure ++ rewrites [fb] ++ rewrites [fc] ++ fd_ss)))
       (pure ++ rewrites [fc]);
  same "A filtered simpset applies its exclusions when rebuilt"
       (remove_ssfrags ["fd"]
          (without fb (pure ++ rewrites [fb] ++ rewrites [fc] -* ["unknown"] ++
                       fd_ss)))
       (pure ++ rewrites [fc]);
  convtest ("A filtered simpset removes excluded rules when rebuilt",
            QCONV (SIMP_CONV
              (remove_ssfrags ["fd"]
                 (without fb (bool_ss ++ rewrites [fb] -* ["BETA_CONV"] ++
                              fd_ss))) []),
            “Q ((\x:'a. x) a) : bool”, “Q ((\x:'a. x) a) : bool”)
end

(* A deletion after a filtered rewrite removes the same sources as it
   does in a fresh build, whether its sources are the ones it removed
   from before or, with a bounded rewrite, compiled again.  It removes
   rewrites of the same name from before and after the filtered one. *)
val _ = let
  fun named (name, th) = ({Thy = "bool", Name = name}, th)
  val fb = ASSUME “(fb:'a -> 'a) x = z”
  and fo = ASSUME “(fo:'a -> 'a) x = z”
  val earlier =
      pureSimps.pure_ss ++
      rewrites_with_names [named ("ga", ASSUME “(ha:'a -> 'a) x = x”)]
  val later =
      rewrites_with_names
        (map named [("gb", ASSUME “(gb:'a -> 'a) x = x”),
                    ("ga", ASSUME “(ga:'a -> 'a) x = x”),
                    ("gc", ASSUME “(gc:'a -> 'a) x = x”)])
  fun without th =
      filter_rewrites (fn (_, th') => not (concl th' ~~ concl th))
  fun sources ss =
      map (concl o #2) (#1 (rewrite_sources ss [])) @
      map (concl o #2 o source_rewrite) (rewrite_source_handles ss)
  fun same name ss fresh =
      (tprint name;
       require (check_result I)
         (fn () => list_eq aconv (sources ss) (sources fresh)) ())
in
  same "Filtering rewrites keeps what a later deletion removed"
       (without fb (earlier ++ rewrites [fb] ++ later -* ["bool.ga"]))
       (earlier ++ later -* ["bool.ga"]);
  same "Filtering bounded rewrites keeps what a later deletion removed"
       (without fb (earlier ++ rewrites [fb] ++ rewrites [Once fo] ++ later
                    -* ["bool.ga"]))
       (earlier ++ rewrites [Once fo] ++ later -* ["bool.ga"]);
  same "Deleting a name removes each of its sources"
       (pureSimps.pure_ss ++
        rewrites_with_names
          (map named [("ga", ASSUME “(ga:'a -> 'a) x = x”),
                      ("gb", ASSUME “(gb:'a -> 'a) x = x”),
                      ("ga", ASSUME “(ha:'a -> 'a) x = x”)]) -* ["bool.ga"])
       (pureSimps.pure_ss ++
        rewrites_with_names
          [named ("gb", ASSUME “(gb:'a -> 'a) x = x”)])
end

(* A relational reducer makes rules only of the facts about its
   relation *)
val _ = let
  val refl = ASSUME “!x:bool. Rrel x x”
  and trans = ASSUME “!x y z:bool. Rrel x y /\ Rrel y z ==> Rrel x z”
  val rel_ss = pureSimps.pure_ss ++
               relsimp_ss {refl = refl, trans = trans, weakenings = [],
                           subsets = [], rewrs = []}
  val fa = ASSUME “!x:'a. (fa:'a -> 'a) x = x”
  val pfa = ASSUME “p ==> !x:'a. (fa:'a -> 'a) x = x”
  fun specs ss =
      (Count.counting_thms true; Count.reset_thm_count ();
       ignore (ss ++ rewrites [fa, pfa]);
       #SPEC (Count.thm_count ()) before Count.counting_thms false)
in
  tprint "A relational reducer leaves other facts unspecialised";
  require (check_result I)
    (fn () => specs rel_ss = specs pureSimps.pure_ss) ()
end

(* User reducers *)
val _ = let
  exception Unused
  val seen = ref ([] : string list)
  val p = mk_var("p", bool) and q = mk_var("q", bool)
  fun ord_name term_ord =
      case term_ord (p, q) of LESS => "<" | EQUAL => "=" | GREATER => ">"
  fun note s tm = (seen := s :: !seen; NO_CONV tm)
  val config = Traverse.CONFIG_REDUCER
    {name = SOME "config", initial = Unused, addcontext = #1,
     apply = fn {cond_depth, term_ord, ...} =>
       note ("config " ^ (case cond_depth of NONE => "none"
                                           | SOME n => Int.toString n) ^
             ord_name term_ord)}
  val context = Traverse.CONTEXT_REDUCER
    {name = SOME "context", initial = Unused, addcontext = #1,
     apply = fn {cond_depth, term_ord, ...} =>
       note ("context " ^ Int.toString cond_depth ^ ord_name term_ord)}
  val ss = set_term_ord (fn _ => GREATER)
             (set_cond_depth 2
                (pureSimps.pure_ss ++ dproc_ss config ++ dproc_ss context))
  fun run () =
      (seen := [];
       ignore (QCONV (SIMP_CONV ss []) p);
       #apply (Traverse.dest_reducer config)
         {solver = K (K TRUTH), conv = K (K TRUTH), context = Unused,
          stack = [], relation = (equality, K TRUTH)} p
         handle HOL_ERR _ => TRUTH;
       !seen)
in
  tprint "User reducers get the side-condition depth and term order";
  require_msg
    (check_result (fn l => Lib.mem "config 2>" l andalso
                           Lib.mem "context 2>" l andalso
                           List.exists (String.isPrefix "config none") l))
    (String.concatWith ", ") run ()
end

val _ = exit_count0 failcount
