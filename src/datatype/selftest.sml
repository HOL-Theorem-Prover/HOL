(* tests for Hol_datatype *)

open HolKernel Parse
open testutils

val _ = new_theory "scratch"

val _ = HOLFlags.set_flag (Theory.save_thm_reporting, 0);
val _ = HOLFlags.set_bflag (Theory.allow_rebinds, true);

fun Hol_datatype q = let
  open TextIO Feedback
  val _ = Datatype.Hol_datatype q
      handle e => (output(stdErr, "Exception raised: "^exn_to_string e);
                   Process.exit Process.failure)
in
  ()
end

val Datatype = Datatype.Datatype

fun primrec_test ty = let
  val rcd = {nchotomy = TypeBase.nchotomy_of ty,
             case_def = TypeBase.case_def_of ty}
  open Prim_rec
in
  (prove_case_elim_thm rcd, prove_case_rand_thm rcd)
end

val _ = Hol_datatype `type1 = one_constructor`

val _ = let
  val _ = tprint "type_to_string immediately after type defn"
  val s = prim_mk_const{Thy = "scratch", Name = "one_constructor"}
                       |> type_of |> Parse.type_to_string
in
  if s = ":type1" then OK()
  else die ("\nFAILED: got \"" ^ String.toString s ^ "\"; not \":type1\"")
end


val _ = Hol_datatype `type2 = ##`;
val _ = Hol_datatype `type3 = /\`;
val _ = Hol_datatype `type4 = /\ | \/ | feh`;
val _ = Hol_datatype `type5 = foo of num | bar of 'a`;

val _ = map primrec_test [``:type1``, ``:type4``, ``:'a type5``]

val _ = tprint "prove_case_rand_thm with a bounded case definition"
val _ = let
  val ty = ``:type4``
  val case_def = TypeBase.case_def_of ty
  val nchotomy = TypeBase.nchotomy_of ty
  val expected = Prim_rec.prove_case_rand_thm
    {case_def = case_def, nchotomy = nchotomy}
  val actual = Prim_rec.prove_case_rand_thm
    {case_def = BoundedRewrites.Once case_def, nchotomy = nchotomy}
in
  if null (hyp actual) andalso aconv (concl actual) (concl expected) then OK ()
  else die "FAILED!"
end

val _ = Hol_datatype `foo = NIL | CONS of 'a => foo`;
val _ = Hol_datatype `list = NIL | :: of 'a => list`;
val _ = Hol_datatype `void = Void`;
val _ = Hol_datatype `pair = CONST of 'a#'b`;
val _ = Hol_datatype `onetest = OOOO of one`;
val _ = Hol_datatype `tri = Hi | Lo | Fl`;
val _ = Hol_datatype `iso = ISO of 'a`;
val _ = Hol_datatype `ty = C1 of 'a
          | C2
          | C3 of 'a => 'b => ty
          | C4 of ty => 'c => ty => 'a => 'b
          | C5 of ty => ty`;
val _ = primrec_test ``:('a,'b,'c)ty``
val _ = Hol_datatype `bintree = LEAF of 'a | TREE of bintree => bintree`;
val _ = Hol_datatype `typ = C of one => (one#one)
                      => (one -> one -> 'a list)
                      => ('a,one#one,'a list) ty`;
val _ = primrec_test ``:'a typ``
val _ = Hol_datatype `Typ = D of one # (one#one)
                      # (one -> one -> 'a list)
                      # ('a, one#one, 'a list) ty`;
val _ = primrec_test ``:'a Typ``
val _ = Hol_datatype`ftyp = ftypC1 of num => (num -> num) => ftyp
                          | ftypC2 of bool => (num -> bool)`;
val _ = primrec_test ``:ftyp``

val _ = Hol_datatype `
       var = V of num ;

     atexp = var_exp of var
           | let_exp of dec => exp ;

       exp = aexp    of atexp
           | app_exp of exp => atexp
           | fn_exp  of match ;

     match = match  of rule
           | matchl of rule => match ;

      rule = rule of pat => exp ;

       dec = val_dec   of valbind
           | local_dec of dec => dec
           | seq_dec   of dec => dec ;

   valbind = bind  of pat => exp
           | bindl of pat => exp => valbind
           | rec_bind of valbind ;

       pat = wild_pat
           | var_pat of var`;

val state = Type`:ind->bool`;
val nexp  = Type`:^state -> ind`;
val bexp  = Type`:^state -> bool`;

val _ = Hol_datatype `comm = skip
            | :=    of bool list => ^nexp
            | ;;    of comm => comm
            | if    of ^bexp => comm => comm
            | while of ^bexp => comm`;

val _ = Hol_datatype
          `ascii = ASCII of bool=>bool=>bool=>bool=>bool=>bool=>bool=>bool`;

val _ = Hol_datatype`
          small_record = <| fld1 : num -> bool ; fld2 : num |>
`;

val _ = Hol_datatype`squish_record = <|fld1:bool|>`
val _ = Hol_datatype`poly_squish_record = <|fld1:'a->'b|>`
val _ = Datatype.Datatype`parentest1 = C (('a,'b)fun)`

val _ = tprint "Parse polymorphic record literal"
val r = HOLFlags.with_bflags [(Preterm.guess_tyvars, false)] Parse.Term
                       `<| fld1 := SUC |>`
val rnd = repeat rand r
val fupd_t = repeat rator r
val (args, _) = strip_fun (type_of fupd_t)
val fty = hd args
val (d,r) = dom_rng fty
val _ = if type_of rnd = ``:(num, num)poly_squish_record`` andalso
           Type.compare(d,r) = EQUAL
        then OK()
        else die "FAILED!"
val _ = tprint "TypeBase.mk_record on polymorphic record"
val _ =
    case Lib.total TypeBase.mk_record
                   (``:(num,num)poly_squish_record``, [("fld1", ``SUC``)]) of
        NONE => die "FAILED!"
      | SOME _ => OK()

val _ = Hol_datatype`K = <| F : 'a -> bool; S : num |>`

val _ = Hol_datatype`
  big_record = <| fld3 : num ; fld4: bool ; fld5 : num -> num;
                  fld6 : bool -> bool ; fld7 : 'a -> num ;
                  fld8 : num -> num ; fld9: bool # num ;
                  fld10 : num + bool ; fld11 : bool option ;
                  fld12 : bool ; fld13 : num |>`

(* Tom Ridge's example from 2009/04/23 *)
val _ = Hol_datatype `
  command2 =
     Skip2
   | Seq2 of bool # command2 # command2
   | IfThenElse2 of bool # num # command2 # command2
   | While2 of (num # num) # bool # command2
`;

(* this version raises a different error *)
val _ = Hol_datatype `
  tr20090423 =
     trSkip2
   | trSeq2 of bool # tr20090423 # tr20090423
   | trIfThenElse2 of bool # num # tr20090423 # tr20090423
   | trWhile2 of (num # num) # bool # tr20090423
`;

(* both of these were fixed by r6750, which explicitly handles the product
   type, and recursions underneath it. *)

(* r6750 does not handle the following correctly though *)
val _ = Hol_datatype`
  fake_pair = FP of 'a => 'b
`;

val _ = add_infix_type {Assoc = RIGHT, Name = "fake_pair",
                        ParseName = SOME "**", Prec = 70}

val _ = Hol_datatype`
  trprime = trpSkip
      | trpSeq of bool ** trprime ** trprime
      | trpIf of bool ** num ** trprime ** trprime
      | trpW of (num ** num) ** bool ** trprime
`;

(* Ramana Kumar's example from 2010/08/19 *)
val _ = Hol_datatype`pointer = pnil | pref of 'a`
val _ = Hol_datatype`failure = <| head : 'a pointer; tail : failure pointer |>`

(* Ramana Kumar's examples from 2010/08/25.  A type that recurses through
   an operator holding none of its argument is not something a fixed
   point can be taken of: `t1 itself` has exactly one inhabitant whatever
   t1 is, so such an argument says nothing, and the type it would pin is
   already fixed by the constructor's result.  These are rejected rather
   than built.  (in_repl_mode, because a declaration that fails outside
   the REPL exits the process rather than raising.) *)
val _ = shouldfail {
      testfn = in_repl_mode Datatype.Hol_datatype,
      printarg = (fn _ => "reject t1 = c1 of 'a => t1 itself"),
      printresult = (fn _ => "<type defined>"),
      checkexn = is_struct_HOL_ERR "Datatype"
    } `t1 = c1 of 'a => t1 itself `

(* An `itself` argument over a parameter, rather than over the type being
   declared, pins a type variable that occurs nowhere else.  That is the
   useful idiom, it does not recurse, and it is unaffected. *)
val _ = Hol_datatype `u1 = d1 of 'a itself`;
val _ = Hol_datatype `u2 = d2 of 'a u1 `;

val _ = shouldfail {
      testfn = in_repl_mode Datatype.Hol_datatype,
      printarg = (fn _ => "reject u3/u4, mutually recursive through u1"),
      printresult = (fn _ => "<types defined>"),
      checkexn = is_struct_HOL_ERR "Datatype"
    } `u3 = d3 of u4 u2 u1 ;
       u4 = d4 of u3 u1 `

(* A type being defined has no parameters of its own to be applied to:
   it is written as a bare name, and the arguments it ends up taking
   are whatever type variables the declaration turns out to mention.
   Arguments written on a recursive occurrence had nowhere to be
   recorded and were dropped in silence, so this gave Nd the type
   `'a sa -> 'a sa` rather than the `('a # 'a) sa -> 'a sa` the
   notation suggests.  The notation misleads, so it is rejected. *)
val _ = shouldfail {
      testfn = in_repl_mode Datatype,
      printarg = (fn _ => "reject sa = Lf 'a | Nd (('a # 'a) sa)"),
      printresult = (fn _ => "<type defined>"),
      checkexn = is_struct_HOL_ERR "Datatype"
    } `sa = Lf 'a | Nd (('a # 'a) sa)`

(* the same name qualified with the theory being built names the type
   being defined, so it is held to the same rule *)
val _ = shouldfail {
      testfn = in_repl_mode Datatype,
      printarg = (fn _ => "reject a qualified self-application"),
      printresult = (fn _ => "<type defined>"),
      checkexn = is_struct_HOL_ERR "Datatype"
    } `sa = Lf 'a | Nd (('a # 'a) scratch$sa)`

(* and the spelling that does work: the recursive occurrence bare, with
   the parameter coming from the type variables that are mentioned *)
val _ = tprint "recursive occurrence without arguments"
val _ = let
  val _ = testutils.quietly Datatype `sa = Lf 'a | Nd sa sa`
  val ndty = type_of (Parse.Term `Nd`)
  (* both of Nd's arguments are the type being declared, and so is its
     result; which type variable that type carries is not the point *)
  val (arg1, rest) = dom_rng ndty
  val (arg2, res) = dom_rng rest
in
  if arg1 = res andalso arg2 = res andalso #1 (dest_type res) = "sa" then
    OK()
  else die ("FAILED: Nd : " ^ Parse.type_to_string ndty)
end

(* An AST list built by hand, rather than parsed from a quotation, can
   name a type an earlier call defined and leave it unqualified:
   Import.CTy in examples/l3-machine-code does exactly that, and armScript
   declares CP15 with fields of types declared a few lines earlier.  A
   quotation would have been parsed against the grammar with only the
   declaration's own names hidden, so the package takes an unqualified
   name to be one of the types being defined; astHol_datatype has to
   resolve the others before handing them over. *)
val _ = tprint "astHol_datatype resolves an unqualified earlier type"
val _ = let
  open ParseDatatype
  fun bare s = dTyop {Thy = NONE, Tyop = s, Args = []}
  val build = testutils.quietly (fn () =>
      (Datatype.astHol_datatype
         [("l3likeA", Constructors [("L3A", [bare "num"])])];
       (* a record field naming the type declared just above *)
       Datatype.astHol_datatype
         [("l3likeB", Record [("l3fld", bare "l3likeA")])];
       (* and a constructor argument naming it *)
       Datatype.astHol_datatype
         [("l3likeC", Constructors [("L3C", [bare "l3likeB"])])]))
in
  require (check_result (fn _ => true)) build ()
end

(* Ramana Kumar's TypeNet bug from 2010/08/25 *)
val _ = Hol_datatype `foo = fooC of 'a`
val _ = Hol_datatype `foo = fooC' of num`

(* from uvm-hol, 2016/10/03
     issue is/was lexing of r-paren/semi-colon agglomerations
*)
val _ = Datatype.Datatype `
  uvmhol1 = uvmholC uvmhol2 num (num -> bool);
  uvmhol2 = uvmholD1 num | uvmHOLD2 uvmhol1
`;

val _ = Datatype.Datatype`
  uvmhol3 = <| uvmfld1 : num # (num -> bool); uvmfld2 : bool |>
`;

(* github issue #1140 *)
val _ = tprint "a = aCtr ('a # bool)"
val _ = testutils.quietly Datatype.Datatype‘
  a = aCtr ('a # bool)
’;
val aCtr_t =
    prim_mk_const{Thy = "scratch", Name = "aCtr"}
    handle HOL_ERR _ => (die "constant aCtr doesn't exist"; boolSyntax.T)
val (cty_d,cty_r) = dom_rng $ type_of aCtr_t
val _ = let val {Thy,Tyop,Args} = dest_thy_type cty_d
        in
          if Thy = "pair" andalso Tyop = "prod" andalso length Args = 2 andalso
             is_vartype (hd Args)
          then
            let val {Thy,Tyop,Args} = dest_thy_type cty_r
            in
              if Thy = "scratch" andalso Tyop = "a" andalso
                 length Args = 1 andalso is_vartype (hd Args)
              then
                OK()
              else die "New type has wrong name/type"
            end
          else die ("Argument to aCtr is wrong type: "^type_to_string cty_d)
        end

val _ = tprint "Testing independence of case variables"
val t = Lib.total Parse.Term `case (x:valbind) of
                                bind p e => 3
                              | bindl p' e p => 4
                              | p => 5`
val _ = case t of NONE => (print "FAILED!\n"; Process.exit Process.failure)
                | SOME _ => OK()

val _ = HOLFlags.set_bflag (Parse.avoid_unicode, true)

fun pptest (nm, t, expected) = let
  val _ = tprint ("Pretty-printing of "^nm)
  val s = Parse.term_to_string t
  fun f s = String.translate (fn #" " => UTF8.chr 0x2423 | c => str c) s
in
  if s = expected then OK()
  else die ("FAILED!\n  Expected \""^expected^"\"; got \""^f s^"\"")
end

fun s t = let open HolKernel boolLib
          in
            rhs (concl (QCONV (simpLib.SIMP_CONV (BasicProvers.srw_ss()) []) t))
          end

val _ = Hol_datatype`ovlrcd = <| id : num ; opn : num -> num |>`
val _ = tprint "dest_record on simple literal"
val _ = let
  fun checkid (n,t) = n = "id" andalso aconv t “0”
  fun checkopn (n,t) = n = "opn" andalso aconv t “SUC”
  fun checknops nops =
      case nops of
          [f1, f2] => (checkid f1 andalso checkopn f2) orelse
                      (checkopn f1 andalso checkid f2)
        | _ => false
  fun check (ty,nops) = ty = “:ovlrcd” andalso checknops nops
  fun prnop (n,t) = "(" ^ n ^ ", " ^ term_to_string t ^ ")"
  fun pr (ty,nops) = "(" ^ type_to_string ty ^",[" ^
                     String.concatWith "," (map prnop nops) ^ ")"
in
  require_msg (check_result check) pr TypeBase.dest_record
              “<| id := 0; opn := SUC|>”
end


val _ = overload_on ("ID", ``f.id``)
val _ = overload_on ("inv", ``f.opn``)
val _ = overload_on ("ovlfoo", ``\n r:ovlrcd. opn_fupd (K (K n)) r``)

val _ = type_abbrev ("ms", ``:'a -> num``)
val _ = Hol_datatype`
  polyrcd = <| pfld1 : 'a ms ; pfld2 : 'b -> bool ; pfld3 : num|>
`;

val _ = Datatype.Datatype`
  polyrcd2 = <| p2fld1 : 'a ms ; p2fld2 : 'a # 'b -> bool ; p2fld3 : num |>
`

val _ = List.app pptest
        [("specific upd overload", ``ovlfoo 2 x``, "ovlfoo 2 x"),
         ("field selection", ``r.fld2``, "r.fld2"),
         ("field sel. for fn type", ``r.fld1 x``, "r.fld1 x"),
         ("singleton field update",
          ``r with fld1 := (\x. T)``, "r with fld1 := (\\x. T)"),
         ("multi-field update", ``r with <| fld2 := 3; fld1 := x |>``,
          "r with <|fld2 := 3; fld1 := x|>"),
         ("big field selection", ``r.fld3``, "r.fld3"),
         ("big field selection (simped)", s ``r.fld3``, "r.fld3"),
         ("big field selection (fn type)", ``r.fld7``, "r.fld7"),
         ("big field selection (fn type, simped)", s ``r.fld7``, "r.fld7"),
         ("big singleton update", ``r with fld3 := 4``, "r with fld3 := 4"),
         ("big singleton update (simped)", s ``r with fld3 := 4``,
          "r with fld3 := 4"),
         ("big multi-update", ``r with <| fld3 := 6; fld9 := (T,6)|>``,
          "r with <|fld3 := 6; fld9 := (T,6)|>"),
         ("big multi-update (simped)",
          s ``r with <| fld3 := 6; fld9 := (T,6)|>``,
          "r with <|fld3 := 6; fld9 := (T,6)|>"),
         ("overloaded bare var.fld", ``ID``, "ID"),
         ("overloaded var.fld with args", ``inv x``, "inv x"),
         ("poly simple upd", ``r : ('c,num) polyrcd with pfld1 := K 1``,
            "r with pfld1 := K 1"),
         ("poly simple seln", ``(r : ('c,'d)polyrcd).pfld1``, "r.pfld1"),
         ("bare ('a,'b) polyrcd_pfld1",
             “polyrcd_pfld1 : ('a,'b) polyrcd -> 'a ms”,
             "polyrcd_pfld1"),
         ("bare ('a,'b) polyrcd_pfld1_fupd",
            ``polyrcd_pfld1_fupd :
                ('a ms -> 'a ms) -> ('a,'b) polyrcd -> ('a,'b) polyrcd``,
            "pfld1_fupd"),
         ("bare (num,num) polyrcd_pfld1",
            ``polyrcd_pfld1 : (num,num) polyrcd -> num ms``, "polyrcd_pfld1"),
         ("bare ('c,'d) polyrcd_pfld1",
            ``polyrcd_pfld1 : ('c,'d) polyrcd -> 'c ms``, "polyrcd_pfld1"),
         ("bare ('c,'d) polyrcd_pfld3",
            ``polyrcd_pfld3 : ('c,'d) polyrcd -> num``, "polyrcd_pfld3"),
         ("bare ('c,'d) polyrcd_pfld1_fupd",
            ``polyrcd_pfld1_fupd :
                ('c ms -> 'c ms) -> ('c,'d) polyrcd -> ('c,'d) polyrcd``,
            "pfld1_fupd"),
         ("one-arg polyrcd_pfld1_fupd",
            ``polyrcd_pfld1_fupd f : ('a,'b) polyrcd -> ('a,'b) polyrcd``,
            "pfld1_fupd f")
         ]

val _ = tprint "bare accessor name parses to constant"
val _ = require_msg (check_result is_const) term_to_string Parse.Term
                    ‘polyrcd_pfld1’

(* #906: FORALL_<rcd>, EXISTS_<rcd>, and related literal-form theorems
   used to leak the fresh tyvars introduced by the record package's
   type-changing fupdates. The conclusion of FORALL_polyrcd should
   mention only the two tyvars actually declared by polyrcd. *)
local
  fun tvcount nm = length (type_vars_in_term (concl (DB.fetch "-" nm)))
in
val _ = tprint "FORALL_polyrcd has only polyrcd's tyvars (#906)"
val _ = require_msg (check_result (fn n => n = 2)) Int.toString
                    tvcount "FORALL_polyrcd"

val _ = tprint "EXISTS_polyrcd has only polyrcd's tyvars (#906)"
val _ = require_msg (check_result (fn n => n = 2)) Int.toString
                    tvcount "EXISTS_polyrcd"

val _ = tprint "polyrcd_literal_nchotomy has only polyrcd's tyvars (#906)"
val _ = require_msg (check_result (fn n => n = 2)) Int.toString
                    tvcount "polyrcd_literal_nchotomy"

val _ = tprint "polyrcd_literal_11 has only polyrcd's tyvars (#906)"
val _ = require_msg (check_result (fn n => n = 2)) Int.toString
                    tvcount "polyrcd_literal_11"

val _ = tprint "polyrcd_updates_eq_literal has only polyrcd's tyvars (#906)"
val _ = require_msg (check_result (fn n => n = 2)) Int.toString
                    tvcount "polyrcd_updates_eq_literal"
end

val _ = with_flag (Globals.linewidth, 40) pptest
                  ("multiline record 1",
                   ``<|fld1 := a very long expression indeed ;
                       fld2 := also a long expression|>``,
                  "<|fld1 := a very long expression indeed;\n\
                  \  fld2 := also a long expression|>")

val _ = with_flag (Globals.linewidth, 40) pptest
                  ("multiline record 2",
                   ``<|fld3 := a very long expression indeed ;
                       fld4 := also a long expression|>``,
                  "<|fld3 := a very long expression indeed;\n\
                  \  fld4 := also a long expression|>")

val _ = with_flag (Globals.linewidth, 40) pptest
                  ("multiline record 3",
                   “f x =  <|fld3 := a very long expression indeed ;
                             fld4 := also a long expression|>”,
                   "f x =\n\
                   \<|fld3 := a very long expression indeed;\n\
                   \  fld4 := also a long expression|>")

val _ = with_flag (Globals.linewidth, 40) pptest
                  ("multiline record 4",
                   “let x = <|fld3 := a very long expression indeed ;
                             fld4 := also a long expression|> in f x”,
                   "let\n\
                   \  x =\n\
                   \    <|fld3 :=\n\
                   \        a very long expression indeed;\n\
                   \      fld4 := also a long expression|>\n\
                   \in\n\
                   \  f x")

val _ = with_flag (Globals.linewidth, 40) pptest
                  ("multiline record 5",
                   “R P (f x)
                      <|fld3 := a very long expression indeed ;
                             fld4 := also a long expression|>”,
                   "R P (f x)\n\
                   \  <|fld3 :=\n\
                   \      a very long expression indeed;\n\
                   \    fld4 := also a long expression|>")

val _ = app convtest [
      ("EVAL field K-composition", computeLib.CBV_CONV (computeLib.the_compset()),
       ``<| fld1 updated_by K t1 o K t2 |>``,
       ``<| fld1 := t1 |>``)
    ]


val _ = Feedback.emit_MESG := false

(* a test for Hol_defn that requires a datatype: *)
(* mutrec defs with sums *)
val _ = tprint "Mutrec defn with sums"
val _ = Hol_datatype `foo2 = F1 of unit | F2 of foo2 + num`
val _ = require (check_result (K true)) (Defn.Hol_defn "foo") `
(foo1 (F1 ()) = F1 ()) /\
(foo1 (F2 sf) = F2 (foo2 sf)) /\
(foo2 (INR n) = INL (F1 ())) /\
(foo2 (INL f) = INL (foo1 f))`

val _ = tprint "Non-recursive num"
val _ = Datatype.Datatype `num = C10 num$num | C11 num | C12 scratch$num`;
val (d,r) = dom_rng (type_of ``C10``)
val _ = if Type.compare(d, numSyntax.num) = EQUAL then () else die "FAILED!"
val (d,r) = dom_rng (type_of ``C11``)
val _ = if Type.compare(d, numSyntax.num) <> EQUAL then () else die "FAILED!"
val (d,r) = dom_rng (type_of ``C12``)
val _ = if Type.compare(d, numSyntax.num) <> EQUAL then () else die "FAILED!"
val _ = OK()

val _ = tprint "Datatype and antiquote (should be quick)"
val num = numSyntax.num
val _ = Datatype.Datatype `dtypeAQ = C13 ^num bool | C14 (^num -> bool)`
val _ = OK()

fun doesnt_fail f x = require (check_result (K true)) f x
val _ = tprint "Records with polymorphic fields 1"
val _ = doesnt_fail Parse.Term ‘polyrcd_pfld1_fupd :
             ('c ms -> 'e ms) -> ('c,'d) polyrcd -> ('e,'d)polyrcd’

val _ = tprint "Records with polymorphic fields 2"
val _ = doesnt_fail Parse.Term `polyrcd2_p2fld1_fupd :
             ('a ms -> 'a ms) -> ('a,'b) polyrcd2 -> ('a,'b)polyrcd2`

val _ = tprint "Records with polymorphic fields 3"
val _ = doesnt_fail Parse.Term `polyrcd2_p2fld2_fupd :
             (('a # 'b -> bool) -> ('a # 'c -> bool)) ->
             ('a,'b) polyrcd2 -> ('a,'c)polyrcd2`

val _ = tprint "Records with polymorphic fields 4"
val _ =
  case Lib.total (HOLFlags.with_bflags
                    [(Parse.show_typecheck_errors, false)] Parse.Term)
       `polyrcd2_p2fld1_fupd :
             ('a ms -> 'b ms) -> ('a,'c) polyrcd2 -> ('b,'c)polyrcd2`
  of
    NONE => OK()
  | _ => die "FAILED!";

val _ = tprint "Record whose cases variable is a constant name"
val _ = Parse.temp_overload_on ("RR", boolSyntax.T)
val _ = doesnt_fail Datatype.Datatype ‘Rrcd = <| rrfld : num |>’

val _ = tprint "Testing overriding calls in mutual recursive style";
val _ = quiet_warnings (fn () =>
           (Datatype`a2 = A num ; b = B 'a`;
            Datatype`a2 = A num ; b = B 'a `;
            Datatype `foo = Foo`;
            Datatype`a = A ; b = B `;
            Datatype`a2 = A ; b = B `;
            Datatype`a2 = A ; b2 = B `;
            Datatype `foo = Foo`)) () handle _ => die "FAILED!"
val _ = OK()

val _ = tprint "Test for prove_case_elim_thm (20171201)";
val _ = quiet_warnings (fn () =>
          Datatype `pcet20171201 = C20171201 num | D20171201 (num -> bool)`) ()
          handle _ => die "FAILED!"
val _ = OK()

val _ = tprint "Initial test of indirect datatype recursion with basic types";
(* there are more thorough tests of this in the datatypes_basic_test theory *)
val _ = quiet_warnings (fn () =>
           (Datatype `v_rec = V (v_rec + num) | W`)
           ) () handle _ => die "FAILED!"
val _ = quiet_warnings (fn () =>
           (Datatype`a_rec = A ((a_rec # unit # num option # (unit + num)) list) | B unit`)
           ) () handle _ => die "FAILED!"
val _ = OK()

val _ = tprint "Test for lambdas in supplied sizes (github issue #1400)";

val _ = quiet_warnings (fn () => let in
  Hol_datatype `list_syn = L of (('a # 'b) list)`;
  Defn.Hol_defn "list_syn_size_v1_def"
    `list_syn_size_v1 (f : ('a # 'b) -> num$num) = (\x : ('a, 'b) list_syn. 0)`;
  ()
  end) ()

val size_v2_defn = Defn.Hol_defn "list_syn_size_v2_def"
  `list_syn_size_v2 = (\x_sz y_sz. list_syn_size_v1 (\k. x_sz (FST k) + y_sz (SND k)))`;
val size_v2_def = hd (Defn.eqns_of size_v2_defn);

(* coerce a non-standard size term *)
val _ = TypeBase.export [
    TypeBasePure.mk_nondatatype_info (
      ``: ('a, 'b) list_syn``,
      {encode = NONE,
       size = SOME (``\(xsize : 'a -> num$num) (ysize : 'b -> num$num).
                list_syn_size_v2 (\x : 'a. 0) (\y. ysize y + 1)``,
            size_v2_def),
       induction = NONE,
       nchotomy = NONE}
      )
  ]

(* test the type with the non-standard size can be used in a size eq proof *)
val _ = Hol_datatype `t1 = T1 of (((num, num) list_syn # t2) list)
    ;  t2 = T2 of t1`;

(* #1086: the case-printer's strip_case used to merge clauses by
   substituting [v |-> e] into a pattern when the inner case scrutinised
   `v = e`, but it didn't check whether v still occurred in the
   corresponding rhs. For a closed input like
       case x of MCons y ys => if y = T then y else F | MNil => F
   the merge produced
       case x of MCons T ys => y | MCons y ys => F | MNil => F
   with `y` orphaned in the first clause, so the printer rendered the
   closed term as a string that fails to round-trip through the parser. *)
val _ = Hol_datatype `boollist = MNil | MCons of bool => boollist`
local
  val orig =
      Parse.Term`(\x. case x of MCons y ys => if y = T then y else F
                              | MNil => F) z`
  fun roundtrip t = Parse.Term [QUOTE (Parse.term_to_string t)]
in
val _ = tprint "case-printer keeps bound vars bound (#1086)"
val _ = require_msg (check_result (aconv orig)) term_to_string
                    roundtrip orig
end

(* ----------------------------------------------------------------------
    the principle the older construction produced, from the one this
    package proves.  This theory has a list of its own, so the operator
    tested here is the option; the list is exercised where one is
    normally in scope.
   ---------------------------------------------------------------------- *)

val _ = Hol_datatype `zo = ZOA of num | ZOB of zo option`

local
  fun same t1 t2 = can (match_term t1) t2 andalso can (match_term t2) t1
  val optOp = {induction = TypeBase.induction_of “:'a option”,
               sets = Drule.CONJUNCTS bnfPrelimsTheory.optSET_def}
in
val _ = tprint "the principle in the shape the older construction gave"
val _ =
    (* set_induction_of, not induction_of: what a reader sees may have
       been reshaped by a development's datatype_simp theorems, and
       this is the shape legacyInduction reads *)
    let val th = legacyInduction.mutual_induction [optOp]
                   (TypeBase.set_induction_of “:zo”)
    in
      if same (concl th)
           “∀P Q. (∀n. P (ZOA n)) ∧ (∀v. Q v ⇒ P (ZOB v)) ∧ Q NONE ∧
                  (∀a. P a ⇒ Q (SOME a)) ⇒ (∀v. P v) ∧ ∀v. Q v”
      then OK() else die "not the shape the older construction gave"
    end
end

(* ----------------------------------------------------------------------
    and where an argument reaches the type more than one way: twice at
    the same depth, where the package states the hypothesis with a
    disjunction, at two depths, parting below the top, and beside
    another hypothesis of the clause's
   ---------------------------------------------------------------------- *)

val _ = Datatype ‘zp = ZPA | ZPB ((zp # zp) option)’
val _ = Datatype ‘zq = ZQA (zq option) | ZQB ((zq # zq) option)’
val _ = Datatype ‘zr = ZRA ((zr # zs # num) option) ; zs = ZSA num | ZSB zr’
val _ = Datatype ‘zt = ZTA | ZTB ((num # zt # zt # num) option)’
val _ = Datatype ‘zu = ZUA | ZUB ((zu # zu) option) zu’
val _ = Datatype ‘zx = ZXA | ZXB (((zx # num) # (zx # num)) option)’

local
  fun same t1 t2 = can (match_term t1) t2 andalso can (match_term t2) t1
  fun shape nm ty tm =
      (tprint ("the older shape where " ^ nm);
       (* the stated principle: legacyInduction reads the set functions *)
       let val th = legacyInduction.mutual_ind_from_ops
                      (TypeBase.set_induction_of ty)
       in
         if same (concl th) tm then OK()
         else die ("not the older shape: " ^ thm_to_string th)
       end)
in
val _ = shape "a pair holds the type twice" “:zp”
          “∀P Q0 Q1. P ZPA ∧ (∀v. Q0 v ⇒ P (ZPB v)) ∧ Q0 NONE ∧
                     (∀a. Q1 a ⇒ Q0 (SOME a)) ∧
                     (∀p1 p2. P p1 ∧ P p2 ⇒ Q1 (p1,p2)) ⇒
                     (∀v. P v) ∧ (∀v. Q0 v) ∧ ∀v. Q1 v”
val _ = shape "that pair is beside another operator" “:zq”
          “∀P Q0 Q1 Q2. (∀v. Q0 v ⇒ P (ZQA v)) ∧ (∀v. Q1 v ⇒ P (ZQB v)) ∧
                        Q0 NONE ∧ (∀a. P a ⇒ Q0 (SOME a)) ∧
                        Q1 NONE ∧ (∀a. Q2 a ⇒ Q1 (SOME a)) ∧
                        (∀p1 p2. P p1 ∧ P p2 ⇒ Q2 (p1,p2)) ⇒
                        (∀v. P v) ∧ (∀v. Q0 v) ∧ (∀v. Q1 v) ∧ ∀v. Q2 v”
val _ = shape "members are reached at two depths" “:zr”
          “∀P0 P1 Q0 Q1 Q2.
             (∀v. Q0 v ⇒ P0 (ZRA v)) ∧ (∀n. P1 (ZSA n)) ∧
             (∀r. P0 r ⇒ P1 (ZSB r)) ∧ Q0 NONE ∧ (∀a. Q1 a ⇒ Q0 (SOME a)) ∧
             (∀p1 p2. P0 p1 ∧ Q2 p2 ⇒ Q1 (p1,p2)) ∧
             (∀p1 p2. P1 p1 ⇒ Q2 (p1,p2)) ⇒
             (∀v. P0 v) ∧ (∀v. P1 v) ∧ (∀v. Q0 v) ∧ (∀v. Q1 v) ∧ ∀v. Q2 v”
val _ = shape "the type is held twice, at two depths" “:zt”
          “∀P Q0 Q1 Q2 Q3.
             P ZTA ∧ (∀v. Q0 v ⇒ P (ZTB v)) ∧ Q0 NONE ∧
             (∀a. Q1 a ⇒ Q0 (SOME a)) ∧ (∀p1 p2. Q2 p2 ⇒ Q1 (p1,p2)) ∧
             (∀p1 p2. P p1 ∧ Q3 p2 ⇒ Q2 (p1,p2)) ∧
             (∀p1 p2. P p1 ⇒ Q3 (p1,p2)) ⇒
             (∀v. P v) ∧ (∀v. Q0 v) ∧ (∀v. Q1 v) ∧ (∀v. Q2 v) ∧ ∀v. Q3 v”
val _ = shape "the pair's clause has another hypothesis" “:zu”
          “∀P Q0 Q1. P ZUA ∧ (∀v z. Q0 v ∧ P z ⇒ P (ZUB v z)) ∧ Q0 NONE ∧
                     (∀a. Q1 a ⇒ Q0 (SOME a)) ∧
                     (∀p1 p2. P p1 ∧ P p2 ⇒ Q1 (p1,p2)) ⇒
                     (∀v. P v) ∧ (∀v. Q0 v) ∧ ∀v. Q1 v”
val _ = shape "the ways part below the top" “:zx”
          “∀P Q0 Q1 Q2.
             P ZXA ∧ (∀v. Q0 v ⇒ P (ZXB v)) ∧ Q0 NONE ∧
             (∀a. Q1 a ⇒ Q0 (SOME a)) ∧ (∀p1 p2. Q2 p1 ∧ Q2 p2 ⇒ Q1 (p1,p2)) ∧
             (∀p1 p2. P p1 ⇒ Q2 (p1,p2)) ⇒
             (∀v. P v) ∧ (∀v. Q0 v) ∧ (∀v. Q1 v) ∧ ∀v. Q2 v”
end

(* ----------------------------------------------------------------------
    and where the operator is one a declaration defined rather than one
    the library wrote.  What a set function says at its constructors is
    saved with the operator either way, so there is no separate path
    for a user's own: the principle is read as any other is.
   ---------------------------------------------------------------------- *)

val _ = Datatype ‘bx = BX 'a bool’
val _ = Datatype ‘ub = UB (ub bx) | UN’
val _ = Datatype ‘rl = RN | RC 'a rl’
val _ = Datatype ‘ur = UR (ur rl) | URN’

local
  fun same t1 t2 = can (match_term t1) t2 andalso can (match_term t2) t1
  fun shape nm ty tm =
      (tprint ("the older shape where " ^ nm);
       let val th = legacyInduction.mutual_ind_from_ops
                      (TypeBase.set_induction_of ty)
       in
         if same (concl th) tm then OK()
         else die ("not the older shape: " ^ thm_to_string th)
       end)
in
val _ = shape "the operator is a declaration's own" “:ub”
          “∀P Q0. (∀b. Q0 b ⇒ P (UB b)) ∧ P UN ∧
                  (∀a b. P a ⇒ Q0 (BX a b)) ⇒
                  (∀u. P u) ∧ ∀b. Q0 b”
val _ = shape "that operator recurses itself" “:ur”
          “∀P Q0. (∀r. Q0 r ⇒ P (UR r)) ∧ P URN ∧ Q0 RN ∧
                  (∀r a. P a ∧ Q0 r ⇒ Q0 (RC a r)) ⇒
                  (∀u. P u) ∧ ∀r. Q0 r”
end

(* ----------------------------------------------------------------------
    a type that does not recur says what its map and set functions do at
    its constructors, as a recursive one does: the induction principle
    of a type nested through it is stated with its set function
   ---------------------------------------------------------------------- *)

val _ = Datatype ‘cbox = CBox 'a bool’
val _ = Datatype ‘cboxr = <| cfld : 'a ; ctag : bool |>’
val _ = Datatype ‘cbare = CBare 'a’

local
  fun eqn nm tm =
      (tprint ("constructor equation " ^ nm);
       case Lib.total (DB.fetch "-") nm of
           NONE => die "not saved"
         | SOME th =>
           if can (simpLib.SIMP_PROVE (BasicProvers.srw_ss()) [th]) tm
           then OK()
           else die ("does not prove " ^ term_to_string tm))
in
val _ = eqn "cboxSET_thm" “cboxSET (CBox (x:'a) b) = {x}”
val _ = eqn "cboxMAP_thm" “cboxMAP (f:'a -> 'b) (CBox x b) = CBox (f x) b”
val _ = eqn "cboxrSET_thm" “cboxrSET (cboxr (x:'a) b) = {x}”
val _ = eqn "cboxrMAP_thm"
            “cboxrMAP (f:'a -> 'b) (cboxr x b) = cboxr (f x) b”
val _ = tprint "a bare parameter's set equation in set notation"
val _ =
    let val th = DB.fetch "-" "cbareSET_thm"
        fun same t1 t2 = can (match_term t1) t2 andalso can (match_term t2) t1
    in
      if same (concl (Drule.SPEC_ALL th)) “cbareSET (CBare (x:'a)) = {x}”
      then OK() else die (thm_to_string th)
    end
end

(* ------------------------------------------------------------------- *)
(* GH #2096: which type variable answers a case constant.  The          *)
(* convention is the first of 'a, 'b, ... that the type's own arguments *)
(* leave free, so a type with no arguments is answered in 'a, as num    *)
(* and the enumerations are, and a type over 'a is answered in 'b.      *)
(* ACCEPT_TAC and the like match up to the names of type variables, so  *)
(* the choice is observable rather than cosmetic.                       *)
(* ------------------------------------------------------------------- *)

val _ = Datatype`gh2096shape = Gh2096Circle num | Gh2096Square num`
val _ = Datatype`gh2096par = Gh2096P 'a | Gh2096Q num`
val _ = Datatype`gh2096enum = Gh2096Red | Gh2096Green`

local
  fun answerTy ty =
      #2 (boolSyntax.strip_fun (type_of (TypeBase.case_const_of ty)))
  fun test nm ty expected =
      (tprint nm;
       if Type.compare (answerTy ty, expected) = EQUAL then OK()
       else die ("answered in " ^ type_to_string (answerTy ty)))
in
val _ = test "GH2096: a type with no arguments is answered in 'a"
             “:gh2096shape” alpha
val _ = test "GH2096: a type over 'a is still answered in 'b"
             “:'a gh2096par” beta
val _ = test "GH2096: an enumeration is answered in 'a, as before"
             “:gh2096enum” alpha
val _ = test "GH2096: num is answered in 'a, as it always was"
             “:num” alpha
end

(* A type with more arguments than the conventional names used to run
   to was answered in a generated variable, which prints as
   %%gen_tyvar%%NNN and whose number depends on how much generating had
   happened earlier -- so two declarations of the same shape got
   different names, and a name nobody can rely on is no use to the
   ACCEPT_TAC matching the convention exists for. *)

val _ = Datatype`
  gh2096big = GH2096Big 'a 'b 'c 'd 'e 'f 'g 'h num
`

local
  fun generated ty = String.isSubstring "gen_tyvar" (dest_vartype ty)
  fun badvars th = List.filter generated (type_vars_in_term (concl th))
in
val _ = tprint "GH2096: more arguments than letters still names them"
val _ =
    let
      val nms = List.map (fn s => "gh2096big" ^ s)
                         ["_Axiom", "_case_cong", "_case_eq", "_nchotomy",
                          "_induction", "_case_def"]
      val ths = List.mapPartial (Lib.total (DB.fetch "-")) nms
      val bad = List.concat (List.map badvars ths)
    in
      if null ths then die "no theorems saved for gh2096big"
      else if null bad then OK()
      else die (String.concatWith ", " (List.map type_to_string bad))
    end
end

val _ = OK ()

val _ = Process.exit Process.success;
