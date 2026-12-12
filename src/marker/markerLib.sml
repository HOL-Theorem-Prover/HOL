structure markerLib :> markerLib =
struct

open HolKernel boolLib markerTheory markerSyntax;

val ERR = mk_HOL_ERR "markerLib" ;

(*---------------------------------------------------------------------------*)
(* Support for "short-term markers".                                         *)
(*---------------------------------------------------------------------------*)

val stmark_term = REWR_CONV (GSYM stmarker_def)

fun stmark_conjunct P tm = let
in
  if is_conj tm then
    LAND_CONV (stmark_conjunct P) ORELSEC RAND_CONV (stmark_conjunct P)
  else if P tm then stmark_term
  else NO_CONV
end tm

fun stmark_disjunct P tm = let
in
  if is_disj tm then
    LAND_CONV (stmark_disjunct P) ORELSEC RAND_CONV (stmark_disjunct P)
  else if P tm then stmark_term
  else NO_CONV
end tm

fun is_stmarked t = same_const stmarker_tm (rator t) handle HOL_ERR _ => false

val [comm, assoc, commassoc] = CONJUNCTS (SPEC_ALL markerTheory.move_left_conj)

fun move_stmarked_conj_left tm = let
in
  if is_stmarked tm then ALL_CONV
  else if is_conj tm then
    (LAND_CONV move_stmarked_conj_left THENC TRY_CONV (REWR_CONV assoc))
      ORELSEC
    (RAND_CONV move_stmarked_conj_left THENC
     (REWR_CONV commassoc ORELSEC REWR_CONV comm))
  else NO_CONV
end tm

val move_stmarked_conj_left =
    move_stmarked_conj_left THENC
    (LAND_CONV (REWR_CONV stmarker_def) ORELSEC REWR_CONV stmarker_def)

val move_stmarked_conj_right =
    PURE_REWRITE_CONV [move_right_conj] THENC
    (RAND_CONV (REWR_CONV stmarker_def) ORELSEC REWR_CONV stmarker_def)
val move_stmarked_disj_left =
    PURE_REWRITE_CONV [move_left_disj] THENC
    (LAND_CONV (REWR_CONV stmarker_def) ORELSEC REWR_CONV stmarker_def)

val move_stmarked_disj_right =
    PURE_REWRITE_CONV [move_right_conj] THENC
    (RAND_CONV (REWR_CONV stmarker_def) ORELSEC REWR_CONV stmarker_def)

fun move_conj_left P = stmark_conjunct P THENC move_stmarked_conj_left
fun move_conj_right P = stmark_conjunct P THENC move_stmarked_conj_right
fun move_disj_left P = stmark_disjunct P THENC move_stmarked_disj_left
fun move_disj_right P = stmark_disjunct P THENC move_stmarked_disj_right

(*---------------------------------------------------------------------------*)
(* Dealing with simplifier directives encoded as tags on theorems.           *)
(*---------------------------------------------------------------------------*)

fun AC th1 th2 =
  EQ_MP (SYM (SPECL [concl th1, concl th2] markerTheory.AC_DEF))
        (CONJ th1 th2);

fun unAC th = let val th1 = PURE_REWRITE_RULE [AC_DEF] th
              in (CONJUNCT1 th1, CONJUNCT2 th1)
              end;

fun genCong def th = EQ_MP (SYM (SPEC (concl th) def)) th

fun genUnCong marker def th =
  (if same_const marker (rator (concl th)) then
     SOME (PURE_REWRITE_RULE [def] th)
   else NONE)
  handle HOL_ERR _ => NONE

fun Cong th = genCong markerTheory.Cong_def th;

fun unCong th = PURE_REWRITE_RULE [Cong_def] th;

fun Split th = EQ_MP (SYM (SPEC (concl th) markerTheory.Split_def)) th
fun destSplit th = PURE_REWRITE_RULE [Split_def] th

fun genmktagged th nm =
    let val v = mk_var(nm, alpha)
    in
      EQT_ELIM (SPEC v th)
    end
val Excl = genmktagged markerTheory.Exclude_def
val FRAG = genmktagged markerTheory.FRAG_def
val ExclSF = genmktagged markerTheory.ExcludeFrag_def
val ExclX = genmktagged markerTheory.ExcludeX_def


fun mk_marker_const nm = prim_mk_const{Thy = "marker", Name = nm}
val Excl_t = mk_marker_const "Exclude"
val ExclSF_t = mk_marker_const "ExcludeFrag"
val FRAG_t = mk_marker_const "FRAG"
val ExclX_t = mk_marker_const "ExcludeX"
fun gendest_tagged t th =
    let val c = concl th
        val f = rator c
    in
      if same_const t f then SOME (#1 (dest_var (rand c)))
      else NONE
    end handle HOL_ERR _ => NONE
val destExcl = gendest_tagged Excl_t
val destFRAG = gendest_tagged FRAG_t
val destExclSF = gendest_tagged ExclSF_t
val destExclX = gendest_tagged ExclX_t

val Req0_t = mk_marker_const "Req0"
val Req0_th = EQT_ELIM markerTheory.Req0_def
val ReqD_t = mk_marker_const "ReqD"
val ReqD_th = EQT_ELIM markerTheory.ReqD_def
val mk_Req0 = ADD_ASSUM Req0_t
val mk_ReqD = ADD_ASSUM ReqD_t

fun dest_Req0 th =
    if HOLset.member(hypset th, Req0_t) then SOME (PROVE_HYP Req0_th th)
    else NONE
fun dest_ReqD th =
    if HOLset.member(hypset th, ReqD_t) then SOME (PROVE_HYP ReqD_th th)
    else NONE

(* th's Req0 and ReqD wrappers: the theorem each wraps, and th without
   them *)
fun requirement th =
    let
      val req0 = dest_Req0 th
      val reqD = dest_ReqD (getOpt (req0, th))
    in
      {req0 = req0, reqD = reqD,
       plain = getOpt (reqD, getOpt (req0, th))}
    end

(* The checks a requirement asks for.  Ho_Rewrite's checks print their
   theorem when applied to it, so build them only when they are used. *)
fun require_check {req0, reqD, plain} =
    let
      val check = case req0 of
                      NONE => I
                    | SOME p => Ho_Rewrite.REQUIRE0_TAC p
    in
      case reqD of
          NONE => check
        | SOME p => Ho_Rewrite.REQUIRE_DECREASE_TAC p o check
    end

(* Only the last theorem's checks apply. The worker is recursive so that
   Poly/ML does not inline it: inlined, it lets RW_TAC
   and the like expand the whole simplifier tactic chain at every call
   site, and scripts become much slower to compile. *)
fun collect_requirements tac (acc,checked) [] = checked (List.rev acc)
  | collect_requirements tac (acc,_) (th :: rest) =
      let
        val (check,th) =
          case dest_Req0 th of
              NONE => (tac,th)
            | SOME p => (Ho_Rewrite.REQUIRE0_TAC p o tac,p)
        val (check,th) =
          case dest_ReqD th of
              NONE => (check,th)
            | SOME p => (Ho_Rewrite.REQUIRE_DECREASE_TAC p o check,p)
      in
        collect_requirements tac (th :: acc,check) rest
      end

fun mk_require_tac tac = collect_requirements tac ([],tac)

fun add_requirement ({req0=NONE, reqD=NONE, plain=_}, acc) = acc
  | add_requirement (req, acc) = require_check req o acc

(* Every theorem's checks *)
fun require_all thl =
    List.foldl (fn (th,acc) => add_requirement (requirement th,acc)) I thl

fun mk_require_all_tac tac thl =
    let
      fun collect (th, (plain,checks)) =
        let val req = requirement th
        in (#plain req :: plain, add_requirement (req,checks))
        end
      val (plain,checks) = List.foldl collect ([],I) thl
    in
      checks (tac (List.rev plain))
    end

(*---------------------------------------------------------------------------*)
(* Support for abbreviations.                                                *)
(*---------------------------------------------------------------------------*)

val DeAbbrev = CONV_RULE (REWR_CONV Abbrev_def)

fun Abbrev_wrap eqth =
    EQ_MP (SYM (Thm.SPEC (concl eqth) Abbrev_def)) eqth

fun ABB l r =
 CHOOSE_THEN (fn th => SUBST_ALL_TAC th THEN ASSUME_TAC (Abbrev_wrap(SYM th)))
             (Thm.EXISTS(mk_exists(l, mk_eq(r, l)), r) (Thm.REFL r));

fun ABBREV_TAC eq = let val (l,r) = dest_eq eq in ABB l r end;

val {flag = PAT_ABBREV_TAC_match_var_const, ...} =
    HOLFlags.create_btrace(
      {group = "markerLib", name = "PAT_ABBREV_TAC_match_var_const"},
      true
    )
local
in

   fun PAT_ABBREV_TAC fv_set eq (g as (asl, w)) ctxt =
      let
         open HOLset
         val (l, r) = dest_eq eq
         val rvs = FVL [r] empty_tmset
         val l' = gen_variant (Parse.get_is_constname ctxt) ""
                              (listItems(union(fv_set, rvs))) l
         fun matchr t =
           case raw_match [] fv_set r t ([],[]) of
               ((tmsub, _), (tysub, _)) => (tmsub, tysub)
         fun finder (bvs, t) =
           case List.find (fn v => HOLset.member(rvs, v)) bvs of
               SOME _ => NONE
             | NONE =>
               if (is_var t orelse is_const t) andalso
                  not (HOLFlags.get_bflagC ctxt
                                           PAT_ABBREV_TAC_match_var_const)
               then NONE
               else
                 case Lib.total matchr t of
                     NONE => NONE
                   | SOME (tmsub, tysub) =>
                     let
                       open HOLset
                       val bv_set = addList(empty_tmset, bvs)
                       fun badt t =
                         not (isEmpty (intersection (FVL [t] empty_tmset,
                                                     bv_set)))
                     in
                       case List.find (fn {redex,residue=t} => badt t) tmsub of
                           NONE => SOME(t, tysub)
                         | SOME _ => NONE
                     end
      in
         case gen_find_term finder w of
            NONE => raise ERR "PAT_ABBREV_TAC" "No matching term found"
          | SOME (t, tysub) => ABB (Term.inst tysub l') t g ctxt
      end
end

fun fixed_tyvars ctxt pattern =
  Lib.U (map type_vars_in_term (op_intersect aconv ctxt (free_vars pattern)))

fun ABB' {redex=l,residue=r} = ABB l r

val safe_inst_cmp = let
  fun img {redex,residue} =
      (term_size residue, (residue, #1 (dest_var redex) handle HOL_ERR _ => ""))
  val cmp = pair_compare
             (flip_cmp Int.compare, pair_compare (Term.compare, String.compare))
in
  inv_img_cmp img cmp
end
val safe_inst_sort =
    List.filter
      (fn {redex,residue} => String.sub(#1 (dest_var redex),0) <> #"_") o
    Listsort.sort safe_inst_cmp

fun MATCH_ABBREV_TAC fv_set pattern (g as (asl, w)) = let
  val fvl = HOLset.listItems fv_set
  val (tminst,_) = match_terml (fixed_tyvars fvl pattern) fv_set pattern w
in
  MAP_EVERY ABB' (safe_inst_sort tminst) g
end

fun MATCH_ASSUM_ABBREV_TAC fv_set pattern (g as (asl, w)) ctxt = let
  val fvl = HOLset.listItems fv_set
  val fixed = fixed_tyvars fvl pattern
  fun find [] = raise ERR "MATCH_ASSUM_ABBREV_TAC" "No matching assumption found"
    | find (asm::tl) =
      case total (match_terml fixed fv_set pattern) asm of
        NONE => find tl
      | SOME (tminst,_) => MAP_EVERY ABB' (safe_inst_sort tminst) g ctxt
                           handle HOL_ERR e => find tl
in find asl end

fun HO_MATCH_ABBREV_TAC fv_set pattern (gl as (asl,w)) =
 let val fvl = HOLset.listItems fv_set
     val (tminst, tyinst) =
         ho_match_term (fixed_tyvars fvl pattern) fv_set pattern w
     val unbeta_goal =
        Tactical.default_prover(mk_eq(w, subst tminst (inst tyinst pattern)),
                                BETA_TAC THEN REFL_TAC)
in
  CONV_TAC (K unbeta_goal) THEN MAP_EVERY ABB' (safe_inst_sort tminst)
end gl;

fun UNABBREV_TAC s gl ctxt =
 FIRST_X_ASSUM(SUBST_ALL_TAC o
               assert(equal s o fst o dest_var o lhs o concl) o
               DeAbbrev) gl ctxt
 handle HOL_ERR _ =>
   raise ERR "UNABBREV_TAC"
         ("No assumption of the form `Abbrev (" ^ s ^ " = ...)`");

val UNABBREV_ALL_TAC =
 let fun ttac th0 =
      let val th = DeAbbrev th0
      in SUBST_ALL_TAC th ORELSE ASSUME_TAC th
      end
 in
  REPEAT (FIRST_X_ASSUM ttac)
end

fun RM_ABBREV_TAC s =
  FIRST_X_ASSUM (K ALL_TAC o
                 assert(equal s o fst o dest_var o lhs o concl) o
                 DeAbbrev)

val RM_ALL_ABBREVS_TAC = REPEAT (FIRST_X_ASSUM (K ALL_TAC o DeAbbrev))

(*---------------------------------------------------------------------------*)
(* Given an abbreviation context, and a goal with possibly more abbrevs,     *)
(* reabbreviate the goal.                                                    *)
(*---------------------------------------------------------------------------*)

fun CNTXT_REABBREV_TAC abbrevs (gl as (asl,_)) =
 let val abbrevs' = filter is_abbrev asl
     val ordered_abbrevs = topsort compare_abbrev (abbrevs@abbrevs')
     val lrs = map (dest_eq o rand) ordered_abbrevs
 in UNABBREV_ALL_TAC THEN MAP_EVERY (uncurry ABB) lrs
 end gl;

(*---------------------------------------------------------------------------*)
(* Execute a tactic in a goal with no abbreviations, then restore the        *)
(* abbrevs, also taking account of any new abbreviations that came in from   *)
(* the application of the tactic.                                            *)
(*---------------------------------------------------------------------------*)

fun WITHOUT_ABBREVS tac (gl as (asl,_)) =
 let val abbrevs = filter is_abbrev asl
 in UNABBREV_ALL_TAC THEN tac THEN CNTXT_REABBREV_TAC abbrevs
 end gl;

(*---------------------------------------------------------------------------*)
(* REABBREV_TAC ought to be called after BasicProvers.LET_ELIM_TAC, which    *)
(* introduces an abbrev, but doesn't propagate the abbrev. to the other      *)
(* assumptions. This has been done in basicProof/BasicProvers.               *)
(*---------------------------------------------------------------------------*)

val REABBREV_TAC = WITHOUT_ABBREVS ALL_TAC;

(*---------------------------------------------------------------------------*)
(*  ABBRS_THEN: expand specified abbreviations before applying a tactic.     *)
(* Typically, the abbreviations are designated in the thm list of a          *)
(* simplification tactic thusly:                                             *)
(*                                                                           *)
(*     ASM_SIMP_TAC ss [ ..., Abbr`m`, ... ]                                 *)
(*                                                                           *)
(* which says to find and expand the abbreviation                            *)
(*                                                                           *)
(*      Abbrev (m = tm)                                                      *)
(*                                                                           *)
(* in the assumptions of the goal before proceeding with simplification.     *)
(*---------------------------------------------------------------------------*)

fun ABBRS_THEN thl_tac thl =
 let val (abbrs, rest) = List.partition is_abbr thl
 in
  MAP_EVERY (UNABBREV_TAC o dest_abbr) abbrs THEN thl_tac rest
 end

val MK_ABBREVS_OLDSTYLE =
    RULE_ASSUM_TAC (fn th => (th |> DeAbbrev |> SYM) handle HOL_ERR _ => th)

(* ----------------------------------------------------------------------
    Abbreviation Tidying

    Abbreviations should be of the form

       Abbrev(v = e)

    with v a variable. The tidying process eliminates assumptions that
    have Abbrev present at the top with an argument that is not of the
    right shape. As simplification sees abbreviation equations as
    rewrites of the form e = v (replacing occurrences of e with the
    abbreviation), the tidying process will flip equations to keep
    this "orientation".
   ---------------------------------------------------------------------- *)

fun TIDY_ABBREV_CONV t =
    if is_malformed_abbrev t then
      (REWR_CONV markerTheory.Abbrev_def THENC TRY_CONV (REWR_CONV EQ_SYM_EQ)) t
    else ALL_CONV t
val TIDY_ABBREV_RULE = CONV_RULE TIDY_ABBREV_CONV
val TIDY_ABBREVS = RULE_ASSUM_TAC TIDY_ABBREV_RULE


(*---------------------------------------------------------------------------*)
(* Support for user-defined labels.                                          *)
(*---------------------------------------------------------------------------*)

val DEST_LABEL_CONV = REWR_CONV label_def

val DEST_LABELS_CONV = PURE_REWRITE_CONV [label_def]

val DEST_LABEL = CONV_RULE DEST_LABEL_CONV
val DEST_LABELS = CONV_RULE DEST_LABELS_CONV

val DEST_LABELS_TAC = CONV_TAC DEST_LABELS_CONV THEN RULE_ASSUM_TAC DEST_LABELS


fun MK_LABEL(s, th) = EQ_MP (SYM (SPECL [mk_label_var s, concl th] label_def)) th

local
fun splitp p [] = ([], [])
  | splitp p (x::xs) =
    if p x then
      ([], x::xs)
    else
      let
        val (ys, zs) = splitp p xs
      in
        (x::ys, zs)
      end
in
fun ASSUME_NAMED_TAC s bth (g as (asl,w)) (_ : Context.t) =
  let
    val label_thm = MK_LABEL(s, bth)
    val (xs,ys) = splitp (not o is_label) (List.rev (asl))
    val asl' = List.revAppend (ys,(concl label_thm::(List.rev xs)))
  in
   ([(asl',w)],(fn resths => PROVE_HYP label_thm (hd resths)))
  end
end;

val assume_named_tac = ASSUME_NAMED_TAC;
val mk_asm = ASSUME_NAMED_TAC;

(*---------------------------------------------------------------------------*)
(* Given an LB encoded label reference, finds a corresponding term in the    *)
(*   assumption list.                                                        *)
(*---------------------------------------------------------------------------*)

fun find_labelled_assumption labelth asl = let
  val labname = dest_label_ref labelth
  fun matching_asm t =
      (#1 (dest_label t) = labname) handle HOL_ERR _ => false
in
  case List.find matching_asm asl of
    SOME t => DEST_LABEL (ASSUME t)
  | NONE => raise ERR "find_labelled_assumption"
                      ("No assumption with label \""^labname^"\"")
end;

fun LABEL_ASSUM s ttac (asl, w) =
   ttac (find_labelled_assumption (L s) asl) (asl, w)

val label_assum = LABEL_ASSUM;
val asm = LABEL_ASSUM;

(*---------------------------------------------------------------------------*)
(* LABEL_X_ASSUM is almost identical to LABEL_ASSUM. But it is not applied   *)
(* to the goal, but to a goal with the labelled assumption removed.          *)
(*---------------------------------------------------------------------------*)

fun name_assoc s [] = NONE
  | name_assoc s (tm::rst) =
     case total dest_label tm
      of NONE => name_assoc s rst
       | SOME (n,tm') => if s=n then SOME(tm,(n,tm'))
                          else name_assoc s rst;

fun LABEL_X_ASSUM s ttac : tactic =
 fn (asl,w) =>
   case name_assoc s asl
    of NONE => raise ERR "LABEL_X_ASSUM"
                ("Can't find term named by "^Lib.quote s^" in assumptions")
     | SOME(named_tm,_)
         => ttac (DEST_LABEL(ASSUME named_tm))
                 (op_set_diff aconv asl [named_tm],w);

val label_x_assum = LABEL_X_ASSUM;
val asm_x = LABEL_X_ASSUM;

(*---------------------------------------------------------------------------*)
(* Given a list of theorems thl and a list of assumptions asl, return a list *)
(* consisting of (a) the elements of thl that are not just tags signifying   *)
(* which elements of asl to assume; (b) the non-labelled elements of asl     *)
(* (just ASSUME'd); (c) the elements of asl having labels obtained by        *)
(* looking at the dummy theorems in thl of the form |- label = label. This   *)
(* means that some labelled elements of asl might be excluded.               *)
(*---------------------------------------------------------------------------*)

fun LLABEL_RESOLVE thl asl = let
  val (labelled_asms, other_asms) = List.partition is_label asl
  val (labelrefs, realths) = List.partition is_label_ref thl
  val wanted_lab_assums =
      map (fn lb => find_labelled_assumption lb labelled_asms) labelrefs
in
  map ASSUME other_asms @ wanted_lab_assums @ realths
end

fun matching_asm th t =
    let
      val labname = dest_label_ref th
    in
      #1 (dest_label t) = labname
    end handle HOL_ERR _ => false

fun has_label_from lrefs t =
    List.exists (C matching_asm t) lrefs

fun LLABEL_RES_THEN thltac thl (g as (asl,w)) =
    let
      val (labelrefs, realths) = List.partition is_label_ref thl
      val (wanted_labelled_asms, rest) =
           List.partition (has_label_from labelrefs) asl
    in
      thltac (map (DEST_LABEL o ASSUME) wanted_labelled_asms @ realths) g
    end


fun LABEL_RESOLVE th (asl, w) = hd (LLABEL_RESOLVE [th] asl)

(* ----------------------------------------------------------------------
    using : tactic * thm -> tactic

    using th tac stashes theorem th in the goal so that tactic tac can
    use it if desired. If the tactic terminates, the stashed theorem
    is removed.

    Stashing is done by adding an assumption encoding the name of the
    theorem to the assumption list. This will cause mess-ups if you
    attempt something like

       pop_assum foo using bar

    so, don't do that.

    This can be nested, with multiple theorems stashed at once; the
    cleanup looks for the exact using theorem that it stashed when it
    removes it and does so with UNDISCH_THEN. So, if there are
    multiples of the same name, the most recent will be taken.

   ---------------------------------------------------------------------- *)

fun tac using th =
    let
      val uth = MK_USING th
    in
      ASSUME_TAC uth >>
      tac >>
      UNDISCH_THEN (concl uth) (K ALL_TAC)
    end

fun usingA tac th = tac using th

fun loc2thm loc =
    case loc of
        DB.Local s => (valOf (DB.local_thm s)
                       handle Option => raise ERR "loc2thm" "No such theorem")
      | DB.Stored {Name,Thy} =>
        DB.fetch Thy Name
        handle HOL_ERR _ => raise ERR "loc2thm" "No such theorem"


fun maybe_using gen ttac (g as (asl,w)) =
    case asl of
        h::_ => if is_using h then ttac (DEST_USING (ASSUME h)) g
                else MAP_FIRST ttac (gen()) g
      | _ => MAP_FIRST ttac (gen()) g

(* ----------------------------------------------------------------------
    hiding assumptions
   ---------------------------------------------------------------------- *)

val hidec = prim_mk_const{Thy = "marker", Name = "hide"}
val sv = mk_var("s", bool)
val tv = mk_var("t", bool)

fun hide_pp (tyg,tmg) backend printer ppfns gravs depth t =
    let
      open term_pp_types term_pp_utils smpp
      val (f,xs) = strip_comb t
      val _ = same_const f hidec andalso length xs = 2 orelse
              raise UserPP_Failed
      val (vname,_) = dest_var (hd xs) handle HOL_ERR _ => raise UserPP_Failed
      val {add_string, ublock, add_break, ...} = ppfns:ppstream_funs
      fun syspr t =
          printer { gravs = gravs, depth = decdepth depth, binderp = false } t
    in
      ublock PP.CONSISTENT 2 (
        add_string "HIDDEN:" >> add_break(1, 0) >>
        add_string vname
      )
    end

val hide_pat = list_mk_comb(hidec, [sv,tv])
fun install_hidepp() =
    Parse.temp_add_user_printer ("hide-printer", hide_pat, hide_pp)
val _ = install_hidepp()
fun remove_hidepp() =
    ignore (Parse.temp_remove_user_printer ("hide-printer", hide_pat))

fun mk_hide s t = list_mk_comb(hidec, [mk_var(s,bool), t])
fun MK_HIDE s th =
    EQ_MP (SYM (SPECL [mk_var(s,bool), concl th] hide_def)) th
val UNHIDE = CONV_RULE (REWR_CONV hide_def)

fun hide_tac s th (asl,w) (_ : Context.t) =
    ([(asl @ [mk_hide s (concl th)], w)],
     fn ths => PROVE_HYP (MK_HIDE s th) (hd ths))

fun dest_hide t =
    let val (f,xs) = strip_comb t
        val _ = same_const f hidec andalso length xs = 2 orelse
                raise mk_HOL_ERR "hide" "dest_hide" "Not a hide term"
        val (s,_) = dest_var (hd xs)
                    handle HOL_ERR _ => raise mk_HOL_ERR "hide"
                                              "dest_hide"
                                              "First argument not a variable"
    in
      (s,hd (tl xs))
    end

val is_hide = can dest_hide

fun unignoring_hide tac = unignoringc hidec tac

fun unhide_tac s =
    let fun do1 th =
            case total dest_hide (concl th) of
                NONE => th
              | SOME (s',_) => if s' = s then CONV_RULE (REWR_CONV hide_def) th
                               else th
    in
      unignoring_hide (RULE_ASSUM_TAC do1)
    end

fun hide_assum s ttac =
    first_x_assum (fn th => ttac th THEN hide_tac s th)

fun unhide_assum0 extractor k s ttac =
    let
      fun find th0 =
          case total dest_hide (concl th0) of
              NONE => NO_TAC
            | SOME (s', _) => if s = s' then
                                let val th = UNHIDE th0
                                in
                                  ttac th THEN k th
                                end
                              else NO_TAC
    in
      extractor find
    end

val unhide_assum = unhide_assum0 first_x_assum assume_tac
val unhide_x_assum = unhide_assum0 first_x_assum (K all_tac)
val use_hidden_assum = unhide_assum0 first_assum (K all_tac)

val NoAsms = EQT_ELIM markerTheory.NoAsms
val NoAsms_t = concl NoAsms

fun q2str [] = ""
  | q2str (QUOTE s :: rest) = s ^ q2str rest
  | q2str (ANTIQUOTE t :: rest) =
        raise ERR "IgnAsm"
              "Pattern quotation must not include antiquotes"
val IgnAsm_t = mk_thy_const {Thy = "marker", Name = "IgnAsm",
                             Ty = alpha --> bool}
fun IgnAsm qpat =
    let val s = q2str qpat
        val s_t = mk_var(s, alpha)
    in
      EQT_ELIM (SPEC s_t IgnAsm_def)
    end

fun print_ignasm (tyg,tmg) backend printer ppfns (pgr,lgr,rgr) depth tm =
    let
      open term_pp_types smpp
      val (f, x) = dest_comb tm
      val {add_string, ...} = ppfns:ppstream_funs
      val _ = same_const IgnAsm_t f andalso is_var x andalso type_of x = alpha
              orelse raise UserPP_Failed
    in
      add_string ("IgnAsm" ^ UnicodeChars.lsquo ^ #1 (dest_var x) ^
                  UnicodeChars.rsquo)
    end

val _ = Parse.temp_add_user_printer("markerLib.IgnAsm",
                                    mk_comb(IgnAsm_t, mk_var("x", alpha)),
                                    print_ignasm)

(*---------------------------------------------------------------------------*)
(* The theorem-list directive vocabulary.  Hypothesis-carried wrappers are  *)
(* reported first: they enclose whatever the conclusion says, and a         *)
(* consumer strips them before looking at the payload.                      *)
(*---------------------------------------------------------------------------*)

datatype directive =
    DAC of thm * thm
  | DCong of thm
  | DExcl of string
  | DExclSF of string
  | DFRAG of string
  | DReq0 of thm
  | DReqD of thm
  | DBounded of thm * int
  | DNoAsms
  | DIgnAsm of string
  | DAbbr of string
  | DLabel of string
  | DSplit of thm
  | DExclX of string

fun marker_head tm = if is_comb tm then marker_head (rator tm) else tm

fun has_marker_head marker th = same_const marker (marker_head (concl th))

fun dest_wrapper th =
    if HOLset.isEmpty (hypset th) then NONE
    else case dest_Req0 th of
        SOME p => SOME (DReq0 p)
      | NONE =>
        case dest_ReqD th of
            SOME p => SOME (DReqD p)
          | NONE => Option.map DBounded (total BoundedRewrites.DEST_BOUNDED th)

fun dest_concl_directive th =
    let
      val c = concl th
      val head = marker_head c
    in
      if same_const boolSyntax.equality head then
        if is_abbr th then SOME (DAbbr (dest_abbr th))
        else Option.map DLabel (total dest_label_ref th)
      else if not (is_const head) orelse
              #Thy (dest_thy_const head) <> "marker" then NONE
      else if same_const AC_tm head then SOME (DAC (unAC th))
      else if same_const Cong_tm head then SOME (DCong (unCong th))
      else if same_const Split_tm head then SOME (DSplit (destSplit th))
      else if aconv c NoAsms_t then SOME DNoAsms
      else if same_const IgnAsm_t head then
        SOME (DIgnAsm (#1 (dest_var (rand c))))
      else if same_const Excl_t head then Option.map DExcl (destExcl th)
      else if same_const ExclSF_t head then
        Option.map DExclSF (destExclSF th)
      else if same_const FRAG_t head then Option.map DFRAG (destFRAG th)
      else if same_const ExclX_t head then
        Option.map DExclX (destExclX th)
      else NONE
    end

fun dest_directive th =
    case dest_wrapper th of
        SOME d => SOME d
      | NONE => dest_concl_directive th

val is_directive = Option.isSome o dest_directive

fun strip_wrappers th =
    case dest_wrapper th of
        SOME (DReq0 p) => strip_wrappers p
      | SOME (DReqD p) => strip_wrappers p
      | SOME (DBounded (p,_)) => strip_wrappers p
      | _ => th

datatype tacoptions = TO_NoAsms | TO_IgnAsm of string |
                      TO_Abbr of string | TO_Label of string |
                      TO_thm of thm
datatype aslP = AP_NoAsms | AP_Ign of string

fun directive_tacoption th d =
    case d of
        SOME DNoAsms => TO_NoAsms
      | SOME (DIgnAsm s) => TO_IgnAsm s
      | SOME (DAbbr s) => TO_Abbr s
      | SOME (DLabel s) => TO_Label s
      | _ => TO_thm th

fun dest_tacmarked th = directive_tacoption th (dest_directive th)

fun optcons NONE l = l
  | optcons (SOME x) xs = x::xs

fun matching_asm lnm t =
    (#1 (dest_label t) = lnm) handle HOL_ERR _ => false

fun process_tacoption to asl =
    case to of
        TO_thm th => (NONE, NONE, SOME th)
      | TO_NoAsms => (NONE, SOME AP_NoAsms, NONE)
      | TO_IgnAsm s => (NONE, SOME (AP_Ign s), NONE)
      | TO_Abbr s => (SOME (UNABBREV_TAC s), NONE, NONE)
      | TO_Label s => (NONE, NONE,
                       case List.find (matching_asm s) asl of
                           NONE => raise ERR "process_taclist"
                                         ("No assumption with label "^s)
                         | SOME t => SOME (DEST_LABEL (ASSUME t)))

fun asl_match ctxt s =
    let
      val q0 = [QUOTE s]
      val (q, comment_opt) = apsnd (Option.map Portable.remove_wspace)
                                   (HOLquotation.dest_last_comment q0)
      val pat = Parse.parse_in_context ctxt q
      val ctxt_s = HOLset.fromList Term.compare ctxt
      fun basematch t = Term.raw_match [] ctxt_s pat t ([],[])
    in
      case comment_opt of
          NONE => can basematch
        | SOME "sa" => can (find_term (can basematch))
        | SOME s => can basematch
    end

fun apply_aslPs ctxt aps asl =
    case aps of
        [] => asl
      | (AP_NoAsms :: _) => []
      | (AP_Ign s :: rest) =>
        apply_aslPs ctxt rest (List.filter (not o asl_match ctxt s) asl)

fun process_tacoptions tos asl pretacs aslPs asms =
    case tos of
        [] => {pre = EVERY (List.rev pretacs), asms = List.rev asms,
               aslPs = aslPs}
      | to::rest =>
        let val (tac_opt, aslP_opt, asm_opt) = process_tacoption to asl
        in
          process_tacoptions rest asl
                             (optcons tac_opt pretacs)
                             (optcons aslP_opt aslPs)
                             (optcons asm_opt asms)
        end

fun filter_then asms aslPs thltac (gl as (asl0,g)) =
    let
      val asl =
        case aslPs of
            AP_NoAsms :: _ => []
          | [] => filter (not o is_label) asl0
          | _ => apply_aslPs (free_varsl (g::asl0)) aslPs
                             (filter (not o is_label) asl0)
    in
      thltac (map ASSUME asl @ asms) gl
    end

fun prepare_taclist classify asl arg =
    process_tacoptions (map classify arg) asl [] [] []

fun process_taclist_then {arg} thltac (gl as (asl,g)) =
    let val {pre,asms,aslPs} = prepare_taclist dest_tacmarked asl arg
    in
      Tactical.THEN(pre, filter_then asms aslPs (mk_require_tac thltac)) gl
    end

(* Only assumption-policy directives are recognised under wrappers.
   Without a wrapper, classify the conclusion once as in dest_tacmarked. *)
fun dest_bound_tacmarked th =
    case dest_wrapper th of
        NONE => directive_tacoption th (dest_concl_directive th)
      | SOME _ =>
          if aconv (concl th) NoAsms_t then TO_NoAsms
          else if has_marker_head IgnAsm_t th then
            TO_IgnAsm (#1 (dest_var (rand (concl th))))
          else if is_abbr th then TO_Abbr (dest_abbr th)
          else (case total dest_label_ref th of
                    SOME s => TO_Label s | NONE => TO_thm th)

(* Bounds on an assumption-policy directive qualify the directive, not a
   rewrite.  Every argument's requirement checks are kept, including those
   on directives.  The arguments are stripped of their wrappers here,
   because thltac may use them on later goals: one that still carried its
   wrapper would take its marker$ hypothesis into that goal's
   justification. *)
fun process_taclist_then_bind {arg} thltac (gl as (asl,g)) =
    let
      val {pre,asms,aslPs} = prepare_taclist dest_bound_tacmarked asl arg
      val check = require_all arg
      val asms = map (#plain o requirement) asms
      fun recur next = filter_then [] aslPs next
    in
      (* thltac is applied only after pre succeeds, so a failing Abbr
         comes before anything thltac does with the arguments *)
      Tactical.THEN
        (pre, check (fn goal => recur (thltac asms recur) goal)) gl
    end

(* ----------------------------------------------------------------------
    suspend : string -> tactic

    Cheats the current goal by assuming it under a "named/labelled"
    hypothesis.
   ---------------------------------------------------------------------- *)

val susp_t = prim_mk_const{Thy = "marker", Name = "suspendlabel"}
val (resconj_t, mk_resconj, dest_resconj, is_resconj) =
    syntax_fns2 "marker" "resconj"
val list_mk_resconj = list_mk_rbinop (curry mk_resconj)
val strip_resconj = strip_binop dest_resconj

val (suspimp_t, mk_suspimp, dest_suspimp, is_suspimp) =
    syntax_fns2 "marker" "suspendimp"
val strip_suspimp = strip_gen_left dest_suspimp

(* The label variable's name encodes both a closure-variable count and the
   user-supplied label name in the format "N name" where N is the number of
   universally quantified closure variables wrapping the goal body.
   The count is always present, even when 0.
   Decoding is done by decode_suspend_label from boolLib. *)
fun encode_label (nm, n) = Int.toString n ^ " " ^ nm

fun dest_slab t =
    let val (f, xs) = strip_comb t
        val _ = same_const susp_t f orelse
                raise ERR "dest_slab" "Term not a suspendlabel"
    in
      case xs of
          [labt, arg] =>
            let val (raw, _) = dest_var labt
                               handle HOL_ERR _ =>
                                      raise ERR "dest_slab"
                                                "Label argument invalid"
                val (nm, nclosure) = boolLib.decode_suspend_label raw
            in
              (nm, nclosure, arg)
            end
        | _ => raise ERR "dest_slab" "Incomplete suspendlabel term"
    end

(* to keep it tail-recursive, does it "backwards" *)
fun list_mk_suspimp (asl, g) =
  case asl of
      [] => g
    | a::rest => list_mk_suspimp(rest, mk_suspimp(a,g))

fun sMP simpth th =
    let val (a, c) = dest_suspimp (concl simpth)
                     handle HOL_ERR _ =>
                            raise ERR "sMP" "Th1 not a suspended implication"
        val impth = EQ_MP (AP_THM (AP_THM suspendimp_def a) c) simpth
    in
      MP impth th
    end

fun spopmp ([], g) (_ : Context.t) = raise ERR "spopmp" "No assumptions"
  | spopmp (a::rest, g) (_ : Context.t) =
    ([(rest, list_mk_suspimp([a], g))],
     fn ths => sMP (hd ths) (ASSUME (lhand (concl (hd ths)))))

fun suspend nm g =
  let
    val gl_t = list_mk_suspimp g
    (* Universally close over free variables in gl_t so that they don't
       leak into the suspendlabel hypothesis. This prevents GEN from failing
       when proof reconstruction needs to re-generalise variables that were
       introduced by GEN_TAC. *)
    val fvs = free_vars gl_t
    val closed_gl_t = list_mk_forall(fvs, gl_t)
    val lab_t = mk_var(encode_label(nm, length fvs), ind)
    val eqth = SPECL [lab_t,closed_gl_t] suspendlabel_def
    val th = ASSUME (lhs (concl eqth))
    val usable_th = SPECL fvs (EQ_MP eqth th)
    fun foldthis (ath, mpth) = sMP mpth ath
  in
    Tactical.THEN(rpt spopmp, ACCEPT_TAC usable_th)
  end g

val simp_def' = SYM suspendimp_def
val slab_def' = GSYM suspendlabel_def
val labty = slab_def' |> concl |> dest_forall |> #1 |> dest_var |> #2
fun sDISCH t th =
    CONV_RULE (RATOR_CONV (RATOR_CONV (K simp_def'))) $ DISCH t th

fun add_suspension_label nm th = EQ_MP (SPECL [mk_var(nm, labty), concl th] slab_def') th

val elimrc_conv = RATOR_CONV (RATOR_CONV (REWR_CONV resconj_def))
val elimsi_conv = RATOR_CONV (RATOR_CONV (REWR_CONV suspendimp_def))

fun RESCONJ_PAIR th =
    if is_resconj (concl th) then
      th |> CONV_RULE elimrc_conv |> CONJ_PAIR
    else raise ERR "RESCONJ_PAIR" "not a resumption conjunction"

(* Split only the right-associated spine built by resumption_to_goal:
   an individual obligation may itself conclude a resconj. *)
fun RESCONJS n th =
    let fun recurse A 1 th = rev (th::A)
          | recurse A n th =
            let val (th1, th2) = RESCONJ_PAIR th
            in recurse (th1::A) (n - 1) th2 end
    in
      recurse [] n th
    end

fun RESCONJS_TAC g =
    TRY (CONV_TAC elimrc_conv THEN CONJ_TAC THEN RESCONJS_TAC) g

fun SUSPIMPS_TAC g =
    TRY (CONV_TAC elimsi_conv THEN DISCH_THEN ASSUME_TAC THEN SUSPIMPS_TAC) g

val RESUME_TAC = RESCONJS_TAC THEN SUSPIMPS_TAC


(* th is the theorem corresponding to the suspended goal (which the user has
   presumably just proved interactively);
   s_t is the term encoding that goal.
   nm is the name of the label
   tgt is the theorem that has a corresponding suspended hypothesis.
   Then aim is to produce a version of tgt with fewer hypotheses.

   For the simple case, where the user hasn't encoded multiple goals with the
   same name, we need to generate the theorem |- s_t so that we can PROVE_HYP
   this against the main, overall theorem.  This is done by prove_suspended0.

   When there are multiple goals, we need to repeat the above having stripped
   away the "resumption conjunctions".
 *)
fun strip_n_foralls_vars 0 t = ([], t)
  | strip_n_foralls_vars n t =
    let val (v, body) = dest_forall t
        val (vs, rest) = strip_n_foralls_vars (n - 1) body
    in (v :: vs, rest)
    end

(* Reconstruct |- suspendlabel (encoded_nm) closed_term from a user-proved
   theorem th whose conclusion matches body (the term under the closure
   foralls). *)
fun prove_suspended0 nm nclosure s_t th tgt =
    let
      val (closure_vars, body) = strip_n_foralls_vars nclosure s_t
      val result =
          if is_suspimp (concl th) then th
          else
            let
              val (imps, c) = strip_suspimp body
            in
              itlist sDISCH imps th
            end
      val closed_result = GENL closure_vars result
      val encoded_nm = encode_label(nm, nclosure)
    in
      PROVE_HYP (add_suspension_label encoded_nm closed_result) tgt
    end

(* prove_suspended: handle both single and multi-goal (resconj) cases.
   ncts is the list of (nclosure, term) pairs from extract_suspended_goal. *)
fun prove_suspended nm ncts th tgt =
  case ncts of
      [(nc, s_t)] => prove_suspended0 nm nc s_t th tgt
    | _ =>
      let val ths = RESCONJS (length ncts) th
          fun foldthis ((nc, s_t), th, tgt) =
              prove_suspended0 nm nc s_t th tgt
      in
        ListPair.foldl foldthis tgt (ncts, ths)
      end

(* extract_suspended_goal: returns a list of (nclosure, term) pairs,
   one per hypothesis with the given label. *)
fun extract_suspended_goal thms label =
    let
      fun myhyp t =
          case total dest_slab t of
              SOME (nm,nc,t0) => if nm = label then SOME (nc,t0) else NONE
            | NONE => NONE
      val to_ncts = List.mapPartial myhyp o hyp
    in
      case List.find (not o null) (List.map to_ncts thms) of
          NONE => raise ERR "extract_suspended_goal"
                        ("No such label in theorem: " ^ label)
        | SOME ncts => ncts
    end

(* resumption_to_goal: given the (nclosure, term) list from
   extract_suspended_goal, produce the goal to present to the user.
   For a single hypothesis, strip nclosure foralls then strip suspimps.
   For multiple hypotheses, strip each one's closure foralls individually,
   then combine with resconj. *)
fun resumption_to_goal ncts =
    case ncts of
        [(nclosure, r_t)] =>
          let val (_, body) = strip_n_foralls_vars nclosure r_t
              val (asl0, g) = strip_suspimp body
          in
            (List.rev asl0, g)
          end
      | _ => ([], list_mk_resconj
                    (map (fn (nc, t) => #2 (strip_n_foralls_vars nc t)) ncts))


fun prim_resume (th,label,tac) =
    let val ncts = extract_suspended_goal [th] label
        val goal = resumption_to_goal ncts
        val sub_th = prove_goal(goal, tac)
    in
      {subresult = sub_th,
       updated_main = prove_suspended label ncts sub_th th}
    end

(* ----------------------------------------------------------------------
    Persistent, ancestor-aware storage for suspended theorems and
    resumption proofs.

    Two AncestryData stores live here, sharing the "suspension." prefix
    so their relationship is visible in the theory files:

      suspension.theorems
        name (string)  ->  the suspended parent theorem
          (its conclusion is the original statement, and each still-open
           subgoal is recorded as a suspendlabel hypothesis)

      suspension.resumptions
        (parent_thy, parent_name, label)  ->  list of proved
          |- suspendlabel "lab" G  theorems, one per matching
          hypothesis of the parent.

    Finalise consults both stores (merged across the current theory
    and its ancestors) to assemble the clean theorem.
   ---------------------------------------------------------------------- *)

open ThyDataSexp

(* --- suspension.theorems store --- *)

(* Key: kernelname {Thy, Name}.  Theory qualification allows distinct
   theorems with the same name in different theories.  Strictly a
   slight bending of the semantics -- kernelnames are usually
   logical entities like constants and type-operators -- but
   reusing the existing top-level KNametab avoids defining a
   parallel structure. *)
type susp_key = KernelSig.kernelname

datatype susp_delta =
    AddSuspended of susp_key * thm
  | RemoveSuspended of susp_key

type susp_table = thm KNametab.table

val empty_susp_table : susp_table = KNametab.empty

fun apply_susp_delta d (tab : susp_table) : susp_table =
    case d of
        AddSuspended (k, th) => KNametab.update (k, th) tab
      | RemoveSuspended k => KNametab.delete_safe k tab

val (susp_enc, susp_dec) = bij_ed (
      (fn AddSuspended ({Thy,Name}, th) => inl ((Thy,Name), th)
        | RemoveSuspended {Thy,Name} => inr (Thy,Name)),
      (fn inl ((Thy,Name), th) =>
              AddSuspended ({Thy=Thy,Name=Name}, th)
        | inr (Thy,Name) => RemoveSuspended {Thy=Thy,Name=Name})
    ) (tagged_sum ("add", pair_ed (pair_ed (string_ed, string_ed), thm_ed))
                  ("rm", pair_ed (string_ed, string_ed)))

(* An add is out of date once the global table no longer holds its
   theorem under its key: a remove took it out, and the key may since
   have been added again with another theorem.  AncestryData then drops
   it from the current theory's data, so descendants don't load
   theorems no lookup can reach.  Scanning decodes the data afresh, so
   theorems are compared by statement.  The table only exists once
   fullmake returns, hence the reference. *)
fun same_statement th1 th2 =
    aconv (concl th1) (concl th2) andalso
    HOLset.equal (hypset th1, hypset th2)

val susp_global = ref (fn () => empty_susp_table)
fun susp_uptodate (AddSuspended (k, th)) =
      (case KNametab.lookup (!susp_global ()) k of
           SOME th' => same_statement th th'
         | NONE => false)
  | susp_uptodate (RemoveSuspended _) = true

val {record_delta = record_suspension_delta_raw,
     get_global_value = get_susp_global,
     update_global_value = update_susp_global,
     DB = susp_DB,
     merge = susp_merge, ...} :
    (susp_delta, susp_table) AncestryData.fullresult =
    AncestryData.fullmake {
      adinfo = {tag = "suspension.theorems",
                initial_values = [("min", empty_susp_table)],
                apply_delta = apply_susp_delta},
      uptodate_delta = susp_uptodate,
      sexps = {dec = susp_dec, enc = susp_enc},
      globinfo = {apply_to_global = apply_susp_delta,
                  thy_finaliser = NONE,
                  initial_value = empty_susp_table}
    }

val _ = susp_global := get_susp_global

(* Wrapper that both persists the delta and updates the in-memory global *)
fun record_suspension_delta d =
    (update_susp_global (apply_susp_delta d);
     record_suspension_delta_raw d)

(* --- suspension.resumptions store --- *)

(* Key: (parent_thy, parent_name, label).  Theory qualification lets
   sibling theories resume unrelated parents that happen to share a
   name. *)
type res_key = string * string * string

fun triple_compare (c1, c2, c3) ((a1,a2,a3), (b1,b2,b3)) =
    case Portable.pair_compare (c1, c2) ((a1,a2), (b1,b2)) of
      EQUAL => c3 (a3, b3)
    | r => r

val res_key_compare =
    triple_compare (String.compare, String.compare, String.compare)

structure ResTab = Table(struct
  type key = res_key
  val ord = res_key_compare
  fun pp (s1,s2,s3) = HOLPP.add_string (s1 ^ "$" ^ s2 ^ "$" ^ s3)
end)

datatype res_delta =
    AddResumption of res_key * thm
  | RemoveResumptions of string * string  (* parent_thy, parent_name *)

type res_dict = thm list ResTab.table

val empty_res_dict : res_dict = ResTab.empty

fun apply_res_delta d (dict : res_dict) : res_dict =
    case d of
        AddResumption (k, th) =>
          let val existing =
                  case ResTab.lookup dict k of
                      NONE => []
                    | SOME ths => ths
          in
            ResTab.update (k, th :: existing) dict
          end
      | RemoveResumptions (thy, nm) =>
          ResTab.fold
            (fn (k as (t,n,_), v) => fn acc =>
                if t = thy andalso n = nm then acc
                else ResTab.update (k, v) acc)
            dict
            empty_res_dict

val reskey_ed : res_key ed = pair3_ed (string_ed, string_ed, string_ed)

val (res_enc, res_dec) = bij_ed (
      (fn AddResumption p => inl p | RemoveResumptions p => inr p),
      (fn inl p => AddResumption p | inr p => RemoveResumptions p)
    ) (tagged_sum ("add", pair_ed (reskey_ed, thm_ed))
                  ("rm", pair_ed (string_ed, string_ed)))

(* As for suspensions: an add is out of date once the global table no
   longer holds its theorem under its key. *)
val res_global = ref (fn () => empty_res_dict)
fun res_uptodate (AddResumption (k, th)) =
      (case ResTab.lookup (!res_global ()) k of
           SOME ths => List.exists (same_statement th) ths
         | NONE => false)
  | res_uptodate (RemoveResumptions _) = true

val {record_delta = record_resumption_delta_raw,
     get_global_value = get_res_global,
     update_global_value = update_res_global,
     DB = res_DB,
     merge = res_merge, ...} :
    (res_delta, res_dict) AncestryData.fullresult =
    AncestryData.fullmake {
      adinfo = {tag = "suspension.resumptions",
                initial_values = [("min", empty_res_dict)],
                apply_delta = apply_res_delta},
      uptodate_delta = res_uptodate,
      sexps = {dec = res_dec, enc = res_enc},
      globinfo = {apply_to_global = apply_res_delta,
                  thy_finaliser = NONE,
                  initial_value = empty_res_dict}
    }

val _ = res_global := get_res_global

(* Wrapper that both persists the delta and updates the in-memory global *)
fun record_resumption_delta d =
    (update_res_global (apply_res_delta d);
     record_resumption_delta_raw d)

(* Public lookup helpers. *)

(* lookup_suspension: look up by (thy, name) key or unqualified name.
   For unqualified lookup, scans the dictionary keys for any match.
   Returns (thy, thm) on success so caller knows which theory. *)
fun lookup_suspension_qualified (thy, nm) =
    case KNametab.lookup (get_susp_global ()) {Thy = thy, Name = nm} of
        NONE => NONE
      | SOME th => SOME (thy, th)

fun lookup_suspension_unqualified nm =
    let
      val tab = get_susp_global ()
      val matches = KNametab.fold
            (fn ({Thy = t, Name = n}, th) => fn acc =>
                if n = nm then (t, th) :: acc else acc)
            tab []
    in
      (* Several theories may hold one; the current theory's comes first *)
      case List.find (fn (t, _) => t = Theory.current_theory ()) matches of
          SOME m => SOME m
        | NONE => (case matches of [] => NONE | m :: _ => SOME m)
    end

(* Main entry point: supports both "foo" and "thyname.foo" forms *)
fun lookup_suspension nm =
    case String.fields (fn c => c = #".") nm of
        [thy, n] => lookup_suspension_qualified (thy, n)
      | _ => lookup_suspension_unqualified nm

fun lookup_resumption {parent_thy, parent_name, label} =
    case ResTab.lookup (get_res_global ())
                       (parent_thy, parent_name, label) of
        NONE => []
      | SOME ths => ths

(* Install boolLib's shim so that Theorem...suspend...QED routes the
   suspended theorem into our AncestryData store instead of the normal
   theorem DB. *)
val _ = boolLib.suspended_theorem_recorder :=
    (fn (n, th) => record_suspension_delta
                     (AddSuspended
                        ({Thy = Theory.current_theory(), Name = n}, th)))

(* Given a suspendlabel term, return SOME (Thy, Name) for the
   already-registered suspended theorem that carries it as a hyp, or
   NONE if no registered theorem owns it -- in which case the slab
   must be fresh, i.e. introduced by the proof currently in progress.
   Used both by save_thm_attrs (via the boolLib shim below) and by
   resume to reject bodies that consume already-suspended theorems. *)
fun slab_owner_lookup slab =
    KNametab.get_first
      (fn ({Thy, Name}, th) =>
          if HOLset.member (Thm.hypset th, slab) then SOME (Thy, Name)
          else NONE)
      (get_susp_global ())

val _ = boolLib.slab_owner_lookup := slab_owner_lookup

(* Finalisers of the current theory's names, such as a definition still
   to be completed: what finalising the suspended theorem of that name
   does in place of saving it.  Resume and Finalise of such a name look
   only in the current theory. *)
val finaliser_slot : (string * (thm -> thm)) list Context.Data.slot =
    Context.Data.new {name = "markerLib.finalisers", empty = [],
                      pp = String.concatWith ", " o map #1}

fun finalisers () = Context.Data.get finaliser_slot (Context.snapshot ())

fun set_finaliser name f =
    Context.Data.modify finaliser_slot
      (fn fs => (case f of NONE => [] | SOME f => [(name, f)]) @
                List.filter (fn (n, _) => n <> name) fs)

fun has_finaliser name = List.exists (fn (n, _) => n = name) (finalisers ())

(* A theory is exported only once its finalisers have run; a new theory
   drops those of the previous one *)
val _ = Theory.register_hook
  ("markerLib.finalisers",
   fn TheoryDelta.ExportTheory _ =>
        (case finalisers () of
             [] => ()
           | fs => raise ERR "export_theory"
                     ("These must be completed and finalised in their own \
                      \theory: " ^
                      String.concatWith ", " (map #1 fs)))
    | TheoryDelta.NewTheory {newseg, ...} =>
        (Context.Data.write finaliser_slot [];
         (* A restarted theory starts again without its suspensions *)
         update_susp_global
           (fn tab => KNametab.fold
                        (fn (k, th) => fn acc =>
                            if #Thy k = newseg then acc
                            else KNametab.update (k, th) acc)
                        tab empty_susp_table);
         update_res_global
           (fn dict => ResTab.fold
                         (fn (k as (t, _, _), v) => fn acc =>
                             if t = newseg then acc
                             else ResTab.update (k, v) acc)
                         dict empty_res_dict))
    | _ => ())

(* ----------------------------------------------------------------------
    Finding the parent theorem for a Resume / Finalise.

    Strategy:
     1. Look up in the suspension.theorems store (current theory merged
        with ancestry) -- this is the normal case.
     2. Fall back to DB.fetch: when Holmake --fast is in effect, the
        tactic body of Theorem...suspend...QED is not run, so the
        theorem is saved to DB normally (without any suspendlabel
        hypothesis) and does not appear in the suspension store.
        Resume and Finalise both detect this by finding a parent in
        DB whose hyp set has no relevant suspendlabel -- see callers.
   ---------------------------------------------------------------------- *)

datatype parent_source =
    FromStore  (* normal suspended theorem *)
  | FromDB     (* fallback: likely --fast, possibly already-finalised *)

(* Returns (source, parent_thy, thm).  A theorem of the current theory
   comes before an ancestor's suspended one if it is suspended, or was
   proved by the fast prover (--fast), which completes it at once. *)
fun find_parent nm : (parent_source * string * thm) option =
    let
      val cur = Theory.current_theory ()
      fun in_db t =
          Option.map (fn th => (FromDB, t, th)) (Lib.total (DB.fetch t) nm)
      fun fast (_, _, th) =
          Lib.mem "fast_proof" (#1 (Tag.dest_tag (Thm.tag th)))
      fun search [] = NONE
        | search (t::rest) =
          case in_db t of NONE => search rest | found => found
      val own = has_finaliser nm
    in
      case if own then lookup_suspension_qualified (cur, nm)
           else lookup_suspension nm of
          SOME (thy, th) =>
          (case if thy = cur then NONE
                else Option.mapPartial (Option.filter fast) (in_db cur) of
               NONE => SOME (FromStore, thy, th)
             | found => found)
        | NONE => if own then NONE else search (cur :: Theory.ancestry cur)
    end

(* ----------------------------------------------------------------------
    resume : save one (or more) resumption proofs

    Looks up the parent; under --fast (parent has no suspendlabel hyp
    matching the label), shortcuts to a placeholder oracle theorem.
    Otherwise proves the subgoal and records a resumption delta for
    each matching suspendlabel hypothesis.
   ---------------------------------------------------------------------- *)

(* Build |- suspendlabel "lab" G_i theorems for each matching
   hypothesis, reusing the closure-reconstruction logic of
   prove_suspended0. *)
fun build_suspendlabel_thms label_nm (ncts, sub_th) =
    let
      fun mk_susp_thm (nc, s_t) th =
        let
          val (closure_vars, body) = strip_n_foralls_vars nc s_t
          val result =
              if is_suspimp (concl th) then th
              else
                let val (imps, _) = strip_suspimp body
                in itlist sDISCH imps th end
          val closed_result = GENL closure_vars result
          val encoded_nm = encode_label (label_nm, nc)
        in
          add_suspension_label encoded_nm closed_result
        end
    in
      case ncts of
          [nct] => [mk_susp_thm nct sub_th]
        | _ =>
            let val ths = RESCONJS (length ncts) sub_th
            in ListPair.map (fn (nct, th) => mk_susp_thm nct th)
                            (ncts, ths)
            end
    end

fun fast_shortcut () =
    Thm.mk_oracle_thm "fast_proof" ([], boolSyntax.T)

fun resume {suspension_name, label_name} tac ctxt =
    case find_parent suspension_name of
        NONE => raise ERR "resume"
                  ("No suspended theorem named " ^ suspension_name ^
                   " in the current theory or its ancestors")
      | SOME (_, parent_thy, th) =>
        let val sths = lookup_resumption {parent_thy = parent_thy,
                                          parent_name = suspension_name,
                                          label = label_name}
        in
          (case Lib.total (extract_suspended_goal (th::sths)) label_name of
               NONE =>
               (* No suspendlabel hypothesis for this label.  This is the
                  --fast case (or the user is trying to resume a label of
                  an already-finalised theorem, or making a typo);
                  shortcut. *)
               fast_shortcut ()
             | SOME ncts =>
               let
                 val goal = resumption_to_goal ncts
                 (* `Resume X[lab]` reaches the prover from a plain value
                    binding rather than `store_thm_at`, so without this
                    the proof would be anonymous. *)
                 val sub_th =
                     boolLib.prove_named ctxt
                       {name = suspension_name ^ "[" ^ label_name ^ "]",
                        goal = goal, tac = tac}
                 (* A resumption proof may consume only finalised
                    theorems.  A slab in sub_th's hyps whose owner is
                    some already-registered suspended theorem means
                    the body cited either another still-suspended
                    theorem (cross-theorem use) or the parent itself
                    (self-cycle, #1960); both are forbidden.  Fresh
                    slabs whose owner is unknown are legitimate
                    re-suspends -- the user is deferring the subgoal
                    further. *)
                 val owned_in_body =
                     List.mapPartial
                       (fn h => case slab_owner_lookup h of
                                    NONE => NONE
                                  | SOME (t,n) => SOME (h, t, n))
                       (List.filter (can dest_slab) (hyp sub_th))
                 val _ =
                     case owned_in_body of
                         [] => ()
                       | owned =>
                         let val refs = String.concatWith ", "
                               (map (fn (_,Thy,Name) =>
                                        KernelSig.name_toString
                                          {Thy=Thy,Name=Name})
                                    owned)
                         in
                           raise ERR "resume"
                             ("Resumption proof for " ^ suspension_name ^
                              "[" ^ label_name ^
                              "] cites still-suspended theorem(s): " ^
                              refs ^ ".  Only finalised theorems may \
                              \appear in a Resume body; finalise the \
                              \cited theorem(s) first.")
                         end
                 (* Build |- suspendlabel "lab" G_i for each hyp i and
                    record each as its own resumption delta. *)
                 val susp_thms =
                     build_suspendlabel_thms
                         label_name (ncts, sub_th)
                 fun record_suspend_resumptions rth =
                     List.app (fn h =>
                                  case total dest_slab h of
                                      SOME (nm, _, _) =>
                                      record_resumption_delta
                                          (AddResumption
                                               ((parent_thy, suspension_name, nm),
                                                rth))
                                    | NONE => ())
                              (hyp rth)
                 val _ =
                     List.app
                         (fn rth => (
                              record_resumption_delta
                                  (AddResumption
                                       ((parent_thy, suspension_name, label_name),
                                        rth));
                              record_suspend_resumptions rth))
                         susp_thms
               in
                   sub_th
               end)
        end

fun prim_set_suspended_goal tacmod {suspension_name, label_name} =
    case find_parent suspension_name of
        NONE => raise ERR "set_suspended_goal"
                  ("No suspended theorem named " ^ suspension_name ^
                   " in the current theory or its ancestors")
      | SOME (_, parent_thy, th) =>
        let val sths = lookup_resumption {parent_thy = parent_thy,
                                          parent_name = suspension_name,
                                          label = label_name}
        in
          proofManagerLib.new_goalstack (
              resumption_to_goal (extract_suspended_goal (th::sths) label_name)
          )
          tacmod
          I
        end

val set_suspended_goal = prim_set_suspended_goal Manager.id_tacm

(* ----------------------------------------------------------------------
    Finalise support: given a suspended parent theorem, look up a
    resumption proof for each suspendlabel hypothesis and PROVE_HYP
    them in.  Save the clean result under the parent's name to the
    normal theorem DB.  Record a RemoveSuspended delta so the
    suspension store no longer lists this name as pending.

    Under --fast the parent comes from the DB fallback with no
    suspendlabel hypotheses; the assembly loop is a no-op and we just
    re-save the parent with the user-supplied attributes.
   ---------------------------------------------------------------------- *)

fun assemble_finalised parent_thy parent_nm parent_th =
    let
      val susp_hyps =
          List.filter (Option.isSome o total dest_slab) (hyp parent_th)
      fun find_res_for hyp_t =
          case total dest_slab hyp_t of
              NONE => raise ERR "Finalise"
                        "internal: non-suspendlabel hyp reached assembly"
            | SOME (label, _, _) =>
              let
                val key = (parent_thy, parent_nm, label)
                val candidates =
                    case ResTab.lookup (get_res_global ()) key of
                        NONE => []
                      | SOME ths => ths
                (* Pick the candidate whose conclusion aconv-matches
                   the parent's hyp.  Multiple candidates can exist
                   when the same label has multiple hypotheses (the
                   resconj case): each hyp has a distinct term shape
                   so one candidate will match. *)
                val pick =
                    List.find (fn rth => aconv (concl rth) hyp_t)
                              candidates
              in
                case pick of
                    SOME rth => rth
                  | NONE =>
                      raise ERR "Finalise"
                        ("No resumption proof found for label " ^ label ^
                         " of " ^ parent_thy ^ "$" ^ parent_nm)
              end
      fun aux current_th current_susp_hyps = let
          val founds = map find_res_for current_susp_hyps
          val finalised = List.foldl (fn (rth, acc) => PROVE_HYP rth acc)
                                     current_th founds
          val remaining_susp_hyps = List.filter (Option.isSome o total dest_slab)
                                                (hyp finalised)
          (* Progress check: every slab from current_susp_hyps must
             actually disappear in this iteration.  PROVE_HYP only
             drops the targeted slab, so if any current slab reappears
             in `remaining_susp_hyps` then some resumption proof
             reintroduced the slab we were trying to discharge -- a
             cycle.  New (unrelated) slabs appearing are fine; that's
             how nested Resume works. *)
          val any_reintroduced =
              List.exists (fn h => tmem h remaining_susp_hyps)
                          current_susp_hyps
      in
          if null remaining_susp_hyps then finalised
          else if any_reintroduced then
            raise ERR "Finalise"
              ("Assembly stalled for " ^ parent_thy ^ "$" ^ parent_nm ^
               ": resumption proofs reintroduce the suspendlabel \
               \hypotheses they are meant to discharge (likely a \
               \circular dependency among Resume proofs).")
          else aux finalised remaining_susp_hyps
      end
    in
      aux parent_th susp_hyps
    end

fun finalise_suspended_thm loc nm0 =
    let
      val attrblock = ThmAttribute.extract_attributes nm0
      val name = #thmname attrblock
    in
      case find_parent name of
          NONE => raise ERR "finalise_suspended_thm"
                    ("No such suspended theorem: " ^ name)
        | SOME (src, parent_thy, parent_th) =>
          let
            val clean_th = assemble_finalised parent_thy name parent_th
            val remaining = boolLib.get_suspended_names clean_th
            val _ = null remaining orelse
                    raise ERR "finalise_suspended_thm"
                       ("Theorem retains unproved subgoals: " ^
                        String.concatWith ", " remaining)
            val own =
                if parent_thy <> Theory.current_theory () then NONE
                else Option.map #2 (List.find (fn (n, _) => n = name)
                                              (finalisers ()))
            val _ = not (Option.isSome own) orelse
                    null (#attrs attrblock) andalso
                    null (#reserved attrblock) andalso
                    null (#unknown attrblock) orelse
                    raise ERR "finalise_suspended_thm"
                      ("Give the attributes of " ^ name ^
                       " where its proof started, not here")
            (* Save under the user name.  For FromStore this is the
               first time the name hits the DB; for FromDB (--fast or
               re-finalise) it's already there and we need rebind. *)
            val saved =
                case (src, own) of
                    (FromStore, SOME f) => f clean_th
                  | (FromStore, NONE) =>
                      boolLib.save_thm_attrs loc (attrblock, clean_th)
                  | (FromDB, _) =>
                      HOLFlags.with_bflags [(Theory.allow_rebinds, true)]
                        (fn () =>
                            boolLib.save_thm_attrs loc (attrblock, clean_th)) ()
            (* Drop this name from the suspension store so it's no
               longer considered pending.  (For FromDB there was no
               entry to drop anyway; the delta is harmless.) *)
            val _ = record_suspension_delta
                      (RemoveSuspended {Thy = parent_thy, Name = name})
            (* Also clean up the resumption proofs for this theorem. *)
            val _ = record_resumption_delta (RemoveResumptions (parent_thy, name))
            val _ = if Option.isSome own then set_finaliser name NONE
                    else ()
          in
            saved
          end
    end

(* ----------------------------------------------------------------------
    Safety net at export_theory time: no theorem persisted to the
    current theory's DB may retain a suspendlabel hypothesis.

    save_thm_attrs and resume already block this at the offending
    line, but DB inserts via Theory.gen_save_thm (or its
    save_thm/save_private_thm wrappers) bypass save_thm_attrs.  This
    hook catches anything that slipped through.
   ---------------------------------------------------------------------- *)

local
  open Theory TheoryDelta
  fun fmt_offender (n, th) =
      if boolLib.has_suspended_subgoals th then
        SOME (n ^ " [" ^ String.concatWith ", "
                           (boolLib.get_suspended_names th) ^ "]")
      else NONE
in
val _ = register_hook
  ("markerLib.no_suspended_in_DB",
   fn ExportTheory _ =>
        (case List.mapPartial fmt_offender (current_theorems ()) of
             [] => ()
           | offenders =>
             raise ERR "export_theory"
               ("Theorems in the current theory retain suspendlabel \
                \hypotheses: " ^ String.concatWith ", " offenders ^
                ".  A theorem may only use already-finalised theorems; \
                \only `Resume X[label]` may consume a still-suspended X."))
     | _ => ())
end

end (* struct *)
