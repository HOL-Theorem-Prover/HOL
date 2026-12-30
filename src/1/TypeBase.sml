(*---------------------------------------------------------------------------*
 * Building records of facts about datatypes.                                *
 *---------------------------------------------------------------------------*)

structure TypeBase :> TypeBase =
struct

open HolKernel TypeBasePure;

val ERR = mk_HOL_ERR "TypeBase";

(* ----------------------------------------------------------------------
    Functions used to tweak "bare" tyinfo values
   ---------------------------------------------------------------------- *)
fun list_compose [] x = x | list_compose (f :: fs) x = list_compose fs (f x);

(* tyinfo values can include references to conversions through the
   ssfrag database
*)
fun resolve_ssfragconvs tyi =
  let
    open ThyDataSexp
    fun apply_extra s tyi =
      case s of
          List [Sym tag, String str, Thm th] =>
            if tag = simpfrag.simpfrag_conv_tag then
              case simpfrag.lookup_simpfrag_conv str of
                  SOME f => SOME (TypeBasePure.add_ssfrag_convs [f th] tyi)
                | NONE => (HOL_WARNING "TypeBase" "resolve_ssfragconvs"
                                       ("No function "^str^" registered");
                           NONE)
            else NONE
        | _ => NONE
    fun apply_all unapplied extras tyi =
      case extras of
          [] => TypeBasePure.put_extra (List.rev unapplied) tyi
        | e::es => (case apply_extra e tyi of
                        SOME tyi' => apply_all unapplied es tyi'
                      | NONE => apply_all (e::unapplied) es tyi)
  in
    apply_all [] (TypeBasePure.extra_of tyi) tyi
  end

(* tyinfos lacking the "standard simplifications" have those added here. *)
fun maybe_add_simpls tyi =
    let
      open boolSyntax
      val cc = case_const_of tyi
      val rwts = #rewrs (simpls_of tyi) |> map Drule.CONJUNCTS |> List.concat
                        |> map (#2 o strip_forall o concl)
      fun iscasedef t =
          same_const cc (t |> lhs |> strip_comb |> #1) handle HOL_ERR _ => false
    in
      if List.exists iscasedef rwts then tyi else add_std_simpls tyi
    end handle HOL_ERR _ => tyi

fun tweak_tyi tyi = tyi |> maybe_add_simpls |> resolve_ssfragconvs

(* ----------------------------------------------------------------------
    Initial value of the database
   ---------------------------------------------------------------------- *)

val bool_info =
    TypeBasePure.mk_datatype_info
      {ax=ORIG boolTheory.boolAxiom,
       induction = ORIG boolTheory.bool_INDUCT,
       case_def = boolTheory.bool_case_thm,
       case_eq = boolTheory.bool_case_eq,
       case_elim =
         Prim_rec.prove_case_ho_elim_thm{
           case_def = boolTheory.bool_case_thm,
           nchotomy = boolTheory.BOOL_CASES_AX
         },
       case_cong = boolTheory.COND_CONG,
       distinct = SOME (CONJUNCT1 boolTheory.BOOL_EQ_DISTINCT),
       nchotomy = boolTheory.BOOL_CASES_AX,
       fields = [], accessors = [], updates = [], one_one = NONE,
       recognizers=[], destructors = [],
       size = NONE, encode = NONE, lift = NONE} |> tweak_tyi

(* and similarly for the itself type constructor *)
val [itself_info0] = let
  open boolTheory
in
  TypeBasePure.gen_datatype_info {ax = itself_Axiom, ind = itself_induction,
                                  case_defs = [itself_case_thm]}
end
val itself_info = tweak_tyi itself_info0

(*--------------------------------------------------------------------------*
 * Create the database.                                                     *
 *--------------------------------------------------------------------------*)

local
  val update_fns_slot : (tyinfo -> tyinfo) list Context.Data.slot =
      Context.Data.new
        {name = "TypeBase.update_fns", empty = [],
         pp = fn _ => "<TypeBase.update_fns>"}
in
  fun register_update_fn f =
      Context.Data.modify update_fns_slot (fn fs => fs @ [f])
  fun apply_update_fns_of ctxt tyi =
      list_compose (Context.Data.get update_fns_slot ctxt) tyi
  fun apply_update_fns tyi = apply_update_fns_of (Context.snapshot()) tyi
end;

fun apply_delta tyi tyb = TypeBasePure.insert tyb (tweak_tyi tyi)

fun definitions_of tyi =
    List.mapPartial (fn SOME (_, ORIG def) => SOME def | _ => NONE)
                    [size_of0 tyi, encode_of0 tyi]

val load_log : (tyinfo * thm list) LoadLog.t = LoadLog.new "TypeBase.load_log"

(* present is the entry that tyi replaces, if there is one *)
fun part_added present tyi =
    let
      val ty = ty_name_of tyi
      fun with_defs tyi = (tyi, definitions_of tyi)
      fun added_by m =
          let
            val log = LoadLog.dest load_log
            fun is_home m' = m' = #1 ty ^ "Theory"
            (* What was present is left out, unless the type's own theory gave
               it and m hasn't logged it yet.  Writes append, so the first
               copies are the present ones. *)
            fun added keep_unlogged same parts =
                let
                  fun logged who x =
                      List.exists
                        (fn e as (tyi', _) =>
                            ty_name_of tyi' = ty andalso
                            List.exists (same x) (parts e))
                        (List.concat (map #2 (List.filter (who o #1) log)))
                  fun kept x =
                      not (logged (equal m) x) andalso
                      (logged is_home x orelse
                       keep_unlogged andalso not (logged (K true) x))
                  fun own [] _ = []
                    | own (x :: xs) old =
                        case total (pluck (same x)) old of
                            NONE => x :: own xs old
                          | SOME (_, old') =>
                              if kept x then x :: own xs old'
                              else own xs old'
                in
                  own (parts (with_defs tyi))
                      (case present of
                           NONE => []
                         | SOME tyi0 => parts (with_defs tyi0))
                end
            fun same_thm th1 th2 = aconv (concl th1) (concl th2)
            fun same_conv (c1 : simpfrag.convdata) (c2 : simpfrag.convdata) =
                #name c1 = #name c2
          in
            (put_simpls
               {rewrs = added false same_thm (#rewrs o simpls_of o #1),
                convs = added false same_conv (#convs o simpls_of o #1)}
               tyi,
             (* a module that is loaded again sets a definition, which makes no
                second copy *)
             added true same_thm #2)
          end
    in
      case Portable.loading_module () of
          NONE => with_defs tyi
        | SOME m => if String.isSuffix "Theory" m then with_defs tyi
                    else added_by m
    end

fun apply_to_global tyi0 tyb =
    let val tyi = apply_update_fns (tweak_tyi tyi0)
    in
      (* what fullmake replays as this module loads is logged after it *)
      if Portable.loading_module () = SOME "TypeBase" then ()
      else LoadLog.loading load_log
             (part_added (TypeBasePure.fetch tyb (ty_of tyi)) tyi);
      TypeBasePure.insert tyb tyi
    end
val initial_tydb = TypeBasePure.empty
                     |> rev_itlist apply_delta [bool_info, itself_info]

val fullresult as {DB = thy_typebase, get_global_value = theTypeBase,
                   get_global_value_of = theTypeBase_of,
                   record_delta, get_deltas = thy_updates,
                   merge = merge_typebases, update_global_value, ...} =
    let open TypeBasePure
    in
      AncestryData.fullmake{
        adinfo = {tag = "TypeBase", initial_values = [("min", initial_tydb)],
                  apply_delta = apply_delta
                 },
        uptodate_delta = K true,
        sexps = { dec = fromSEXP, enc = toSEXP },
        globinfo = {apply_to_global = apply_to_global,
                    thy_finaliser = NONE,
                    initial_value = initial_tydb}
      }
    end

(* the datatypes of the theories loaded before this module *)
fun log_theory thy =
    List.app (LoadLog.add load_log (thy ^ "Theory") o
              (fn tyi => (tyi, definitions_of tyi)) o tweak_tyi)
val () = (log_theory "min" [bool_info]; log_theory "bool" [itself_info])
val () = List.app (fn thy => log_theory thy (thy_updates {thyname = thy}))
                  (ancestry "-")

fun write tyis = update_global_value (rev_itlist apply_to_global tyis)
fun export tyis = (write tyis; List.app record_delta tyis)

(* various ways to access the global value *)
fun read {Thy,Tyop} = prim_get (theTypeBase()) (Thy,Tyop);
fun fetch_of ctxt ty = TypeBasePure.fetch (theTypeBase_of ctxt) ty
fun fetch ty = fetch_of (Context.snapshot()) ty
fun own_part tyi = part_added (fetch (ty_of tyi)) tyi
fun elts_of ctxt = listItems (theTypeBase_of ctxt)
val elts = listItems o theTypeBase;

fun print_sp_type ty =
  let val {Thy,Tyop,Args} = dest_thy_type ty
  in Thy ^ "$" ^ Tyop
  end;

fun valOf2 ty t opt =
  case opt of
    NONE => raise ERR t ("No "^t^" information for type "^print_sp_type ty)
  | SOME x => x

fun pfetch s ty =
 case TypeBasePure.fetch (theTypeBase()) ty
  of SOME x => x
   | NONE => raise ERR s
              ("unable to find "^
               Lib.quote (print_sp_type ty)^" in the TypeBase");

fun axiom_of ty        = TypeBasePure.axiom_of (pfetch "axiom_of" ty)
fun induction_of ty    = TypeBasePure.induction_of (pfetch "induction_of" ty)
fun set_induction_of ty =
    let val tyi = pfetch "set_induction_of" ty
    in
      case TypeBasePure.set_induction_of tyi of
          SOME th => th
        | NONE => TypeBasePure.induction_of tyi
    end
fun constructors_of ty =
    TypeBasePure.constructors_of (pfetch "constructors_of" ty)
fun destructors_of ty  =
    TypeBasePure.destructors_of (pfetch "destructors_of" ty)
fun recognizers_of ty  =
    TypeBasePure.recognizers_of (pfetch "recognizers_of" ty)
fun case_const_of ty   = TypeBasePure.case_const_of (pfetch "case_const_of" ty)
fun case_cong_of ty    = TypeBasePure.case_cong_of (pfetch "case_cong_of" ty)
fun case_def_of ty     = TypeBasePure.case_def_of (pfetch "case_def_of" ty)
fun case_eq_of ty      = TypeBasePure.case_eq_of (pfetch "case_eq_of" ty)
fun nchotomy_of ty     = TypeBasePure.nchotomy_of (pfetch "nchotomy_of" ty)
fun fields_of ty       = TypeBasePure.fields_of (pfetch "fields_of" ty)
fun accessors_of ty    = TypeBasePure.accessors_of (pfetch "accessors_of" ty)
fun updates_of ty      = TypeBasePure.updates_of (pfetch "updates_of" ty)
fun simpls_of ty       = TypeBasePure.simpls_of (pfetch "simpls_of" ty)
fun axiom_of0 ty       = TypeBasePure.axiom_of0 (pfetch "axiom_of" ty)
fun induction_of0 ty   = TypeBasePure.induction_of0 (pfetch "induction_of0" ty)

fun distinct_of ty     = valOf2 ty "distinct_of"
                           (TypeBasePure.distinct_of (pfetch "distinct_of" ty))
fun one_one_of ty      = valOf2 ty "one_one_of"
                            (TypeBasePure.one_one_of (pfetch "one_one_of" ty))
fun size_of0 ty        = TypeBasePure.size_of0 (pfetch "size_of0" ty)
fun encode_of0 ty      = TypeBasePure.encode_of0 (pfetch "encode_of0" ty)
fun size_of ty         = valOf2 ty "size_of"
                           (TypeBasePure.size_of (pfetch "size_of" ty))
fun encode_of ty       = valOf2 ty "encode_of"
                            (TypeBasePure.encode_of (pfetch "encode_of" ty))




fun tyi_from_name_of ctxt s =
  let
    open type_grammar
    fun tyi_from_kid thy nm =
      case Type.op_arity{Tyop=nm,Thy=thy} of
          NONE => raise ERR "tyi_from_name" ("No such type: "^thy^"$"^nm)
        | SOME i =>
          let
            val st = TYOP {Args = List.tabulate(i, PARAM), Thy = thy, Tyop = nm}
          in
            case fetch_of ctxt (structure_to_type st) of
                NONE => raise ERR "tyi_from_name" ("No tyinfo for "^thy^"$"^nm)
              | SOME tyi => tyi
          end
  in
    case String.fields (equal #"$") s of
        [nm] =>
        let
          val tyg = Parse.get_type_grammar ctxt
        in
          case Symtab.lookup (privileged_abbrevs tyg) nm of
              NONE => raise ERR "tyi_from_name"
                            ("Ty-grammar doesn't know name: "^nm)
            | SOME thy =>
              (case KNametab.lookup (parse_map tyg) {Thy = thy, Name = nm} of
                   NONE => raise ERR "tyi_from_name"
                                 ("Ty-grammar has bad abbrev-map for name: "^nm)
                 | SOME (TYOP {Thy,Tyop,...}) => tyi_from_kid Thy Tyop
                 | SOME _ => raise ERR "tyi_from_name"
                                   "Impossible return from type-grammar \
                                   \abbreviation information")
        end
      | [thy,nm] => tyi_from_kid thy nm
      | _ => raise ERR "tyi_from_name" ("Malformed tyname: "^s)
  end

fun CaseEq_of ctxt = TypeBasePure.case_eq_of o tyi_from_name_of ctxt
fun CaseEqs_of ctxt = Drule.LIST_CONJ o map (CaseEq_of ctxt)
fun CaseEq s = CaseEq_of (Context.snapshot()) s
fun CaseEqs ss = CaseEqs_of (Context.snapshot()) ss
fun AllCaseEqs_of ctxt =
  let
    fun foldthis(ty, tyi, acc) =
      case Lib.total TypeBasePure.case_eq_of tyi of
          NONE => acc
        | SOME th => if aconv (concl acc) boolSyntax.T then th
                     else CONJ th acc
  in
    TypeBasePure.fold foldthis boolTheory.TRUTH (theTypeBase_of ctxt)
  end
fun AllCaseEqs() = AllCaseEqs_of (Context.snapshot())

fun type_info_of ty = {case_def = case_def_of ty, nchotomy = nchotomy_of ty}

fun case_rand_of ty = let
    val thm = Prim_rec.prove_case_rand_thm (type_info_of ty)
    val f = concl thm |> boolSyntax.lhs |> rator
  in GEN f thm end

val case_pred_disj_of = Prim_rec.prove_case_ho_elim_thm o type_info_of
val case_pred_imp_of = Prim_rec.prove_case_ho_imp_thm o type_info_of

fun CasePred' tyinfo =
    let
      val id = mk_abs(mk_var ("x", bool), mk_var ("x", bool))
    in
      case_elim_of tyinfo
      |> Drule.ISPEC id
      |> Conv.CONV_RULE (Conv.LHS_CONV Thm.BETA_CONV)
    end

fun CasePred_of ctxt = CasePred' o tyi_from_name_of ctxt
fun CasePreds_of ctxt = Drule.LIST_CONJ o map (CasePred_of ctxt)
fun CasePred s = CasePred_of (Context.snapshot()) s
fun CasePreds ss = CasePreds_of (Context.snapshot()) ss
fun AllCasePreds_of ctxt =
  let
    fun foldthis(ty, tyi, acc) =
      case Lib.total CasePred' tyi of
          NONE => acc
        | SOME th => if aconv (concl acc) boolSyntax.T then th
                     else CONJ th acc
  in
    TypeBasePure.fold foldthis boolTheory.TRUTH (theTypeBase_of ctxt)
  end
fun AllCasePreds() = AllCasePreds_of (Context.snapshot())

(* ---------------------------------------------------------------------- *
 * Install case transformation function for parser                        *
 * ---------------------------------------------------------------------- *)

val _ =
  let fun lookup s =
        case read s
         of SOME tyi => SOME {constructors = TypeBasePure.constructors_of tyi,
                              case_const = TypeBasePure.case_const_of tyi}
          | NONE => NONE
      open GrammarSpecials
  in
    set_case_specials ((fn t => #functional (Pmatch.mk_functional lookup t)),
                       (fn s =>
                             case lookup s of
                               NONE => []
                             | SOME {constructors,...} => constructors))
  end

(*---------------------------------------------------------------------------*)
(* Is a term a constructor for some datatype.                                *)
(*---------------------------------------------------------------------------*)

fun is_constructor x = TypeBasePure.is_constructor (theTypeBase()) x;

(*---------------------------------------------------------------------------*)
(* Syntax operations on case expressions                                     *)
(*---------------------------------------------------------------------------*)

fun mk_case x   = TypeBasePure.mk_case (theTypeBase()) x
fun dest_case_of c x = TypeBasePure.dest_case (theTypeBase_of c) x
fun dest_case x = dest_case_of (Context.snapshot()) x
fun is_case_of c x = TypeBasePure.is_case (theTypeBase_of c) x
fun is_case x   = is_case_of (Context.snapshot()) x;
fun strip_case x = TypeBasePure.strip_case (theTypeBase()) x

fun mk_pattern_fn css =
   let
      val pmthry = TypeBasePure.toPmatchThry (theTypeBase ())
   in
      Pmatch.mk_pattern_fn pmthry css
   end

(*---------------------------------------------------------------------------*)
(* Syntax operations on records                                              *)
(*---------------------------------------------------------------------------*)

fun mk_record x   = TypeBasePure.mk_record (theTypeBase()) x
fun dest_record x = TypeBasePure.dest_record (theTypeBase()) x
fun is_record x   = TypeBasePure.is_record (theTypeBase()) x;

fun dest_record_type x = TypeBasePure.dest_record_type (theTypeBase()) x;
fun is_record_type x = TypeBasePure.is_record_type (theTypeBase()) x;

fun ty2knm ty =
    let
      val {Thy,Tyop,...} = dest_thy_type ty
    in
      {Thy = Thy, Tyop = Tyop}
    end

fun general_update0 fname ty upd =
    let
      val knm = ty2knm ty
    in
      case read knm of
          NONE => HOL_WARNING "TypeBase" fname
                              ("No type corresponding to " ^
                               #Thy knm ^ "$" ^ #Tyop knm ^ " to update")
        | SOME tyi => export [upd tyi]
    end
val general_update = general_update0 "general_update"


fun update_induction th =
    let
      open boolSyntax
      val (Ps, _) = strip_forall (concl th)
      val upd = TypeBasePure.put_induction (TypeBasePure.ORIG th)
    in
      List.app (fn v => v |> type_of |> dom_rng |> #1
                          |> C (general_update0 "update_induction") upd)
               Ps
    end

fun update_axiom th =
    let
      open boolSyntax
      val (_, b) = strip_forall (concl th)
      val (exvs, _) = strip_exists b
      val upd = TypeBasePure.put_axiom (TypeBasePure.ORIG th)
    in
      List.app (fn v => v |> type_of |> dom_rng |> #1
                          |> C (general_update0 "update_axiom") upd)
               exvs
    end

(* ----------------------------------------------------------------------
    Initialise the case-split munger in the pretty-printer
   ---------------------------------------------------------------------- *)

val _ = term_pp.init_casesplit_munger strip_case

end
