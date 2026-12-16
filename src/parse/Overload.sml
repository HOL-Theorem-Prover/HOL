structure Overload :> Overload =
struct

open HolKernel Lexis
infix ##

(* invariant on the type overloaded_op_info;
     base_type is the anti-unification of all the types in the actual_ops
     list
   invariant on the overload_info list:
     all members of the list have non-empty actual_ops lists
*)

type nthy_rec = {Name : string, Thy : string}

fun lose_constrec_ty {Name,Ty,Thy} = {Name = Name, Thy = Thy}

type overloaded_op_info = {base_type : Type.hol_type, actual_ops : term list,
                           tyavoids : Type.hol_type list}

(* the overload info is thus a pair:
   * first component is for the "parsing direction"; it's a map from
     identifier name to an overloaded_op_info record, with the subset of
     names needed when building the lexer.
   * second component is for the "printing direction"; it's an
     LVTermNet (PrintMap, see below) whose stored values are
     printmap_data = (term, string, int) triples (a term pattern, the
     name to print it as, and a timestamp).  Lookup is keyed by the
     term shape rather than by a {Name,Thy} record, so a single
     constant may match multiple patterns; the pretty-printer breaks
     ties by preferring the most recent timestamp.  If nothing
     matches, the constant is printed in thy$constname form.
*)


type printmap_data = term * string * int
  (* the term is the lambda abstraction provided by the user, the
     string is the name that it is to be used in the printing process, and
     the int is the 'timestamp' *)
fun pmdata_compare ((t1,s1,_), (t2,s2,_)) =
    case Term.compare(t1,t2) of
        EQUAL => String.compare(s1,s2)
      | r => r
val pos_tstamp : bool -> int = let
  val neg = ref 0
  val cnt = ref 1
in
  fn true => (!cnt before (cnt := !cnt + 1))
   | false => (!neg before (neg := !neg - 1))
end
fun tstamp () = pos_tstamp true

structure PMDataSet = struct
  type value = printmap_data
  type t = value HOLset.set
  val empty = HOLset.empty pmdata_compare
  val insert = HOLset.add
  val fold = HOLset.foldl
  val listItems = HOLset.listItems
  fun filter P s =
      fold (fn (v,a) => if P v then insert(a,v) else a)
           empty
           s
  val numItems = HOLset.numItems
end

structure PrintMap = LVTermNetFunctor(PMDataSet)

type parse_map = {entries : overloaded_op_info Symtab.table,
                  lexer_names : string HOLset.set}

type overload_info = parse_map * PrintMap.lvtermnet

(* Use the size change to detect single-key insertions and deletions. Keep
   bad encodings so the lexer still reports them when it processes its names. *)
fun update_parse_map name entries ({entries = old, lexer_names} : parse_map) =
  let
    val size = Symtab.size entries
    val old_size = Symtab.size old
    val names =
        if size = old_size orelse
           not (term_tokens.is_special_token name handle UTF8.BadUTF8 _ => true)
        then lexer_names
        else if size > old_size then HOLset.add (lexer_names, name)
        else HOLset.delete (lexer_names, name)
  in
    {entries = entries, lexer_names = names}
  end

fun raw_print_map ((x,y):overload_info) = y

fun nthy_rec_cmp ({Name = n1, Thy = thy1}, {Name = n2, Thy = thy2}) =
    pair_compare (String.compare, String.compare) ((thy1, n1), (thy2, n2))

val null_oinfo : overload_info =
    ({entries = Symtab.empty, lexer_names = HOLset.empty String.compare},
     PrintMap.empty)

fun oinfo_ops ((parse, _) : overload_info) = Symtab.dest (#entries parse)
fun print_map (_, pm) = let
  fun foldthis (_,(t,nm,_),acc) =
      if Theory.uptodate_term t then
        (lose_constrec_ty (dest_thy_const t),nm) :: acc
        handle HOL_ERR _ => acc
      else acc
in
  PrintMap.fold foldthis [] pm
end

fun update_assoc k v [] = [(k,v)]
  | update_assoc k v ((k',v')::kvs) = if k = k' then (k,v)::kvs
                                      else (k',v')::update_assoc k v kvs

exception OVERLOAD_ERR of string

fun tmlist_tyvs tlist =
  List.foldl (fn (t,acc) => Lib.union (type_vars_in_term t) acc) [] tlist

local
  open stmonad Lib Type
  infix >- >>
  fun lookup n (env,avds) =
    case assoc1 n env of
      NONE => ((env,avds), NONE)
    | SOME (_,v) => ((env,avds), SOME v)
  fun extend x (env,avds) = ((x::env,avds), ())
  (* invariant on type generation part of state:
       not (next_var MEM sofar)
  *)
  fun newtyvar (env, (next_var, sofar)) = let
    val new_sofar = next_var::sofar
    val new_next = gen_variant tyvar_vary sofar (tyvar_vary next_var)
    (* new_next can't be in new_sofar because gen_variant ensures that
       it won't be in sofar, and tyvar_vary ensures it won't be equal to
       next_var *)
  in
    ((env, (new_next, new_sofar)), mk_vartype next_var)
  end

  fun au (ty1, ty2) =
    if ty1 = ty2 then return ty1
    else
      lookup (ty1, ty2) >-
      (fn result =>
       case result of
         NONE =>
           if not (is_vartype ty1) andalso not (is_vartype ty2) then let
               val {Thy = thy1, Tyop = tyop1, Args = args1} = dest_thy_type ty1
               val {Thy = thy2, Tyop = tyop2, Args = args2} = dest_thy_type ty2
             in
               if tyop1 = tyop2 andalso thy1 = thy2 then
                 mmap au (ListPair.zip (args1, args2)) >-
                 (fn tylist =>
                   return (mk_thy_type{Thy = thy1, Tyop = tyop1,
                                       Args = tylist}))
               else
                 newtyvar >- (fn new_ty => extend ((ty1, ty2), new_ty) >>
                              return new_ty)
             end
           else
             newtyvar >- (fn new_ty =>
                          extend ((ty1, ty2), new_ty) >>
                          return new_ty)
        | SOME v => return v)

  fun initial_state (ty1, ty2) = let
    val avoids = map dest_vartype (type_varsl [ty1, ty2])
    val first_var = gen_variant tyvar_vary avoids "'a"
  in
    ([], (first_var, avoids))
  end
  fun generate_iterates n f x =
    if n <= 0 then []
    else x::generate_iterates (n - 1) f (f x)

  fun canonicalise ty = let
    val tyvars = type_vars ty
    val replacements =
      map mk_vartype (generate_iterates (length tyvars) tyvar_vary "'a")
    val subst =
      ListPair.map (fn (ty1, ty2) => Lib.|->(ty1, ty2)) (tyvars, replacements)
  in
    type_subst subst ty
  end
in
  fun anti_unify ty1 ty2 = let
    val (_, result) = au (ty1, ty2) (initial_state (ty1, ty2))
  in
    canonicalise result
  end
end

(* find anti-unification for list of types *)
fun aul tyl =
    case tyl of
      [] => raise Fail "Overload.aul applied to empty list - shouldn't happen"
    | (h::t) => foldl (uncurry anti_unify) h t

fun au_tml tml =
    case tml of
      [] => raise Fail "Overload.au_tml applied to empty list: shouldn't happen"
    | tm :: tms => foldl (fn (t,acc) => anti_unify (type_of t) acc)
                         (type_of tm)
                         tms

fun fupd_actual_ops f {base_type, actual_ops, tyavoids} =
  {base_type = base_type, actual_ops = f actual_ops, tyavoids = tyavoids}

fun fupd_base_type f {base_type, actual_ops, tyavoids} =
  {base_type = f base_type, actual_ops = actual_ops, tyavoids = tyavoids}

fun fupd_tyavoids f {base_type, actual_ops, tyavoids} =
    {base_type = base_type, actual_ops = actual_ops, tyavoids = f tyavoids}

fun fupd_dict_at_key k f dict =
    case Symtab.lookup dict k of
        SOME kitem => Symtab.update (k, f kitem) dict
      | NONE => raise Option

fun info_for_name (overloads:overload_info) s =
  Symtab.lookup (#entries (#1 overloads)) s
fun is_overloaded (overloads:overload_info) s =
  isSome (info_for_name overloads s)

fun remove_overloaded_form s (oinfo:overload_info) = let
  val (parse, cnst2op) = oinfo
  val op2cnst = #entries parse
  val (okopc, badopc0) =
      case Symtab.lookup op2cnst s of
          NONE => (op2cnst, [])
        | SOME info => (Symtab.delete s op2cnst, #actual_ops info)
  val badopc = List.filter Theory.uptodate_term badopc0
  (* will keep okopc, but should now remove from cnst2op all pairs of the form
       (c, s)
     where s is the s above *)
  fun foldthis (k,fullv as (t,v,_),acc as (map,removed)) =
      if not (Theory.uptodate_term t) then (map, removed)
      else if v = s then (map, t ::removed)
      else (PrintMap.insert(map, k, fullv), removed)

  val (okcop, badcop) = PrintMap.fold foldthis (PrintMap.empty,[]) cnst2op
in
  ((update_parse_map s okopc parse, okcop), (badopc, badcop))
end

fun raw_map_insert s (new_op2cs, new_c2ops)
                   ((parse, c2op_map) : overload_info) = let
  fun install_ty (r as {Name,Thy}) =
    Term.prim_mk_const r
    handle HOL_ERR _ =>
      raise OVERLOAD_ERR ("No such constant: "^Thy^"$"^Name)
  val withtypes = map install_ty new_op2cs

  val new_c2op_map = let
    val withtypes = map install_ty new_c2ops
  in
    List.foldl (fn (t,acc) => PrintMap.insert(acc, ([],t), (t,s,tstamp())))
               c2op_map
               withtypes
  end
in
  case withtypes of
    [] => (parse, new_c2op_map)
  | (r::rs) => let
      val au = foldl (fn (r1, t) => anti_unify (type_of r1) t) (type_of r) rs
      val entries =
          Symtab.update
            (s, {base_type = au, actual_ops = withtypes,
                 tyavoids = tmlist_tyvs (HOLset.listItems
                                           (FVL withtypes empty_tmset))})
            (#entries parse)
    in
      (update_parse_map s entries parse, new_c2op_map)
    end
end

(* put a new overloading resolution into the database, not objecting if it's already
   there for a given string.  If provided, use inserter function to place the mapping from
   string to term into the parse list. When inserter_opt = NONE, don't put into parse list
   at all (overload is for output only).  Inserter function expected to put something either
   to front or back.

   If tstamp_opt is SOME tf, then insert the reverse mapping into the printing map.
   (For printing, precedence is handled by specificity and size of match and then the tstamp
   last of all.)  With not tstamp function, don't change the print map
*)
fun add_overloading_with_inserter {inserter_opt, tstamp_opt} (opname, term) oinfo = let
  val _ = Theory.uptodate_term term orelse
          raise OVERLOAD_ERR ("Term is out-of-date; opname = "^opname)
  val _ = isSome inserter_opt orelse isSome tstamp_opt orelse
          raise OVERLOAD_ERR "Request to overload with parsing and printing both disabled"
  val (parse, cop0) = oinfo
  val opc0 = #entries parse
  val opc =
      case (inserter_opt, info_for_name oinfo opname) of
          (NONE, _) => opc0
        | (SOME inserter, SOME {base_type, actual_ops = a0, tyavoids}) => let
            (* this name is already overloaded *)
            val actual_ops = List.filter Theory.uptodate_term a0
            val changed = length actual_ops <> length a0
          in
            case Lib.total (Lib.pluck (aconv term)) actual_ops of
              SOME (_, rest) => let
                (* this term was already in the map *)
                (* must replace it *)
                val (avoids, base_type) =
                    if changed then
                      (tmlist_tyvs (free_varsl actual_ops), au_tml actual_ops)
                    else (tyavoids, base_type)
              in
                Symtab.update
                  (opname, {actual_ops = inserter(term,rest),
                            base_type = base_type,
                            tyavoids = avoids}) opc0
              end
            | NONE => let
                (* Wasn't in the map, so can just cons its record in *)
                val (newbase, new_avoids) =
                    if changed then
                      (au_tml (term::actual_ops),
                       tmlist_tyvs (free_varsl (term::actual_ops)))
                    else
                      (anti_unify base_type (type_of term),
                       Lib.union (tmlist_tyvs (free_vars term)) tyavoids)
              in
                Symtab.update
                  (opname, {actual_ops = inserter(term,actual_ops),
                            base_type = newbase,
                            tyavoids = new_avoids}) opc0
              end
          end
        | (SOME _, NONE) =>
          (* this name not overloaded at all *)
          Symtab.update
            (opname, {actual_ops = [term], base_type = type_of term,
                      tyavoids = tmlist_tyvs (free_vars term)}) opc0
  val cop =
      case tstamp_opt of
          NONE => cop0
        | SOME tstamp =>
          let
            val fvs = free_vars term
            val (_, pat) = strip_abs term
          in
            PrintMap.insert(cop0,(fvs,pat),(term,opname,tstamp()))
          end
in
  (update_parse_map opname opc parse, cop)
end

val add_overloading = add_overloading_with_inserter {
      inserter_opt = SOME (op ::),
      tstamp_opt = SOME (fn () => pos_tstamp true)
    }

val add_inferior_overloading = add_overloading_with_inserter {
      inserter_opt = SOME (fn (a,l) => l @ [a]),
      tstamp_opt = SOME (fn() => pos_tstamp false)
    }

fun prim_add_overloading{print,parse,frontp} =
    let val ts = if print then
                   SOME (fn () => pos_tstamp frontp)
                 else NONE
        val is = if parse then if frontp then SOME (op ::)
                               else SOME (fn (a,l) => l @ [a])
                 else NONE
    in
      add_overloading_with_inserter {inserter_opt = is, tstamp_opt = ts}
    end

local
  fun foverloading f {opname, realname, realthy} oinfo = let
    val nthy_rec = {Name = realname, Thy = realthy}
    val cnst = prim_mk_const nthy_rec
      handle HOL_ERR _ =>
        raise OVERLOAD_ERR ("No such constant: "^realthy^"$"^realname)
    val (parse, cop0) = oinfo
    val opc0 = #entries parse
    val opc =
        case info_for_name oinfo opname of
          SOME {base_type, actual_ops, tyavoids} => let
            (* this name is overloaded *)
          in
            case List.find (aconv cnst) actual_ops of
              SOME x => (* the constant is in the map *)
                Symtab.update
                  (opname, {actual_ops = f (aconv cnst) actual_ops,
                            base_type = base_type,
                            tyavoids = tyavoids}) opc0
            | NONE => raise OVERLOAD_ERR
                        ("Constant not overloaded: "^realthy^"$"^realname)
          end
        | NONE => raise OVERLOAD_ERR
                    ("No overloading for Operator: "^opname)
  in
    (update_parse_map opname opc parse, cop0)
  end

  fun send_to_back P l = let val (m,r) = Lib.pluck P l in r @ [m] end
  fun bring_to_front P l = let val (m,r) = Lib.pluck P l in m::r end
in
  fun send_to_back_overloading x oinfo = foverloading send_to_back x oinfo
  fun bring_to_front_overloading x oinfo = foverloading bring_to_front x oinfo
end;


fun myfind f [] = NONE
  | myfind f (x::xs) = case f x of (v as SOME _) => v | NONE => myfind f xs

fun isize0 acc f [] = acc
  | isize0 acc f ({redex,residue} :: rest) = isize0 (acc + f residue + 1) f rest
fun isize f x = isize0 0 f x

fun strip_comb ((_, prmap): overload_info) namePred t = let
  val matches = PrintMap.match(prmap, t)
  val cmp0 = pair_compare (measure_cmp (isize term_size),
                           pair_compare (measure_cmp (isize type_size),
                                         flip_order o Int.compare))
  val cmp = inv_img_cmp (fn (a,b,c,d) => (a,(b,c))) cmp0

  fun test ((fvs, pat), (orig, nm, tstamp)) = let
    val _ = assert namePred nm
    val tyvs = tmlist_tyvs fvs
    val tmset = HOLset.addList(empty_tmset, fvs)
    val ((tmi0,tmeq),(tyi0,tyeq)) = raw_match tyvs tmset pat t ([],[])
    (* Checked only once raw_match has accepted the candidate:
       uptodate_term walks all of `orig`, doing a KernelSig lookup and a
       type traversal per constant, and `test` runs over every entry the
       print map offers.  Paying that before the match meant paying it
       for the majority that raw_match rejects immediately. *)
    val _ = assert Theory.uptodate_term orig
    val tmi = HOLset.foldl (fn (t,acc) => if HOLset.member(tmset,t) then acc
                                          else (t |-> t) :: acc)
                           tmi0
                           tmeq
    val tyi = List.foldl (fn (ty,acc) => if mem ty tyvs then acc
                                         else (ty |-> ty) :: acc)
                         tyi0
                         tyeq
  in
    SOME (tmi, tyi, tstamp, (orig, nm))
  end handle HOL_ERR _ => NONE

  val inst_data = List.mapPartial test matches
  val sorted = Listsort.sort cmp inst_data
  fun rearrange (tmi, _, _, (orig, nm)) = let
    val (bvs,basepat) = strip_abs orig
    fun findarg v =
        case List.find (fn {redex,residue} => aconv redex v) tmi of
          NONE => mk_const("ARB", type_of v)
        | SOME i => #residue i
    val args = map findarg bvs
    val fconst_ty = List.foldr (fn (arg,acc) => type_of arg --> acc)
                               (type_of t)
                               args
    val origopt = let
      val (hd, args) = HolKernel.strip_comb basepat
    in
      (* ListPair.all stops at the shorter list, so the lengths have to be
         compared too: basepat stands for hd only when it applies hd to
         exactly the bound variables, no fewer and no more. *)
      if length bvs = length args andalso
         ListPair.all (uncurry aconv) (bvs, args)
      then
        let
          val {Name,Thy,...} = dest_thy_const hd
        in
          SOME {Thy=Thy,Name=Name}
        end handle HOL_ERR _ => NONE
      else NONE
    end
  in
    (mk_var(GrammarSpecials.mk_fakeconst_name {fake = nm, original = origopt},
            fconst_ty),
     args)
  end
in
  case sorted of
    [] => NONE
  | (m as (_, _, _, (_, nm))) :: _ => if nm = "" then NONE
                                      else SOME (rearrange m)
end
fun oi_strip_combP oinfo P t = let
  fun recurse acc t =
      case strip_comb oinfo P t of
        NONE => let
        in
          case Lib.total dest_comb t of
            NONE => NONE
          | SOME (f,x) => recurse (x::acc) f
        end
      | SOME (f,args) => SOME(f, args @ acc)
  val (realf, args) = HolKernel.strip_comb t
in
  if is_var realf andalso
     String.isPrefix GrammarSpecials.fakeconst_special (#1 (dest_var realf))
  then
    SOME(realf, args)
  else recurse [] t
end

fun oi_strip_comb oinfo t = oi_strip_combP oinfo (fn _ => true) t


fun overloading_of_termP (oinfo as (_, prmap) : overload_info) P t =
    case strip_comb oinfo P t of
      SOME (f, []) => f |> dest_var |> #1 |> GrammarSpecials.dest_fakeconst_name
                        |> Option.map #fake
    | _ => NONE

fun overloading_of_term oinfo t = overloading_of_termP oinfo (fn _ => true) t

fun overloading_of_nametype (oinfo:overload_info) r =
    case Lib.total prim_mk_const r of
      NONE => NONE
    | SOME c => overloading_of_term oinfo c

fun rev_append [] rest = rest
  | rev_append (x::xs) rest = rev_append xs (x::rest)

fun merge_oinfos ((p1, pr1) : overload_info) ((p2, pr2) : overload_info) =
let
  val O1ops_sorted = Symtab.dest (#entries p1)
  val O2ops_sorted = Symtab.dest (#entries p2)
  fun merge acc op1s op2s =
    case (op1s, op2s) of
      ([], x) => rev_append acc x
    | (x, []) => rev_append acc x
    | ((k1,op1)::op1s', (k2,op2)::op2s') => let
      in
        case String.compare (k1, k2) of
          LESS => merge ((k1,op1)::acc) op1s' op2s
        | EQUAL => let
            val name = k1
            val ty1 = #base_type op1
            val ty2 = #base_type op2
            val newty = anti_unify ty1 ty2
            val newopinfo =
              (name,
               {base_type = newty,
                actual_ops =
                Lib.op_union aconv (#actual_ops op1) (#actual_ops op2),
                tyavoids = Lib.union (#tyavoids op1) (#tyavoids op2)})
          in
            merge (newopinfo::acc) op1s' op2s'
          end
        | GREATER => merge ((k2, op2)::acc) op1s op2s'
      end
    infix ##
    fun foldthis (k,v as (t,_,_),acc) =
        if Theory.uptodate_term t then PrintMap.insert(acc,k,v)
        else acc
    val new_prmap = PrintMap.fold foldthis pr2 pr1
    val entries =
        List.foldr (fn ((k,v),dict) => Symtab.update (k,v) dict)
                   Symtab.empty
                   (merge [] O1ops_sorted O2ops_sorted)
    val names = HOLset.union (#lexer_names p1, #lexer_names p2)
in
  ({entries = entries, lexer_names = names}, new_prmap)
end

fun known_constants ((parse, _) : overload_info) = Symtab.keys (#entries parse)

fun lexer_names ((parse, _) : overload_info) =
    HOLset.listItems (#lexer_names parse)

fun remove_omapping t str opdict =
    case Symtab.lookup opdict str of
        NONE => opdict
      | SOME kitem =>
        let
          fun ok_actual t' = not (aconv t' t)
          val new_rec = fupd_actual_ops (List.filter ok_actual) kitem
          val dictlessk = Symtab.delete str opdict
        in
          if (null (#actual_ops new_rec)) then dictlessk
          else Symtab.update (str, new_rec) dictlessk
        end

fun gen_remove_mapping str t ((parse, cop) : overload_info) = let
  val cop' = let
    val ds = PrintMap.peek (cop, ([], t))
    val ds' = PMDataSet.filter (fn (_, s, _) => s <> str) ds
  in
    if PMDataSet.numItems ds' = PMDataSet.numItems ds then cop
    else let
        val (pm',_) = PrintMap.delete(cop, ([], t))
      in
        PMDataSet.fold (fn (d,acc) => PrintMap.insert(acc,([],t),d))
                       pm'
                       ds'
      end
  end
  val entries = remove_omapping t str (#entries parse)
in
  (update_parse_map str entries parse, cop')
end
fun remove_mapping str crec = gen_remove_mapping str (prim_mk_const crec)

end (* Overload *)
