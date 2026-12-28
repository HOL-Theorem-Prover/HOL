(*---------------------------------------------------------------------------
 * The functions in this module (except [from_term] and [inst_dterm]) are
 * called only to build the database of rewrite rules. Therefore,
 * optimisation is not so important.
 *
 * [from_term] is the first step of normalisation, and it is not called
 * later on (except with external conv).
 *---------------------------------------------------------------------------*)

structure clauses :> clauses =
struct

open HolKernel boolSyntax Drule Conv compute_rules

val CL_ERR = mk_HOL_ERR "clauses"
infix ##

(*---------------------------------------------------------------------------
 * Checking that a given thm is a reduction rule we can handle:
 *         (c p1...pn) = rhs
 * with p1...pn  either a const applied to patterns or a free variable.
 *---------------------------------------------------------------------------*)

(* Raised by `check_arg_form`. *)
exception Not_suitable;

datatype pattern =
    Pvar of int
  | Papp of { Head : term, Args : pattern list};

(*
   `check_arg_form : term -> term list * term * pattern list`

   Check that the given term is acceptable as the left hand side of an equation
   accepted by computeLib. `check_arg_form t` gives `(l, c, patl)` where `l` is
   a list of the free variables of `t`, `c` head constant of `t` and `patl` is
   the list of arguments of `t` as a `pattern` with free variables numbered
   according to their position in `l`. If `t` is not of the required form, then
   raise an exception.
*)
fun check_arg_form trm =
  let
    fun chk t stk free =
      if is_comb t then
        let
          val (Rator,Rand) = dest_comb t
          val (free',pat1) = chk Rand [] free
        in
          chk Rator (pat1::stk) free'
        end
      else if (is_var t) then
        if null stk then
          let
            val newi = length free
          in
            (free, Pvar (newi - index (aconv t) free - 1))
            handle HOL_ERR _ => (t::free, Pvar newi)
          end
        else
          raise CL_ERR "check_arg_form"
                       (Lib.quote (fst(dest_var t))^
                       " occurs as a variable on lhs")
      else if is_const t then
        (free, Papp{Head=t, Args=rev stk})
      else
        raise Not_suitable
  in case chk trm [] [] of
       (fv,Papp{Head,Args}) => (rev fv,Head,Args)
     | _ => raise CL_ERR "check_arg_form" "ill-formed lhs"
  end;

(*
   Useful information about a term.
   - `CLOS` denotes a delayed substitution (closure).
   - `CST` denotes an applied constant. Its first argument is the head constant;
     the second is the list of its arguments (we keep both the term and its
     abstract representation); the last one is the set of rewrites that still
     have a chance to be used, ie. those with a lhs wider than the number of
     applied args.
   - `NEUTR` is a slight improvement of `CST` with an empty list of rewrites, so
     that arguments of a variable are immediatly strongly reduced.

  `fterm`s can be built from HOL4 terms with `from_term` followed by
  `equations.mk_clos`.

   Presumably means “focused term” based on [Barras2000] (reference given in
   computeLib.sml).
*)
datatype 'a fterm
    = (* order of Args: outermost ahead *)
      CST of { Head : term,
               Args : (term * 'a fterm) list,
               Rws  : 'a,
               Skip : int option }
    | NEUTR
    | CLOS of { Env : 'a fterm list, Term : 'a dterm }

(*
   Shadow terms with all information needed by `computeLib`. Only instantiated
   with `'a = db`.
   - They are real de Bruijn terms, so that abstraction destruction is in
     constant time.
   - Application is n-ary (slight optimization)
   - We forget the names of variables
   - Constants are tagged with the set of rewrites that apply to it. It's a
     reference since dterm is used to represent rhs of rewrites, and fixpoints
     equations add rewrites for a constant that appear in the rhs.

   These shadow terms can be built from HOL4 terms with `from_term`.

   Presumably means “de-Bruijin term” based on [Barras2000] (reference given in
   computeLib.sml).
*)
and 'a dterm
    = Bv of int
    | Fv
    | Cst of term * ('a * int option) ref
    | App of 'a dterm * 'a dterm list  (* order: outermost ahead *)
    | Abs of 'a dterm;

(* Make a combination of shadow terms. Left-nested applications are composed so
as to preserve the following invariant: the first arg of App never is an App. *)
fun appl(App(a,l1),arg) = App(a,arg::l1)
  | appl(t,arg) = App(t,[arg]);

(*---------------------------------------------------------------------------
 * Type variable instantiation in dterm. Make it tail-recursive ?
 *---------------------------------------------------------------------------*)
fun inst_type_dterm ([],v) = v
  | inst_type_dterm (tysub,v) =
      let fun tyi_dt (Cst(c,dbsk)) = Cst(Term.inst tysub c, dbsk)
            | tyi_dt (App(h,l))  = App(tyi_dt h, map tyi_dt l)
            | tyi_dt (Abs v)     = Abs(tyi_dt v)
            | tyi_dt v           = v
      in tyi_dt v end;

fun lex_string_comp ((s1, s2), (s3, s4)) =
  case String.compare (s1, s3) of
    EQUAL => String.compare (s2, s4)
  | x => x

structure SSPairTab = Table(struct
  type key = string * string
  val ord = lex_string_comp
  fun pp (s1,s2) = HOLPP.add_string (s1 ^ "$" ^ s2)
end)

(* A conversion is given the compset that is being evaluated with. *)
datatype action =
    Rewrite of rewrite list
  | Conv of compset -> term -> Thm.thm

(*
   Database of actions for a single constant. There is a linked list through the
   argument of `NeedArg` and `Tail` of `Try`. The linked-to `db` is for the same
   constant with arity greater by 1. The `db` that appears as a value in the
   table in the `compset` is the `db` for arity 0 for that
   constant.

   TO-DO: Which type instance of the constant is `Hcst`?
*)
and db =
    EndDb
  | Try of { Hcst : term, Rws : action, Tail : db }
  | NeedArg of db

(* An equation used as a rewrite in the compset. *)
and rewrite =
    RW of { cst: term,           (* constant which the rule applies to *)
            ants: db dterm list, (* Antecedents of the `thm` *)
            lhs: pattern list,   (* patterns = constant args in lhs of thm *)
            npv: int,            (* number of distinct pat vars in lhs *)
            rhs: db dterm,
            thm: Thm.thm }       (* thm we use for rewriting *)

(*
   Compsets are databases of actions where each action is (1) an equation used
   for rewriting or (2) a conversion with an associated pattern; the conversion
   is used where the pattern matches. Currently implemented as a map from
   constants to per-constant databases of actions.

   TO-DO: We should try to factorize the rules (cf. discrimination nets). Rules
   are packed according to their head constant, and then sorted according to the
   width of their lhs.

   The compset type is functional at the outer level (no ref wrapping the dict),
   but the per-constant entries are still refs to keep the treatment of
   recursive equations straightforward.

   A compset can be "sealed" to prevent mutation of existing constant entries.
   This allows base compsets (like bool_compset) to be shared safely as values:
   a change to a sealed compset is made to a copy of it (see `unshare`).
   Adding rules for NEW constants to a sealed compset works fine.
   Adding rules for EXISTING constants in a sealed compset raises an exception.
   Use `copy` to create an unsealed copy if you need to extend existing
   constants.
*)
and compset =
    Compset of { sealed: bool,
                 dict: (db * int option) ref SSPairTab.table };

(*
   The key of an individual rewrite used in the compset map.

   `key_of rw --> ((const_name, theory_name), arg_count, head_const)`
 *)
fun key_of (RW{cst, lhs, ...}) =
  let val {Name,Thy,...} = dest_thy_const cst in
  ((Name,Thy), length lhs, cst)
  end;

fun is_skip (_, CST {Skip=SOME n,Args,...}) = (n <= List.length Args)
  | is_skip _ = false;

fun partition_skip (SOME n) Args =
  let val len = List.length Args in
     if n <= len
     then Lib.split_after (len - n) Args
     else ([], Args)
  end
   | partition_skip NONE Args = ([], Args);

val empty_rws = Compset { sealed = true, dict = SSPairTab.empty };

(* Seal a compset, preventing mutation of existing constant entries. *)
fun seal (Compset {dict, ...}) = Compset {sealed = true, dict = dict}

(* Create an unsealed copy of a compset with fresh refs for all constants.
   Use this when you need to extend rules for existing constants.
   The rules' shadow terms are made to point at the fresh refs too, so rules
   added to the copy are seen inside the copy's existing rules, and none of
   them reaches the original. *)
fun copy (Compset {dict, ...}) =
  let
    val fresh = SSPairTab.map (fn _ => fn r => ref (!r)) dict
    fun new_ref c r =
      let val {Name,Thy,...} = dest_thy_const c
      in
        case SSPairTab.lookup dict (Name,Thy) of
          SOME r0 => if r0 = r then valOf (SSPairTab.lookup fresh (Name,Thy))
                     else r
        | NONE => r
      end
    fun dterm (Cst (c, r)) = Cst (c, new_ref c r)
      | dterm (App (h, l)) = App (dterm h, map dterm l)
      | dterm (Abs b) = Abs (dterm b)
      | dterm t = t
    fun rewrite (RW {cst, ants, lhs, npv, rhs, thm}) =
      RW {cst = cst, ants = map dterm ants, lhs = lhs, npv = npv,
          rhs = dterm rhs, thm = thm}
    fun action (Rewrite rws) = Rewrite (map rewrite rws)
      | action a = a
    fun db EndDb = EndDb
      | db (NeedArg d) = NeedArg (db d)
      | db (Try {Hcst, Rws, Tail}) =
          Try {Hcst = Hcst, Rws = action Rws, Tail = db Tail}
    fun update (_, r) () = let val (d, sk) = !r in r := (db d, sk) end
  in
    SSPairTab.fold update fresh ();
    Compset {sealed = false, dict = fresh}
  end

(* A compset that may be written to: other compsets may share a sealed one's
   refs, so a sealed compset is copied, and the copy stays sealed. *)
fun unshare (cs as Compset {sealed, ...}) =
  if sealed then seal (copy cs) else cs

(*
   Look up the per-constant database of `cst` in the given compset. If it does
   not exist, create an empty database for this constant. The constant is given
   as a pair `(const_name, theory_name)`. Returns the (possibly updated) compset
   and the ref to the per-constant database.
*)
fun assoc_clause (Compset {sealed, dict}) cst =
  case SSPairTab.lookup dict cst
   of SOME rl => (Compset {sealed=sealed, dict=dict}, rl)
    | NONE => let val mt = ref (EndDb, NONE)
              in (Compset {sealed=false,
                           dict=SSPairTab.update (cst,mt) dict}, mt)
              end;

(* Check if modifying this constant would violate sealing.
   Returns true if the compset is sealed AND the constant already has rules.
   Empty entries (created by from_term for RHS constants) don't count. *)
fun is_sealed_existing (Compset {sealed, dict}) cst =
  sealed andalso
  (case SSPairTab.lookup dict cst of
     SOME r => (case !r of (EndDb, _) => false | _ => true)
   | NONE => false)

fun add_in_db (n,cst,act,EndDb) =
      funpow n NeedArg (Try{Hcst=cst, Rws=act, Tail=EndDb})
  | add_in_db (0,cst,act as Rewrite nrws,Try{Hcst,Rws as Rewrite rws,Tail}) =
      if aconv cst Hcst then
        Try{ Hcst=Hcst, Rws=Rewrite(nrws@rws), Tail=Tail }
      else
        Try { Hcst=Hcst, Rws=Rws, Tail=add_in_db(0,cst,act,Tail) }
  | add_in_db (n,cst,act,Try{Hcst,Rws,Tail}) =
      Try { Hcst=Hcst, Rws=Rws, Tail=add_in_db(n,cst,act,Tail) }
  | add_in_db (0,cst,act,db) = Try{ Hcst=cst, Rws=act, Tail=db }
  | add_in_db (n,cst,act,NeedArg tail) =
      NeedArg(add_in_db(n-1,cst,act,tail));

fun add_in_db_upd compset (name,arity,hcst) action =
  let val _ = if is_sealed_existing compset name then
                raise CL_ERR "add_in_db_upd"
                  ("cannot add rules for existing constant " ^
                   #2 name ^ "$" ^ #1 name ^
                   " in sealed compset; use copy to create an unsealed copy")
              else ()
      val (compset', rl) = assoc_clause compset name
      val (db, sk) = !rl
  in rl := (add_in_db (arity,hcst,action,db), sk)
   ; compset'
  end;

fun set_skip compset0 p sk =
  let val compset = unshare compset0
      val _ = if is_sealed_existing compset p then
                raise CL_ERR "set_skip"
                  ("cannot modify skip for existing constant " ^
                   #2 p ^ "$" ^ #1 p ^
                   " in sealed compset; use copy to create an unsealed copy")
              else ()
      val (compset', rl) = assoc_clause compset p
      val (db,_) = !rl
  in rl := (db,sk)
   ; compset'
  end;

fun scrub_const cs c =
  let val {Thy,Name,Ty} = dest_thy_const c
      val Compset {dict, ...} = unshare cs
  in Compset {sealed=false, dict = SSPairTab.delete_safe (Name,Thy) dict}
  end;

(*
   `from_term(compset,env,t)` converts the HOL term `t` into a shadow term with
   the given compset. `env` is the environments of variables free in `t` when
   `t` is a subterm encounterd descending on a term. Returns the (possibly
   updated) compset along with the shadow term; the compset is updated to add
   an empty entry for any constant that does not exist in the compset.

   Combinations nested in the left in the HOL term are translated into a single
   combination in the shadow term.
*)
fun from_term (rws,env,t) =
  let
    (* `c`: explicit representation of continuation.
       `rws`: threaded compset that may be updated when constants are found. *)
    fun down (rws,env,t,c) =
      case dest_term t of
        VAR _ => up(rws, (Bv (index (aconv t) env) handle HOL_ERR _ => Fv), c)
      | CONST{Name,Thy,...} =>
          let val (rws',rl) = assoc_clause rws (Name,Thy)
          in up(rws', Cst (t,rl), c)
          end
      (* Descend immediately into operator. Descend into operand in the
      continuation. If this is a left-nested combination, it is composed in a
      single `App` when ascending back from the operand. *)
      | COMB(Rator,Rand) => down(rws,env,Rator,Zrator{Rand=(env,Rand),Ctx=c})
      | LAMB(Bvar,Body) => down(rws, Bvar :: env, Body, Zabs{Bvar=(), Ctx=c})
    (* `dt`: shadow term. *)
    and up (rws, dt, Ztop) = (rws, dt)
      | up (rws, dt, Zrator{Rand=(env,arg), Ctx=c}) =
          down (rws,env,arg,Zrand{Rator=dt, Ctx=c})
      | up (rws, dt, Zrand{Rator=dr, Ctx=c}) = up (rws, appl(dr,dt), c)
      | up (rws, dt, Zabs{Ctx=c,...}) = up(rws, Abs dt, c)
  in
    down (rws,env,t,Ztop)
  end;

(*---------------------------------------------------------------------------
 * Note: if the list of free variables of the lhs was empty, we could
 * evaluate (weak reduction) the rhs now. This implies that the
 * theorems must be added in dependencies order.
 *---------------------------------------------------------------------------*)
fun mk_rewrite compset thm =
  let
    val (ants, conseq) = strip_imp_only (concl thm)
    val (lhs,rhs) = dest_eq conseq
    val (fv,cst,pats) = check_arg_form lhs
    val gen_thm = foldr (uncurry GEN) thm fv
    val env = rev fv
    val (compset', rhsc) = from_term (compset, env, rhs)
    val (compset'', ants_in_db) =
        foldl (fn (t, (cs, acc)) =>
                  let val (cs', dt) = from_term (cs, env, t)
                  in (cs', dt::acc)
                  end)
              (compset', []) ants
    val ants_in_db = rev ants_in_db
  in
    (compset'',
     RW{ cst=cst,
         ants=ants_in_db,
         lhs=pats,
         rhs=rhsc,
         npv=length fv,
         thm=gen_thm })
  end;

fun unsuitable t = let
  val (l, r) = dest_eq t
in
  can (match_term l) r
end

val eqt_intro_conv =
  REWR_CONV (SYM (List.nth (BODY_CONJUNCTS boolTheory.EQ_CLAUSES, 1)))
val eqf_intro_conv =
  REWR_CONV (SYM (List.nth (BODY_CONJUNCTS boolTheory.EQ_CLAUSES, 3)))

fun enter_thm compset thm0 = let
  val t = concl thm0
  val (ants, conseq) = strip_imp_only t
  fun add cs thm =
    let
      val rw_option =
        SOME (mk_rewrite cs thm)
        handle Not_suitable => NONE
        handle HOL_ERR hol_err =>
          raise (wrap_exn "clauses"
                          ("enter_thm: computeLib cannot use thm\n"
                           ^Parse.thm_to_string thm0)
                          (HOL_ERR hol_err))
    in
      case rw_option of
        SOME (cs', rw) => add_in_db_upd cs' (key_of rw) (Rewrite [rw])
      | NONE => cs
    end
  (*
     First try to add an useful rewrite. After stripping antencedents:

     * An equation is added as a rewrite as-is. Exception: Some trivially
       looping cases are detected with `unsuitable` and ignored.
     * A negation `~P` is added as a rewrite of `P` to `F`.
     * Any other proposition `P` is added as a rewrite `P` to `T`, except in the
       case that `P` is `T`.
  *)
  val compset' =
    if is_eq conseq then
      if unsuitable conseq then
        compset
      else
        add compset thm0
    else if is_neg conseq then
      add compset
          (CONV_RULE (funpow (length ants) RAND_CONV eqf_intro_conv) thm0)
    else if conseq ~~ T then
      (* Do not add a rewrite `T <=> T` which causes a loop when reducing. *)
      compset
    else
      add compset
          (CONV_RULE (funpow (length ants) RAND_CONV eqt_intro_conv) thm0)
  (* If `thm0` is an implication then add a rewrite of the implication itself to
  `T`. *)
in
  if not (List.null ants) then
    add compset' (EQT_INTRO thm0)
  else
    compset'
end

(* Like `BODY_CONJUNCTS` but descends into the consequent of implications. *)
fun split_conjuncts thm =
  let
    fun recurse [] acc =
        List.rev acc
      | recurse ((thm, ants)::rest) acc =
        (* `ants` is the list of antecedents to be discharged from `thm` before
        putting it in `acc`. *)
        let
          val t = concl (thm)
        in
          if is_conj t then
            recurse ((CONJUNCT1 thm, ants)::(CONJUNCT2 thm, ants)::rest) acc
          else if is_imp_only t then
            let
              val (ant, conseq) = dest_imp_only t
            in
              recurse ((MP thm (ASSUME ant), ant::ants)::rest) acc
            end
          else if is_forall t then
            recurse ((SPEC_ALL thm, ants)::rest) acc
          else
            recurse rest (List.foldl (uncurry DISCH) thm ants::acc)
        end
  in
    recurse [(thm, [])] []
  end

fun add_thms lthm compset =
  foldl (fn (thm, cs) =>
            foldl (fn (t, cs') => enter_thm cs' t) cs (split_conjuncts thm))
        (unshare compset) lthm;

fun add_thmset setname compset = let
  open ThmSetData
  val data = all_data {settype = setname}
in
  foldl (fn ((s, deltas), cs) => add_thms (added_thms deltas) cs) compset data
end

fun add_extern (cst,arity,fconv) compset =
  let val {Name,Thy,...} = dest_thy_const cst in
  add_in_db_upd (unshare compset) ((Name,Thy),arity,cst) (Conv fconv)
  end;

val new_rws =
  add_thms [boolTheory.REFL_CLAUSE] empty_rws;

(* `new_rws` is not sealed, so each compset built from it gets its own copy *)
fun from_list lthm = add_thms lthm (copy new_rws);

fun scrub_thms lthm compset =
 let val tmlist = map (concl o hd o BODY_CONJUNCTS) lthm
     val clist = map (fst o strip_comb o lhs o snd o strip_forall) tmlist
 in foldl (fn (c, cs) => scrub_const cs c) compset clist
 end
 handle e => raise wrap_exn "clauses" "del_list" e;

(*---------------------------------------------------------------------------*)
(* Support for analysis of compsets                                          *)
(*---------------------------------------------------------------------------*)

fun rws_of (Compset {dict, ...}) =
 let val thinglist = SSPairTab.dest dict
     fun db_of_entry (ss, r) = let val (db,opt) = !r in db end
     val dblist = List.map db_of_entry thinglist
     fun get_actions db =
      case db
       of EndDb => []
        | NeedArg db' => get_actions db'
        | Try{Hcst,Rws,Tail} => (Hcst,Rws)::get_actions Tail
     val actionlist = List.concat (List.map get_actions dblist)
     fun dest (RW{thm, ...}) = thm
     fun dest_action (Hcst,Rewrite rws) = (Hcst,map dest rws)
       | dest_action (Hcst,Conv _) = (Hcst,[])
     val rwlist = List.map dest_action actionlist
 in
   rwlist
 end;

datatype transform
  = Conversion of (term -> thm)
  | RRules of thm list;

(*---------------------------------------------------------------------------*)
(* Compute the "attachments" for each element of the compset. Fortunately,   *)
(* it seems that the insertion of an attachment into a compset also makes    *)
(* insertions for the constants mentioned in the rhs of the rewrite.         *)
(* Otherwise, one would have to do a transitive closure sort of construction *)
(* to make all the dependencies explicit.                                    *)
(*---------------------------------------------------------------------------*)
fun deplist (compset as Compset {dict, ...}) =
 let val thinglist = SSPairTab.dest dict
     fun db_of_entry (ss, r) = let val (db,opt) = !r in (ss,db) end
     val dblist = List.map db_of_entry thinglist
     fun get_actions db =
      case db
       of EndDb => []
        | NeedArg db' => get_actions db'
        | Try{Hcst,Rws,Tail} => Rws::get_actions Tail
     val actionlist = List.map (I##get_actions) dblist
     fun dest (RW{thm, ...}) = thm
     fun dest_action (Rewrite rws) = RRules (map dest rws)
       | dest_action (Conv ecnv) = Conversion (fn tm => ecnv compset tm)
     val rwlist = List.map (I##(map dest_action)) actionlist
 in
   rwlist
 end;

fun mkCSET () =
 let val tyinfol = TypeBasePure.listItems (TypeBase.theTypeBase())
     val init_set = HOLset.empty
                      (inv_img_cmp (fn {Thy,Name,Ty} => (Thy,Name))
                              (pair_compare(String.compare,String.compare)))
     fun insert_const c cset = HOLset.add(cset,dest_thy_const c)
     fun insert_tycs tyinfo cset =
        itlist insert_const (TypeBasePure.constructors_of tyinfo) cset
 in
     itlist insert_tycs tyinfol init_set
 end;

(*---------------------------------------------------------------------------*)
(* Compute the attachments for each constant, then delete the constructors.  *)
(*---------------------------------------------------------------------------*)
fun no_transform compset =
 let val CSET = mkCSET()
     fun inCSET t = HOLset.member(CSET, dest_thy_const t)
     fun interesting (ss,_::_) = false
       | interesting ((Name,Thy),[]) =
          let val c = prim_mk_const{Name=Name,Thy=Thy}
          in not(inCSET c)
          end
 in
    map fst (filter interesting (deplist compset))
 end;

end
