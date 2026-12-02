(* ========================================================================= *)
(* FILE          : Theory.sml                                                *)
(* DESCRIPTION   : Management of logical theories.                           *)
(*                                                                           *)
(* AUTHOR        : Konrad Slind, University of Calgary                       *)
(*                 (also T.U. Munich and Cambridge)                          *)
(* DATE          : September 11, 1991                                        *)
(* REVISION      : August 7, 1997                                            *)
(*               : March 9, 1998                                             *)
(*               : August 2000                                               *)
(*                                                                           *)
(* ========================================================================= *)

(* ----------------------------------------------------------------------
    Updated November/December 2002 - by Michael Norrish
   ---------------------------------------------------------------------- *)

(*---------------------------------------------------------------------------

     Notes on the design.

  We provide a single current theory segment, which can be thought of as
  a scratchpad for building the segment that eventually gets exported.
  The following are the important components of a segment:

      - the types and terms declared in the current segment (stored in
        the "symbol tables" maintained in modules Term and Type).

      - the unique id for the theory, along with its parents, which
        should be already-loaded theory segments.

      - the theory graph, used to enforce a prohibition on circular
        dependencies among segments.

      - the axioms, definitions, and theorems stored in the segment so far.

  The parents of the segment are held in the theory graph.

  When a segment is exported, we dump everything in it to a text file
  representing an ML structure.

  Elements in the current segment can be deleted or overwritten, which
  makes consistency maintenance an issue.  Before a theory is exported,
  everything that is about to be exported gets checked for up-to-date-ness.

 ---------------------------------------------------------------------------*)


structure Theory :> Theory =
struct

open Feedback Lib Type Term Thm ;

open TheoryPP

val {get = get_debug, flag = debug, ...} = HOLFlags.create_btrace(
      {name = "debug", group = "Theory"},
      false
    )

fun DPRINT f = if get_debug() then print ("Theory.DEBUG: " ^ f ()) else ()

structure PP = HOLPP
type num = Arbnum.num

val ERR  = mk_HOL_ERR "Theory";
val WARN = HOL_WARNING "Theory";

(* Certain words cannot be the names of theories.
   These forbidden words are stored in a text file that we read on
   startup. *)
val reserved_words_filename =
    let
      infix ++
      val op++ = OS.Path.concat
    in
      Globals.HOLDIR ++ "src" ++ "prekernel" ++ "HOLkeywords.txt"
    end
val reserved_names = let
  val chomp = Portable.remove_external_wspace
  val istrm = TextIO.openIn reserved_words_filename
  fun recurse A =
      case TextIO.inputLine istrm of
          NONE => (TextIO.closeIn istrm; A)
        | SOME s => recurse (chomp s::A)
in
  recurse []
end handle e => (print ("Exception raised reading reserved words file: " ^
                        General.exnMessage e);
                 OS.Process.exit OS.Process.failure);

open DB_dtype

val delta_hook : TheoryDelta.t Listener.t = Listener.new_listener()

fun register_hook sf = Listener.add_listener delta_hook sf

fun call_hooks td =
    let
      fun error_report (s,_,e) =
          Feedback.HOL_WARNING
            "Theory"
            "callhooks"
            ("Hook " ^ s ^ " failed on event " ^ TheoryDelta.toString td ^
             " with problem " ^ Feedback.exn_to_string e)
    in
      List.app error_report (Listener.call_listener delta_hook td)
    end

(* For a definition the kernel has already made: store it and send its
   events.  An Interrupt while doing so is raised again once every event
   has been sent, so that every hook hears of the new constants and
   types. *)
fun store_and_announce store events =
    let
      fun interrupted f x = (f x; false) handle Portable.Interrupt => true
      val stored = Exn.capture store ()
      val lost = case stored of
                     Exn.Exn Portable.Interrupt => true
                   | Exn.Exn e => raise e
                   | Exn.Res _ => false
      val lost =
          List.foldl (fn (ev, l) => interrupted call_hooks ev orelse l)
                     lost events
    in
      if lost then raise Portable.Interrupt else Exn.release stored
    end

fun hooks_or_abort td =
    case Listener.call_listener delta_hook td of
        [] => ()
      | (s,_,e)::_ => raise ERR "hooks_or_abort"
                         ("Hook " ^ s ^ " failed on event " ^
                          TheoryDelta.toString td ^ " with problem " ^
                          Feedback.exn_to_string e)

(* These references are set in course of loading the parsing library *)
val pp_thm = ref (fn _:thm => PP.add_string "<thm>")
val pp_type = ref (fn _:hol_type => PP.add_string "<ty>")

(*---------------------------------------------------------------------------*
 * Unique identifiers, for securely linking a theory to its parents when     *
 * loading from disk.                                                        *
 *---------------------------------------------------------------------------*)
local
  open Arbnum
in
abstype thyid = UID of {name:string, hash:string}
with
  fun thyid_eq x (y:thyid) = (x=y);

  fun dest_thyid (UID{name, hash}) = (name,hash)

  val thyid_name = #1 o dest_thyid;
  val thyid_hash = #2 o dest_thyid;

  fun make_thyid(s,h) = UID{name=s, hash=h}

  fun thyid_to_string (UID{name,hash}) =
     String.concat["(",Lib.quote name,",",hash,")"]

  val min_thyid =
      UID{name="min", hash=""}  (* Ur-theory *)

end;
end (* local *)

fun thyid_assoc x [] = raise ERR "thyid_assoc" "not found"
  | thyid_assoc x ((a,b)::t) = if thyid_eq x a then b else thyid_assoc x t;

fun thyname_assoc x [] = raise ERR "thyname_assoc" "not found"
  | thyname_assoc x ((a,b)::t) = if x = thyid_name a then b
                                 else thyname_assoc x t;


(*---------------------------------------------------------------------------
    The theory graph is a list of pairs (thyid,parents), newest first.
    The "min" theory is already installed; it has no parents.  The same
    nodes are also kept by theory name, newest first for each name, so
    that finding a node or a theory's newest node doesn't walk the list.
 ---------------------------------------------------------------------------*)

structure Graph = struct type graph = (thyid * thyid list) list
type indexed = {list : graph, by_name : graph Symtab.table}
local
  fun index_add (p as (n, _)) tab = Symtab.cons_list (thyid_name n, p) tab
  val graph_slot : indexed Context.Data.slot =
      Context.Data.new
        {name = "theory.graph",
         empty = {list = [(min_thyid,[])],
                  by_name = index_add (min_thyid,[]) Symtab.empty},
         pp = fn _ => "<theory.graph>"}
  fun read_of ctxt = Context.Data.get graph_slot ctxt
  fun read () = read_of (Context.snapshot())
  fun named ({by_name, ...} : indexed) n =
      Symtab.lookup_list by_name (thyid_name n)
in
   fun add p = Context.Data.modify graph_slot
                 (fn {list, by_name} => {list = p :: list,
                                         by_name = index_add p by_name})
   fun add_parent (n,newp) =
     let fun same (node,_) = thyid_eq node n
         fun addp(node,parents) = (node, op_union thyid_eq [newp] parents)
         fun ins (a::rst) = if same a then addp a::rst else a::ins rst
           | ins [] = raise ERR "Graph.add_parent.ins" "not found"
         fun upd {list, by_name} =
             {list = ins list,
              by_name = Symtab.update (thyid_name n,
                                       ins (named {list = list,
                                                   by_name = by_name} n))
                                      by_name}
     in Context.Data.modify graph_slot upd
     end
   fun isin n = Lib.can (thyid_assoc n) (named (read ()) n);
   fun parents_of n = thyid_assoc n (named (read ()) n);
   fun ancestryl L =
    let val g = read ()
        fun local_parents_of n = thyid_assoc n (named g n)
        fun Anc P Q = rev_itlist
           (fn nde => fn A => if op_mem thyid_eq nde A then A
             else Anc (local_parents_of nde handle HOL_ERR _ => []) (nde::A))
           P Q
    in Anc L []
    end;
   fun fringe () =
     let val g = #list (read ())
         val all_parents = List.map #2 g
         fun is_parent y = Lib.exists (Lib.op_mem thyid_eq y) all_parents
     in List.filter (not o is_parent) (List.map #1 g)
     end;
   (* the newest node of the theory named [s] *)
   fun newest s =
       case Symtab.lookup (#by_name (read ())) s of
           SOME (p :: _) => p
         | _ => raise ERR "Graph.newest" "not found"
end
end; (* structure Graph *)


(*---------------------------------------------------------------------------*
 * A type for distinguishing the different kinds of theorems that may be     *
 * stored in a theory.                                                       *
 *---------------------------------------------------------------------------*)

fun drop_pthmkind (s, (th,{private,loc,class})) =
    if private then NONE else SOME (s,th)

(*---------------------------------------------------------------------------*
 * The type of HOL theory segments. Lacks fields for the type and term       *
 * signatures, which are held locally in the Type and Term structures.       *
 * Also lacks a field for the theory graph, which is held in Graph.          *
 *---------------------------------------------------------------------------*)

type shared_readmaps = {strings : int -> string, terms : string -> term}


datatype thydata = Loaded of UniversalType.t
                 | Pending of (HOLsexp.t * shared_readmaps) list
type ThyDataMap = thydata Symtab.table
                  (* map from string identifying the "type" of the data,
                     e.g., "simp", "mono", "cong", "grammar_update",
                     "LaTeX map", to the data itself. *)
val empty_datamap : ThyDataMap = Symtab.empty

fun fact_thm (s, (th, _)) = th

type thminfo = DB_dtype.thminfo
type segment =
     {facts   : (thm * thminfo) Symtab.table,                 (* stored thms *)
      thydata : ThyDataMap,                             (* extra theory data *)
      mldeps  : string HOLset.set}
local
  open FunctionalRecordUpdate
  fun seg_mkUp z = makeUpdate3 z
in
  fun update_seg z = let
    fun from facts mldeps thydata =
      {facts=facts, mldeps=mldeps, thydata=thydata}
    (* fields in reverse order to above *)
    fun from' thydata mldeps facts =
      {facts=facts, mldeps=mldeps, thydata=thydata}
    fun to f {facts, mldeps, thydata} =
      f facts mldeps thydata
  in
    seg_mkUp (from, from', to)
  end z
  val U = U
  val $$ = $$
end (* local *)

type metadata = {path: string, timestamp: Time.time}
local
  val metadata_slot : metadata Symtab.table Context.Data.slot =
      Context.Data.new
        {name = "theory.metadata",
         empty = Symtab.empty,
         pp = fn _ => "<theory.metadata>"}
in
  fun metadata_lookup_of ctxt thy =
      Symtab.lookup (Context.Data.get metadata_slot ctxt) thy
  fun metadata_lookup thy = metadata_lookup_of (Context.snapshot()) thy
  fun record_metadata thy md =
      Context.Data.modify metadata_slot (Symtab.update (thy, md))
end
fun thy_timestamp thy = #timestamp (valOf (metadata_lookup thy))


(*---------------------------------------------------------------------------*
 *                 CREATE THE INITIAL THEORY SEGMENT.                        *
 *---------------------------------------------------------------------------*)

val fresh_segment : segment =
    {facts=Symtab.empty, thydata = empty_datamap,
     mldeps = HOLset.empty String.compare}

local
  val segment_slot : segment Context.Data.slot =
      Context.Data.new {name = "theory.segment",
                        empty = fresh_segment,
                        pp = fn _ => "<segment>"}
in
  fun theCT_of ctxt = Context.Data.get segment_slot ctxt
  fun theCT() = theCT_of (Context.snapshot())
  val makeCT = Context.Data.write segment_slot
end;

fun current_theory () =
    case Thm.getCT() of
        SOME s => s
      | NONE => raise ERR "current_theory"
                  "no current theory (kernel state uninitialised)"


(*---------------------------------------------------------------------------*
 *                  READING FROM THE SEGMENT                                 *
 *---------------------------------------------------------------------------*)
local
  fun filter P tab =
      Symtab.fold (fn nmv => fn A => if P nmv then nmv :: A else A) tab []
  fun is_axiom (n,(th,i:thminfo)) = #class i = Axm
  fun is_theorem (n,(th,i:thminfo)) = #class i = Thm
  fun is_defn (n,(th,i:thminfo)) = #class i = Def
in
fun thy_types thyname               = Type.thy_types thyname
fun thy_constants thyname           = Term.thy_consts thyname
fun thy_hash thyname                = thyid_hash (fst (Graph.newest thyname))
fun thy_parents thyname             = snd (Graph.newest thyname)
fun thy_axioms (th:segment)   = filter is_axiom   (#facts th)
fun thy_theorems (th:segment) = filter is_theorem (#facts th)
fun thy_defns (th:segment)    = filter is_defn    (#facts th)
end

local fun norm_name "-" = current_theory()
        | norm_name s = s
      fun grab_item style name alist =
        case Lib.assoc1 name alist
         of SOME (_,th) => th
          | NONE => raise ERR style
                      ("couldn't find "^style^" named "^Lib.quote name)
      val cleaned = List.mapPartial drop_pthmkind
in
 val hash             = thy_hash o norm_name
 val mod_time         = thy_timestamp o norm_name
 val types            = thy_types o norm_name
 val constants        = thy_constants o norm_name
 fun get_parents "-"  = Graph.fringe()
   | get_parents s    =
       if (case Thm.getCT() of SOME ct => s = ct | NONE => false)
       then Graph.fringe() else thy_parents s
 val parents          = map thyid_name o get_parents
 val ancestry         = map thyid_name o Graph.ancestryl o get_parents
 fun current_axioms() = cleaned (thy_axioms (theCT()))
 fun current_theorems() = cleaned (thy_theorems (theCT()))
 fun current_definitions() = cleaned (thy_defns (theCT()))
 fun current_ML_deps() = HOLset.listItems (#mldeps (theCT()))
end;

(*---------------------------------------------------------------------------*
 * Is a segment empty?                                                       *
 *---------------------------------------------------------------------------*)

fun empty_segment ({facts, ...}:segment) =
    let val thyname = current_theory()
    in null (thy_types thyname) andalso
       null (thy_constants thyname) andalso
       Symtab.is_empty facts
    end;

(*---------------------------------------------------------------------------*
 *              ADDING TO THE SEGMENT                                        *
 *---------------------------------------------------------------------------*)

val {get = get_allow_rebinds, flag = allow_rebinds, ...} =
    HOLFlags.create_btrace(
      {group = "Theory", name = "allow_rebinds"},
      false
    )

fun add_type {name,theory,arity} thy =
    (Type.prim_new_type {Thy = theory, Tyop = name} arity; thy)

fun add_term {name,theory,htype} thy =
    (Term.prim_new_const {Thy = theory, Name = name} htype; thy)

fun add_fact th (seg : segment) =
    let val updator =
            if !Globals.interactive orelse get_allow_rebinds() orelse
               is_temp_binding (#1 th)
            then
              Symtab.update
            else Symtab.update_new
    in
      update_seg seg (U #facts (updator th (#facts seg))) $$
    end

fun add_ML_dep s (seg as {mldeps, ...} : segment) =
  update_seg seg (U #mldeps (HOLset.add(mldeps, s))) $$

type upddeltaty = {old:thminfo,new:thminfo,thm:thm}
fun upd_binding_p s f (seg as {facts,...}:segment) : (segment*upddeltaty) option=
    case Symtab.lookup facts s of
        NONE => NONE
      | SOME (th, i) =>
        let val new = f i
        in
          SOME (update_seg seg (U #facts (Symtab.update(s,(th, new)) facts)) $$,
                {old=i,new=new,thm=th})
        end

local fun plucky k tab =
          case Symtab.lookup tab k of
              NONE => NONE
            | SOME v => SOME(v,Symtab.delete k tab)
in
fun set_MLbind (s1,s2) (seg as {facts, ...} : segment) =

    case plucky s1 facts of
      NONE => (WARN "set_MLbind" (Lib.quote s1^" not found in current theory");
               seg)
    | SOME (data, f0) =>
      update_seg seg (U #facts (Symtab.update(s2,data) f0)) $$
end;

(*---------------------------------------------------------------------------
            Deleting from the segment
 ---------------------------------------------------------------------------*)

fun del_type (name,thyname) thy =
    (Type.prim_delete_type {Thy = thyname, Tyop = name}; thy)

(*---------------------------------------------------------------------------
        Remove a constant from the signature.
 ---------------------------------------------------------------------------*)

fun del_const (name,thyname) thy =
    (Term.prim_delete_const {Thy = thyname, Name = name} ; thy)

fun del_binding name (s as {facts,...} : segment) =
  update_seg s (U #facts (Symtab.delete_safe name facts)) $$;

(*---------------------------------------------------------------------------
   Clean out the segment. Note: this clears out the segment, and the
   signatures, but does not alter the theory graph. The segment will
   still be there, with its parents.
 ---------------------------------------------------------------------------*)

fun zap_segment s (_ : segment) =
    (Type.del_segment s; Term.del_segment s;
     fresh_segment)

(*---------------------------------------------------------------------------
       Wrappers for functions that alter the segment.
 ---------------------------------------------------------------------------*)

local
  fun inCT f arg = makeCT(f arg (theCT()))
  fun inCT' f arg = let val (seg',v) = f arg (theCT())
                    in
                      makeCT seg';
                      v
                    end
  open TheoryDelta
  fun add_factCT p = (inCT add_fact p;
                      call_hooks (TheoryDelta.NewBinding p))
in
  val add_typeCT        = inCT add_type
  val add_termCT        = inCT add_term
  fun add_axiomCT(r,ax,loc) =
      add_factCT(Nonce.dest r,(ax,{private=false,loc=loc,class=Axm}))
  fun add_defnCT(s,def,loc) =
      add_factCT(s, (def, {private=false,loc=loc,class=Def}))
  fun add_thmCT(s,th,v) = add_factCT(s, (th, v))
  val add_ML_dependency = inCT add_ML_dep

  fun delete_type n     = let val Thy = current_theory() in
                            inCT del_type (n,Thy);
                            call_hooks (DelTypeOp{Name = n, Thy = Thy})
                          end
  fun delete_const n    = let val Thy = current_theory() in
                            inCT del_const (n,Thy);
                            call_hooks (DelConstant{Name = n, Thy = Thy})
                          end

  fun delete_binding s  = (inCT del_binding s; call_hooks (DelBinding s))

  fun set_MLname s1 s2  = inCT set_MLbind (s1,s2)
  fun upd_binding s f   =
      let val deltadata = inCT' (fn f => fn seg =>
                                   case upd_binding_p s f seg of
                                       NONE => raise ERR
                                                     "upd_binding"
                                                     ("No such binding: "^s)
                                     | SOME v => v)
                                f
      in
        call_hooks(UpdBinding(s,deltadata))
      end


  val zapCT             = inCT zap_segment

end;

(*---------------------------------------------------------------------------*
 *            INSTALLING CONSTANTS IN THE CURRENT SEGMENT                    *
 *---------------------------------------------------------------------------*)

fun new_type (Name,Arity) =
  let val Thy = current_theory() in
    if Lexis.allowed_type_constant Name orelse
       not (!Globals.checking_type_names)
    then ()
    else WARN "new_type" (Lib.quote Name^" is not a standard type name");
    add_typeCT {name=Name, arity=Arity, theory = Thy};
    call_hooks (TheoryDelta.NewTypeOp {Name = Name, Thy = Thy})
  end

fun new_constant (Name,Ty) =
  let val Thy = current_theory() in
    if Lexis.allowed_term_constant Name orelse
       not (!Globals.checking_const_names)
    then ()
    else WARN "new_constant" (Lib.quote Name^" is not a standard constant name");
    add_termCT {name=Name, theory=Thy, htype=Ty};
    call_hooks (TheoryDelta.NewConstant {Name = Name, Thy = Thy})
  end

(*---------------------------------------------------------------------------
     Install constants in the current theory, as part of loading a
     previously built theory from disk.
 ---------------------------------------------------------------------------*)

fun install_type(s,a,thy)   = add_typeCT {name=s, arity=a, theory=thy};
fun install_const(s,ty,thy) = add_termCT {name=s, htype=ty, theory=thy}


(* ----------------------------------------------------------------------
    Is an object wellformed (current) wrt the symtab, i.e., have none
    of its constants been re-declared after it was built? This is
    handled by the kernelid type from KernelSig and the accompanying
    symbol table type. If a constant (term or tyop) is deleted
    outright, or replaced by a new one, all instances of the old
    constant are flagged as out-of-date (by adjusting the one
    appropriate reference underneath. Derived values like theorems are
    out-of-date if they refer to any out-of-date constants/tyops.

    When a new entry is made in the theory, it is checked to see if it is
    uptodate (else it is not added).

    When a theory is about to be exported it is also "scrubbed" clean of
    theorems that may have been out-dated by actions after they were first
    added; this is handled by the functions scrub and scrubCT below.
   ---------------------------------------------------------------------- *)

(* Registry of axioms from replayed theories. When theories are loaded via
   proof trace replay (--thmsrc=tr), axiom theorems retain their nonces in
   tags (unlike disk_thm which strips them). This registry allows
   uptodate_axioms to find those axioms even though they're not in theCT(). *)
local
  val replayed_axioms_slot :
        (string Nonce.t * term) list Context.Data.slot =
      Context.Data.new
        {name = "theory.replayed_axioms",
         empty = [],
         pp = fn _ => "<theory.replayed_axioms>"}
in
  fun replayed_axioms_of ctxt =
      Context.Data.get replayed_axioms_slot ctxt
  fun replayed_axioms () = replayed_axioms_of (Context.snapshot())
  val upd_replayed_axioms = Context.Data.modify replayed_axioms_slot
end

fun register_replayed_axiom th =
    case Tag.axioms_of (Thm.tag th) of
        [nonce] =>
          if not (HOLset.isEmpty (Thm.hypset th))
          then raise ERR "register_replayed_axiom" "theorem has hypotheses"
          else if Lib.mem nonce (map #1 (replayed_axioms ()))
          then raise ERR "register_replayed_axiom" "nonce already registered"
          else upd_replayed_axioms (fn xs => (nonce, Thm.concl th) :: xs)
      | [] => raise ERR "register_replayed_axiom" "no axiom nonce in tag"
      | _ => raise ERR "register_replayed_axiom" "multiple axiom nonces in tag"

fun uptodate_axioms [] = true
  | uptodate_axioms rlist =
    let
      fun get_axtag th = hd (Tag.axioms_of (tag th))
      val axs = map (fn (_,(th,_)) => (get_axtag th,concl th))
                    (thy_axioms(theCT()))
      val all_axs = axs @ replayed_axioms ()
    in
      (* tempting to call uptodate_thm here, but this would put us into a loop
         because axioms have themselves as tags, also unnecessary because
         axioms never have hypotheses (check type of new_axiom) *)
      Lib.all (uptodate_term o Lib.C Lib.assoc all_axs) rlist
    end handle HOL_ERR _ => false

fun uptodate_thm thm =
    List.all Term.uptodate_term (concl thm :: hyp thm) andalso
    uptodate_axioms (Tag.axioms_of (Thm.tag thm))



fun tabfilter P tab =
    Symtab.fold (fn nmv => fn A => if P nmv then Symtab.update nmv A else A)
                tab
                Symtab.empty
fun scrub_ax (s as {facts,...} : segment) =
   let fun check (nm, (th, i)) =
           #class i <> Axm orelse uptodate_term (Thm.concl th)
   in
      update_seg s (U #facts (tabfilter check facts)) $$
   end

fun scrub_thms (s as {facts,...}: segment) =
   let fun check (nm, (th, i)) = #class i = Axm orelse uptodate_thm th
   in
     update_seg s (U #facts (tabfilter check facts)) $$
   end

fun scrub () = makeCT (scrub_thms (scrub_ax (theCT())))

fun scrubCT() = (scrub(); theCT());


(*---------------------------------------------------------------------------*
 *   WRITING AXIOMS, DEFINITIONS, AND THEOREMS INTO THE CURRENT SEGMENT      *
 *---------------------------------------------------------------------------*)

fun format_name_message {pfx, name} =
    (if size pfx >= 20 then pfx
     else StringCvt.padRight #"_" 21 (pfx ^ " ")) ^ " " ^
    Lib.quote name ^ "\n"

fun oracle_string_of th  =
  let val tags = Lib.set_diff (fst (Tag.dest_tag (Thm.tag th))) ["DISK_THM"]
  in if List.null tags
        then NONE
      else if Lib.mem "cheat" tags then SOME "CHEAT"
      else if Lib.mem "fast_proof" tags then SOME "FAST-CHEAT"
      else SOME "ORACLE thm"
  end

val {get = get_save_thm_reporting, flag = save_thm_reporting, ...} =
    HOLFlags.create_trace(
      {group = "Theory", name = "save_thm_reporting"},
      {max = 2, initial = 1}
    )
local
  fun check_name tempok (fname,s) =
    if Lexis.ok_sml_identifier s andalso
       not (Lib.mem s ["ref", "true", "false", "::", "nil", "="]) orelse
       tempok andalso is_temp_binding s
      then ()
    else raise ERR fname ("Can't use name " ^ Lib.mlquote s ^
                          " as a theory-binding")
  fun DATED_ERR f bindname = ERR f (Lib.quote bindname^" is out-of-date!")
  fun mesg_str th =
    case oracle_string_of th
     of NONE => "theorem"
      | SOME str => str
  val msgOut = with_flag(MESG_to_string,Lib.I) HOL_MESG
  fun save_mesg s name =
      let val str = get_save_thm_reporting()
      in
        if str = 0 orelse !Globals.interactive andalso str < 2 then ()
        else if !Globals.interactive then
          msgOut ("Saved " ^ s ^ " " ^ Lib.quote name ^ "\n")
        else msgOut (format_name_message{pfx = "Saved " ^ s, name = name})
      end
in
  fun save_thm0 fnm fmsg (i as {private, loc}) (name, th) =
    let
      val th' = save_dep (current_theory()) th
    in
      check_name true (fnm, name)
      ; if uptodate_thm th' then
          add_thmCT (name, th', {private=private,loc=loc,class=Thm})
        else raise DATED_ERR fnm name
      ; save_mesg (fmsg th') name
      ; th'
    end
  val save_thm = save_thm0 "save_thm" mesg_str {private=false, loc = Unknown}
  val save_private_thm =
      save_thm0 "save_private_thm" (fn th => "private " ^ mesg_str th)
                {private=true, loc = Unknown}
  fun gen_save_thm{name,private,thm,loc} =
      save_thm0 "gen_save_thm" mesg_str {private=private, loc = loc} (name,thm)

  fun new_axiom0 fnm (name,tm,loc) =
    let
      val rname  = Nonce.mk name
      val axiom  = Thm.mk_axiom_thm (rname, tm)
      val axiom' = save_dep (current_theory()) axiom
    in
      check_name false (fnm,name)
      ; if uptodate_term tm then add_axiomCT (rname, axiom',loc)
        else raise DATED_ERR "new_axiom" name
      ; axiom'
    end
  fun new_axiom (name,tm) = new_axiom0 "new_axiom" (name,tm,Unknown)
  fun gen_new_axiom (name,tm,loc) = new_axiom0 "gen_new_axiom" (name,tm,loc)

  fun store_definition0 fnm (name, def, loc) =
    let
      val def' = save_dep (current_theory()) def
    in
      check_name true (fnm, name)
      ; uptodate_thm def' orelse raise DATED_ERR fnm name
      ; add_defnCT (name, def',loc)
      ; def'
    end
  fun store_definition(name,def) =
      store_definition0 "store_definition" (name,def,Unknown)
  fun gen_store_definition(name,def,loc) =
      store_definition0 "gen_store_definition" (name,def,loc)
end;

(*---------------------------------------------------------------------------*
 * Adding a new theory into the current theory graph.                        *
 *---------------------------------------------------------------------------*)

fun set_diff a b = filter (fn x => not (Lib.op_mem thyid_eq x b)) a;
fun node_set_eq S1 S2 = null(set_diff S1 S2) andalso null(set_diff S2 S1);

fun link_parents thy plist =
 let val node = make_thyid thy
     val parents = map make_thyid plist
 in
 if Lib.all Graph.isin parents
 then if Graph.isin node
      then if node_set_eq parents (Graph.parents_of node) then ()
           else (HOL_MESG
                  "link_parents: the theory has two unequal sets of parents";
                 raise ERR "link_parents" "")
      else Graph.add (node,parents)
 else let val baddies = Lib.filter (not o Graph.isin) parents
          val names = map thyid_to_string baddies
    in HOL_MESG (String.concat
        ["link_parents: the following parents of ",
         Lib.quote (thyid_name node),
         "\n  should already be in the theory graph (but aren't): ",
         String.concat (commafy names)]);
       raise ERR "link_parents" ""
    end
 end;

(* Theories loaded from disk get sealed kernel entries (see
   KernelSig.insert_sealed_type/_const); the result says whether every
   entry got its canonical epoch. *)
fun incorporate_types thy tys =
    List.foldl (fn ((s,a), ok) =>
                   Type.prim_load_type {Thy = thy, Tyop = s} a andalso ok)
               true tys

fun incorporate_consts thy consts =
    List.foldl (fn ((s,ty), ok) =>
                   Term.prim_load_const {Thy = thy, Name = s} ty andalso ok)
               true consts

(* ----------------------------------------------------------------------
    Theory data functions

    In addition to the data in the current segment, we want to track the data
    associated with all previous segments.  We do this with another reference
    variable (yuck).
   ---------------------------------------------------------------------- *)

structure LoadableThyData =
struct

  type t = UniversalType.t
  type shared_writemaps = {strings : string -> int, terms : term -> string}
  type shared_readmaps = shared_readmaps
  type 'a operations =
    {thydataty : string, pp : 'a -> string, merge : 'a * 'a -> 'a,
     terms : 'a -> term list, strings : 'a -> string list,
     read : shared_readmaps -> HOLsexp.t -> 'a option,
     write : shared_writemaps -> 'a -> HOLsexp.t}
  type DataOps = {merge : t * t -> t, pp : t -> string,
                  read : shared_readmaps -> HOLsexp.t -> t option,
                  write : shared_writemaps -> t -> HOLsexp.t,
                  terms : t -> term list, strings : t -> string list,
                  owns : t -> bool,
                  prepare : (unit ref *
                    (shared_readmaps -> HOLsexp.t -> t option)) option}
  local
    val allthydata_slot : ThyDataMap Symtab.table Context.Data.slot =
        Context.Data.new {name = "theory.allthydata",
                          empty = Symtab.empty,
                          pp = fn _ => "<allthydata>"}
    val dataops_slot : DataOps Symtab.table Context.Data.slot =
        Context.Data.new {name = "theory.dataops",
                          empty = Symtab.empty,
                          pp = fn _ => "<dataops>"}
  in
    fun allthydata_of ctxt = Context.Data.get allthydata_slot ctxt
    fun allthydata () = allthydata_of (Context.snapshot())
    val upd_allthydata = Context.Data.modify allthydata_slot
    fun dataops_of ctxt = Context.Data.get dataops_slot ctxt
    fun dataops () = dataops_of (Context.snapshot())
    val upd_dataops = Context.Data.modify dataops_slot
  end

  val base_preparers : unit ref Symtab.table option ref = ref NONE
  fun fix_preparers () =
      if Option.isSome (!base_preparers) then ()
      else
        let
          fun add (name, {prepare, ...} : DataOps) tab =
              case prepare of
                  NONE => tab
                | SOME (id, _) => Symtab.update (name, id) tab
        in
          base_preparers := SOME (Symtab.fold add (dataops()) Symtab.empty)
        end

  fun prepare_entry ty maps data =
      case !base_preparers of
          NONE => NONE
        | SOME base =>
          case Symtab.lookup base ty of
              NONE => NONE
            | SOME id =>
              case Symtab.lookup (dataops()) ty of
                  SOME {prepare = SOME (id', read), ...} =>
                  if id = id' then read maps data else NONE
                | _ => NONE

  fun segment_data {thy,thydataty} = let
    val {thydata,...} = theCT()
    fun check_map m =
        case Symtab.lookup m thydataty of
          NONE => NONE
        | SOME (Loaded value) => SOME value
        | SOME (Pending _) => raise ERR "segment_data"
                                        "Can't interpret pending loads"
  in
    if Thm.getCT() = SOME thy then
      (DPRINT
         (fn _ => "segment_data for " ^ thydataty ^
                  " coming from current_theory\n");
       check_map thydata)
    else
      case Symtab.lookup (allthydata()) thy of
        NONE => NONE
      | SOME dmap => check_map dmap
  end

  fun segment_data_string (arg as {thy,thydataty}) =
      case Symtab.lookup (dataops()) thydataty of
          SOME {pp,...} => Option.map pp (segment_data arg)
        | NONE => raise Fail ("No pp-fn for "^thydataty)
  val sexp_string_dbg = HOLPP.pp_to_string 75 HOLsexp.printer

  fun write_data_update {thydataty,data} =
      case Symtab.lookup (dataops()) thydataty of
        NONE => raise ERR "write_data_update"
                          ("No operations defined for "^thydataty)
      | SOME {merge,pp,...} => let
          val (s as {thydata,...}) = theCT()
          fun updatemap inmap = let
            val newdata =
                case Symtab.lookup inmap thydataty of
                  NONE => Loaded data
                | SOME (Loaded t) => Loaded (merge(t, data))
                | SOME (Pending ds) =>
                    raise Fail "write_data_update invariant failure"
            val _ = DPRINT
                      (fn () =>
                          let
                            val newdata_s =
                                case newdata of
                                    Loaded t => pp t
                                  | Pending ds =>
                                    "Pending[" ^
                                    String.concatWith ", " (
                                      List.map (sexp_string_dbg o fst) ds
                                    ) ^ "]"
                          in
                            "write_data_update/" ^ thydataty ^ ": writing " ^
                            newdata_s ^ "\n"
                          end)
          in
            Symtab.update (thydataty, newdata) inmap
          end
        in
          makeCT (update_seg s (U #thydata (updatemap thydata)) $$)
        end

  fun set_theory_data {thydataty,data} =
      case Symtab.lookup (dataops()) thydataty of
        NONE => raise ERR "set_theory_data"
                          ("No operations defined for "^thydataty)
      | SOME{pp,...} => let
          val (s as {thydata,...}) = theCT()
        in
          DPRINT (fn _ => "Updating "^thydataty^" in segment with value " ^
                          pp data ^ "\n");
          makeCT
            (update_seg s
                        (U #thydata
                           (Symtab.update (thydataty, Loaded data) thydata))
                        $$)
        end

  fun temp_prepared_update prepared {thy,thydataty,data,shared_readmaps} =
      let
        val (s as {thydata, ...}) = theCT()
        fun updatemap inmap = let
          val baddecode = ERR "temp_encoded_update"
                          ("Bad decode for "^thydataty^" (" ^
                           sexp_string_dbg data ^ ")" )
          fun decode ({read, owns, ...} : DataOps) =
              let
                fun from_disk () =
                    valOf (read shared_readmaps data)
                    handle Option => raise baddecode
              in
                case prepared of
                    SOME v => if owns v then v else from_disk ()
                  | NONE => from_disk ()
              end
          val newdata =
              case (Symtab.lookup inmap thydataty,
                    Symtab.lookup (dataops()) thydataty) of
                  (NONE, NONE) => Pending [(data,shared_readmaps)]
                | (NONE, SOME ops) => Loaded (decode ops)
                | (SOME (Loaded t), NONE) =>
                  raise Fail "temp_encoded_update invariant failure 1"
                | (SOME (Loaded t), SOME (ops as {merge,...})) =>
                  Loaded (merge(t, decode ops))
                | (SOME (Pending ds), NONE) =>
                    Pending ((data,shared_readmaps)::ds)
                | (SOME (Pending _), SOME _) =>
                  raise Fail "temp_encoded_update invariant failure 2"
        in
          Symtab.update (thydataty, newdata) inmap
        end
  in
    if Thm.getCT() = SOME thy then
      makeCT (update_seg s (U #thydata (updatemap thydata)) $$)
    else let
      val newsubmap =
          case Symtab.lookup (allthydata()) thy of
              NONE => updatemap empty_datamap
            | SOME dm => updatemap dm
    in
      upd_allthydata (Symtab.update (thy, newsubmap))
    end
  end

fun temp_encoded_update args = temp_prepared_update NONE args

fun update_pending (m,r) thydataty = let
  fun update1 inmap =
      case Symtab.lookup inmap thydataty of
        NONE => inmap
      | SOME (Loaded t) =>
          raise ERR "LoadableThyData.new"
                    ("Theory data name " ^ Lib.quote thydataty ^
                     " already in use.")
      | SOME (Pending []) => raise Fail "update_pending invariant failure 2"
      | SOME (Pending (ds as (_ :: _))) => let
          fun foldthis ((d,tmrd),acc) = m(acc, valOf (r tmrd d))
          val ds' = List.rev ds
          val (d1,tmrd1) = hd ds'
        in
          Symtab.update (thydataty,
                         Loaded (List.foldl foldthis
                                   (valOf (r tmrd1 d1)) (tl ds'))) inmap
        end
  fun foldthis (k,v) acc = Symtab.update (k, update1 v) acc
  val _ = upd_allthydata (fn m => Symtab.fold foldthis m Symtab.empty)
  val (seg as {thydata,...}) = theCT()
in
  makeCT (update_seg seg (U #thydata (update1 thydata)) $$)
end

fun 'a register prepare {thydataty, merge, read, write, terms, strings, pp} =
let
  val (mk : 'a -> t, dest) = UniversalType.embed ()
  fun vdest t = valOf (dest t)
  fun merge' (t1, t2) = mk(merge(vdest t1, vdest t2))
  fun read' shrmaps s = Option.map mk (read shrmaps s)
  fun write' shwmaps t = write shwmaps (vdest t)
  fun terms' t = terms (vdest t)
  fun strings' t = strings (vdest t)
  fun pp' t = pp (vdest t)
  val prepare' =
      Option.map (fn f => (ref (), fn maps => Option.map mk o f maps)) prepare
in
  update_pending (merge',read') thydataty;
  upd_dataops (Symtab.update
                 (thydataty,
                  {merge=merge', read=read', write=write',
                   terms=terms', pp=pp', strings=strings',
                   owns=Option.isSome o dest, prepare=prepare'}));
  (mk,dest)
end

fun new ops = register NONE ops
fun new_preparable prepare ops = register (SOME prepare) ops


end (* struct *)



(*---------------------------------------------------------------------------*
 *         PRINTING THEORIES OUT AS ML STRUCTURES AND SIGNATURES.            *
 *---------------------------------------------------------------------------*)

fun theory_out p ostrm =
 let
 in
   PP.prettyPrint ((fn s => TextIO.output(ostrm,s)), 75) p
     handle e => (Portable.close_out ostrm; raise e);
   TextIO.closeOut ostrm
 end;

(*---------------------------------------------------------------------------
    We always export the theory, except if it is the initial theory (named
    "scratch") and the initial theory is empty. If the initial theory is
    *not* empty, i.e., the user made some definitions, or stored some
    theorems or whatnot, then the initial theory will be exported.
 ----------------------------------------------------------------------------*)

fun total_cpu {usr,sys} = Time.+(usr,sys)
val new_theory_time = ref (total_cpu (Timer.checkCPUTimer Globals.hol_clock))

val {get = report_times, flag = report_thy_times, ...} =
    HOLFlags.create_btrace(
      {group = "Theory", name = "report_thy_times"},
      true
    )

local
  val mesg = Lib.with_flag(Feedback.MESG_to_string, Lib.I) HOL_MESG
  fun rel_to_holdir d = let
    val h = Systeml.HOLDIR
  in
    if d = h then ""
    else if String.isPrefix (h ^ "/") d then
      String.extract (d, size h + 1, NONE)
    else d
  end
  fun thy_log_key thyname =
    case rel_to_holdir (FileSys.getDir()) of
      "" => thyname
    | rel => rel ^ "/" ^ thyname
  fun maybe_log_time_to_disk thyname timestr = let
    open FileSys
    val filename_opt = let
      val build = Systeml.build_log_file
      val currentdir = Systeml.make_log_file
    in
      List.find (fn s => access(s, [A_WRITE])) [build, currentdir]
    end
  in
    case filename_opt of
      SOME s => let
        val fs = TextIO.openAppend s
      in
        TextIO.output(fs, thy_log_key thyname ^ " " ^ timestr ^ "\n");
        TextIO.closeOut fs
      end
    | NONE => ()
  end
  (* Atomic temp+rename used below when exporting a theory: writes go to
     <path>.<sfx>.tmp (alongside the eventual file in .hol/objs/), and
     the rename into place only happens once every output has been
     written.  Without this, killing the build mid-export could leave
     0-byte fooTheory.{sig,sml} files that Holmake mistook for up-to-date
     outputs.  Portable.unique_tmp_suffix keeps the temp filename unique
     across concurrent Holmake processes, which can both end up
     rebuilding the same theory when sharing a dependency. *)
  type tempstrm = {final : string, tmp : string,
                   ostrm : TextIO.outstream}
  fun open_temp logical_path : tempstrm =
    let
      val sfx = "." ^ Portable.unique_tmp_suffix () ^ ".tmp"
      val (final, tmp) =
          case HFS_NameMunge.HOLtoFS logical_path of
              NONE => (logical_path, logical_path ^ sfx)
            | SOME {fullfile, dir} =>
                (HOLFS_dtype.createDirIfNecessary dir;
                 (fullfile, fullfile ^ sfx))
    in
      {final = final, tmp = tmp, ostrm = TextIO.openOut tmp}
    end
  fun commit_temp ({final, tmp, ostrm = _} : tempstrm) =
    OS.FileSys.rename {old = tmp, new = final}
    handle OS.SysErr _ =>
      (OS.FileSys.remove final handle _ => ();
       OS.FileSys.rename {old = tmp, new = final})
  fun abort_temp ({tmp, ostrm, final = _} : tempstrm) =
    (TextIO.closeOut ostrm handle _ => ();
     OS.FileSys.remove tmp handle _ => ())
  val anonymous_thms = ref (0,[])
  val export_proof_counter = ref 0
in
fun add_anonymous_thm th = let
  val (n,ls) = !anonymous_thms
  val () = anonymous_thms := (n+1,th::ls)
in n end

fun export_proof (name, th) = let
  val thyname = current_theory ()
  val file = HFS_NameMunge.product_file
               (concat [thyname, "Theory.", name, ".tr.gz"])
in
  Tracing.export_proof {file = file, tag = Thm.SavedName name} th
end

val {get = inc_html, flag = include_html_docs, ...} =
    HOLFlags.create_btrace (
      {group = "TheoryPP", name = "include_html_docs"},
      true
    )

fun export_proof_anon th = let
  val n = !export_proof_counter
  val () = export_proof_counter := n + 1
  val thyname = current_theory ()
  val file = HFS_NameMunge.product_file
               (concat [thyname, "Theory._anon", Int.toString n, ".tr.gz"])
in
  Tracing.export_proof {file = file, tag = Thm.SavedAnon n} th
end
fun export_theory_return_hash () = let
  val thyname = current_theory()
  val _ = hooks_or_abort (TheoryDelta.ExportTheory thyname)
  val {facts,thydata,mldeps,...} = scrubCT()
  fun foldthis (nm, (thm, info)) A =
      if is_temp_binding nm then A else (nm,thm,info)::A
  val all_thms = Symtab.fold foldthis facts []
  val concat = String.concat
  val name = thyname^"Theory"
  val parent_names = map thyid_name (Graph.fringe())
  val sigthry = {name = thyname,
                 parents = parent_names,
                 all_thms = all_thms}
  fun parent_doc_url pname =
      case metadata_lookup pname of
          NONE => NONE
        | SOME {path = parent_dat, ...} =>
          let val parent_src = OS.Path.dir parent_dat
              val target =
                  OS.Path.concat(HFS_NameMunge.docsdir_for parent_src,
                                 pname ^ "Theory.html")
              val curr_docs =
                  HFS_NameMunge.docsdir_for (OS.FileSys.getDir())
          in
              SOME (OS.Path.mkRelative {path = target, relativeTo = curr_docs})
              handle OS.Path.Path => SOME (pname ^ "Theory.html")
          end
  val docthry =
      {name = thyname,
       parents =
         List.mapPartial
           (fn p => Option.map (fn url => {name = p, url = url})
                               (parent_doc_url p))
           parent_names,
       types = thy_types thyname,
       constants = Lib.mapfilter Term.dest_const (thy_constants thyname),
       all_thms = all_thms}
  fun mungethydata dmap = let
    fun foldthis (k,v) (acc as (strlist,tmlist,dict)) =
        case v of
          Loaded t =>
          let
            val {write,terms,strings,...} =
                case Symtab.lookup (LoadableThyData.dataops()) k of
                    SOME ops => ops
                  | NONE => raise ERR "export_theory"
                              ("Couldn't find thydata ops for "^k)
          in
            (strings t @ strlist,
             terms t @ tmlist,
             Symtab.update (k, fn wrtm => write wrtm t) dict)
          end
        | _ => acc
  in
    Symtab.fold foldthis dmap ([], [], Symtab.empty)
  end
  val structthry =
      {theory = thyname,
       parents = map dest_thyid (Graph.fringe()),
       types = thy_types thyname,
       constants = Lib.mapfilter Term.dest_const (thy_constants thyname),
       all_thms = all_thms,
       thydata = mungethydata thydata,
       mldeps = HOLset.listItems mldeps}
  fun filtP s = not (Lexis.ok_sml_identifier s) andalso
                not (is_temp_binding s)
 in
   case filter filtP (map #1 all_thms) of
     [] =>
     (let fun thypath ext = concat["./",name,ext]
          val datfile_t  = open_temp(thypath ".dat")
          val sigfile_t  = open_temp(thypath ".sig")
          val smlfile_t  = open_temp(thypath ".sml")
          val temps      = [datfile_t, sigfile_t, smlfile_t]
          fun cleanup () = List.app abort_temp temps
      in
        (let
           val time_now = total_cpu (Timer.checkCPUTimer Globals.hol_clock)
           val time_since = Time.-(time_now, !new_theory_time)
           val tstr = Lib.time_to_string time_since
           val () = mesg ("Exporting theory "^Lib.quote thyname^" ... ");
           val () = anonymous_thms := (0,[])
           val () = theory_out (TheoryPP.pp_thydata structthry)
                               (#ostrm datfile_t);
           val hash = SHA1.sha1_file {filename = #tmp datfile_t}
         in
           theory_out (TheoryPP.pp_sig sigthry) (#ostrm sigfile_t);
           theory_out (TheoryPP.pp_struct hash structthry) (#ostrm smlfile_t);
           if inc_html() then
             let val docsdir =
                     HFS_NameMunge.docsdir_for (OS.FileSys.getDir())
                 val () = HOLFS_dtype.createDirIfNecessary docsdir
                 val sigdoc_strm =
                     Portable.open_out
                       (OS.Path.concat(docsdir, name ^ ".html"))
                 val script_path =
                     OS.Path.concat(OS.FileSys.getDir(), thyname ^ "Script.sml")
                 val script_html_path =
                     OS.Path.concat(docsdir, thyname ^ "Script.html")
             in
               (TheoryPP.print_doc_html
                   {pp_thm = !pp_thm, pp_type = !pp_type}
                   docthry sigdoc_strm
                  handle e => (Portable.close_out sigdoc_strm; raise e);
                Portable.close_out sigdoc_strm);
               if OS.FileSys.access(script_path, [OS.FileSys.A_READ]) then
                 TheoryPP.write_script_html
                   {script_path = script_path, out_path = script_html_path}
                 handle e =>
                   (mesg ("\nFailed to mirror " ^ thyname ^ "Script.sml: " ^
                          General.exnMessage e ^ "\n"))
               else ()
             end
           else ();
           (case !TraceMode.mode of
              TraceMode.TraceAndExport =>
                Tracing.trace_theory name {
                  theory    = thyname,
                  parents   = #parents structthry,
                  types     = #types structthry,
                  constants = #constants structthry,
                  all_thms  = all_thms,
                  anon_thms = rev(#2(!anonymous_thms)),
                  mldeps    = #mldeps structthry }
            | _ => ());
           List.app commit_temp temps;
           Thm.mark_sealed thyname;
           Tracing.record_signature {theory=thyname, hash=hash};
           mesg "done.\n";
           if report_times() then
             (mesg ("Theory "^Lib.quote thyname^" took "^ tstr ^
                    " to build\n");
              maybe_log_time_to_disk thyname (Time.toString time_since))
           else ();
           hash
         end
         handle e => (cleanup ();
                      Lib.say "\nFailure while writing theory!\n"; raise e))
      end)

   | badnames =>
     (HOL_MESG
        (String.concat
           ["\nThe following ML binding names in the theory to be exported:\n",
            String.concat (Lib.commafy (map Lib.quote badnames)),
            "\n are not acceptable ML identifiers.\n",
            "   Use `set_MLname <bad> <good>' to change each name."]);
        raise ERR "export_theory" "bad binding names")
end
fun export_theory () =
  if !Globals.interactive then () else ignore (export_theory_return_hash ())
end;


(* ----------------------------------------------------------------------
    "on load" stuff
   ---------------------------------------------------------------------- *)

fun load_complete thyname =
    (Thm.mark_sealed thyname;
     call_hooks (TheoryDelta.TheoryLoaded thyname))


(* ----------------------------------------------------------------------
     Allocate a new theory segment over an existing one. After
     that, initialize any registered packages. A package registers
     with a call to "register_hook".
    ---------------------------------------------------------------------- *)

fun new_theory str =
    if not(Lexis.ok_identifier str) then
      raise ERR "new_theory"
                ("proposed theory name "^Lib.quote str^" is not an identifier")
    else if Portable.mem str reserved_names then
      raise ERR "new_theory"
            ("proposed theory name "^Lib.quote str^
             " is not permitted as a theory name.")
    else let
        val prev = Thm.getCT()
        val tdelta = TheoryDelta.NewTheory{oldseg=prev,newseg=str}
        fun mk_thy () = (HOL_MESG ("Created theory "^Lib.quote str);
                         makeCT fresh_segment;
                         Thm.setCT str;
                         call_hooks tdelta)
        val _ =
            new_theory_time := total_cpu (Timer.checkCPUTimer Globals.hol_clock)
      in
        case prev of
            NONE => mk_thy ()
          | SOME thyname =>
            if str=thyname then
              (HOL_MESG("Restarting theory "^Lib.quote str);
               zapCT str;
               Thm.setCT str;
               call_hooks tdelta)
            else if mem str (ancestry thyname) then
              raise ERR"new_theory" ("theory: "^Lib.quote str^" already exists.")
            else if thyname="scratch" andalso empty_segment (theCT()) then
              mk_thy()
            else if !Globals.interactive then
              (* `export_theory` is a no-op in an interactive session
                 (above), so the implicit export below would be the only
                 thing such a session writes to disk, and its `Graph.add`
                 would make the abandoned segment an ancestor -- coming
                 back to its name would then raise "already exists".
                 Worse, exporting seals the name in
                 `KernelSig.sealed_ref`, which sits outside `Context` by
                 design, so no snapshot restore can recover it.  An
                 editor re-running a script's header after the name
                 changed must be able to change it back.  Discard the
                 abandoned segment instead.  `thyname` is the current
                 theory, and a sealed theory can never be current, so
                 `zapCT`'s del_segment cannot trip the sealed guard. *)
              (if empty_segment (theCT()) then ()
               else HOL_MESG ("Discarding theory "^Lib.quote thyname);
               zapCT thyname;
               mk_thy ())
            else let
              val hash = export_theory_return_hash ();
              val thid = make_thyid(thyname, hash);
              val () = Graph.add (thid, Graph.fringe())
            in
               mk_thy ()
            end
      end


(* ----------------------------------------------------------------------
    Function f tries to extend current theory. If that fails then
    revert to previous state.

    We do not (yet) track changes to the state used by any hooks, though the
    hooks should see the changes adding and removing things from the
    "signature".
   ---------------------------------------------------------------------- *)

fun try_theory_extension f x =
  let open Term
      val tnames1 = map fst (types"-")
      val cnames1 = map (fst o dest_const) (constants"-")
      fun revert _ =
        let val tnames2 = map fst (types"-")
            val cnames2 = map (fst o dest_const) (constants"-")
            val new_tnames = Lib.set_diff tnames2 tnames1
            val new_cnames = Lib.set_diff cnames2 cnames1
        in map delete_type new_tnames;
           map delete_const new_cnames;
           scrub()
        end
  in
    f x handle e => (revert(); raise e)
  end;

structure Definition =
struct
(* ----------------------------------------------------------------------
   DESCRIPTION   : Principles of type definition, constant specification
                   and constant definition. Almost the same as in hol88,
                   except that parsing status is not dealt with by the
                   functions in this module (at this stage, the parser
                   hasn't been compiled yet). A further difference is
                   the principle of constant definition is not derived
                   from constant specification, as in hol88. The
                   principle of definition has also been changed to be
                   simpler than that of hol88.

   AUTHOR        : (c) Mike Gordon, University of Cambridge
   TRANSLATOR    : Konrad Slind, University of Calgary
   DATE          : September 11, 1991  -- translated
   DATE          : October 1, 2000     -- union of previous 3 modules
   ---------------------------------------------------------------------- *)

val ERR       = mk_HOL_ERR "Definition";
val TYDEF_ERR = ERR "new_type_definition"
val DEF_ERR   = ERR "new_definition"
val SPEC_ERR  = ERR "new_specification";

val TYDEF_FORM_ERR = TYDEF_ERR "expected a theorem of the form \"?x. P x\"";
val DEF_FORM_ERR   = DEF_ERR   "expected a term of the form \"v = M\"";

(*---------------------------------------------------------------------------
      Misc. utilities. There are some local definitions of syntax
      operations, since we delay defining all the basic formula
      operations until after boolTheory is built.
 ---------------------------------------------------------------------------*)

fun mk_exists (absrec as (Bvar,_)) =
  mk_comb(mk_thy_const{Name="?",Thy="bool", Ty= (type_of Bvar-->bool)-->bool},
          mk_abs absrec)

fun dest_exists M =
 let val (Rator,Rand) = with_exn dest_comb M (TYDEF_ERR"dest_exists")
 in case total dest_thy_const Rator
     of SOME{Name="?",Thy="bool",...} => dest_abs Rand
      | otherwise => raise TYDEF_ERR"dest_exists"
 end

fun nstrip_exists 0 t = ([],t)
  | nstrip_exists n t =
     let val (Bvar, Body) = dest_exists t
         val (l,t'') = nstrip_exists (n-1) Body
     in (Bvar::l, t'')
     end;

fun mk_eq (lhs,rhs) =
 let val ty = type_of lhs
     val eq = mk_thy_const{Name="=",Thy="min",Ty=ty-->ty-->bool}
 in list_mk_comb(eq,[lhs,rhs])
 end;

fun dest_eq M =
  let val (Rator,r) = dest_comb M
      val (eq,l) = dest_comb Rator
  in case dest_thy_const eq
      of {Name="=",Thy="min",...} => (l,r)
       | _ => raise ERR "dest_eq" "not an equality"
  end;

fun check_null_hyp th f =
  if null(Thm.hyp th) then ()
  else raise f "theorem must have no assumptions";

fun check_free_vars tm f =
  case free_vars tm
   of [] => ()
    | V  => raise f (String.concat
            ("Free variables in rhs of definition: "
             :: commafy (map (Lib.quote o fst o dest_var) V)));

fun check_tyvars body_tyvars ty f =
 case Lib.set_diff body_tyvars (type_vars ty)
  of [] => ()
   | extras =>
      raise f (String.concat
         ("Unbound type variable(s) in definition: "
           :: commafy (map (Lib.quote o dest_vartype) extras)));

val new_definition_hook = ref
    ((fn tm => ([], tm)),
     (fn (V,th) =>
       if null V then th
       else raise ERR "new_definition" "bare post-processing phase"));

fun okChar c = Char.isGraph c andalso c <> #"(" andalso c <> #")"

fun check_name princ_name name =
  if CharVector.all okChar name then true
  else raise ERR
             princ_name
             ("Entity name >"^name^"< includes non-printable/bad character")

(*---------------------------------------------------------------------------*)
(*                DEFINITION PRINCIPLES                                      *)
(*---------------------------------------------------------------------------*)

(* new_type_definition *)
fun located_new_type_definition0 fnm (loc,name,thm) = let
  val Thy = current_theory()
  val _ = is_temp_binding name orelse check_name fnm name
  val tydef = Thm.prim_type_definition(name, thm)
 in
   store_and_announce
     (fn () => gen_store_definition (name^"_TY_DEF", tydef,loc))
     [TheoryDelta.NewTypeOp{Name = name, Thy = Thy}]
 end
 handle e => raise (wrap_exn "Theory.Definition" fnm e);

fun located_new_type_definition {loc,name,witness} =
    located_new_type_definition0 "located_new_type_definition"
                                 (loc,name,witness)
fun new_type_definition (name,witness) =
    located_new_type_definition0 "new_type_definition" (Unknown,name,witness)

(* gen_new_specification *)
fun located_gen_new_specification0 fnm (loc, name, th) = let
  val thy = current_theory()
  val (cnames,def) = Thm.gen_prim_specification th
 in
  store_and_announce
    (fn () => gen_store_definition (name, def,loc))
    (map (fn s => TheoryDelta.NewConstant{Name=s, Thy=thy}) cnames)
 end
 handle e => raise (wrap_exn "Definition" fnm e);

fun located_gen_new_specification {loc,name,witness} =
    located_gen_new_specification0
      "located_gen_new_specification"
      (loc,name,witness)

fun gen_new_specification (s,thm) =
    located_gen_new_specification0 "gen_new_specification" (Unknown,s,thm)

(* new specification *)
fun located_new_specification0 fnm {name, constnames=cnames, witness=th,loc} =
    let
      val thy   = current_theory()
      val _     = is_temp_binding name orelse
                  List.all (check_name fnm) cnames
      val def   = Thm.prim_specification cnames th
    in
      store_and_announce
        (fn () => gen_store_definition (name, def,loc))
        (map (fn s => TheoryDelta.NewConstant{Name=s, Thy = thy}) cnames)
    end
    handle e => raise (wrap_exn "Definition" fnm e);
val located_new_specification =
    located_new_specification0 "located_new_specification0"
fun new_specification(n,cnames,th) =
    located_new_specification0 "new_specification"
                               {loc = Unknown, constnames = cnames,
                                witness = th, name = n}

(* new definition *)
fun located_new_definition0 fnm {name,def=M,loc} =
 let val (dest,post) = !new_definition_hook
     val (V,eq)      = dest M
     val (nm, _)     = eq |> dest_eq |> #1 |> dest_var
                          handle HOL_ERR _ =>
                                 raise ERR ("Definition." ^ fnm)
                                       "Definition not an equality"
     val _           = is_temp_binding name orelse check_name fnm nm
     val Thy         = current_theory()
     val (cn,def_th) = Thm.gen_prim_specification (Thm.ASSUME eq)
     val Name        = case cn of [Name] => Name | _ => raise Match
 in
   store_and_announce
     (fn () => gen_store_definition (name, post(V,def_th),loc))
     [TheoryDelta.NewConstant{Name=Name, Thy=Thy}]
 end
 handle e => raise wrap_exn "Definition" fnm e
;

val located_new_definition =
    located_new_definition0 "located_new_definition"

fun new_definition(n,def_t) =
    located_new_definition0 "new_definition" {loc=Unknown,def=def_t,name=n}

end (* Definition struct *)

end (* Theory *)
