(*===========================================================================*)
(* FILE          : simpLib.sml                                            *)
(* DESCRIPTION   : A programmable, contextual, conditional simplifier        *)
(*                                                                           *)
(* AUTHOR        : Donald Syme                                               *)
(*                 Based loosely on original HOL rewriting by                *)
(*                 Larry Paulson et al,                                      *)
(*                 and not-so-loosely on the Isabelle simplifier.            *)
(*===========================================================================*)

structure simpLib :> simpLib =
struct

infix oo;

open HolKernel boolLib liteLib Trace Cond_rewr Travrules Traverse Ho_Net

structure Set = Binaryset

type thname = KernelSig.kernelname

val source_token = Portable.make_counter {init=1, inc=1}
type 'a source_slot = {item : 'a, token : int}
fun source_slot item = {item=item, token=source_token ()}
type source_origin =
  {event : int, slot : int, component : int, conjunct : int}
datatype rewrite_source = RewriteSource of
  {origin : source_origin, rewrite : thname option * thm,
   bound : (int ref * int) option}

fun source_rewrite (RewriteSource {rewrite,...}) = rewrite

fun rewrite_source_compare
      (RewriteSource {origin=a,...},RewriteSource {origin=b,...}) =
  case Int.compare (#event a,#event b) of
      EQUAL =>
        (case Int.compare (#slot a,#slot b) of
             EQUAL =>
               (case Int.compare (#component a,#component b) of
                    EQUAL => Int.compare (#conjunct a,#conjunct b)
                  | order => order)
           | order => order)
    | order => order

fun same_rewrite_source
      (s1 as RewriteSource {origin=o1,rewrite=(n1,t1),bound=b1},
       s2 as RewriteSource {origin=o2,rewrite=(n2,t2),bound=b2}) =
  Portable.pointer_eq (s1,s2) orelse
  (o1 = o2 andalso n1 = n2 andalso
   (Portable.pointer_eq (t1,t2) orelse
    (aconv (concl t1) (concl t2) andalso HOLset.equal (hypset t1, hypset t2)))
   andalso Option.map #2 b1 = Option.map #2 b2)

fun source_event (RewriteSource {origin,...}) = #event origin
fun source_is_bounded (RewriteSource {bound,...}) = Option.isSome bound

fun source_index include_source sources =
  List.foldl
    (fn (source,index) =>
      if include_source source then Binarymap.insert (index,source,source)
      else index)
    (Binarymap.mkDict rewrite_source_compare) sources

(* Whether a list has at least [n] elements, without measuring all of it. *)
fun at_least 0 _ = true
  | at_least _ [] = false
  | at_least n (_::rest) = at_least (n - 1) rest

(* Test the ratio without measuring either list in full. *)
fun at_least_four_per [] _ = true
  | at_least_four_per (_::xs) (_::_::_::_::ys) =
      at_least_four_per xs ys
  | at_least_four_per _ _ = false

(* A sparse query index requires one additional group of four sources. *)
fun sparse_source_queries queries (_::_::_::_::sources) =
      at_least_four_per queries sources
  | sparse_source_queries _ _ = false

(* Lookups select the last source-list entry at each origin, then check
   its statement. Sparse lookups index only requested origins. Report
   completeness so replay can reuse a dense index for surviving controls. *)
fun queried_source_index queries sources =
  if not (at_least 4 queries) then
    let
      fun origin (RewriteSource {origin,...}) = origin
      val wanted = map origin queries
      val index = source_index
        (fn source => Lib.mem (origin source) wanted) sources
    in (index,false) end
  else if sparse_source_queries queries sources then
    let
      val wanted = Binaryset.addList
        (Binaryset.empty rewrite_source_compare,queries)
      val index = source_index
        (fn source => Binaryset.member (wanted,source)) sources
    in (index,false) end
  else (source_index (K true) sources,true)

fun grouped_by compare key items =
  let
    fun add (item,groups) =
      let
        val k = key item
        val previous = Option.getOpt (Binarymap.peek (groups,k),[])
      in Binarymap.insert (groups,k,item::previous) end
  in List.foldr add (Binarymap.mkDict compare) items end

fun group_items groups key =
  Option.getOpt (Binarymap.peek (groups,key),[])

(* Match within each origin bucket because replay can change a statement
   without changing its origin. *)
fun source_finder sources query_key queries =
  case (sources,queries) of
      (_::_::_::_,_::_::_::_::_) =>
        let
          val matching_origins =
            if at_least_four_per sources queries then sources
            else
              let
                val wanted = Binaryset.addList
                  (Binaryset.empty rewrite_source_compare,map query_key queries)
              in
                List.filter (fn source => Binaryset.member (wanted,source))
                  sources
              end
          val groups = grouped_by rewrite_source_compare I matching_origins
        in fn wanted =>
          List.find (fn other => same_rewrite_source (wanted,other))
            (group_items groups wanted)
        end
    | _ => fn wanted =>
        List.find (fn other => same_rewrite_source (wanted,other)) sources

local open markerTheory in end;

fun ERR x      = STRUCT_ERR "simpLib" x ;
fun WRAP_ERR x = STRUCT_WRAP "simpLib" x;

fun f oo g = fn x => flatten (map f (g x));

(*---------------------------------------------------------------------------*)
(* Representation of conversions manipulated by the simplifier.              *)
(*---------------------------------------------------------------------------*)


type convdata = {name  : string,
                 key   : (term list * term) option,
                 trace : int,
                 conv  : (term list -> term -> thm) -> term list -> conv};
(* NONE must reach each native candidate intact: a preceding failing
   user conversion can change Cond_rewr.stack_limit in the same net lookup. *)
type reducer_ctxt =
  {solver : term list -> term -> thm,
   stack : term list,
   cond_depth : int option,
   term_ord : term * term -> order}
type contextual_convdata =
  {name : string,
   key : (term list * term) option,
   trace : int,
   conv : reducer_ctxt -> conv}
type tagged_convdata =
  {thypart : string option, cd : contextual_convdata,
   legacy : (term list -> term -> thm) -> term list -> conv,
   source : (thname option * thm) option,
   prepared : Cond_rewr.prepared option,
   bound : (int ref * int) option}

(* slot_local means each bounded result uses its own slot's fresh input
   counter. Different slots then cannot share a counter. *)
type prepared_native =
  {rules : (tagged_convdata * rewrite_source) list, slot_local : bool}

fun lift_convdata {name,key,trace,conv} : contextual_convdata =
  {name=name, key=key, trace=trace,
   conv=fn {solver,stack,...} => conv solver stack}
fun opttheory NONE s = s | opttheory (SOME thy) s = thy ^ "." ^ s

type stdconvdata = { name: string,
                     pats: term list,
                     conv: conv}

(*---------------------------------------------------------------------------*)
(* Make a rewrite rule into a conversion.                                    *)
(*---------------------------------------------------------------------------*)

fun dest_tagged_rewrite th =
  if HOLset.isEmpty (hypset th) then (th,UNBOUNDED)
  else BoundedRewrites.dest_tagged_rewrite th

(* Whether a theorem carries a bound (Once, Ntimes) *)
fun bound_tagged th =
  isSome (HOLset.find (fn h => is_comb h andalso
                               aconv (rator h) boolSyntax.bounded_tm)
                      (hypset th))

fun split_name {Thy,Name} = (SOME Thy, Name)
fun mk_rewr_convdata (nmopt,(thm,tag)) : tagged_convdata option = let
  val th = SPEC_ALL thm
  val (thypart,nm) =
      case Option.map split_name nmopt of
          NONE => (NONE, "rewrite:<anonymous>")
        | SOME (thypart,b) => (thypart, "rewrite:"^b)
in
  let
    fun key_lhs tm =
      if is_comb tm then
        let val (f,r) = dest_comb tm
        in
          if is_comb f andalso same_const (rator f) boolSyntax.implication
          then key_lhs r
          else lhs tm
        end
      else lhs tm
    val key = SOME (free_varsl (hyp th), key_lhs (concl th))
    val bound = case tag of
                    UNBOUNDED => NONE | BOUNDED r => SOME (r, !r)
    val prepared = Cond_rewr.prepare (nm,th) tag
    val {legacy,configured} = Cond_rewr.runners prepared
  in
    SOME {thypart = thypart, source = SOME (nmopt, th), legacy = legacy,
          prepared = SOME prepared, bound = bound,
          cd = {name = nm, key = key,
                trace = 100, (* COND_REWR_CONV provides the tracing. *)
                conv = configured}}
  end before
  trace(2, Trace.LZ_TEXT(fn () =>
                           "New rewrite: " ^ Hol_pp.thm_to_string th))
  handle HOL_ERR _ =>
         (trace (2, Trace.LZ_TEXT(fn () =>
                               Hol_pp.thm_to_string th ^
                               " dropped (conversion to rewrite failed)"));
          NONE)
end

(* Replay rebinds an installed matcher, never recompiles its theorem.
   The declared allowance belongs to the source, not the current ref value. *)
fun rebind_convdata
      ({thypart,cd={name,key,trace,...},source,prepared,...} : tagged_convdata)
      (counter,declared) : tagged_convdata =
  let
    val prepared = Cond_rewr.rebind (valOf prepared) (BOUNDED counter)
    val {legacy,configured} = Cond_rewr.runners prepared
  in
    {thypart=thypart,source=source,prepared=SOME prepared,legacy=legacy,
     cd={name=name,key=key,trace=trace,conv=configured},
     bound=SOME (counter,declared)}
  end

(*---------------------------------------------------------------------------*)
(* Composable simpset fragments                                              *)
(*---------------------------------------------------------------------------*)

type relsimpdata = {refl: thm, trans:thm, weakenings:thm list,
                    subsets : thm list, rewrs : thm list}

type conv_info =
  {name : string,
   conval : (term list -> term -> thm) -> term list -> conv}
(* Every entry owns its cold companion, including rules compiled from
   supplied facts and addcontext, which source inventories do not cover.
   The lifted default evaluator selects ci, never this companion.  A
   rule of the simpset's own rewrites, or of a view of one, carries the
   origin of the rewrite's source, for removing the rules of a filtered
   rewrite from the net.  It carries no more of the source, so that the
   net leads to none of what a deletion reads in the lists of sources,
   and a saved heap keeps those lists together. *)
type configured_conv_info = {conval : reducer_ctxt -> conv}
type net_conv_info =
  {thypart : string option, ci : conv_info,
   configured : configured_conv_info, origin : source_origin option}
type net = net_conv_info Ho_Net.net
type weakener_data =
  Travrules.preorder list * thm list * Traverse.reducer

(* One resolved rule exclusion.  [pattern] is what [name_match] tests the
   net's entries against; [original] is the spelling a decision procedure
   is registered under, and the two are not interchangeable.  A rule
   exclusion carries its parsed pattern for immediate application.  Strict
   Excl names are reparsed when history is replayed; ExclX rule targets
   keep their resolved patterns across theory contexts. *)
type rule_exclusion =
  {original : string, pattern : string option * string, strict : bool}

(* A simpset's net and rewrite sources *)
type installed =
  {net : net, rewrite_sources : (thname option * thm) list,
   native_sources : rewrite_source list}

fun same_installed ({net,rewrite_sources,native_sources} : installed,
                    current : installed) =
  Portable.pointer_eq (net,#net current) andalso
  Portable.pointer_eq (rewrite_sources,#rewrite_sources current) andalso
  Portable.pointer_eq (native_sources,#native_sources current)

(* What adding a fragment made of the simpset it was added to, for a
   replay that reaches the fragment with the same inputs: the maker
   [result] the fragment left behind and the rules its rewrites compiled
   to with [maker], unless one is bounded; the traversal rules [merged]
   it made of [travrules]; the decision procedures [primed] it made of
   [reducers], with its rewrites [facts] less those [suspended], unless
   it gave one a bounded fact; and the net and sources [output] it made
   of [input] with the rules [native].  Rewrite makers, congruence
   procedures and reducers are taken to be functions of their arguments:
   a replay reusing these does not run them again. *)
type fragment_memo =
  {maker : controlled_thm -> controlled_thm list,
   result : controlled_thm -> controlled_thm list,
   rules : (tagged_convdata * rewrite_source) list option,
   travrules : travrules, merged : travrules,
   reducers : reducer list, facts : (thname option * thm) source_slot list,
   suspended : rewrite_source list, primed : reducer list option,
   native : (tagged_convdata * rewrite_source) list,
   input : installed, output : installed}

(* What rule exclusions made of the simpset they were applied to: the
   net and sources [output] of [input], and the decision procedures
   [kept] of [reducers]. *)
type deletion_memo =
  {input : installed, reducers : reducer list,
   output : installed, kept : reducer list}

(* What a split exclusion names: the split rule of a split looper, by
   whether it splits assumptions and by its name, or the case split of a
   datatype, by its bare or theory-qualified type name.  ExclX text is
   parsed into these once, by [resolve_exclusion]. *)
datatype split_target =
    SplitRule of bool * string
  | CaseType of string

fun split_target_compare (SplitRule r1,SplitRule r2) =
      Lib.pair_compare (Lib.bool_compare,String.compare) (r1,r2)
  | split_target_compare (SplitRule _,CaseType _) = LESS
  | split_target_compare (CaseType _,SplitRule _) = GREATER
  | split_target_compare (CaseType t1,CaseType t2) = String.compare (t1,t2)

datatype looper_kind = OrdinaryLooper | SplitLooper of bool
and looper_entry = LooperEntry of
  {kind : looper_kind, name : string, apply : simpset -> tactic}
and ssfrag = SSFRAG_CON of {
    name           : string option,
    convs          : tagged_convdata list,
    rewrs          : (thname option * thm) source_slot list,
    ac             : (thm * thm) source_slot list,
    (* Cache successful and rejected view matchers after installation.
       Replay checks the source statement and rebinds its actual control. *)
    views          : (rewrite_source * thm *
                      tagged_convdata option option) list,
    filter         : (controlled_thm -> controlled_thm list) option,
    dprocs         : Traverse.reducer list,
    congs          : thm list,
    threaded_congs : thm list,
    relsimps       : relsimpdata list,
    loopers        : looper_entry list,
    unsafe_solvers : Traverse.ssolver list,
    safe_solvers   : Traverse.ssolver list
}
and history_item =
    ADDFRAG of ssfrag * int *
      prepared_native option * rewrite_source list * fragment_memo
                 | DELETE_EVENT of rule_exclusion list * deletion_memo
                 | ADDWEAKENER of weakener_data
                 | STRATEGY_EVENT of strategy_event
                 | SET_MK_REWRS of
                     (controlled_thm -> controlled_thm list)
and strategy_event =
    ADD_LOOPER_EVENT of looper_entry
  | DEL_LOOPER_EVENT of looper_kind * string
  | SET_LOOPER_EVENT of looper_entry
  | ADD_UNSAFE_SOLVER_EVENT of Traverse.ssolver
  | ADD_SAFE_SOLVER_EVENT of Traverse.ssolver
  | SET_UNSAFE_SOLVERS_EVENT of Traverse.ssolver list
  | SET_SAFE_SOLVERS_EVENT of Traverse.ssolver list
  | REMOVE_SOLVER_EVENT of string
  | SET_SUBGOALER_EVENT of Traverse.subgoaler option
  | SET_COND_DEPTH_EVENT of int option
  | SET_TERM_ORD_EVENT of (term * term -> order) option
  (* Add one resolved split or case target to the persistent suppression
     set. Unlike DEL_LOOPER_EVENT this also suppresses later additions and
     rules supplied by the ambient split/TypeBase stores. Replay never
     resolves the target again. Repeated events are idempotent. *)
  | EXCLUDE_LOOPER_EVENT of split_target
  | SET_STRATEGY_EVENT of strategy_data
and simpset = SS of {
    mk_rewrs       : controlled_thm -> controlled_thm list,
    history        : history_item list,
    initial_net    : net,
    rewrite_sources : (thname option * thm) list,
    native_sources : rewrite_source list,
    dprocs         : reducer list,
    travrules      : travrules,
    limit          : int option,
    excluded       : string Binaryset.set,
    strategy       : strategy_data
}
(* The traversal-strategy knobs are grouped so that the simpset updaters
   that leave them alone do not have to mention them one by one. *)
withtype strategy_data =
  {loopers        : looper_entry list,
   unsafe_solvers : Traverse.ssolver list,
   safe_solvers   : Traverse.ssolver list,
   subgoaler      : Traverse.subgoaler option,
   cond_depth     : int option,
   term_ord       : (term * term -> order) option,
   excl_splits    : split_target Binaryset.set}

fun frag_name (SSFRAG_CON {name,...}) = name

fun normCong cong_th =
  Rewrite.PURE_REWRITE_RULE [Conv.GSYM boolTheory.AND_IMP_INTRO] cong_th

fun ordinary_looper (name,apply) =
  LooperEntry {kind=OrdinaryLooper,name=name,apply=apply}

(* Each setter rebuilds a fragment with one field replaced and every other
   field kept as the same value. *)
fun setfrag_name name
      (SSFRAG_CON {convs,rewrs,ac,views,filter,dprocs,congs,threaded_congs,
                   relsimps,loopers,unsafe_solvers,safe_solvers,...}) =
  SSFRAG_CON
    {name=name, convs=convs, rewrs=rewrs, ac=ac, views=views, filter=filter,
     dprocs=dprocs, congs=congs, threaded_congs=threaded_congs,
     relsimps=relsimps, loopers=loopers,
     unsafe_solvers=unsafe_solvers, safe_solvers=safe_solvers}

fun setfrag_rewrs rewrs
      (SSFRAG_CON {name,convs,ac,views,filter,dprocs,congs,threaded_congs,
                   relsimps,loopers,unsafe_solvers,safe_solvers,...}) =
  SSFRAG_CON
    {name=name, convs=convs, rewrs=rewrs, ac=ac, views=views, filter=filter,
     dprocs=dprocs, congs=congs, threaded_congs=threaded_congs,
     relsimps=relsimps, loopers=loopers,
     unsafe_solvers=unsafe_solvers, safe_solvers=safe_solvers}

fun setfrag_views views
      (SSFRAG_CON {name,convs,rewrs,ac,filter,dprocs,congs,threaded_congs,
                   relsimps,loopers,unsafe_solvers,safe_solvers,...}) =
  SSFRAG_CON
    {name=name, convs=convs, rewrs=rewrs, ac=ac, views=views, filter=filter,
     dprocs=dprocs, congs=congs, threaded_congs=threaded_congs,
     relsimps=relsimps, loopers=loopers,
     unsafe_solvers=unsafe_solvers, safe_solvers=safe_solvers}

val empty_frag_data =
  {name=NONE, convs=[], rewrs=[], ac=[], views=[], filter=NONE,
   dprocs=[], congs=[], threaded_congs=[],
   relsimps=[], loopers=[], unsafe_solvers=[], safe_solvers=[]}
val empty_ssfrag = SSFRAG_CON empty_frag_data

fun tag_legacy_conv conv : tagged_convdata =
  {thypart=NONE, cd=lift_convdata conv, legacy= #conv conv,
   source=NONE, prepared=NONE, bound=NONE}

fun SSFRAG {name,convs,rewrs,ac,filter,dprocs,congs} =
  let
    val convs = map tag_legacy_conv convs
    val rewrs = map source_slot rewrs
    val ac = map source_slot ac
    val congs = map normCong congs
  in
    SSFRAG_CON
      {name=name, convs=convs, rewrs=rewrs, ac=ac, views=[], filter=filter,
       dprocs=dprocs, congs=congs, threaded_congs=[], relsimps=[],
       loopers=[], unsafe_solvers=[], safe_solvers=[]}
  end

fun ssf_upd_rewrs f (frag as SSFRAG_CON s) =
  setfrag_rewrs (map source_slot (f (map #item (#rewrs s)))) frag

(* ----------------------------------------------------------------------
    maintain a global database of (named) ssfrags
   ---------------------------------------------------------------------- *)

val ssfragDB_slot : ssfrag Symtab.table Context.Data.slot =
    Context.Data.new {name = "simpLib.ssfragDB", empty = Symtab.empty,
                      pp = fn _ => "<simpLib.ssfragDB>"}
fun ssfragDB () = Context.Data.get ssfragDB_slot (Context.snapshot())
fun register_frag ssf =
    case frag_name ssf of
        NONE => raise ERR ("register_frag", "Can only register named ssfrags")
      | SOME n =>
        (case Symtab.lookup (ssfragDB()) n of
             NONE =>
               (Context.Data.modify ssfragDB_slot (Symtab.update(n,ssf)); ssf)
           | SOME _ => (HOL_WARNING "simpLib" "register_frag"
                                    ("Discarding existing entry for "^n);
                        Context.Data.modify ssfragDB_slot
                                            (Symtab.update(n,ssf));
                        ssf))
fun lookup_named_frag n = Symtab.lookup (ssfragDB()) n
fun all_named_frags() = Symtab.keys (ssfragDB())

(*---------------------------------------------------------------------------*)
(* Operation on ssfrag values                                                *)
(*---------------------------------------------------------------------------*)

fun name_ss s frag = setfrag_name (SOME s) frag

fun rewrites rewrs =
  setfrag_rewrs (map (source_slot o pair NONE) rewrs) empty_ssfrag

fun rewrites_with_names rewrs =
  setfrag_rewrs (map (source_slot o apfst SOME) rewrs) empty_ssfrag

fun rewrite_views views =
  setfrag_views (map (fn (source,th) => (source,th,NONE)) views) empty_ssfrag

fun threaded_cong_ss congs =
  SSFRAG_CON
    {name=NONE, convs=[], rewrs=[], ac=[], views=[], filter=NONE,
     dprocs=[], congs=[], threaded_congs=map normCong congs, relsimps=[],
     loopers=[], unsafe_solvers=[], safe_solvers=[]}

fun dproc_ss dproc =
  SSFRAG_CON
    {name=NONE, convs=[], rewrs=[], ac=[], views=[], filter=NONE,
     dprocs=[dproc], congs=[], threaded_congs=[], relsimps=[],
     loopers=[], unsafe_solvers=[], safe_solvers=[]}

fun ac_ss aclist =
  SSFRAG_CON
    {name=NONE, convs=[], rewrs=[], ac=map source_slot aclist, views=[],
     filter=NONE, dprocs=[], congs=[], threaded_congs=[], relsimps=[],
     loopers=[], unsafe_solvers=[], safe_solvers=[]}

fun conv_fragment convs =
  SSFRAG_CON
    {name=NONE, convs=convs,
     rewrs=[], ac=[], views=[], filter=NONE, dprocs=[], congs=[],
     threaded_congs=[], relsimps=[], loopers=[],
     unsafe_solvers=[], safe_solvers=[]}

fun conv_ss conv = conv_fragment [tag_legacy_conv conv]

fun relsimp_ss rsdata =
  SSFRAG_CON
    {name=NONE, convs=[], rewrs=[], ac=[], views=[], filter=NONE,
     dprocs=[], congs=[], threaded_congs=[], relsimps=[rsdata],
     loopers=[], unsafe_solvers=[], safe_solvers=[]}

fun looper_ss looper =
  SSFRAG_CON
    {name=NONE, convs=[], rewrs=[], ac=[], views=[], filter=NONE,
     dprocs=[], congs=[], threaded_congs=[], relsimps=[],
     loopers=[ordinary_looper looper], unsafe_solvers=[], safe_solvers=[]}

fun solver_ss solver =
  SSFRAG_CON
    {name=NONE, convs=[], rewrs=[], ac=[], views=[], filter=NONE,
     dprocs=[], congs=[], threaded_congs=[], relsimps=[],
     loopers=[], unsafe_solvers=[solver], safe_solvers=[]}

fun safe_solver_ss solver =
  SSFRAG_CON
    {name=NONE, convs=[], rewrs=[], ac=[], views=[], filter=NONE,
     dprocs=[], congs=[], threaded_congs=[], relsimps=[],
     loopers=[], unsafe_solvers=[], safe_solvers=[solver]}

fun D (SSFRAG_CON s) = s;

fun dest_ssfrag (SSFRAG_CON
      {name,convs,rewrs,ac,filter,dprocs,congs,threaded_congs,relsimps,
       views,loopers,unsafe_solvers,safe_solvers}) =
  let
    fun inspect_conv ({thypart,cd={name,key,trace,...},legacy,...}
                      : tagged_convdata) =
      {thypart=thypart, cd={name=name,key=key,trace=trace,conv=legacy}}
  in
    {name=name, convs=map inspect_conv convs, rewrs=map #item rewrs,
     ac=map #item ac, filter=filter, dprocs=dprocs, congs=congs,
     threaded_congs=threaded_congs, relsimps=relsimps,
     has_extensions=not (null views andalso null loopers andalso
                         null unsafe_solvers andalso null safe_solvers)}
  end

fun frag_rewrites ssf = map (#2 o #item) (#rewrs (D ssf))

fun add_named_rwt nth ssfrag = ssf_upd_rewrs (cons (apfst SOME nth)) ssfrag

fun merge_options combine project [] = NONE
  | merge_options combine project [x] = project x
  | merge_options combine project xs =
      case List.mapPartial project xs of
          [] => NONE
        | [x] => SOME x
        | xs => SOME (combine xs)

fun merge_names_by name_of xs =
    merge_options (fn names => String.concatWith ", " names) name_of xs

fun merge_names s = merge_names_by frag_name s
fun merge_filters s =
    merge_options (fn filters => liteLib.end_foldr (op oo) filters)
                  (#filter o D) s

(*---------------------------------------------------------------------------*)
(* Possibly need to suppress duplicates in the merge?                        *)
(*---------------------------------------------------------------------------*)

fun merge_ss (s:ssfrag list) =
  let
    fun collect field =
      List.foldr (fn (frag,tail) => field (D frag) @ tail) [] s
  in
    SSFRAG_CON
    { name     = merge_names s,
      convs    = collect #convs,
      rewrs    = map (source_slot o #item) (collect #rewrs),
      filter   = merge_filters s,
      ac       = map (source_slot o #item) (collect #ac),
      views    = collect #views,
      dprocs   = collect #dprocs,
      congs    = collect #congs,
      threaded_congs = collect #threaded_congs,
      relsimps = collect #relsimps,
      loopers  = collect #loopers,
      unsafe_solvers = collect #unsafe_solvers,
      safe_solvers = collect #safe_solvers
    }
  end

fun named_rewrites name = (name_ss name) o rewrites;
fun named_rewrites_with_names name = (name_ss name) o rewrites_with_names;
fun named_merge_ss name = (name_ss name) o merge_ss;

fun std_conv_ss {name,conv,pats} =
  let
    val legacy = K (K conv)
    fun cnv key =
      tag_legacy_conv {conv=legacy, trace=2, name=name, key=key}
  in
    case pats of
        [] => conv_fragment [cnv NONE]
      | _ => conv_fragment (map (fn p => cnv (SOME ([],p))) pats)
  end

fun ssfrag_name (SSFRAG_CON s) = #name s

(* Fragment-name sets: "" stands for the anonymous fragments *)
fun names_member [] = K false
  | names_member [name] =
    let val anonymous = name = ""
    in fn SOME n => n = name | NONE => anonymous end
  (* These names are read repeatedly during a history scan. Sort once for
     larger batches, and use direct comparisons for short lists. *)
  | names_member (names as first::_::_::_::_) =
    if List.all (fn name => name = first) names then names_member [first]
    else
    let
      val keys =
          Vector.fromList (Lib.uniq (Listsort.sort String.compare names))
      fun member key =
        let
          fun search lo hi =
            if lo >= hi then false
            else
              let val mid = lo + (hi - lo) div 2
              in
                case String.compare (key, Vector.sub (keys,mid)) of
                    LESS => search lo mid
                  | EQUAL => true
                  | GREATER => search (mid + 1) hi
              end
        in search 0 (Vector.length keys) end
      val anonymous = member ""
    in fn SOME n => member n | NONE => anonymous end
  | names_member names =
    let val anonymous = Lib.mem "" names
    in fn SOME n => Lib.mem n names | NONE => anonymous end

fun partition_ssfrags names frags =
  case names of
        [selected] =>
          List.partition
            (fn f => case ssfrag_name f of
                         SOME name =>
                           Portable.pointer_eq (name,selected) orelse
                           name = selected
                       | NONE => false) frags
      | _ =>
          (* Sorting the names pays off only for a large enough scan. *)
          if at_least 16 names andalso at_least 64 frags then
            let val member = names_member names
            in
              List.partition
                (fn f => case ssfrag_name f of n as SOME _ => member n
                                             | NONE => false) frags
            end
          else
            List.partition
              (fn f => case ssfrag_name f of SOME name => Lib.mem name names
                                           | NONE => false) frags

(*---------------------------------------------------------------------------*)
(* Simpsets and basic operations on them. Simpsets contain enough            *)
(* information to spark off term traversal quickly and efficiently. In       *)
(* theory the net need not be stored (and the code would look neater if it   *)
(* wasn't), but in practice it has to be.                                    *)
(* --------------------------------------------------------------------------*)

(* Names in [excluded] are forbidden from being added by [++].
   [exclude_ssfrags] sets them and [force_add] clears them per name. *)

val empty_excluded : string Binaryset.set = Binaryset.empty String.compare

(* Rebuild a simpset with [f] applied to its net and every other field
   kept as the same value. *)
fun ssupd_net f (SS s) =
  let val initial_net = f (#initial_net s)
  in
    SS {mk_rewrs = #mk_rewrs s, history = #history s,
        initial_net = initial_net, rewrite_sources = #rewrite_sources s,
        native_sources = #native_sources s, dprocs = #dprocs s,
        travrules = #travrules s, limit = #limit s,
        excluded = #excluded s, strategy = #strategy s}
  end

val empty_strategy : strategy_data =
  {loopers=[], unsafe_solvers=[], safe_solvers=[], subgoaler=NONE,
   cond_depth=NONE, term_ord=NONE,
   excl_splits=Binaryset.empty split_target_compare}

val empty_ss =
  SS{mk_rewrs=fn x => [x], history=[], limit=NONE, initial_net=empty,
     rewrite_sources=[], native_sources=[],
     dprocs=[], travrules=EQ_tr, excluded=empty_excluded,
     strategy=empty_strategy}

 fun ssfrags_of (SS x) =
     List.mapPartial
       (fn ADDFRAG (sf,_,_,_,_) => SOME sf | _ => NONE) (#history x)

fun rewrite_source_handles (SS s) = #native_sources s

datatype history_entry =
    FRAGMENT of {fragment : ssfrag, has_prepared_rules : bool}
  | RULE_EXCLUSIONS of rule_exclusion list
  | WEAKENER of weakener_data
  | CONFIGURATION_CHANGE

fun dest_simpset (SS {history,limit,excluded,...}) =
  let
    fun entry (ADDFRAG (fragment,_,prepared,suspended,_)) =
          FRAGMENT {fragment=fragment,
                    has_prepared_rules=isSome prepared orelse
                                       not (null suspended)}
      | entry (DELETE_EVENT (excls,_)) = RULE_EXCLUSIONS excls
      | entry (ADDWEAKENER data) = WEAKENER data
      | entry (STRATEGY_EVENT _) = CONFIGURATION_CHANGE
      | entry (SET_MK_REWRS _) = CONFIGURATION_CHANGE
  in
    {history=List.foldl (fn (item,acc) => entry item :: acc) [] history,
     limit=limit,
     excluded=Binaryset.listItems excluded}
  end

fun optprint NONE = "NONE"
  | optprint (SOME s) = "SOME "^s

(*---------------------------------------------------------------------------*)
(* Names of the conversions in a simpset's net                               *)
(*---------------------------------------------------------------------------*)

(* A pattern [(thy,base)] matches an entry named [base], [rewrite:base] or
   [rewrite:base.<suffix>], in theory [thy] if that is given. *)
local
fun prepare_entry_pattern (thy,base) =
    let
      val rewrite = "rewrite:" ^ base
      val prefix = rewrite ^ "."
      fun matches name =
          base = name orelse rewrite = name orelse String.isPrefix prefix name
    in
      case thy of
          NONE => K matches
        | SOME _ => fn thypart => if thy = thypart then matches else K false
    end

datatype entry_patterns =
    Pending of (string option * string) list
  | Ready of string option * string * string * string * entry_patterns ref
in
fun prepare_entry_name_match [] = K (K false)
  | prepare_entry_name_match [pattern] = prepare_entry_pattern pattern
  | prepare_entry_name_match pats =
    let
      (* Prepare and cache each pattern only as far as a match requires. *)
      val first = ref (Pending pats)
      fun matches current thypart name =
          case !current of
              Ready (thy,base,rewrite,prefix,next) =>
                ((not (isSome thy) orelse thy = thypart) andalso
                 (base = name orelse rewrite = name orelse
                  String.isPrefix prefix name)) orelse
                matches next thypart name
            | Pending [] => false
            | Pending ((thy,base)::rest) =>
                let val rewrite = "rewrite:" ^ base
                in
                  current := Ready (thy,base,rewrite,rewrite ^ ".",
                                    ref (Pending rest));
                  matches current thypart name
                end
    in
      matches first
    end
end

(* The match above for the net entry a rewrite source [(nm,_)] installs,
   named [rewrite:Name], or [rewrite:<anonymous>] with no theory part.
   Matching [rewrite:n] against [base], [rewrite:base] and the prefix
   [rewrite:base.] is matching [n] against [base] with a leading
   [rewrite:] removed, [base] and the prefix [base.], so the entry name is
   never built. *)
fun prepare_source_name_match pats =
    let
      fun prepare (thy,base) =
          let
            val base_dot = base ^ "."
            val stripped =
                if String.isPrefix "rewrite:" base then
                  SOME (String.extract (base,8,NONE))
                else NONE
            fun matches n =
                base = n orelse String.isPrefix base_dot n orelse
                (case stripped of SOME s => s = n | NONE => false)
            val anonymous = not (isSome thy) andalso matches "<anonymous>"
          in
            fn NONE => anonymous
             | SOME {Thy,Name} =>
                 (case thy of NONE => true | SOME t => t = Thy) andalso
                 matches Name
          end
    in
      case map prepare pats of
          [matches] => matches
        | matchers => fn nm => List.exists (fn matches => matches nm) matchers
    end

fun name_match matches ({thypart,ci,...}:net_conv_info) =
  matches thypart (#name ci)

(* The dotted spelling of a user key: [Name], [Name.<digits>],
   [Thy.Name] or [Thy.Name.Suffix]. [qualify] handles a [Thy.Name] key. *)
fun dotted_simpset_name qualify p =
  case String.fields (equal #".") p of
      [_] => (NONE,p)
    | [s1,s2] =>
        if CharVector.all Char.isDigit s2 then (NONE,p)
        else qualify (s1,s2)
    | [s1,s2,s3] => (SOME s1,s2 ^ "." ^ s3)
    | _ => raise ERR ("-*", "User key has too many dots")

(* [Thy.Name] keys in [-*] and literal exclusions require an ancestor.
   Look up the ancestry on demand and share it across the batch. *)
fun munge_simpset_name () =
  let
    val loaded = Susp.delay (fn () => ancestry "-")
    fun qualify (thy,name) =
      if mem thy (Susp.force loaded) then (SOME thy,name)
      else raise ERR ("-*", "bad theory name: "^thy)
  in
    dotted_simpset_name qualify
  end

(* [rule:] exclusions can name entries from unloaded theories. A nonempty
   [Thy$Name] key leaves dots in [Name] literal. Other keys use the dotted
   spelling. *)
fun excl_simpset_name p =
  let
    fun dotted () = dotted_simpset_name (fn (thy,name) => (SOME thy,name)) p
  in
    case String.fields (equal #"$") p of
        [thy,name] =>
          if thy <> "" andalso name <> "" then (SOME thy,name) else dotted ()
      | _ => dotted ()
  end

(* [Ho_Net.fold'] visits every entry; an exclusion only needs to know
   whether one of them matches, so a local exception stops the traversal at
   the first hit. *)
local exception FoundEntry
in
fun net_exists P net =
  (Ho_Net.fold' (fn entry => fn () => if P entry then raise FoundEntry
                                      else ())
                net ();
   false)
  handle FoundEntry => true
end

fun simpset_has_dproc name (SS s) =
  List.exists
    (fn reducer => Traverse.reducer_name reducer = SOME name)
    (#dprocs s)

(* The historical rewrite exclusion operation also removes decision
   procedures by name.  Treat the two stores as one target here so a rewrite
   and a dproc sharing a name are excluded together, as [ss -* names] has
   always specified.  [pending] holds the rule exclusions that
   [apply_exclusions] has resolved but not yet applied to the net; masking
   them here is what makes deferring the filter invisible.  Only exclusion
   resolution asks this, and supplies the already parsed pattern. *)
fun simpset_has_rule_target {pending : rule_exclusion list}
                            ({original=name,pattern,...} : rule_exclusion)
                            (ss as SS s) =
  let
    val target = name_match (prepare_entry_name_match [pattern])
    val gone =
      name_match (prepare_entry_name_match (map #pattern pending))
  in
    net_exists (fn nd => target nd andalso not (gone nd)) (#initial_net s)
    orelse
    (not (List.exists (fn e : rule_exclusion => #original e = name)
                      pending) andalso
     simpset_has_dproc name ss)
  end

fun dphas_name_from nms reducer =
  case Traverse.reducer_name reducer of
      SOME name => Lib.mem name nms
    | NONE => false

(* Apply already parsed exclusions. Replay refreshes strict Excl patterns
   first, but retains resolved ExclX patterns. The history records that
   distinction even when no current entry matches a strict exclusion.
   What the exclusions make depends only on them and on the net, sources
   and decision procedures they apply to.  Refreshing a strict pattern
   either fails or gives it again, so a replay reaching the [memo]'s
   inputs reuses what the exclusions made of them.  A replay that does
   not [install] leaves the net as it is, and records the [memo]. *)
fun delete_exclusions install memo (excls : rule_exclusion list)
                      (ss as SS s) =
    if null excls then ss
    else
      let
        val input = {net = #initial_net s,
                     rewrite_sources = #rewrite_sources s,
                     native_sources = #native_sources s}
        fun delete () =
          let
            val patterns = map #pattern excls
            val excluded_source = prepare_source_name_match patterns
            fun retained (nm, _) = not (excluded_source nm)
            fun retained_native (RewriteSource {rewrite = (nm, _), ...}) =
              not (excluded_source nm)
            (* What [P] keeps of [l], where the [memo] says what it kept
               of a [previous] list.  [P] depends only on the element,
               so an element of that list keeps its verdict.  Walking
               the two lists together finds it, and any other element
               is tested.  With no memo, what [P] keeps whole is shared,
               as the net is, so that the memos of later events find it
               again. *)
            fun refilter P previous l =
              case memo of
                  NONE => filter_shared P l
                | SOME {input,output,...} =>
                    let
                      fun walk [] _ _ = []
                        | walk (l as x :: xs) old kept =
                          case old of
                              [] => List.filter P l
                            | y :: ys =>
                              let
                                val (keeps,kept) =
                                  case kept of
                                      z :: zs =>
                                        if Portable.pointer_eq (y,z)
                                        then (true,zs)
                                        else (false,kept)
                                    | [] => (false,kept)
                              in
                                if not (Portable.pointer_eq (x,y))
                                then walk l ys kept
                                else if keeps then x :: walk xs ys kept
                                else walk xs ys kept
                              end
                      val l' = walk l (previous input) (previous output)
                    in
                      if length l' = length l then l else l'
                    end
          in
            ({net = if not install then #initial_net s
                    else
                      let val matches = prepare_entry_name_match patterns
                      in
                        Ho_Net.vfilter (fn e => not (name_match matches e))
                          (#initial_net s)
                      end,
              rewrite_sources =
                refilter retained #rewrite_sources (#rewrite_sources s),
              native_sources =
                refilter retained_native #native_sources
                  (#native_sources s)},
             filter_shared (not o dphas_name_from (map #original excls))
               (#dprocs s))
          end
        val reused =
          case memo of
              SOME {input = previous,reducers,...} =>
                same_installed (previous,input) andalso
                Portable.pointer_eq (reducers,#dprocs s)
            | NONE => false
        val (output,kept) =
          if reused then (#output (valOf memo),#kept (valOf memo))
          else delete ()
        val recorded =
          if install orelse reused then
            {input = input,reducers = #dprocs s,output = output,kept = kept}
          else valOf memo
        val history = DELETE_EVENT (excls,recorded) :: #history s
      in
        SS {mk_rewrs = #mk_rewrs s, history = history,
            initial_net = #net output,
            rewrite_sources = #rewrite_sources output,
            native_sources = #native_sources output, dprocs = kept,
            travrules = #travrules s, limit = #limit s,
            excluded = #excluded s, strategy = #strategy s}
      end

fun exclusion_of_name munge p : rule_exclusion =
  {original = p, pattern = munge p, strict = true}

fun replay_exclusion munge (excl : rule_exclusion) =
  if #strict excl then exclusion_of_name munge (#original excl) else excl

fun ss -* [] = ss
  | ss -* nms =
    delete_exclusions true NONE
      (map (exclusion_of_name (munge_simpset_name ())) nms) ss
fun remove_simps nms ss = ss -* nms


  (* ---------------------------------------------------------------------
   * USER_CONVS shares trace strings between direct and configured runners.
   * Each runner wraps a bit of tracing around a user conversion: [enter]
   * before applying it, [leave] with its result and [failed] with the
   * exception it raised.
   *
   * net_add_convs (internal function) adds conversions to the
   * initial context net.
   * ---------------------------------------------------------------------*)

 fun USER_CONVS {name,key,trace=trace_level,conv} legacy =
  let val trace_string1 = "trying "^name^" on"
      val trace_string2 = name^" ineffectual"
      val trace_string3 = name^" left term unchanged"
      val trace_string4 = name^" raised an unusual exception (ignored)"
      fun enter tm = trace(trace_level+2,Trace.REDUCE(trace_string1,tm))
      fun leave (tm, thm) =
          (trace(trace_level,Trace.PRODUCE(tm,name,thm)); thm)
      fun failed (e as HOL_ERR _) =
            (trace (trace_level+2,Trace.TEXT trace_string2); raise e)
        | failed (e as Conv.UNCHANGED) =
            (trace (trace_level+2,Trace.TEXT trace_string3); raise e)
        | failed e = (trace (trace_level, Trace.TEXT trace_string4); raise e)
  in
    {legacy = fn solver => fn stack => fn tm =>
                 (enter tm; leave (tm, legacy solver stack tm))
                 handle e => failed e,
     configured = fn ctxt => fn tm =>
                 (enter tm; leave (tm, conv ctxt tm))
                 handle e => failed e}
  end;

 val any = mk_var("x",Type.alpha);

 (* The key a rule is entered in the net under *)
 fun entry_key ({cd = {key,...},...} : tagged_convdata) =
   (option_cases #1 [] key, option_cases #2 any key)

 fun net_add_conv origin
       (tagged as {thypart,legacy,cd = data as {name,...},...}
          : tagged_convdata) =
   let
     val runners = USER_CONVS data legacy
     val (fvars,tm) = entry_key tagged
   in
     enter (fvars, tm,
            {thypart = thypart,
             configured = {conval = #configured runners},
             ci = {name = name, conval = #legacy runners}, origin = origin})
   end

(* itlist is like foldr, so that theorems get added to the context starting
   from the end of the list *)
 fun net_add_convs net convs = itlist (net_add_conv NONE) convs net;


 fun mk_ac p A =
   let val (a,b,c) = Drule.MK_AC_LCOMM p
       val opn = a |> concl |> strip_forall |> #2 |> lhs |> strip_comb |> #1
       val nm = let val {Name,Thy,...} = dest_thy_const opn
                in
                  SOME {Thy = Thy, Name = "AC " ^ Name}
                end handle HOL_ERR _ => NONE
   in (nm, (a, UNBOUNDED))::(nm, (b, UNBOUNDED))::(nm, (c, UNBOUNDED))::A
   end handle HOL_ERR _ => A;

 fun ssfrag_names_of ss =
       ss |> ssfrags_of
          |> List.mapPartial ssfrag_name
          |> Lib.mk_set

 fun fupdlimit f (SS s) =
   let val limit = f (#limit s)
   in
     SS {mk_rewrs = #mk_rewrs s, history = #history s,
         initial_net = #initial_net s, rewrite_sources = #rewrite_sources s,
         native_sources = #native_sources s, dprocs = #dprocs s,
         travrules = #travrules s, limit = limit,
         excluded = #excluded s, strategy = #strategy s}
   end

 fun limit n = fupdlimit (fn _ => SOME n)

val unlimit = fupdlimit (fn _ => NONE)

fun getlimit (SS ss) = #limit ss

fun map_strategy f (SS s) =
  let val strategy = f (#strategy s)
  in
    SS {mk_rewrs = #mk_rewrs s, history = #history s,
        initial_net = #initial_net s, rewrite_sources = #rewrite_sources s,
        native_sources = #native_sources s, dprocs = #dprocs s,
        travrules = #travrules s, limit = #limit s,
        excluded = #excluded s, strategy = strategy}
  end

(* Monomorphic field updaters retain every other strategy value unchanged. *)
fun upd_loopers f (s:strategy_data) : strategy_data =
  let val loopers = f (#loopers s)
  in
    {loopers = loopers, unsafe_solvers = #unsafe_solvers s,
     safe_solvers = #safe_solvers s, subgoaler = #subgoaler s,
     cond_depth = #cond_depth s, term_ord = #term_ord s,
     excl_splits = #excl_splits s}
  end
fun upd_unsafe_solvers f (s:strategy_data) : strategy_data =
  let val unsafe_solvers = f (#unsafe_solvers s)
  in
    {loopers = #loopers s, unsafe_solvers = unsafe_solvers,
     safe_solvers = #safe_solvers s, subgoaler = #subgoaler s,
     cond_depth = #cond_depth s, term_ord = #term_ord s,
     excl_splits = #excl_splits s}
  end
fun upd_safe_solvers f (s:strategy_data) : strategy_data =
  let val safe_solvers = f (#safe_solvers s)
  in
    {loopers = #loopers s, unsafe_solvers = #unsafe_solvers s,
     safe_solvers = safe_solvers, subgoaler = #subgoaler s,
     cond_depth = #cond_depth s, term_ord = #term_ord s,
     excl_splits = #excl_splits s}
  end
fun upd_subgoaler f (s:strategy_data) : strategy_data =
  let val subgoaler = f (#subgoaler s)
  in
    {loopers = #loopers s, unsafe_solvers = #unsafe_solvers s,
     safe_solvers = #safe_solvers s, subgoaler = subgoaler,
     cond_depth = #cond_depth s, term_ord = #term_ord s,
     excl_splits = #excl_splits s}
  end
fun upd_cond_depth f (s:strategy_data) : strategy_data =
  let val cond_depth = f (#cond_depth s)
  in
    {loopers = #loopers s, unsafe_solvers = #unsafe_solvers s,
     safe_solvers = #safe_solvers s, subgoaler = #subgoaler s,
     cond_depth = cond_depth, term_ord = #term_ord s,
     excl_splits = #excl_splits s}
  end
fun upd_term_ord f (s:strategy_data) : strategy_data =
  let val term_ord = f (#term_ord s)
  in
    {loopers = #loopers s, unsafe_solvers = #unsafe_solvers s,
     safe_solvers = #safe_solvers s, subgoaler = #subgoaler s,
     cond_depth = #cond_depth s, term_ord = term_ord,
     excl_splits = #excl_splits s}
  end
fun upd_excl_splits f (s:strategy_data) : strategy_data =
  let val excl_splits = f (#excl_splits s)
  in
    {loopers = #loopers s, unsafe_solvers = #unsafe_solvers s,
     safe_solvers = #safe_solvers s, subgoaler = #subgoaler s,
     cond_depth = #cond_depth s, term_ord = #term_ord s,
     excl_splits = excl_splits}
  end

fun fupdhistory f (SS s) =
  let val history = f (#history s)
  in
    SS {mk_rewrs = #mk_rewrs s, history = history,
        initial_net = #initial_net s, rewrite_sources = #rewrite_sources s,
        native_sources = #native_sources s, dprocs = #dprocs s,
        travrules = #travrules s, limit = #limit s,
        excluded = #excluded s, strategy = #strategy s}
  end

fun record_strategy event =
  fupdhistory (fn history => STRATEGY_EVENT event::history)

fun same_looper_id
      (LooperEntry {kind=OrdinaryLooper,name,...})
      (OrdinaryLooper,name') = name = name'
  | same_looper_id (LooperEntry {kind=SplitLooper asm,name,...})
      (SplitLooper asm',name') = asm = asm' andalso name = name'
  | same_looper_id _ _ = false

fun looper_data (LooperEntry data) = data

fun looper_display (LooperEntry {kind=OrdinaryLooper,name,...}) = name
  | looper_display (LooperEntry {kind=SplitLooper asm,name,...}) =
      (if asm then "split_asm " else "split ") ^ name

fun update_looper (looper,[]) = [looper]
  | update_looper (looper,entry::rest) =
      if same_looper_id entry
           (#kind (looper_data looper),#name (looper_data looper))
      then looper::rest
      else entry::update_looper(looper,rest)

local
  (* Only ordinary loopers can be added by a fragment. An installed split
     looper keeps its slot even if its name is also in the batch. *)
  fun indexed_update batch installed =
    let
      (* First occurrence determines the position, last the entry. *)
      fun remember (entry,(first,pending)) =
        let
          val name = #name (looper_data entry)
          val first = if Symtab.defined pending name then first
                      else name::first
        in (first,Symtab.update (name,entry) pending) end
      val (first,pending) = List.foldl remember ([],Symtab.empty) batch
      fun append pending (name,entries) =
        case Symtab.lookup pending name of
            SOME entry => entry::entries
          | NONE => entries
      fun merge pending installed =
        if Symtab.is_empty pending then installed
        else case installed of
            [] => List.foldl (append pending) [] first
          | (entry as LooperEntry {kind=OrdinaryLooper,name,...})::rest =>
              (case Symtab.lookup pending name of
                  NONE => entry::merge pending rest
                | SOME replacement =>
                    replacement::merge (Symtab.delete_safe name pending) rest)
          | entry::rest => entry::merge pending rest
    in merge pending installed end

  fun group_updates batch installed =
    let
      (* Replacing the same ID leaves its first position intact. Grouping a
         short list once avoids walking the installed list for each repeat. *)
      fun collect [] grouped = List.foldl update_looper installed grouped
        | collect (looper::rest) grouped =
            case update_looper (looper,grouped) of
                grouped as _::_::_::_::_::_ =>
                  indexed_update (grouped @ rest) installed
              | grouped => collect rest grouped
    in collect batch [] end
in
  fun update_loopers [] installed = installed
    | update_loopers [looper] installed = update_looper (looper,installed)
    | update_loopers batch installed =
        if at_least 65 batch then group_updates batch installed
        else List.foldl update_looper installed batch
end

fun add_solver (solver : Traverse.ssolver,
                solvers : Traverse.ssolver list) =
  if List.exists (fn {name,...} => name = #name solver) solvers then solvers
  else solvers @ [solver]

fun add_solvers [] solvers = solvers
  | add_solvers [solver] solvers = add_solver (solver,solvers)
  | add_solvers [first,second] solvers =
      add_solver (second,add_solver (first,solvers))
  | add_solvers batch solvers =
      let
        fun add_indexed added batch =
          let
            fun collect (solver as {name,...} : Traverse.ssolver,
                         acc as (names,added)) =
              if Symtab.defined names name then acc
              else (Symtab.insert_set name names,solver::added)
            val initial = List.foldl
              (fn (solver,names) => Symtab.insert_set (#name solver) names)
              Symtab.empty added
            val (names,added) = List.foldl collect (initial,added) batch
            (* Index only incoming names. A duplicate-only batch can finish
               as soon as it has found those names in the existing list. *)
            fun remove_installed [] pending = pending
              | remove_installed (({name,...} : Traverse.ssolver)::rest)
                                 pending =
                  if Symtab.is_empty pending then pending
                  else remove_installed rest (Symtab.remove_set name pending)
            val pending = remove_installed solvers names
          in
            if Symtab.is_empty pending then solvers
            else if Portable.pointer_eq (names,pending) then
              solvers @ List.rev added
            else solvers @ List.rev
              (List.filter (Symtab.defined pending o #name) added)
          end
        fun finish added =
          if null solvers then List.rev added
          else
            let
              fun collect (solver as {name,...} : Traverse.ssolver, new) =
                if List.exists (fn s => #name s = name) solvers then new
                else solver::new
            in
              case List.foldl collect [] added of
                  [] => solvers
                | new => solvers @ new
            end
        (* A small set of distinct names is cheap to scan, even when
           repeated throughout a long batch. *)
        fun gather [] _ added = finish added
          | gather (batch as (solver as {name,...} : Traverse.ssolver)::rest)
                   room added =
              if List.exists (fn s => #name s = name) added then
                gather rest room added
              else if room = 0 then add_indexed added batch
              else gather rest (room - 1) (solver::added)
        fun skip_installed
              (batch as (solver : Traverse.ssolver)::rest)
              ((installed : Traverse.ssolver)::more) =
              if #name solver = #name installed then skip_installed rest more
              else batch
          | skip_installed batch _ = batch
      in
        case skip_installed batch solvers of
            [] => solvers
          | [solver] => add_solver (solver,solvers)
          | rest => gather rest (if at_least 65 rest then 8 else 64) []
      end

fun dedup_solvers solvers = add_solvers solvers []

fun strategy_of (SS s) = #strategy s
fun has_looper_id id ss =
  List.exists (fn entry => same_looper_id entry id)
    (#loopers (strategy_of ss))
fun has_solver name ss =
  let fun named {name=name',...} = name = name'
  in
    List.exists named (#unsafe_solvers (strategy_of ss)) orelse
    List.exists named (#safe_solvers (strategy_of ss))
  end

(* The single implementation of every strategy change.  The exported
   setters and the [build_from_history] replay both go through it, so the
   simpset a user builds and the one rebuilt from its history cannot
   drift apart. *)
fun apply_strategy_event event =
  map_strategy
    (case event of
         ADD_LOOPER_EVENT looper =>
           upd_loopers (fn ls => update_looper(looper,ls))
       | DEL_LOOPER_EVENT id =>
           upd_loopers (List.filter (fn entry => not (same_looper_id entry id)))
       | SET_LOOPER_EVENT looper => upd_loopers (K [looper])
       | ADD_UNSAFE_SOLVER_EVENT solver =>
           upd_unsafe_solvers (fn ss => add_solver(solver,ss))
       | ADD_SAFE_SOLVER_EVENT solver =>
           upd_safe_solvers (fn ss => add_solver(solver,ss))
       | SET_UNSAFE_SOLVERS_EVENT solvers => upd_unsafe_solvers (K solvers)
       | SET_SAFE_SOLVERS_EVENT solvers => upd_safe_solvers (K solvers)
       | REMOVE_SOLVER_EVENT name =>
           let fun keep {name=name',...} = name <> name'
           in upd_unsafe_solvers (List.filter keep) o
              upd_safe_solvers (List.filter keep)
           end
       | SET_SUBGOALER_EVENT subgoaler => upd_subgoaler (K subgoaler)
       | SET_COND_DEPTH_EVENT cond_depth => upd_cond_depth (K cond_depth)
       | SET_TERM_ORD_EVENT term_ord => upd_term_ord (K term_ord)
       | EXCLUDE_LOOPER_EVENT target =>
           upd_excl_splits (fn excl => Binaryset.add (excl,target))
       | SET_STRATEGY_EVENT strategy => K strategy)

fun strategy_op event ss =
  apply_strategy_event event ss |> record_strategy event

fun add_looper looper =
  strategy_op (ADD_LOOPER_EVENT (ordinary_looper looper))
fun set_looper looper =
  strategy_op (SET_LOOPER_EVENT (ordinary_looper looper))
fun add_unsafe_solver solver = strategy_op (ADD_UNSAFE_SOLVER_EVENT solver)
fun add_safe_solver solver = strategy_op (ADD_SAFE_SOLVER_EVENT solver)
fun set_unsafe_solvers solvers =
  strategy_op (SET_UNSAFE_SOLVERS_EVENT (dedup_solvers solvers))
fun set_safe_solvers solvers =
  strategy_op (SET_SAFE_SOLVERS_EVENT (dedup_solvers solvers))
fun set_subgoaler subgoaler =
  strategy_op (SET_SUBGOALER_EVENT (SOME subgoaler))
fun set_cond_depth depth =
  if depth < 0 then
    raise ERR ("set_cond_depth", "negative depth " ^ Int.toString depth)
  else strategy_op (SET_COND_DEPTH_EVENT (SOME depth))
fun set_term_ord term_ord = strategy_op (SET_TERM_ORD_EVENT (SOME term_ord))

(* Deleting an absent looper is a no-op; only the exported [del_looper]
   warns about it.  Resolved exclusion targets are known to be present. *)
fun del_looper_id_quiet id ss =
  if has_looper_id id ss then strategy_op (DEL_LOOPER_EVENT id) ss else ss

fun del_looper name ss =
  if has_looper_id (OrdinaryLooper,name) ss then
    strategy_op (DEL_LOOPER_EVENT (OrdinaryLooper,name)) ss
  else (HOL_WARNING "simpLib" "del_looper" ("No looper called " ^ name); ss)

fun remove_solver name ss =
  if has_solver name ss then strategy_op (REMOVE_SOLVER_EVENT name) ss else ss

(* The rule is analysed, and a malformed one rejected, here. *)
fun add_split th =
  let
    val rule = splitLib.analyse_rule th
    val tac = splitLib.SPLIT_RULE_TAC [rule]
  in
    strategy_op
      (ADD_LOOPER_EVENT
        (LooperEntry
          {kind=SplitLooper (splitLib.is_asm_rule rule),
           name=splitLib.split_thm_name th, apply=K tac}))
  end

fun strip_namespace prefix = Lib.total (Lib.unprefix prefix)

(* The split rule a split looper's display names: [looper_display] read
   back. *)
fun split_display_rule display =
  case strip_namespace "split " display of
      SOME name => SOME (false,name)
    | NONE =>
        case strip_namespace "split_asm " display of
            SOME name => SOME (true,name)
          | NONE => NONE

fun del_split name ss =
  let
    val ids =
      case split_display_rule name of
          SOME (asm,base) => [(SplitLooper asm,base)]
        | NONE => [(SplitLooper false,name),(SplitLooper true,name)]
  in
    List.foldl (fn (id,result) => del_looper_id_quiet id result) ss ids
  end

(* A tactic solver runs a tactic, which needs a context, but is called from
   conversions, which have none.  The simplifier tactics below record the
   context they are given, on their thread, for the length of the call.
   Outside one, a tactic solver proves against the ambient context. *)
local
  val current : Context.t option ThreadLocal.t = ThreadLocal.new ()
  fun get () = Option.join (ThreadLocal.get current)
in
  fun tactic_context () = get ()
  fun with_tactic_context (tac : tactic) : tactic = fn g => fn ctxt =>
    let
      val old = get ()
      fun reset () = ThreadLocal.set (current, old)
    in
      ThreadLocal.set (current, SOME ctxt);
      Portable.finally reset (fn () => tac g ctxt) ()
    end
end

(* The context a split or case name is resolved in: the tactic's, else, in
   a conversion, which has none, the ambient one. *)
fun split_context () =
  case tactic_context () of
      SOME ctxt => ctxt
    | NONE => Context.snapshot ()

(* The [split] rules and datatypes are those of the context the tactic runs
   in. *)
fun splitter_looper ss (asms, goal) ctxt =
  let
    val excluded = #excl_splits (strategy_of ss)
    val unfiltered = Binaryset.isEmpty excluded
    fun enabled target = not (Binaryset.member (excluded, target))
    fun enabled_named (name, rule) =
      enabled (SplitRule (splitLib.is_asm_rule rule, name))
    val named = splitLib.named_split_rules_of ctxt
    val persistent =
      map #2 (if unfiltered then named else List.filter enabled_named named)
    fun type_enabled ty =
      let val {Thy,Tyop,...} = dest_thy_type ty
      in
        enabled (CaseType Tyop) andalso
        enabled (CaseType (KernelSig.name_toString {Thy=Thy, Name=Tyop}))
      end
    val groups = splitLib.goal_split_rule_groups_of ctxt (goal :: asms)
    val datatype_rules =
      List.concat (map #2
        (if unfiltered then groups else List.filter (type_enabled o #1) groups))
  in
    splitLib.SPLIT_RULE_TAC (persistent @ datatype_rules) (asms, goal) ctxt
  end

val cases_simp =
  let
    val b = mk_var ("b", bool)
    val t = mk_var ("t", bool)
    val expand = SPECL [b,t,t] boolTheory.COND_EXPAND_IMP
    val identity = ISPECL [b,t] boolTheory.COND_ID
  in
    TRANS (SYM expand) identity
  end

val split_ss =
  named_merge_ss "split"
    [looper_ss ("splitter", splitter_looper), rewrites [cases_simp]]

datatype exclusion_target =
    ExcludeRule of rule_exclusion
  | ExcludeLooper of looper_kind * string
  | ExcludeSolver of string
  | ExcludeSplits of (bool * string) list
  | ExcludeCase of string

(* Membership in the split rules and case splits, rather than the lists
   themselves: ExclX asks these questions, and enumerating the case
   splits means walking all of [TypeBase.elts()]. *)
fun split_rule_exists ss (asm,name) =
  has_looper_id (SplitLooper asm,name) ss orelse
  List.exists
    (fn (name',rule) => name' = name andalso splitLib.is_asm_rule rule = asm)
    (splitLib.named_split_rules_of (split_context ()))

fun case_type_exists wanted =
  let
    (* Compare the common qualified spelling without building a string for
       each entry. Type names can contain dollar signs themselves. *)
    val qualified =
      case String.fields (equal #"$") wanted of
          [_] => K false
        | [theory,name] =>
            (fn (thy,tyop) => thy = theory andalso tyop = name)
        | _ => (fn (thy,tyop) =>
            wanted = KernelSig.name_toString {Thy=thy,Name=tyop})
    fun names tyinfo =
      let val (thy,tyop) = TypeBasePure.ty_name_of tyinfo
      in
        wanted = tyop orelse qualified (thy,tyop)
      end
  in
    List.exists names (TypeBase.elts_of (split_context ()))
  end

(* Only ExclX resolves targets. Bare names are first read as rule names
   by [munge_simpset_name]; only when that matches nothing do they fall
   through to the strategy targets. Multiple strategy kinds are ambiguous.
   Unlike literal Excl, an explicit extended exclusion with no target is
   an error. *)
fun no_target original =
  raise ERR ("process_tags", "ExclX did not match " ^ original)

fun ambiguous_target original =
  raise ERR
    ("process_tags",
     "ExclX name " ^ original ^
     " is ambiguous; qualify it with rule:, looper:, solver:, " ^
     "split:, or case:")

fun optional_target _ [] = NONE
  | optional_target _ [target] = SOME target
  | optional_target original _ = ambiguous_target original

(* Parse once for extended resolution and immediate application. History
   replay retains the resolved rule pattern, including for bare names. *)
fun resolve_exclusion munge {pending} ss original =
  let
    fun rule_target name pattern =
      let val excl = {original = name, pattern = pattern, strict = false}
      in
        if simpset_has_rule_target {pending=pending} excl ss
        then SOME excl
        else NONE
      end
  in
  case strip_namespace "rule:" original of
      SOME name =>
        (case Option.mapPartial (rule_target name)
                                (Lib.total excl_simpset_name name) of
             SOME excl => SOME (ExcludeRule excl)
           | NONE => no_target original)
    | NONE =>
      case strip_namespace "looper:" original of
          SOME name =>
            if has_looper_id (OrdinaryLooper,name) ss
            then SOME (ExcludeLooper (OrdinaryLooper,name))
            else no_target original
        | NONE =>
          case strip_namespace "solver:" original of
              SOME name =>
                if has_solver name ss then SOME (ExcludeSolver name)
                else no_target original
            | NONE =>
              case strip_namespace "split:" original of
                  SOME name =>
                    let
                      val candidates = [(false,name),(true,name)]
                    in
                      if List.exists (split_rule_exists ss) candidates
                      then SOME (ExcludeSplits candidates)
                      else no_target original
                    end
                | NONE =>
                  case strip_namespace "case:" original of
                      SOME name =>
                        if case_type_exists name
                        then SOME (ExcludeCase name)
                        else no_target original
                    | NONE =>
                      let
                        fun other_targets () =
                          let
                            val targets =
                              (if has_looper_id (OrdinaryLooper,original) ss
                               then [ExcludeLooper (OrdinaryLooper,original)]
                               else []) @
                              (if has_solver original ss
                               then [ExcludeSolver original] else []) @
                              (case split_display_rule original of
                                   SOME rule =>
                                     if split_rule_exists ss rule
                                     then [ExcludeSplits [rule]] else []
                                 | NONE =>
                                   case strip_namespace "split.case "
                                                        original of
                                       SOME name =>
                                         if case_type_exists name
                                         then [ExcludeCase name] else []
                                     | NONE => [])
                          in
                            case optional_target original targets of
                                NONE => no_target original
                              | target => target
                          end
                        (* A display name such as "split.case bool" is not
                           a rule name: it need not parse as one. *)
                        val rule_excl =
                          SOME {original=original,
                                pattern=munge original,
                                strict=false}
                          handle HOL_ERR _ => NONE
                      in
                        case rule_excl of
                            SOME excl =>
                              if simpset_has_rule_target {pending=pending}
                                                         excl ss
                              then SOME (ExcludeRule excl)
                              else other_targets ()
                          | NONE => other_targets ()
                      end
  end

fun exclude_split_rule (rule as (asm,name),ss) =
  strategy_op (EXCLUDE_LOOPER_EVENT (SplitRule rule))
    (del_looper_id_quiet (SplitLooper asm,name) ss)

fun apply_exclusion (target,ss) =
  case target of
      ExcludeRule excl => delete_exclusions true NONE [excl] ss
    | ExcludeLooper id => strategy_op (DEL_LOOPER_EVENT id) ss
    | ExcludeSolver solver => strategy_op (REMOVE_SOLVER_EVENT solver) ss
    | ExcludeSplits rules => List.foldl exclude_split_rule ss rules
    | ExcludeCase name => strategy_op (EXCLUDE_LOOPER_EVENT (CaseType name)) ss

datatype exclusion_request = LiteralExclusion of string
                           | ExtendedExclusion of string

(* Batch adjacent rule deletions, retaining their order and strictness.
   Pending patterns mask rules during extended resolution. Flush before a
   strategy event so history keeps the same order as direct application.
   Literal names never inspect the extended namespaces or strategy stores,
   and even unmatched ones record the same deletion as [-*]. *)
fun apply_exclusions ss [] = ss
  | apply_exclusions ss requests =
  let
    val munge = munge_simpset_name ()
    fun flush (ss,pending) =
      delete_exclusions true NONE (List.rev pending) ss
    fun step (LiteralExclusion name,(ss,pending)) =
          (ss,exclusion_of_name munge name :: pending)
      | step (ExtendedExclusion name,state as (ss,pending)) =
          case resolve_exclusion munge {pending=pending} ss name of
              NONE => state
            | SOME (ExcludeRule excl) => (ss,excl::pending)
            | SOME target => (apply_exclusion (target,flush state),[])
  in
    flush (List.foldl step (ss,[]) requests)
  end

fun mk_tactic_solver (name,tac) =
  let
    fun solve ({context_thms,...} : Traverse.simp_prover_ctxt) c =
      let
        val g = (map concl context_thms,c)
        val th = case tactic_context () of
                     SOME ctxt => Tactical.TAC_PROOF_in ctxt (g,tac)
                   | NONE => TAC_PROOF (g,tac)
      in
        (* Only the context theorems used, so that unused ones do not
           bring their hypotheses *)
        Lib.itlist (fn c => fn th =>
                       if HOLset.member (hypset th, concl c)
                       then PROVE_HYP c th else th)
                   context_thms th
      end
  in
    {name=name,solve=solve}
  end

 fun wk_mk_travrules (rels, congs) = let
   fun cong2proc th = let
     open Opening Travrules
     fun mk_refl (x as {Rinst=rel,arg= t}) = let
       val PREORDER(_,_,refl) = find_relation rel rels
     in
       refl x
     end
     val congproc = CONGPROC mk_refl th (* do not inline *)
   in
     (fn rel => Conv.QCHANGED_CONV o congproc rel) (* do not eta expand *)
   end
 in
   Travrules.TRAVRULES {relations = rels,
                       congprocs = [],
                       weakenprocs = map cong2proc congs}
 end

 fun add_weakener (wd as (rels,congs,dp)) (SS s) =
   let
     val history = ADDWEAKENER wd :: #history s
     val travrules =
       merge_travrules [#travrules s,wk_mk_travrules(rels,congs)]
     val dprocs = #dprocs s @ [dp]
   in
     SS {mk_rewrs = #mk_rewrs s, history = history,
         initial_net = #initial_net s, rewrite_sources = #rewrite_sources s,
         native_sources = #native_sources s, dprocs = dprocs,
         travrules = travrules, limit = #limit s,
         excluded = #excluded s, strategy = #strategy s}
   end

(* ----------------------------------------------------------------------
    add_relsimp : {trans,refl,weakenings,subsets} -> simpset -> simpset

    trans and refl are the transitivity and reflexivity theorems for the
    relation.  weakenings are theorems for turning (at least) equality goals
    into goals over the new relation.  subsets are theorems that help the
    munger: they say that certain forms imply rules for the relation.  For
    example, if using RTC R as the relation, then RTC_R, which states
      !x y. R x y ==> RTC R x y
    is a good subset theorem
   ---------------------------------------------------------------------- *)

 local
 fun dest_binop t = let
   val (fx,y) = dest_comb t
   val (f,x) = dest_comb fx
 in
   (f,x,y)
 end

 type relational_rewrite = control * thm * conv Susp.susp

 fun munge base subsets =
   let
     val isbase = Opening.samerel base
     (* A relation [add] makes a rule of matches the base relation or is a
        subset's.  Where those are headed by constants without type
        variables, it has the same constant for its head, so a theorem
        whose statement [tm] contains none of these gives no rule.  This
        opens no binder of [tm], unlike specialising the theorem. *)
     val heads = map (#1 o strip_comb) (base :: map #1 subsets)
     fun fixed t = is_const t andalso null (type_vars_in_term t)
     val mentions =
       if List.all fixed heads then
         let val tests = map free_in heads
         in fn tm => List.exists (fn test => test tm) tests end
       else fn _ => true
     fun add asms (th,n) =
       if is_forall (concl th) andalso not (mentions (concl th)) then n
       else
       let
         val th = SPEC_ALL th
         val conclusion = concl th
       in
         case total dest_binop conclusion of
             NONE => n
           | SOME (r,from,to) =>
               if same_const r boolSyntax.conjunction then
                 List.foldl (add asms) n (CONJUNCTS th)
               else if aconv r boolSyntax.implication then
                 add (from::asms) (UNDISCH th,n)
               else if isbase r then
                 let
                   val (th,bound) = dest_tagged_rewrite th
                   val looksloopy = aconv from to orelse
                     (Cond_rewr.is_var_perm (from,to) andalso
                      case bound of UNBOUNDED => true | _ => false)
                 in
                   if looksloopy then n
                   else
                     let
                       val th = List.foldl (fn (t,th) => DISCH t th) th asms
                       (* Preparation failures remain candidate failures. *)
                       val matcher = Susp.delay (fn () =>
                         PART_MATCH (rator o #2 o strip_imp) th)
                     in
                       Net.insert (rator conclusion, (bound,th,matcher)) n
                     end
                 end
               else
                 case List.find (fn (t,_) => aconv r t) subsets of
                     NONE => n
                   | SOME (_,sub_th) => add asms (MATCH_MP sub_th th,n)
       end
   in add [] end

 fun mk_reducer rel_t subsets initial_rewrites = let
   exception redExn of relational_rewrite Net.net
   fun munge_subset_th th = let
     val (_, impn) = strip_forall (concl th)
     val (a, _) = dest_imp impn
     val (f, _, _) = dest_binop a
   in
     (f, th)
   end
   val add_rule = munge rel_t (map munge_subset_th subsets)
   fun addcontext (ctxt, thms) = let
     val n = case ctxt of redExn n => n
                        | _ => raise ERR ("mk_reducer.addcontext",
                                          "Wrong sort of ctxt")
     val n' = List.foldl add_rule n thms
   in
     redExn n'
   end
   val initial_ctxt = addcontext (redExn Net.empty, initial_rewrites)
   fun applythm solver t (bound, th, matcher) = let
     val _ =
         trace(7, Trace.LZ_TEXT (fn () =>
           "Attempting rewrite: " ^ Hol_pp.thm_to_string th))
     fun dec() = case bound of
                   BOUNDED r =>
                     let val n = !r in
                       if n > 0 then r := n - 1
                       else raise ERR ("mk_reducer.applythm",
                                       "Bound exceeded on rwt.")
                     end
                 | UNBOUNDED => ()
     val matched = Susp.force matcher t
     fun do_sideconds th =
       case total liteLib.dest_imp (concl th) of
           NONE => (dec(); trace(2,Trace.REWRITING("?",t,th)); th)
         | SOME (h,_) =>
             let
               val _ = trace(3,Trace.SIDECOND_ATTEMPT h)
               val scond = solver h
               val _ = trace(2,Trace.SIDECOND_SOLVED scond)
             in
               do_sideconds (MP th scond)
             end
   in
     do_sideconds matched
   end

   val matches_relation = Opening.samerel rel_t
   fun apply {solver,conv,context,stack,relation = (relation,_)} t = let
     val _ = matches_relation relation orelse
             raise ERR ("mk_reducer.apply", "Wrong relation")
     val n = case context of redExn n => n
                           | _ => raise ERR ("apply", "Wrong sort of ctxt")
     val lookup_t = mk_icomb(relation,t)
     val _ = trace(7, Trace.LZ_TEXT(fn () =>
                     "Looking up " ^ Hol_pp.term_to_string lookup_t))
     val matches = Net.match lookup_t n
     val _ = trace(7, Trace.LZ_TEXT(fn () =>
                     "Found "^Int.toString (length matches)^" matches"))
   in
     tryfind (applythm (solver stack) lookup_t) matches
   end
 in
   Traverse.REDUCER {name = SOME ("reducer for "^Hol_pp.term_to_string rel_t),
                     addcontext = addcontext,
                     apply = apply,
                     initial = initial_ctxt}
 end

 val equality_po = let
   open Travrules
   val TRAVRULES {relations,...} = EQ_tr
 in
   hd relations
 end

 fun rsd_rel {refl,trans,weakenings,subsets,rewrs} =
     #1 (dest_binop (#2 (strip_forall (concl refl))))
 fun rsd_po {refl,trans,weakenings,subsets,rewrs} =
     Travrules.mk_preorder(trans,refl)
 in
 fun rsd_travrules (rsd as {refl,trans,weakenings,subsets,rewrs}) =
     wk_mk_travrules([rsd_po rsd, equality_po], weakenings)

 fun rsd_reducer rsd =
     mk_reducer (rsd_rel rsd) (#subsets rsd) (#rewrs rsd)

 fun add_relsimp (rsd as {refl,trans,weakenings,subsets,rewrs}) ss =
   let
     val rel_t = rsd_rel rsd
     val rel_po = rsd_po rsd
     val reducer = mk_reducer rel_t subsets rewrs
   in
     add_weakener ([rel_po, equality_po], weakenings, reducer) ss
   end
 end

 fun mk_named_rewrs mk_rewrs (nmopt, th) =
     let
       val ths = mk_rewrs th
       fun reduce {Thy,Name=s} th (i,A) =
           (i + 1,
            (SOME {Thy = Thy, Name = s ^ "." ^ Int.toString i}, th) :: A)
     in
       case nmopt of
           NONE => map (fn th => (NONE, th)) ths
         | SOME s => (1,[]) |> Portable.foldl' (reduce s) ths |> #2 |> List.rev
     end


 fun is_excluded (SS{excluded,...}) f =
     case frag_name f of
         SOME n => Binaryset.member(excluded, n)
       | NONE => false

 fun compile_native_named_rev event slot component named acc =
   let
     fun compile _ [] acc = acc
       | compile conjunct (rw::rest) acc =
           let val next = conjunct + 1
           in
             case mk_rewr_convdata rw of
                 SOME (cd as {source=SOME rewrite,bound,...}) =>
                   let
                     val origin = {event=event, slot=slot, component=component,
                                   conjunct=conjunct}
                     val source = RewriteSource
                       {origin=origin, rewrite=rewrite, bound=bound}
                   in compile next rest ((cd,source)::acc) end
               | _ => compile next rest acc
           end
   in
     compile 1 named acc
   end

 fun compile_native event mk_rewrs slot component item =
   List.rev (compile_native_named_rev event slot component
     (mk_named_rewrs mk_rewrs item) [])

 fun compile_native_rewrite event mk_rewrs {item=(nm,th),token} =
   let
     val item as (plain,input_control) = dest_tagged_rewrite th
     val rules = compile_native event mk_rewrs token 0 (nm,item)
     fun owns (_,RewriteSource {bound=NONE,...}) = true
       | owns (_,RewriteSource {bound=SOME (counter,_),...}) =
           case input_control of
               BOUNDED r => Portable.pointer_eq (r,counter)
             | UNBOUNDED => false
   in (plain,rules,List.all owns rules) end

 (* Compile in stages: decode every ordinary tag, derive all
    AC rules, run every rewrite maker, and only then make conversions.
    Carry origins through these stages without allocating new tokens. *)
 fun compile_frag_native event mk_rewrs ac rewrs =
   let
     val crewrs = map
       (fn {item=(nm,th),token} => (token,0,(nm,dest_tagged_rewrite th)))
       rewrs
     fun derive_ac {item,token} acc =
       let
         fun number _ [] = acc
           | number component (rw::rest) =
               (token,component,rw)::number (component + 1) rest
       in number 1 (mk_ac item []) end
     val acrewrs = Lib.itlist derive_ac ac crewrs
     val named = map
       (fn (slot,component,rw) =>
         (slot,component,mk_named_rewrs mk_rewrs rw)) acrewrs
   in
     List.rev (List.foldl
       (fn ((slot,component,rws),acc) =>
         compile_native_named_rev event slot component rws acc) [] named)
   end

 datatype rewrite_bundle = RewriteBundle of
   {parts : (ssfrag * int * prepared_native) list,
    rules : (thm * rewrite_source list) list,
    context : thm list}

 fun bundle_events parts =
   List.foldl
     (fn ((_,event,_),events) => Binaryset.add (events,event))
     (Binaryset.empty Int.compare) parts

 (* Compilation alone cannot prime an ambient reducer with supplied facts. *)
 fun prepare_rewrite_bundle (SS data) theorems =
   let
     val fragment = name_ss "PREPARED_REWRITES" (rewrites theorems)
     val event = source_token ()
     fun rule (slot as {item=(_,th),...}) =
       let val (plain,rules,slot_local) =
             compile_native_rewrite event (#mk_rewrs data) slot
       in (th,plain,rules,slot_local) end
     val compiled = map rule (#rewrs (D fragment))
     val native = {rules=List.concat (map #3 compiled),
                   slot_local=List.all #4 compiled}
   in
     RewriteBundle
       {parts=[(fragment,event,native)],
        rules=map (fn (th,_,rules,_) => (th,map #2 rules)) compiled,
        context=map #2 compiled}
   end

 fun rewrite_bundle_rules (RewriteBundle {rules,...}) = rules

 (* Combine already compiled bindings; preserve each event and control. *)
 fun combine_rewrite_bundles bundles =
   let
     val data = map (fn RewriteBundle data => data) bundles
     val parts = List.concat (map #parts data)
     val _ = Binaryset.numItems (bundle_events parts) = length parts orelse
       raise ERR ("combine_rewrite_bundles","duplicate binding")
   in RewriteBundle
        {parts=parts,rules=List.concat (map #rules data),
         context=List.concat (map #context data)} end

 datatype view_sources = BundleSources | AvailableSources

 fun add_frag_native view_sources install native_override memo suspended
       rebind event (ss, f) =
   let
   val SS sset = ss
   val SSFRAG_CON ssf = f
   val mk_rewrs' = #mk_rewrs sset
   val history = #history sset
   val travrules = #travrules sset
   val initial_net = #initial_net sset
   val dprocs' = #dprocs sset
   val {convs,rewrs,filter,ac,views,dprocs,congs,threaded_congs,
        relsimps,...} = ssf
   (* Compiling depends only on the event, the fragment's rewrites and
      the maker reaching the fragment, so a replay reaching it with the
      same maker reuses the rules, and passes on the same maker.  Bounded
      rules are compiled again, for fresh counters. *)
   val reused =
     case memo of
         SOME (memo as {maker,...}) =>
           if Portable.pointer_eq (maker,mk_rewrs') then SOME memo else NONE
       | NONE => NONE
   val mk_rewrs = case (reused,filter) of
                    (SOME {result,...},_) => result
                  | (NONE,SOME f) => f oo mk_rewrs'
                  | (NONE,NONE) => mk_rewrs'
   val all_native = case (native_override,reused) of
       (SOME {rules,...},_) => rules
     | (NONE,SOME {rules=SOME rules,...}) => rules
     | (NONE,_) => compile_frag_native event mk_rewrs' ac rewrs
   val (retained,removed_native) =
     if null suspended then (all_native,[])
     else
       let val removed = source_finder suspended #2 all_native
       in List.partition (fn (_,source) => not (isSome (removed source)))
            all_native
       end
   val native = case rebind of NONE => retained | SOME bind => bind retained
   val input = {net = initial_net, rewrite_sources = #rewrite_sources sset,
                native_sources = #native_sources sset}
   (* What installing makes depends only on the rules, the fragment's
      conversions and views, and what they are installed in.  A replay
      finds the views installing found, by the same sources, and their
      conversions compiled then. *)
   val installed =
     case memo of
         SOME {native = previous,input = was,output,...} =>
           if Portable.pointer_eq (previous,native) andalso
              same_installed (was,input)
           then SOME output
           else NONE
       | NONE => NONE
   val native_sources =
     case installed of
         SOME {native_sources,...} => native_sources
       | NONE =>
           List.foldr (fn ((_,source),sources) => source::sources)
             (#native_sources sset) native
   fun bind_view NONE compiled = compiled
     | bind_view (bound as SOME (pair as (counter,declared))) compiled =
         case compiled of
             SOME (data as
                {bound=SOME (r,n),thypart,cd,legacy,source,prepared}) =>
               if not (Portable.pointer_eq (r,counter)) then
                 SOME (rebind_convdata data pair)
               else if n = declared then compiled
               else SOME {thypart=thypart,cd=cd,legacy=legacy,source=source,
                          prepared=prepared,bound=bound}
           | SOME data => SOME (rebind_convdata data pair)
           | NONE => NONE
   fun compile_view (source,view,cached)
         (current as RewriteSource {rewrite=(nm,_),bound,...}) =
     let
       val compiled = case cached of
           NONE =>
             let val control =
                   case bound of NONE => UNBOUNDED | SOME (r,_) => BOUNDED r
             in mk_rewr_convdata (nm,(view,control)) end
         | SOME data => data
       (* A fresh matcher may see a partially spent counter. Retain the
          source's declaration so a later reset replenishes it fully. *)
       val compiled = bind_view bound compiled
     in
       (Option.map (fn data => (data,current)) compiled,
        (source,view,SOME compiled))
     end
   fun retain_view find (entry as (source,_,_)) =
     case find source of
         NONE => (NONE,entry)
       | SOME current => compile_view entry current
   val compiled_views =
     if null views then []
     else case view_sources of
         BundleSources =>
           let
             val find = source_finder (map #2 native) #1 views
             fun own_view (entry as (source,_,_)) =
               case find source of
                   NONE => NONE
                 | SOME current => SOME (compile_view entry current)
           in List.mapPartial own_view views
           end
       | AvailableSources =>
           if isSome native_override andalso at_least 4 views then
             let
               (* Replay also considers ambient sources when a view's
                  own source is missing or has changed. *)
               val own = source_finder (map #2 native) #1 views
               val ambient = Susp.delay
                 (fn () => source_finder (#native_sources sset) #1 views)
               fun find source =
                 case own source of
                     NONE => Susp.force ambient source
                   | found => found
             in map (retain_view find) views end
           else map (retain_view (source_finder native_sources #1 views)) views
   val view_convs = List.mapPartial #1 compiled_views
   fun install_rule (data,RewriteSource {origin,...}) =
     net_add_conv (SOME origin) data
   (* Install from the end so fragment conversions retain priority over
      native rewrites, and native rewrites retain priority over views. *)
   val net =
     case installed of
         SOME {net,...} => net
       | NONE =>
           if not install then initial_net
           else
             itlist install_rule view_convs initial_net
             |> itlist install_rule native
             |> (fn net => net_add_convs net convs)
   fun travrel (TRAVRULES{relations,...}) = relations
   val sset_rels = travrel travrules
   (* give the existing dprocs the rewrs as additional context -
      assume the provided dprocs in the frag have already been
      primed *)
   fun reduced_context slots =
     let
       val affected = List.mapPartial
         (fn (_,source as RewriteSource {origin,...}) =>
           if #component origin = 0 andalso
              Binaryset.member (slots,#slot origin) then SOME source
           else NONE) native
       val retained_slots = grouped_by Int.compare
         (fn RewriteSource {origin,...} => #slot origin) affected
       fun payload (RewriteSource {rewrite=(_,th),bound,...}) =
         case bound of NONE => th
           | SOME (_,declared) => BoundedRewrites.Ntimes th declared
       fun context {item=(_,theorem),token} =
         if Binaryset.member (slots,token) then
           map payload (group_items retained_slots token)
         else [theorem]
     in
       List.concat (map context rewrs)
     end
   (* A slot that lost an ordinary rewrite reconstructs its context facts,
      including validation of their declared bounds. AC components never
      contribute their source theorem to this context.  Also returns
      whether no reducer was given a bounded fact, of which a relation's
      reducer makes a counter (Once, Ntimes). *)
   fun prime () =
     let
       val relreducers = map rsd_reducer relsimps
       val unbounded = not (List.exists (List.exists bound_tagged o #rewrs)
                                        relsimps)
     in
     if null dprocs' andalso null removed_native then
       (dprocs @ relreducers,unbounded)
     else
       let
         val reduced_slots = List.foldl
           (fn ((_,RewriteSource {origin,...}),slots) =>
             if #component origin = 0 then Binaryset.add (slots,#slot origin)
             else slots)
           (Binaryset.empty Int.compare) removed_native
         val context_thms =
           if Binaryset.isEmpty reduced_slots then map (#2 o #item) rewrs
           else reduced_context reduced_slots
         val context_thms =
           if isSome native_override then
             map (#1 o dest_tagged_rewrite) context_thms
           else context_thms
       in
         (map (Traverse.addctxt context_thms) dprocs' @ dprocs @ relreducers,
          unbounded andalso
          (null dprocs' orelse not (List.exists bound_tagged context_thms)))
       end
     end
   (* Reducers are taken to be functions of their context, except for
      the counters a relation's reducer makes of bounded facts, so
      priming is reused only where it gave no reducer a bounded fact.
      The context given depends only on the fragment's rewrites and,
      through the maker, on those of its rules that are suspended. *)
   val (new_dprocs,reusable) =
     case reused of
         SOME {reducers,facts,suspended=previous,primed=SOME primed,...} =>
           if Portable.pointer_eq (reducers,dprocs') andalso
              (null dprocs' orelse
               Portable.pointer_eq (facts,rewrs) andalso
               Portable.pointer_eq (previous,suspended))
           then (primed,true)
           else prime ()
       | _ => prime ()
   val strategy = #strategy sset
   val strategy =
     if null (#loopers ssf) andalso null (#unsafe_solvers ssf) andalso
        null (#safe_solvers ssf) then strategy
     else
       strategy
       |> upd_loopers (update_loopers (#loopers ssf))
       |> upd_unsafe_solvers (add_solvers (#unsafe_solvers ssf))
       |> upd_safe_solvers (add_solvers (#safe_solvers ssf))
 in
   let
     fun retain_source ({source,...} : tagged_convdata,sources) =
       case source of NONE => sources | SOME source => source::sources
     val view_rewrites =
       List.foldr (fn ((data,_),sources) => retain_source (data,sources))
         (#rewrite_sources sset) view_convs
     val rewrite_sources =
       case installed of
           SOME {rewrite_sources,...} => rewrite_sources
         | NONE =>
             List.foldr retain_source
               (List.foldr
                  (fn ((data,_),sources) => retain_source (data,sources))
                  view_rewrites native) convs
     fun merge () =
       case (sset_rels,congs,threaded_congs,relsimps) of
           ([_],[],[],[]) => travrules
         | _ =>
             let
               val reltravs = map rsd_travrules relsimps
               val relations =
                 sset_rels @ List.concat (map travrel reltravs)
             in
               merge_travrules
                 (travrules::mk_travrules relations congs::
                  (if null threaded_congs then reltravs
                   else Travrules.mk_threaded_travrules relations
                                                    threaded_congs::reltravs))
             end
     (* The traversal rules a fragment makes depend only on those it
        is added to. *)
     val merged =
       case memo of
           SOME {travrules=previous,merged,...} =>
             if Portable.pointer_eq (previous,travrules) then merged
             else merge ()
         | NONE => merge ()
     val rules =
       if isSome native_override orelse
          List.exists (source_is_bounded o #2) all_native
       then NONE
       else SOME all_native
     (* A replay that does not install records what installing made
        before *)
     val (native,input,output) =
       case (install,installed,memo) of
           (false,NONE,SOME {native,input,output,...}) =>
             (native,input,output)
         | _ =>
             (native,input,
              {net=net,rewrite_sources=rewrite_sources,
               native_sources=native_sources})
     val history = ADDFRAG
       (if null views then f else setfrag_views (map #2 compiled_views) f,
        event,
        native_override,suspended,
        {maker=mk_rewrs',result=mk_rewrs,rules=rules,travrules=travrules,
         merged=merged,reducers=dprocs',facts=rewrs,
         suspended=suspended,
         primed=if reusable then SOME new_dprocs else NONE,
         native=native,input=input,output=output})
       :: history
   in
     SS {mk_rewrs = mk_rewrs, history = history, initial_net = net,
         rewrite_sources = rewrite_sources, native_sources = native_sources,
         dprocs = new_dprocs, travrules = merged, limit = #limit sset,
         excluded = #excluded sset, strategy = strategy}
   end
 end

 fun add_fragment (ss,fragment) =
   add_frag_native AvailableSources true NONE NONE [] NONE
     (source_token ()) (ss,fragment)

 fun op++ (ss,fragment) =
   (* A prohibited addition preserves the simpset and source serial. *)
   if is_excluded ss fragment then ss else add_fragment (ss,fragment)

 fun setexcluded e (SS s) =
   SS {mk_rewrs = #mk_rewrs s, history = #history s,
       initial_net = #initial_net s, rewrite_sources = #rewrite_sources s,
       native_sources = #native_sources s, dprocs = #dprocs s,
       travrules = #travrules s, limit = #limit s,
       excluded = e, strategy = #strategy s}

 fun unexclude name (ss as SS data) =
   if Binaryset.isEmpty (#excluded data) then ss
   else
     setexcluded (Binaryset.delete (#excluded data,name)) ss
     handle NotFound => ss

 (* Installs a bundle not yet in the simpset. *)
 fun add_rewrite_bundle (RewriteBundle {parts,...}) views ss =
   let
     val views_by_event = grouped_by Int.compare (source_event o #1) views
     fun install ((fragment,event,native),ss) =
       let
         val name = valOf (frag_name fragment)
         val ss = unexclude name ss
         val fragment =
           case group_items views_by_event event of
               [] => fragment
             | views => setfrag_views (map (fn (s,th) => (s,th,NONE)) views)
                          fragment
       in add_frag_native BundleSources true (SOME native) NONE [] NONE event
            (ss,fragment) end
   in List.foldl install ss parts end

 fun install_rewrite_bundle (bundle as RewriteBundle {parts,...}) views
       (ss as SS data) =
   let
     fun installed_single _ [] = false
       | installed_single event (ADDFRAG (_,previous,_,_,_)::rest) =
           previous = event orelse installed_single event rest
       | installed_single event (_::rest) = installed_single event rest
     val duplicate =
       case parts of
           [] => false
         | [(_,event,_)] => installed_single event (#history data)
         | _ =>
             let
               val events = bundle_events parts
             in
               List.exists
                 (fn ADDFRAG (_,previous,_,_,_) =>
                       Binaryset.member (events,previous)
                   | _ => false)
                 (#history data)
             end
   in
     if duplicate then
       raise ERR ("install_rewrite_bundle","binding already installed")
     else add_rewrite_bundle bundle views ss
   end

val mk_simpset = foldl (fn (f,ss) => ss ++ f) empty_ss

fun set_mk_rewrs mk_rewrs (SS s) =
  SS {mk_rewrs = mk_rewrs, history = #history s,
      initial_net = #initial_net s, rewrite_sources = #rewrite_sources s,
      native_sources = #native_sources s, dprocs = #dprocs s,
      travrules = #travrules s, limit = #limit s,
      excluded = #excluded s, strategy = #strategy s}

(* Ordinary replay resets declared quotas, including a quota shared by
   several compiled conjuncts. Prepared shapes need no rewrite-maker call. *)
fun freshen_prepared_native (native as {rules,slot_local}) =
  if not (List.exists (source_is_bounded o #2) rules) then native
  else let
    val fresh =
      if slot_local then
        (* Each slot has its own counter and its rules remain contiguous. *)
        let
          val last = ref NONE
          fun next slot declared =
            let val current = ref declared
            in last := SOME (slot,current); current end
        in fn slot => fn _ => fn declared =>
          case !last of
              SOME (previous,current) =>
                if slot = previous then current
                else next slot declared
            | NONE => next slot declared
        end
      else
        (* A custom maker may have shared a counter across distinct slots. *)
        let val counters = ref []
        in fn _ => fn counter => fn declared =>
          case List.find (fn (old,_) => Portable.pointer_eq (old,counter))
                         (!counters) of
              SOME (_,current) => current
            | NONE =>
                let val current = ref declared
                in counters := (counter,current) :: !counters; current end
        end
    fun reset (pair as (data,RewriteSource {origin,rewrite,bound})) =
      case bound of
          NONE => pair
        | SOME (counter,declared) =>
            let
              val current = fresh (#slot origin) counter declared
              val data = rebind_convdata data (current,declared)
            in (data,RewriteSource
                 {origin=origin,rewrite=rewrite,bound=SOME (current,declared)})
            end
  in {rules=map reset rules,slot_local=slot_local} end

(* Without [install], the net is not built and is left as a replay
   reaches it first *)
fun build_from_history_with rebind install h0 =
    let
      fun foldthis (hi, ss) =
          case hi of
              ADDFRAG (sf,event,cached,suspended,memo) =>
                let
                  val native = case rebind of
                      NONE => Option.map freshen_prepared_native cached
                    | SOME _ => cached
                in
                  add_frag_native AvailableSources install native (SOME memo)
                    suspended rebind event (ss,sf)
                end
            | DELETE_EVENT (excls,memo) =>
                let val replay = replay_exclusion (munge_simpset_name ())
                in
                  delete_exclusions install (SOME memo) (map replay excls) ss
                end
            | ADDWEAKENER wd => add_weakener wd ss
            | STRATEGY_EVENT event => strategy_op event ss
            | SET_MK_REWRS mk_rewrs =>
                set_mk_rewrs mk_rewrs ss
                |> fupdhistory (fn h => SET_MK_REWRS mk_rewrs::h)
    in
      List.foldl foldthis empty_ss (List.rev h0)
    end

fun build_from_history h0 = build_from_history_with NONE true h0

fun rebind_source_controls get_current =
  let
    val current = Susp.delay get_current
    fun rebind index
          (pair as (data,source as RewriteSource {origin,rewrite,...})) =
      if not (source_is_bounded source) then pair
      else
        case Binarymap.peek (index,source) of
            SOME (previous as RewriteSource
                    {bound=bound as SOME (counter,declared),...}) =>
              if not (same_rewrite_source (previous,source)) orelse
                 (case #bound data of
                      SOME (r,_) => Portable.pointer_eq (r,counter)
                    | NONE => false)
              then pair
              else (rebind_convdata data (counter,declared),
                    RewriteSource {origin=origin,rewrite=rewrite,bound=bound})
          | _ => pair
  in
    fn native =>
      if List.exists (source_is_bounded o #2) native then
        map (rebind (Susp.force current)) native
      else native
  end

fun suspend_rewrite_sources [] ss = ss
  | suspend_rewrite_sources requested (ss as SS data) =
    let
      val sources = #native_sources data
      val (current,complete) = queried_source_index requested sources
      fun active source =
        case Binarymap.peek (current,source) of
            SOME installed =>
              if same_rewrite_source (source,installed) then SOME installed
              else NONE
          | NONE => NONE
    in
      case List.mapPartial active requested of
          [] => ss
        | removed =>
            let
              val removed = HOLset.listItems
                (HOLset.addList (HOLset.empty rewrite_source_compare,removed))
              val removed_by_event = grouped_by Int.compare source_event removed
              fun suspend
                    (item as ADDFRAG (fragment,event,prepared,previous,
                                      memo)) =
                    (case group_items removed_by_event event of
                         [] => item
                       | removed =>
                           ADDFRAG (fragment,event,prepared,removed @ previous,
                                    memo))
                | suspend item = item
              (* Use the full index if a bounded survivor needs it. All
                 entries must participate in last-at-origin selection. *)
              val rebind = rebind_source_controls
                (fn () => if complete then current
                          else source_index (K true) sources)
            in
              build_from_history_with (SOME rebind) true
                (map suspend (#history data))
                |> fupdlimit (fn _ => #limit data)
                |> setexcluded (#excluded data)
            end
    end

(* Whether a history item adds a fragment named in `names`; the name ""
   stands for the unnamed fragments. *)
fun adds_named_frag names =
  let val member = names_member names o frag_name
  in fn ADDFRAG (f,_,_,_,_) => member f | _ => false end

fun remove_ssfrags_with_controls _ [] _ = raise Conv.UNCHANGED
  | remove_ssfrags_with_controls preserve names
      (SS{history,limit,excluded,native_sources,...}) =
    let
      val removes = adds_named_frag names
      (* Check the prefix once and copy it only if a fragment is removed. *)
      fun remove_first _ [] = raise Conv.UNCHANGED
        | remove_first n (item::rest) =
            if removes item then
              List.take (history,n) @ List.filter (not o removes) rest
            else remove_first (n + 1) rest
      val history' = remove_first 0 history
      val rebind = if not preserve then NONE else
        SOME (rebind_source_controls
          (fn () => source_index source_is_bounded native_sources))
    in
      build_from_history_with rebind true history'
        |> fupdlimit (fn _ => limit) |> setexcluded excluded
    end

fun remove_ssfrags names ss = remove_ssfrags_with_controls false names ss

(* An invocation replay shares each compatible surviving native counter. *)
fun remove_ssfrags_preserving_controls names ss =
  remove_ssfrags_with_controls true names ss

(* Drops from every fragment the rewrites a predicate rejects, leaving
   the rest of the simpset's history in place.  Rebuilding a simpset
   from `ssfrags_of` instead keeps the ADDFRAGs alone, so a rewrite the
   simpset had removed by name comes back, and so do its `excluded`
   set, its limit and its rewrite maker: the result is not the simpset
   it was filtered from.  Going through `build_from_history` is what
   `remove_ssfrags` does for the same reason.

   Returns the simpset itself where the predicate rejects nothing, so
   the common case costs no replay, and never raises Conv.UNCHANGED. *)
fun filter_rewrites_with_controls preserve keep
      (ss as SS{history,limit,excluded,native_sources,initial_net,...}) =
    let
      (* The rewrites kept, if the predicate rejects one *)
      fun retained_rewrites rewrs =
        let
          fun retain ({item,...} : (thname option * thm) source_slot) =
            keep item
          val retained = filter_shared retain rewrs
        in
          if Portable.pointer_eq (retained,rewrs) then NONE
          else SOME retained
        end
      (* A filtered fragment, with its event and the slots whose rules it
         keeps, and the rules it installed that it drops *)
      fun filtered (ADDFRAG (f,event,cached,suspended,memo)) =
            let
              val {rewrs,ac,...} = D f
            in
              case retained_rewrites rewrs of
                  NONE => NONE
                | SOME retained =>
                  let
                    val slots = Binaryset.addList (Binaryset.empty Int.compare,
                      map #token retained @ map #token ac)
                    (* Compiling is slot by slot, so the rules of the
                       retained slots are what compiling the retained
                       rewrites gives. *)
                    fun kept_rule (_,RewriteSource {origin,...}) =
                      Binaryset.member (slots,#slot origin)
                    val retain = List.filter kept_rule
                  in
                    SOME (ADDFRAG (setfrag_rewrs retained f,event,
                      Option.map (fn {rules,slot_local} =>
                        {rules=retain rules,slot_local=slot_local}) cached,
                      suspended,
                      let
                        val {maker,result,rules,travrules,merged,
                             reducers,facts,suspended,primed,native,input,
                             output} = memo
                      in
                        {maker=maker,result=result,
                         rules=Option.map retain rules,
                         travrules=travrules,merged=merged,
                         reducers=reducers,facts=facts,suspended=suspended,
                         primed=primed,native=native,input=input,
                         output=output}
                      end),
                      ((event,slots),
                       List.filter (not o kept_rule) (#native memo)))
                  end
            end
        | filtered _ = NONE
      fun updated (item,(items,kept)) =
        case filtered item of
            NONE => (item::items,kept)
          | SOME (item,dropped) => (item::items,dropped::kept)
      (* Only build a new history when a rewrite was dropped. *)
      fun first_changed _ [] = NONE
        | first_changed n (item::rest) =
            case filtered item of
                NONE => first_changed (n + 1) rest
              | SOME (changed,dropped) =>
                  let val (rest,kept) = List.foldr updated ([],[]) rest
                  in
                    SOME (List.take (history,n) @ changed :: rest,
                          dropped :: kept)
                  end
      (* A replay compiles rules fresh only where they are bounded, and
         finds a view again exactly where it finds the view's source, a
         rule it keeps.  So without bounded rules it makes the net it was
         built from less the rules of the dropped rewrites and of their
         views.  Removing entries keeps the order of the others in every
         node of the net, so lookups give what a rebuilt net gives, and
         the net is not rebuilt.  Those rules are entered under their
         own keys, or a view's, so only the entries there are tested. *)
      val installs = List.exists source_is_bounded native_sources
      fun view_rules (ADDFRAG (f,_,_,_,_)) =
            List.mapPartial (fn (_,_,cached) => Option.join cached)
              (#views (D f))
        | view_rules _ = []
      fun dropped kept ({origin,...} : net_conv_info) =
        case origin of
            NONE => false
          | SOME {event,slot,...} =>
              case List.find (fn (e,_) => e = event) kept of
                  NONE => false
                | SOME (_,slots) => not (Binaryset.member (slots,slot))
    in
      case first_changed 0 history of
          NONE => ss
        | SOME (history',changes) =>
        let
          val kept = map #1 changes
          val rules = List.concat (map (map #1 o #2) changes) @
                      List.concat (map view_rules history)
          fun remove rule =
            Ho_Net.vfilter_at (entry_key rule) (not o dropped kept)
          val rebind = if not preserve then NONE else
            SOME (rebind_source_controls
              (fn () => source_index source_is_bounded native_sources))
          val replayed =
            build_from_history_with rebind installs history'
            |> fupdlimit (fn _ => limit) |> setexcluded excluded
        in
          if installs then replayed
          else ssupd_net (fn _ => itlist remove rules initial_net) replayed
        end
    end

val filter_rewrites = filter_rewrites_with_controls false
val filter_rewrites_preserving_controls = filter_rewrites_with_controls true

(* Like `remove_ssfrags`, but additionally records the names so that any
   subsequent `++` of a fragment with one of those names is silently
   skipped.  `force_add` is the override that bypasses (and clears) this
   prohibition for a given fragment.  Never raises Conv.UNCHANGED.

   `++` never adds a fragment whose name is in `excluded`, so only the
   fragments named in `names` need dropping here. *)
fun exclude_ssfrags names (SS{history,limit,excluded,...}) =
    build_from_history (List.filter (not o adds_named_frag names) history)
      |> fupdlimit (fn _ => limit)
      |> setexcluded (Binaryset.addList (excluded, names))

(* Force-include a fragment, even if its name is in the simpset's
   excluded set — and remove that name from the excluded set so that
   subsequent `++` of the same fragment also succeeds. *)
fun force_add ss f =
    case frag_name f of
        SOME name => add_fragment (unexclude name ss,f)
      | NONE => add_fragment (ss,f)

fun clear_rules (SS s) =
  let
    val strategy = upd_loopers (K []) (#strategy s)
    (* Rules and fragment loopers are dropped; every other strategy field is
       retained as one value, so adding a field cannot make replay lose it. *)
    val history =
      [STRATEGY_EVENT (SET_STRATEGY_EVENT strategy),
       SET_MK_REWRS (#mk_rewrs s)]
  in
    SS {mk_rewrs = #mk_rewrs s, history = history, initial_net = empty,
        rewrite_sources = [], native_sources = [], dprocs = [],
        travrules = EQ_tr, limit = #limit s, excluded = #excluded s,
        strategy = strategy}
  end

(* Whether a simpset has decision procedures, solvers or a subgoaler,
   which may use any context theorem *)
fun reads_context (SS {dprocs,strategy,...}) =
  not (null dprocs) orelse isSome (#subgoaler strategy) orelse
  not (null (#unsafe_solvers strategy)) orelse
  not (null (#safe_solvers strategy))

(* Conversion identities survive replay; deletions affect their keys too. *)
fun rewrite_context_changes (old_ss as SS old,current_ss as SS current) =
  if Portable.pointer_eq (old_ss,current_ss) then
    {keys=[], rebuild=false, context_sensitive=reads_context old_ss}
  else
  let
    val same_history = Portable.pointer_eq (#history old,#history current)
    fun snapshot history =
      let
        fun scan [] _ convs structural makers =
              (convs,structural,makers)
          | scan (item::rest) excluded convs structural makers =
              case item of
                  DELETE_EVENT (excls,_) =>
                    let
                      val matches =
                        prepare_entry_name_match (map #pattern excls)
                    in
                      scan rest (matches::excluded) convs structural makers
                    end
                | ADDFRAG (SSFRAG_CON f,event,_,_,_) =>
                    let
                      fun add ([],_,found) = found
                        | add ({thypart,cd={name,key,...},...}::cs,i,found) =
                            if List.exists (fn matches => matches thypart name)
                                           excluded then
                              add (cs,i+1,found)
                            else add (cs,i+1,((event,i),key)::found)
                      val special =
                        not (null (#ac f) andalso null (#dprocs f) andalso
                             null (#congs f) andalso
                             null (#threaded_congs f) andalso
                             null (#relsimps f) andalso
                             null (#views f)) orelse Option.isSome (#filter f)
                    in
                      scan rest excluded (add (#convs f,1,convs))
                        (if special then item::structural else structural)
                        makers
                    end
                | ADDWEAKENER _ =>
                    scan rest excluded convs (item::structural) makers
                | SET_MK_REWRS f =>
                    scan rest excluded convs structural (f::makers)
                | _ => scan rest excluded convs structural makers
      in scan history [] [] [] [] end
    (* Fragment and strategy additions preserve the conversion entries in
       the shared suffix. Strategy fields are compared separately below. *)
    fun added_event (item::rest) previous =
          if Portable.pointer_eq (rest,previous) then
            case item of
                ADDFRAG (SSFRAG_CON {views,...},_,_,_,_) =>
                  SOME ([item],null views)
              | STRATEGY_EVENT _ =>
                  SOME ([],Portable.pointer_eq
                    (#native_sources old,#native_sources current))
              | _ => NONE
          else NONE
      | added_event _ _ = NONE
    fun changed_histories (old as _::_, current as _::_) =
          (case added_event current old of
               SOME (events,viewless) => ([],events,viewless)
             | NONE =>
                 case added_event old current of
                     SOME (events,viewless) => (events,[],viewless)
                   | NONE => (old,current,false))
      | changed_histories (old,current) = (old,current,false)
    val (old_history,new_history,viewless_delta) =
      if same_history then ([],[],false)
      else changed_histories (#history old,#history current)
    val (old_convs,old_structure,old_makers) = snapshot old_history
    val (new_convs,new_structure,new_makers) = snapshot new_history
    (* A view event can survive while its compiled dependency disappears.
       Inspect installed compatibility, not just the event/cache identity.
       Cached rejected shapes and inactive stale handles contribute no view;
       neither inspection nor quota consumption prepares a matcher. *)
    fun active_views history queries sources =
      let
        fun active installed
              (source as RewriteSource {origin,...},_,
               SOME (SOME (data:tagged_convdata))) =
              if Binaryset.member (installed,#event origin) andalso
                 (case Binarymap.peek (sources,source) of
                      SOME current => same_rewrite_source (source,current)
                    | NONE => false)
              then Option.map #2 (#source data) else NONE
          | active _ _ = NONE
        val wanted = List.foldl
          (fn (source,events) => Binaryset.add (events,source_event source))
          (Binaryset.empty Int.compare) queries
        (* A source must already exist when a view is installed. Visit
           the relevant events in installation order, including a view's
           own bundle event. A later reinstall must leave a view stale. *)
        fun select (ADDFRAG (SSFRAG_CON {views,...},event,_,_,_),selected) =
              let val tracked = Binaryset.member (wanted,event)
              in
                if tracked orelse not (null views)
                then (views,event,tracked)::selected else selected
              end
          | select (_,selected) = selected
        fun add_views _ _ [] _ found = found
          | add_views installed event ((entry as (source,_,_))::rest)
                i found =
              case active installed entry of
                  NONE => add_views installed event rest (i+1) found
                | SOME th => add_views installed event rest (i+1)
                    (((event,i),source,th)::found)
        fun scan [] _ found = List.rev found
          | scan ((views,event,tracked)::rest) installed found =
              let
                val installed =
                  if tracked then Binaryset.add (installed,event)
                  else installed
              in
                scan rest installed (add_views installed event views 1 found)
              end
      in
        scan (List.foldl select [] history) (Binaryset.empty Int.compare) []
      end
    (* The same bundle event may be installed into separate sets with
       different attached views. Compare compiled statements, not proofs. *)
    fun same_view ((a,s,v),(b,t,w)) =
      a = b andalso same_rewrite_source (s,t) andalso
      aconv (concl v) (concl w) andalso HOLset.equal (hypset v,hypset w)
    fun active_views_of history sources =
      let
        fun collect_view ((source,_,SOME (SOME _)),queries) = source::queries
          | collect_view (_,queries) = queries
        fun collect (ADDFRAG (SSFRAG_CON {views,...},_,_,_,_),queries) =
              List.foldl collect_view queries views
          | collect (_,queries) = queries
      in
        case List.foldl collect [] history of
            [] => []
          | queries =>
              active_views history queries
                (#1 (queried_source_index queries sources))
      end
    fun views_changed () =
      (* A strategy addition leaves views and their sources alone. A
         viewless fragment introduces sources only for its own event. *)
      not (viewless_delta orelse
           (same_history andalso
            Portable.pointer_eq (#native_sources old,#native_sources current)))
      andalso not (ListPair.allEq same_view
        (active_views_of (#history old) (#native_sources old),
         active_views_of (#history current) (#native_sources current)))
    fun same_rules (a : prepared_native) (b : prepared_native) =
      Portable.pointer_eq (#rules a,#rules b)
    fun same_structure (ADDFRAG (_,a,p,_,_),ADDFRAG (_,b,q,_,_)) =
          a = b andalso Portable.option_eq same_rules p q
      | same_structure (a,b) = Portable.pointer_eq (a,b)
    fun only [] _ = []
      | only convs [] = convs
      | only convs others =
          let
            (* A short scan avoids constructing an index for small sets. *)
            val present =
              if not (at_least 64 others) then
                fn id => List.exists (fn (other,_) => id = other) others
              else
                let
                  val identities = List.foldl
                    (fn ((id,_),set) => Binaryset.add (set,id))
                    (Binaryset.empty
                      (Lib.pair_compare (Int.compare,Int.compare)))
                    others
                in fn id => Binaryset.member (identities,id) end
          in
            List.filter (not o present o #1) convs
          end
    val changed = only old_convs new_convs @ only new_convs old_convs
    val old_strategy = #strategy old
    val new_strategy = #strategy current
    fun same a b = Portable.pointer_eq (a,b)
    val strategy_changed =
      #cond_depth old_strategy <> #cond_depth new_strategy orelse
      not (Portable.option_eq same
        (#subgoaler old_strategy) (#subgoaler new_strategy)) orelse
      not (Portable.option_eq same
        (#term_ord old_strategy) (#term_ord new_strategy)) orelse
      not (ListPair.allEq Portable.pointer_eq
        (#unsafe_solvers old_strategy,#unsafe_solvers new_strategy))
    val rebuild =
      #limit old <> #limit current orelse strategy_changed orelse
      not (Portable.pointer_eq (#dprocs old,#dprocs current)) orelse
      not (ListPair.allEq same_structure (old_structure,new_structure)) orelse
      not (ListPair.allEq Portable.pointer_eq (old_makers,new_makers)) orelse
      List.exists (fn (_,key) => not (Option.isSome key)) changed orelse
      views_changed ()
  in
    {keys=List.mapPartial #2 changed, rebuild=rebuild,
     context_sensitive=reads_context old_ss orelse
                       reads_context current_ss}
  end

(*---------------------------------------------------------------------------*)
(* SIMP_QCONV : simpset -> thm list -> conv                                  *)
(*---------------------------------------------------------------------------*)

 exception CONVNET of net;
 fun context_net (CONVNET net) = net
   | context_net context = raise context

 (* Invocation-supplied bounded rewrites are decoded once, then compiled
    against each marker-adjusted simpset without allocating fresh controls. *)
 type prepared_rewrites = controlled_thm list

 fun prepare_rewrites thms : prepared_rewrites =
   map dest_tagged_rewrite thms

 fun source_thms (prepared : prepared_rewrites) = map #1 prepared

 fun compile_rewrites name rules =
     let val rule_name = SOME {Thy = "", Name = name}
     in List.mapPartial (fn rw => mk_rewr_convdata (rule_name,rw)) rules end

 fun context_convdata _ _ [] = []
   | context_convdata name mk_rewrs (prepared : prepared_rewrites) =
     (* Finish the rewrite makers before constructing any conversions. *)
     compile_rewrites name (List.concat (map mk_rewrs prepared))

 (* The context rewrites of a theorem are a function of the theorem and
    of the rewrite maker, and a theorem whose only hypothesis is its
    untagged conclusion is ASSUME of that conclusion.  A context memo
    keeps them for such theorems only, by conclusion, and serves one
    rewrite maker.  A bounded rewrite counts its uses in its conversion,
    so rewrites are kept only when none of them is bounded. *)
 type 'a context_memo = (term, term * 'a) Redblackmap.dict ref

 fun new_context_memo () : 'a context_memo =
   ref (Redblackmap.mkDict Term.compare)

 (* The rewrites of th made with mk_rewrs, given to compile, and kept in
    rws when they can be reused *)
 fun memo_context_rules compile (rws : 'a context_memo) mk_rewrs th : 'a =
   let
     val t = concl th
     val hyps = hypset th
     fun unbounded (_, UNBOUNDED) = true
       | unbounded _ = false
     fun derive () =
       let
         val rwts = mk_rewrs (dest_tagged_rewrite th)
         val cds = compile rwts
       in
         if List.all unbounded rwts then
           rws := Redblackmap.insert (!rws, t, (t, cds))
         else ();
         cds
       end
   in
     if HOLset.numItems hyps = 1 andalso Tag.isEmpty (Thm.tag th)
        andalso HOLset.foldl
          (fn (h,_) => Portable.pointer_eq (h,t)) false hyps then
       case Redblackmap.peek (!rws, t) of
           SOME (t', cds) =>
             if Portable.pointer_eq (t', t) then cds else derive ()
         | NONE => derive ()
     else compile (mk_rewrs (dest_tagged_rewrite th))
   end

 val compile_context = compile_rewrites "rewrite: from context"
 fun delay_compile_context rwts = Susp.delay (fn () => compile_context rwts)

 (* Both extension projections use this setup once. Collectors
    continue compiling facts at their original consumption stage.  With
    a context memo, the rewrites of a context theorem kept there are
    reused. *)
 fun rewriter_context_for_ss_prepared memo
       (SS{mk_rewrs,initial_net,...}) prepared = let
   val prepared_net =
     net_add_convs initial_net
       (context_convdata "rewrite: prepared context" mk_rewrs prepared)
   fun addcontext (context,thms) = let
     val net = context_net context
     val cthms = map dest_tagged_rewrite thms
     val data = context_convdata "rewrite: from context" mk_rewrs cthms
   in
     CONVNET (net_add_convs net data)
   end
   (* All the rewrite makers run before any conversion is compiled, as in
      context_convdata *)
   fun memo_addcontext rws (context,thms) = let
     val net = context_net context
     val rules =
       map (memo_context_rules delay_compile_context rws mk_rewrs) thms
     val data = List.concat (map Susp.force rules)
   in
     CONVNET (net_add_convs net data)
   end
   in
     {initial=CONVNET prepared_net,
      addcontext=case memo of
                     NONE => addcontext
                   | SOME rws => memo_addcontext rws}
   end;

 fun legacy_rewriter {initial,addcontext} = let
   fun apply {solver,conv,context,stack,relation} tm = let
     val net = context_net context
   in
     tryfind (fn {ci = {conval,...},...} => conval solver stack tm)
             (lookup tm net)
   end
   in Traverse.REDUCER
        {name=SOME "rewriter_for_ss", addcontext=addcontext,
         apply=apply, initial=initial} end;

 fun configured_rewriter_for_ss_prepared check_abort traversal memo ss
       prepared = let
   val {initial,addcontext} =
     rewriter_context_for_ss_prepared memo ss prepared
   exception PolicyAbort of exn
   fun apply {solver,conv,context,stack,cond_depth,term_ord,relation} tm = let
     val net = context_net context
     val ctxt = {solver=solver, stack=stack, cond_depth=cond_depth,
                 term_ord=term_ord}
     (* Only the policy check is an abort; conversion exceptions remain
        candidate rejection. Transport an abort as a successful search
        result, then rethrow OUTSIDE tryfind so no later callback runs. *)
     fun keep policy =
       #keep_abstraction policy tm
       handle e => raise PolicyAbort e
     fun apply_entry
           ({ci = {name,...},configured={conval,...},...} : net_conv_info) =
       case traversal of
           ChildFirst policy =>
             if name = "ETA_CONV (eta reduction)" andalso
                is_comb tm andalso is_abs (rand tm) andalso
                keep policy then
               raise UNCHANGED
             else conval ctxt tm
         | ParentFirst => conval ctxt tm
     fun attempt entry =
       case Exn.capture check_abort () of
           Exn.Exn e => Exn.Exn e
         | Exn.Res () => Exn.Res (apply_entry entry)
             handle PolicyAbort e => Exn.Exn e
   in
     case traversal of
         ParentFirst => tryfind apply_entry (lookup tm net)
       | ChildFirst _ => Exn.release (tryfind attempt (lookup tm net))
   end
   in CONFIG_REDUCER
        {name=SOME"rewriter_for_ss", addcontext=addcontext, apply=apply,
         initial=initial}
   end;

 fun configured_traversedata_for_ss_prepared check_abort traversal memo
       (ss as (SS ssdata)) (prepared : prepared_rewrites)
       : Traverse.traverse_data =
   let
     val existing_dprocs = #dprocs ssdata
     val dprocs =
       if null existing_dprocs orelse null prepared then existing_dprocs
       else map (Traverse.addctxt (source_thms prepared)) existing_dprocs
   in
      {rewriters=[configured_rewriter_for_ss_prepared
                    check_abort traversal memo ss prepared],
       dprocs=dprocs,
       relation= boolSyntax.equality,
       travrules= #travrules ssdata,
       limit = #limit ssdata}
   end;

 (* The tracked default projection omits traversal-strategy settings and
    forwards extension decision procedures unchanged. Both projections share
    installed matchers and their actual controls; neither promotes a set. *)
 fun traversedata_for_ss (ss as SS data) : Traverse.traverse_data =
   {rewriters=[legacy_rewriter (rewriter_context_for_ss_prepared NONE ss [])],
    dprocs= #dprocs data, relation=boolSyntax.equality,
    travrules= #travrules data, limit= #limit data};

 (* Settings used only by the explicit configured projection. *)
 fun traverseconfig_for_ss (SS ssdata) : Traverse.traverse_config =
   let
     val strategy = #strategy ssdata
   in
      {subgoaler= #subgoaler strategy,
       solvers= #unsafe_solvers strategy,
       cond_depth= #cond_depth strategy,
       term_ord= #term_ord strategy}
   end;

 fun xtraversedata_with_memo check_abort traversal memo ss prepared
       : Traverse.xtraverse_data =
   (configured_traversedata_for_ss_prepared check_abort traversal memo ss
      prepared,
    traverseconfig_for_ss ss);

 fun xtraversedata_with_abort check_abort traversal ss prepared =
   xtraversedata_with_memo check_abort traversal NONE ss prepared;

 fun xtraversedata_for_ss_prepared traversal ss prepared =
   xtraversedata_with_abort (fn () => ()) traversal ss prepared;

 (* As traversedata_for_ss, making the rewrites of each context
    theorem with convdata *)
 fun traversedata_with convdata (SS data) : Traverse.traverse_data =
   let
     val {mk_rewrs,initial_net,...} = data
     fun addcontext (context,thms) = let
       val net = context_net context
       val batches = map (convdata mk_rewrs) thms
     in
       CONVNET (itlist (C net_add_convs) batches net)
     end
   in
     {rewriters=[legacy_rewriter
                   {initial=CONVNET initial_net,addcontext=addcontext}],
      dprocs= #dprocs data, relation=boolSyntax.equality,
      travrules= #travrules data, limit= #limit data}
   end;

 fun xtraversedata_for_ss ss = xtraversedata_for_ss_prepared ParentFirst ss [];

 fun SIMP_QCONV_WITH_XDATA traversal xdata reducer_context solver_context =
   Traverse.TRAVERSE_WITH_CONTEXT traversal xdata
     {reducer_context=reducer_context,solver_context=solver_context};

 (* Only settings consumed by conversions opt into the extended engine.
    Tactic-only loopers and safe solvers do not change context lifetime. *)
 fun plain_conversions ss =
   case traverseconfig_for_ss ss of
       {subgoaler=NONE,solvers=[],cond_depth=NONE,term_ord=NONE} => true
     | _ => false

 fun SIMP_QCONV ss =
   if plain_conversions ss then Traverse.TRAVERSE (traversedata_for_ss ss)
   else Traverse.XTRAVERSE (xtraversedata_for_ss ss);

val Cong   = markerLib.Cong
val Split  = markerLib.Split
val AC     = markerLib.AC;
val Excl   = markerLib.Excl
val ExclX  = markerLib.ExclX
val ExclSF = markerLib.ExclSF
val Req0   = markerLib.mk_Req0
val ReqD   = markerLib.mk_ReqD

local open markerLib
in
fun frag_of fragnm =
    case lookup_named_frag fragnm of
        NONE => raise ERR ("process_tags", "No frag called " ^ fragnm)
      | SOME sf => sf

fun SF ssfrag =
    case frag_name ssfrag of
        NONE => raise ERR ("SF",
                           "Can't use anonymous ssfrags in thm list arguments")
      | SOME nm => ((case lookup_named_frag nm of
                         NONE => (ignore (register_frag ssfrag);
                                  HOL_WARNING "simpLib" "SF"
                                              ("Registering ssfrag " ^ nm ^
                                               "; this doesn't persist after "^
                                               "theory export!"))
                       | _ => ());
                    markerLib.FRAG nm)

(* A [Split] marker whose theorem cannot be turned into a split rule --
   one that is not shaped like a split rule at all -- drops the marker
   instead of aborting.  [process_tags] is applied to the goal's own
   assumptions as well as to a rule list (see [counted_psr] and the
   implication rebuild in [GEN_GLOBAL_SIMP_TAC]), and there a
   marker-headed assumption is a term the user is reasoning about rather
   than an instruction to the simplifier; the tactics that scan
   assumptions are documented never to fail.  Where the marker was
   written explicitly the drop is reported, because silently ignoring a
   rule that was asked for is worse than a warning. *)
fun add_split_marker report split ss =
    add_split split ss
    handle HOL_ERR e =>
      (if report then
         HOL_WARNING "simpLib" "process_tags"
                     ("Ignoring unusable Split rule: " ^ message_of e)
       else ();
       ss)

fun tactic_only name =
    raise ERR ("process_tags",
               name ^ " is a tactic directive; it cannot be honoured by a " ^
               "conversion or rule")

(* Sort a theorem-list argument by directive, keeping argument order.
   Requirement directives are honoured only by the tactics, which strip
   them (mk_require_tac) before reaching here; one arriving anyway would
   be used as a rewrite and carry its marker$ hypothesis into every
   result, so it is an error.  An assumption that is itself a requirement
   marker passes through: its hypothesis is already the goal's.
   Assumption-policy directives are the tactic layer's too, but
   rule-level calls inside a tactic (SIMP_RULE within FULL_SIMP_TAC) still
   see them, so they are dropped.  Bounded rewrites are honoured by the
   rewriter and pass through. *)
fun process_tags0 {report,preserve} ss thl =
    let
      (* A further bound is not itself a content directive. Look through
         all bounds to classify, but retain the original real rewrite so
         DEST_BOUNDED selects the same allowance as before preparation. *)
      fun bounds_on_directive th =
        case dest_directive th of
            SOME (DBounded (plain,_)) => bounds_on_directive plain
          | NONE => false
          | _ => true
      fun sort (th, acc as (congs, splits, acs, excls, exclfrags, frags,
                            rest)) =
          case dest_directive th of
              NONE =>
                (congs, splits, acs, excls, exclfrags, frags, th :: rest)
            | SOME (DCong c) =>
                (normCong c :: congs, splits, acs, excls, exclfrags, frags,
                 rest)
            | SOME (DSplit sp) =>
                (congs, sp :: splits, acs, excls, exclfrags, frags, rest)
            | SOME (DAC p) =>
                (congs, splits, p :: acs, excls, exclfrags, frags, rest)
            | SOME (DExcl nm) =>
                (congs, splits, acs, LiteralExclusion nm :: excls,
                 exclfrags, frags, rest)
            | SOME (DExclX nm) =>
                (congs, splits, acs, ExtendedExclusion nm :: excls,
                 exclfrags, frags, rest)
            | SOME (DExclSF nm) =>
                (congs, splits, acs, excls, nm :: exclfrags, frags, rest)
            | SOME (DFRAG nm) =>
                (congs, splits, acs, excls, exclfrags, frag_of nm :: frags,
                 rest)
            | SOME (DBounded (plain,_)) =>
                (* Bounds on directives do not turn them into rewrite
                   facts. Genuine rewrite bounds retain their controls. *)
                if bounds_on_directive plain then sort (plain,acc)
                else (congs, splits, acs, excls, exclfrags, frags, th :: rest)
            | SOME (DReq0 _) =>
                if report then tactic_only "Req0"
                else (congs, splits, acs, excls, exclfrags, frags, th :: rest)
            | SOME (DReqD _) =>
                if report then tactic_only "ReqD"
                else (congs, splits, acs, excls, exclfrags, frags, th :: rest)
            | SOME DNoAsms => acc
            | SOME (DIgnAsm _) => acc
            | SOME (DAbbr _) => acc
            | SOME (DLabel _) => acc
      val (congs, splits, acs, excludes, exclfrags, frags, rst) =
          List.foldr sort ([], [], [], [], [], [], []) thl
    in
      (* When no marker matched, the argument simpset is returned as it
         stands rather than rebuilt.  [GEN_GLOBAL_SIMP_TAC]'s traversal
         cache tests its key with [Portable.pointer_eq], so physical
         identity here -- not merely an equal simpset -- is what keeps
         that tactic's assumption scan linear. *)
      if null congs andalso null splits andalso null acs andalso
         null excludes andalso null frags andalso null exclfrags
      then (ss, rst)
      else
        let
          val base =
            if null exclfrags then ss
            else remove_ssfrags_with_controls preserve exclfrags ss
                 handle Conv.UNCHANGED => ss
          val cong_ac =
            SSFRAG_CON
              {name=SOME "Cong and/or AC", convs=[], rewrs=[],
               ac=map source_slot acs, views=[], filter=NONE,
               dprocs=[], congs=congs, threaded_congs=[], relsimps=[],
               loopers=[], unsafe_solvers=[], safe_solvers=[]}
          (* Cong/AC is named but never user-excludable; SF-derived frags
             go through force_add so they override any active exclusion. *)
          val withCongAc = base ++ cong_ac
          val withFrags =
            List.foldl (fn (f,ss) => force_add ss f) withCongAc frags
          val withSplits =
            List.foldl (fn (sp,ss) => add_split_marker report sp ss)
                       withFrags splits
          val invocation =
            apply_exclusions withSplits excludes
        in
          (invocation, rst)
        end
    end

(* [process_tags] handles a rule list the user wrote; [process_asm_tags]
   handles theorems taken from the goal's assumptions, where a marker is
   an accident of the terms being reasoned about. *)
fun process_tags ss thl =
  process_tags0 {report=true,preserve=false} ss thl
fun process_asm_tags ss thl =
  process_tags0 {report=false,preserve=true} ss thl

(* Bind survivors while processing removal, not by replaying the resulting
   history a second time. Direct exclusions already retain actual controls. *)
fun prepare_rewrite_arguments ss thl =
  process_tags0 {report=true,preserve=true} ss thl

(* Inspection only. Marker processing is explicit construction, performed by
   prepare_rewrite_arguments before calling this getter. Decode a supplied
   bound without allocating a throwaway control. *)
fun rewrite_sources (SS data) thl =
  let
    fun supplied th =
      let
        val plain =
          if HOLset.isEmpty (hypset th) then th
          else #1 (BoundedRewrites.DEST_BOUNDED th) handle HOL_ERR _ => th
        val _ = case markerLib.dest_directive plain of
                    NONE => ()
                  | SOME _ => raise ERR ("rewrite_sources",
                      "prepare directives with prepare_rewrite_arguments")
      in plain end
  in (#rewrite_sources data, map supplied thl) end

fun SIMP_CONV ss l tm =
  let val (ss', l') = process_tags ss l
  in Conv.TRY_CONV (SIMP_QCONV ss' l') tm
  end;

(* Policy HOL_ERR is an abort, not a failed rewrite/eta candidate. The
   traversal and native ETA entry must share this guard (see
   Traverse.protect_callback). Scope it per call, restoring an enclosing
   failure even when a callback reenters a saved preparation. Pretests
   need the same lifetime, but no quota changes. *)
fun SIMP_CONV_CHILD_FIRST
      (policy : Traverse.child_first_policy) ss l tm =
  let
    val (ss', l') = process_tags ss l
    val failure = ref (NONE : exn option)
    val policy = Traverse.protect_policy failure policy
    val check_abort = Traverse.check_callback_abort failure
  in
    Traverse.with_callbacks failure
      (TRY_CONV
        (Traverse.CHILD_FIRST_WITH_ABORT check_abort NONE policy
           (xtraversedata_with_abort check_abort (ChildFirst policy) ss' [])
           {reducer_context=l',solver_context=[]})) tm
  end;

fun prepare_child_first_with_observer observer
      (policy : Traverse.child_first_policy) (ss as SS data) =
  let
    val callback_failure = ref (NONE : exn option)
    val policy = Traverse.protect_policy callback_failure policy
    val observer =
      Option.map (Traverse.protect_callback callback_failure) observer
    val check_abort = Traverse.check_callback_abort callback_failure
    val xdata = xtraversedata_with_abort check_abort (ChildFirst policy) ss []
    (* A rule of the net has its source's allowance, and a source is in
       the net with its rules, so the allowances are those of the sources *)
    val bounds =
      List.mapPartial (fn RewriteSource {bound,...} => bound)
        (#native_sources data)
    fun with_bounds conversion tm =
      let
        val saved = map (fn (r, _) => (r, !r)) bounds
        fun restore () = List.app (fn (r, n) => r := n) saved
        fun run argument =
          (List.app (fn (r, declared) => r := declared) bounds;
           Traverse.with_callbacks callback_failure conversion argument)
      in
        Portable.finally restore run tm
      end
    val scoped =
      if null bounds then Traverse.with_callbacks callback_failure
      else with_bounds
    fun traversal premises =
      Traverse.CHILD_FIRST_WITH_ABORT check_abort observer policy xdata
        {reducer_context=premises,solver_context=[]}
    fun child premises = QCONV (TRY_CONV (traversal premises))
    fun observed conversion tm =
      case observer of
          NONE => conversion tm
        | SOME visit =>
            let
              val _ = visit tm
              val theorem = conversion tm
              val _ = visit (boolSyntax.rhs (concl theorem))
            in theorem end
    fun opaque_event
          (ADDFRAG (SSFRAG_CON {congs,threaded_congs,relsimps,...},_,_,_,_)) =
          not (null congs andalso null threaded_congs andalso null relsimps)
      | opaque_event _ = false
    val opaque = not (null (#dprocs data)) orelse
                 List.exists opaque_event (#history data)
    fun has_abs_argument t =
      is_comb t andalso
      (is_abs (rand t) orelse has_abs_argument (rator t))
    fun reducible scan_eta t =
      not (null (Ho_Net.lookup t (#initial_net data))) orelse
      (if is_comb t then
         let
           val (f,x) = dest_comb t
           (* If the application has no abstraction arguments, its
              operator prefixes have no eta candidates either. *)
         in
           is_abs f orelse
           (let val scan =
                  scan_eta andalso (is_abs x orelse has_abs_argument f)
            in
              (scan andalso can (Traverse.eta_argument policy) t) orelse
              reducible scan f orelse reducible true x
            end)
         end
       else is_abs t andalso reducible true (#2 (dest_abs t)))
    fun arguments_reducible tm =
      if is_comb tm then
        (is_abs (rand tm) andalso
         not (#keep_abstraction policy tm)) orelse
        reducible true (rand tm) orelse arguments_reducible (rator tm)
      else if is_abs tm then reducible true (#2 (dest_abs tm))
      else false
  in
    {normalize = fn premises => scoped (observed (child premises)),
     arguments = fn premises => scoped (observed
       (Traverse.NORMALIZE_ARGUMENTS policy (child premises))),
     may_reduce_arguments = Traverse.with_callbacks callback_failure
       (fn tm => opaque orelse arguments_reducible tm)}
  end;

fun prepare_child_first policy =
  prepare_child_first_with_observer NONE policy;

fun prepare_child_first_observed observe policy =
  prepare_child_first_with_observer (SOME observe) policy;

fun SIMP_PROVE ss l t =
  let val (ss', l') = process_tags ss l
  in EQT_ELIM (SIMP_QCONV ss' l' t)
  end;

infix &&;

fun (ss && thl) =
  let val (ss',thl') = process_tags ss thl
  in ss' ++ rewrites thl'
  end;

end;

(*---------------------------------------------------------------------------*)
(*   SIMP_TAC      : simpset -> thm list -> tactic                           *)
(*   ASM_SIMP_TAC  : simpset -> thm list -> tactic                           *)
(*   FULL_SIMP_TAC : simpset -> thm list -> tactic                           *)
(*                                                                           *)
(* FAILURE CONDITIONS                                                        *)
(*                                                                           *)
(* These tactics never fail, though they may diverge.                        *)
(* --------------------------------------------------------------------------*)


fun SIMP_RULE ss l = CONV_RULE (SIMP_CONV ss l)

fun ASM_SIMP_RULE ss l th = SIMP_RULE ss (l@map ASSUME (hyp th)) th;

type simp_mode = {safe : bool}

fun reconcile_hyps asl th =
  let
    val hypotheses = hyp th
    val find_asm =
      if HOLset.numItems (hypset th) < 64 orelse not (at_least 128 asl) then
        (fn h => List.find (aconv h) asl)
      else
        let
          (* Index assumptions only as far as needed. Termtab compares
             up to alpha equivalence, and default keeps the first match. *)
          val unindexed = ref asl
          val index = ref Termtab.empty
          fun advance h [] = (unindexed := []; NONE)
            | advance h (asm::rest) =
                (index := Termtab.default (asm,asm) (!index);
                 if aconv h asm then (unindexed := rest; SOME asm)
                 else advance h rest)
          fun lookup h =
            case Termtab.lookup (!index) h of
                NONE => advance h (!unindexed)
              | found => found
        in lookup end
    fun asm_for h =
      case find_asm h of
          SOME a => a
        | NONE => raise ERR ("GEN_SIMP_TAC", "Solver introduced a hypothesis")
    fun replace_hyp h result = PROVE_HYP (ASSUME (asm_for h)) result
  in
    Lib.itlist ADD_ASSUM asl (Lib.itlist replace_hyp hypotheses th)
  end

fun simp_conv_with_xdata traversal xdata reducer_context solver_context =
  TRY_CONV
    (SIMP_QCONV_WITH_XDATA traversal xdata reducer_context solver_context)

fun final_solver_tac traversal xdata (mode : simp_mode) ss
      reducer_context solver_context =
  let
    val s = strategy_of ss
    val solvers =
      if #safe mode then #safe_solvers s else #unsafe_solvers s
    fun solve_with prover_ctxt ({solve,...} : Traverse.ssolver) (asl,w) =
      let
        val th = solve prover_ctxt w
        val _ = aconv (concl th) w orelse
                raise ERR ("GEN_SIMP_TAC", "Solver proved the wrong term")
      in
        ACCEPT_TAC (reconcile_hyps asl th) (asl,w)
      end
  in
    if null solvers then NO_TAC
    else fn g => fn ctxt =>
      let
        val prover_ctxt =
          {stack=[], context_thms=reducer_context @ solver_context,
           recurse=QCONV
             (simp_conv_with_xdata traversal xdata
                reducer_context solver_context)}
      in
        MAP_FIRST (solve_with prover_ctxt) solvers g ctxt
      end
  end

fun looper_tac ss =
  let
    val s = strategy_of ss
    (* Exclusions name split rules; an ordinary looper is deleted
       instead. *)
    fun enabled (LooperEntry {kind=OrdinaryLooper,...}) = true
      | enabled (LooperEntry {kind=SplitLooper asm,name,...}) =
          not (Binaryset.member (#excl_splits s,SplitRule (asm,name)))
    (* A looper raising UNCHANGED declines the goal *)
    fun apply (LooperEntry {apply,...}) g ctxt =
      apply ss g ctxt
      handle Conv.UNCHANGED => NO_TAC g ctxt
  in
    MAP_FIRST apply (List.filter enabled (#loopers s))
  end

(* Charges the limit only when a looper applies *)
fun bounded_looper rounds tac g ctxt =
  case !rounds of
      SOME n =>
        if n <= 0 then NO_TAC g ctxt
        else
          let val result = tac g ctxt
          in
            rounds := SOME (n - 1);
            result
          end
    | NONE => tac g ctxt

(* [xdata_of] extracts traversal data from a marker-adjusted tracked set. *)
fun gen_simp_tac_with_rounds rounds traversal
      xdata_of solver_context (mode : simp_mode) ss ths =
  with_tactic_context (fn g =>
    let
      fun start supplied recur =
        let
          val (base,rules) = prepare_rewrite_arguments ss supplied
          (* A supplied allowance belongs to the invocation, not to each
             looper branch or solver recursion. Solver facts are untagged. *)
          val (invocation,solver_context) =
            case rules of
                [] => (base,solver_context)
              | _ =>
                  let
                    val bundle as RewriteBundle {context,...} =
                      prepare_rewrite_bundle base rules
                    (* The new bundle's event is fresh. *)
                    val invocation = add_rewrite_bundle bundle [] base
                  in (invocation,context @ solver_context) end
          fun main tagged_thms =
            let
              val (invocation_ss,context_thms) =
                process_asm_tags invocation tagged_thms
              val xdata = xdata_of invocation_ss
              val rewr_tac =
                CONV_TAC
                  (simp_conv_with_xdata traversal xdata
                     context_thms solver_context)
              val solve_tac =
                final_solver_tac traversal xdata mode invocation_ss
                                 context_thms solver_context
              val loop_tac =
                bounded_looper rounds (looper_tac invocation_ss)
            in
              rewr_tac THEN
              (solve_tac ORELSE
               TRY (loop_tac THEN_LT ALLGOALS (recur main)))
            end
        in
          main
        end
    in
      markerLib.process_taclist_then_bind {arg=ths} start g
    end)

fun gen_simp_tac_with_xdata traversal xdata solver_context mode ss ths g
                            ctxt =
  gen_simp_tac_with_rounds (ref (getlimit ss)) traversal
    xdata solver_context mode ss ths g ctxt

fun GEN_SIMP_TAC mode =
  gen_simp_tac_with_xdata ParentFirst xtraversedata_for_ss [] mode

(* Runs tac (ChildFirst policy) so that an exception the policy raises
   ends the tactic, as in SIMP_CONV_CHILD_FIRST, rather than counting as a
   failed rewrite *)
fun with_child_first_policy (policy : Traverse.child_first_policy) tac
      g ctxt =
  let
    val failure = ref (NONE : exn option)
    val policy = Traverse.protect_policy failure policy
  in
    Traverse.with_callbacks failure
      (fn (g, ctxt) => tac (ChildFirst policy) g ctxt) (g, ctxt)
  end

fun GEN_SIMP_TAC_CHILD_FIRST policy mode ss ths =
  with_child_first_policy policy (fn traversal =>
    gen_simp_tac_with_xdata traversal
      (fn ss => xtraversedata_for_ss_prepared traversal ss []) [] mode ss
      ths)

(* Plain tactic entry points process markers with
   [markerLib.process_taclist_then] and rewrite with [SIMP_CONV], unless
   the simpset or an argument sets a traversal strategy; then they use
   [GEN_SIMP_TAC]. *)
fun strategy_free ss ths =
  let
    val s = strategy_of ss
    fun frag_free (SSFRAG_CON {loopers,unsafe_solvers,safe_solvers,...}) =
      null loopers andalso null unsafe_solvers andalso null safe_solvers
    fun head tm = if is_comb tm then head (rator tm) else tm
    (* Req0/ReqD and successful bounded removal preserve concl; a failed
       bound falls through to that same head. Do not build proofs or run
       monitor hooks here, nor inspect payloads underneath AC or Cong. *)
    fun arg_free th =
      if same_const markerSyntax.Split_tm (head (concl th)) then
        false
      else
        case markerLib.destFRAG th of
            NONE => true
          | SOME nm =>
              (case lookup_named_frag nm of
                   NONE => true (* Defer errors to the old lookup stage. *)
                 | SOME frag => frag_free frag)
  in
    null (#loopers s) andalso null (#unsafe_solvers s) andalso
    null (#safe_solvers s) andalso not (Option.isSome (#subgoaler s)) andalso
    not (Option.isSome (#cond_depth s)) andalso
    not (Option.isSome (#term_ord s)) andalso List.all arg_free ths
  end

fun ASM_SIMP_TAC ss ths gl =
    if strategy_free ss ths then
      markerLib.process_taclist_then{arg=ths} (CONV_TAC o SIMP_CONV ss) gl
    else GEN_SIMP_TAC {safe=false} ss ths gl
val asm_simp_tac = ASM_SIMP_TAC
fun SIMP_TAC ss ths = ASM_SIMP_TAC ss (markerLib.NoAsms::ths)
val simp_tac = SIMP_TAC

(* differs from default strip_assume_tac base in that it doesn't call
   OPPOSITE_TAC or DISCARD_TAC.

   Both are reasonable omissions: OPPOSITE_TAC detects mutually
   contradictory assumptions; we'd hope that simplification will turn
   one or the other into F, which is then caught by CONTR_TAC.
   DISCARD_TAC drops duplicates. This should turn into T, which we can
   discard if droptrues is true.
*)

type simptac_config =
     {strip : bool, elimvars : bool, droptrues : bool, oldestfirst : bool}

(* back/front assume_tac; backp is true if the new assumption should go at the
   back of the list *)
fun BF_ASSUME_TAC backp th (g as (asl,w)) ctxt =
    if backp then ([(asl @ [concl th], w)],
                   fn resths => PROVE_HYP th (hd resths))
    else ASSUME_TAC th g ctxt

(* contr/accept/assume *)
fun caa_tac0 backp (c : simptac_config) th =
    let
      val base = FIRST [CONTR_TAC th, ACCEPT_TAC th,
                        BF_ASSUME_TAC backp th]
    in
      if #droptrues c andalso concl th ~~ boolSyntax.T then ALL_TAC
      else base
    end

local
  val caa_tac =
      caa_tac0 false {elimvars = false, droptrues = false, strip = false,
                      oldestfirst = true}
  val STRIP_ASSUME_TAC' = Thm_cont.STRIP_ALL_THEN caa_tac
  fun drop r =
     fn n =>
        POP_ASSUM_LIST
          (fn l =>
             MAP_EVERY ASSUME_TAC
                (Lib.with_exn (r o List.take) (l, List.length l - n)
                  (Feedback.mk_HOL_ERR "simpLib" "drop" "Bad cut off number")))
  fun GEN_FULL_SIMP_TAC (drop, r) tac =
     fn ss => fn thms =>
        let
           fun simp_asm (t, l') = SIMP_RULE ss (l' @ thms) t :: l'
           fun f asms = MAP_EVERY tac (List.foldl simp_asm [] (r asms))
                        THEN drop (List.length asms)
        in
           markerLib.ABBRS_THEN
              (fn l => ASSUM_LIST f THEN ASM_SIMP_TAC ss l) thms
        end
  val full_tac = GEN_FULL_SIMP_TAC (drop List.rev, Lib.I)
  val rev_full_tac = GEN_FULL_SIMP_TAC (drop Lib.I, List.rev)
  fun wrap tac ss ths = with_tactic_context (tac ss ths)
in
  val FULL_SIMP_TAC =
      wrap (markerLib.mk_require_tac o full_tac STRIP_ASSUME_TAC')
  val REV_FULL_SIMP_TAC =
      wrap (markerLib.mk_require_tac o rev_full_tac STRIP_ASSUME_TAC')
  val NO_STRIP_FULL_SIMP_TAC =
      wrap (markerLib.mk_require_tac o full_tac caa_tac)
  val NO_STRIP_REV_FULL_SIMP_TAC =
      wrap (markerLib.mk_require_tac o rev_full_tac caa_tac)
end
val full_simp_tac = FULL_SIMP_TAC
val rev_full_simp_tac = REV_FULL_SIMP_TAC

fun stdcon (c : simptac_config) th =
    if #elimvars c andalso eliminable (concl th) then VSUBST_TAC th
    else
      (if #strip c then Thm_cont.STRIP_ALL_THEN else I)
        (caa_tac0 (not (#oldestfirst c)) c)
        th

fun popper_of (cfg : simptac_config) =
    if #oldestfirst cfg then pop_last_assum else pop_assum

(* SIMP_RULE ss l, with the context rewrites of each assumption in l
   kept in the context memo `rws` and reused, while process_tags leaves ss
   as it is.  Only for a simpset whose conversions have no settings
   (plain_conversions). *)
fun simp_rule_reusing rws ss l =
    let
      fun convdata mk_rewrs th =
          memo_context_rules compile_context rws mk_rewrs th
      fun conv tm =
          let
            val (ss', l') = process_tags ss l
          in
            if Portable.pointer_eq (ss', ss) then
              TRY_CONV (Traverse.TRAVERSE (traversedata_with convdata ss') l')
                       tm
            else TRY_CONV (SIMP_QCONV ss' l') tm
          end
    in
      CONV_RULE conv
    end

(* SIMP_RULE's result depends only on the simpset, the context's assumptions
   in order and the assumption simplified, so an assumption it left
   unchanged under a context needs no second attempt under the same
   context.  `seen` records those (assumption, context) pairs, found by
   the assumption and compared by pointer, for one simpset. *)
fun psr0 (seen, rws) (cfg : simptac_config) ss =
    let
      fun simp th asl =
          let
            val t = concl th
            val tried = getOpt (Redblackmap.peek (!seen, t), [])
            fun same (t', asl') =
                Portable.pointer_eq (t', t) andalso
                ListPair.allEq Portable.pointer_eq (asl', asl)
          in
            if List.exists same tried then th
            else
              let
                val th' = simp_rule_reusing rws ss (map ASSUME asl) th
              in
                if Portable.pointer_eq (concl th', t) then
                  seen := Redblackmap.insert (!seen, t, (t, asl) :: tried)
                else ();
                th'
              end
          end
    in
      with_tactic_context
        (popper_of cfg
           (fn th => fn (g as (asl, _)) => stdcon cfg (simp th asl) g))
    end

fun new_memo () =
    (ref (Redblackmap.mkDict Term.compare), new_context_memo ())

fun allasms0 memo cfg ss (g as (asl,_)) =
    ntac (length asl) (psr0 memo cfg ss) g

fun psr (cfg : simptac_config) ss =
    if plain_conversions ss then psr0 (new_memo ()) cfg ss
    else
      with_tactic_context
        (popper_of cfg (fn th =>
           ASSUM_LIST (fn asms => stdcon cfg (SIMP_RULE ss asms th))))

fun allasms cfg ss (g as (asl,_)) =
    if plain_conversions ss then allasms0 (new_memo ()) cfg ss g
    else ntac (length asl) (psr cfg ss) g

type xsimptac_config =
     {base : simptac_config, concl_in_fixpoint : bool, imp_rebuild : bool,
      imp_premises : bool}

(* Apply a continuation independently to annotated goals, retaining all
   validation functions. *)
fun map_annotated next annotated ctxt =
    let
      val (outputs,validations) =
          ListPair.unzip (map (fn (g,state) => next state g ctxt) annotated)
      val output = List.concat outputs
      val lengths = map length outputs
      val validate = mapshape lengths validations
    in
      (output,validate)
    end

fun bind_annotated (annotated,validation) next ctxt =
    let val (output,validate) = map_annotated next annotated ctxt
    in (output,validation o validate)
    end

(* Continue from an unannotated tactic result. *)
fun then_annotated (goals,validation) next ctxt =
    bind_annotated
      (map (fn g => (g,())) goals,validation) (fn () => next) ctxt

fun rotate_assumption cfg =
    popper_of cfg (BF_ASSUME_TAC (not (#oldestfirst cfg)))

fun counted_psr traversal cfg ss xdata_of solver_context assumptions g ctxt =
    let
      (* [simplify] runs inside a callback, so what it learns about the
         assumption is smuggled out through this cell. *)
      val outcome =
        ref (NONE : {changed:bool, popped:goal, simplified:term} option)
      fun simplify th =
        assumptions
          (fn asms => fn popped_goal => fn ctxt =>
             let
               val (invocation_ss,reducer_context) =
                 process_asm_tags ss asms
               val simplified =
                 CONV_RULE
                   (simp_conv_with_xdata traversal (xdata_of invocation_ss)
                      reducer_context solver_context) th
               val tm = concl simplified
               val _ =
                 outcome :=
                   SOME {changed=not (aconv (concl th) tm),
                         popped=popped_goal,simplified=tm}
             in
               stdcon cfg simplified popped_goal ctxt
             end)
      val (goals,validation) = popper_of cfg simplify g ctxt
      val {changed,popped=(popped_asl,popped_w),simplified} =
        case !outcome of
            SOME outcome => outcome
          | NONE => raise ERR ("counted_psr", "missing assumption")
      (* Compare with BF_ASSUME_TAC's single goal, with the same ordered
         alpha-equivalence as goals_eq, without constructing its assumptions. *)
      fun matches_appended [] [last] = aconv last simplified
        | matches_appended (expected::es) (actual::rest) =
            aconv actual expected andalso matches_appended es rest
        | matches_appended _ _ = false
      fun matches_assumptions asl =
        if #oldestfirst cfg then
          case asl of
              first::rest =>
                aconv first simplified andalso
                (Portable.pointer_eq (rest,popped_asl) orelse
                 Portable.list_eq aconv rest popped_asl)
            | [] => false
        else matches_appended popped_asl asl
      val structural =
        case goals of
            [(asl,w)] =>
              not (matches_assumptions asl andalso aconv w popped_w)
          | _ => true
      val info = {changed=changed orelse structural,
                  structural=structural}
    in
      (map (fn goal => (goal,info)) goals,validation)
    end

fun counted_pass traversal cfg ss xdata_of solver_context assumptions initial_k
                 (g as (asl,_)) ctxt =
    let
      val n = length asl
      val initial =
        {last= ~1, structural=false, k=initial_k, index=0}
      fun loop state goal ctxt =
        if #index state = n then ([(goal,state)],hd)
        else
          let
            val step =
              if #k state = 0 then
                let
                  val (goals,validation) = rotate_assumption cfg goal ctxt
                    val info = {changed=false,structural=false}
                in (map (fn g => (g,info)) goals,validation)
                end
              else counted_psr traversal cfg ss xdata_of
                     solver_context assumptions goal ctxt
            fun next {changed,structural} =
              let
                val k =
                  if changed then ~1
                  else if #k state < 0 then ~1
                  else Int.max (0,#k state - 1)
                val state' =
                  {last=if changed then #index state else #last state,
                   structural= #structural state orelse structural,
                   k=k, index= #index state + 1}
              in
                loop state'
              end
          in
            bind_annotated step next ctxt
          end
    in
      loop initial g ctxt
    end

fun gen_global_simp_tac_with_bound traversal bound mode
      ({base,concl_in_fixpoint,imp_rebuild,imp_premises} : xsimptac_config)
      ss0 =
  let
    val bound_context = case bound of
        NONE => []
      | SOME (RewriteBundle {context,...}) => context
    (* Local directives preserve all installed controls in one replay.
       In particular the already installed bundle must not be reconstructed
       as supplied arguments, or repaired by a second history replay. *)
  in
    with_tactic_context o markerLib.mk_require_all_tac (
      markerLib.ABBRS_THEN (
        markerLib.LLABEL_RES_THEN (
          fn thl =>
             let
               (* Tactic-only assumption controls are not rewrite tags.
                  Retain them for every changing proof context. *)
               val assumption_controls = List.filter
                     (fn th => case markerLib.dest_directive
                                      (markerLib.strip_wrappers th) of
                         SOME markerLib.DNoAsms => true
                       | SOME (markerLib.DIgnAsm _) => true
                       | _ => false) thl
               val assumptions =
                 if null assumption_controls then ASSUM_LIST
                 else fn next => markerLib.process_taclist_then_bind
                   {arg=assumption_controls} (fn _ => fn _ => next)
               fun selected_context context target ctxt =
                 if null assumption_controls then context
                 else
                   let
                     val selected = ref []
                     val _ = assumptions
                       (fn ths => (selected := ths; ALL_TAC))
                       (map concl context,target) ctxt
                   in !selected end
               val (ss,thl') = prepare_rewrite_arguments ss0 thl
               (* Each local marker-adjusted simpset compiles these prepared
                  rules while retaining their invocation-wide controls. *)
               val prepared = prepare_rewrites thl'
               val solver_context = bound_context @ source_thms prepared

               fun strip_implications (g as (_,w)) ctxt =
                 if can boolSyntax.dest_imp_only w then
                   (DISCH_TAC THEN strip_implications) g ctxt
                 else ALL_TAC g ctxt

               val pop_head_mp = POP_ASSUM MP_TAC

               (* Every assumption, fixpoint pass, conclusion pass and
                  rebuild-scan suffix asks for a traversal state, and
                  compiling one costs a pass over the invocation's rules.
                  Markers among the assumptions are the exception, so the
                  requests almost always present the same simpset and get
                  the same state back; the state is a function of that
                  simpset and of the prepared rules alone, so one built for
                  an earlier request serves a later one.

                  The key test is [Portable.pointer_eq], so the hits
                  depend on [process_tags0] handing back its argument
                  simpset itself on the marker-free path.  A version that
                  rebuilt the simpset unconditionally would turn every hit
                  into a miss and recompile the rules on every request, with
                  no test failing. *)
               val traversal_cache = ref NONE
               fun traversal_state invocation_ss =
                 let
                   (* The state keeps the context rewrites of the
                      assumptions in a memo of its own, since the
                      simpset's rewrite maker is part of the key *)
                   fun build () =
                     let
                       val data =
                         xtraversedata_with_memo (fn () => ()) traversal
                           (SOME (new_context_memo ())) invocation_ss
                           prepared
                     in
                       traversal_cache := SOME (invocation_ss,data);
                       data
                     end
                 in
                   case !traversal_cache of
                       SOME (cached_ss,data) =>
                         if Portable.pointer_eq (cached_ss,invocation_ss)
                         then data else build ()
                     | NONE => build ()
                 end

               (* Conclusion/fixpoint reentry and sibling branches belong
                  to this same global invocation's looper budget. *)
               val rounds = ref (getlimit ss)
               val conclusion_tac =
                 gen_simp_tac_with_rounds rounds
                   traversal traversal_state solver_context mode ss
                   assumption_controls

               fun root_rewrite_of context target ctxt =
                 let
                   val context = selected_context context target ctxt
                   val (invocation_ss,reducer_context) =
                     process_asm_tags ss context
                   val root_rewrite =
                     Traverse.ROOT_REWRITE_WITH_CONTEXT
                       (traversal_state invocation_ss)
                 in
                   SOME (root_rewrite
                           {reducer_context=reducer_context,
                            solver_context=solver_context} target)
                   handle HOL_ERR _ => NONE
                        | Conv.UNCHANGED => NONE
                 end

               (* A rule stated on the whole implication is a redex of the
                  conclusion as it stands, and [strip_implications] takes
                  that term apart before the traversal has seen it: the
                  traversal's own order is outside-in, so the rules are
                  owed the root before the premises leave it.  [rebuild]
                  recovers a root rewrite once the fixpoint has finished,
                  but on the conclusion the fixpoint has left -- and an
                  equation whose right-hand side simplified away is no
                  longer the term the rule is stated on. *)
               fun root_first (goal as (asl,w)) ctxt =
                 if not (can boolSyntax.dest_imp_only w) then ALL_TAC goal ctxt
                 else
                   case root_rewrite_of (map ASSUME asl) w ctxt of
                       NONE => ALL_TAC goal ctxt
                     | SOME eq => CONV_TAC (K eq) goal ctxt

               (* [outer] is a suffix of the assumption list and [assumed]
                  the matching suffix of its theorems, so that the scan
                  does not re-[ASSUME] the tail it is about to walk. *)
               fun find_rebuild nested (outer,assumed) count ctxt =
                 case (outer,assumed) of
                     (a::rest, _::assumed_rest) =>
                       let
                         val target = mk_imp (a,nested)
                       in
                         case root_rewrite_of assumed_rest target ctxt of
                             SOME eq => SOME (count,eq)
                           | NONE =>
                               find_rebuild target (rest,assumed_rest)
                                            (count + 1) ctxt
                       end
                   | _ => NONE

               fun fixpoint k goal ctxt =
                 let
                   val pass as (annotated,validation) =
                     counted_pass traversal base ss traversal_state
                       solver_context assumptions k goal ctxt
                   val pass' =
                     case annotated of
                         [(g,state)] =>
                           if (#last state <> ~1 orelse #structural state)
                              andalso boolSyntax.goal_eq g goal then
                             ([(g,{last= ~1,structural=false,k= #k state,
                                    index= #index state})],validation)
                           else pass
                       | _ => pass
                 in
                   bind_annotated pass' after_pass ctxt
                 end

               and after_pass state goal ctxt =
                 if concl_in_fixpoint then
                   let
                     val result as (goals,_) = conclusion_tac goal ctxt
                     val unchanged =
                       case goals of
                           [g] => boolSyntax.goal_eq g goal
                         | _ => false
                     fun continue next = then_annotated result next ctxt
                   in
                     if not unchanged orelse #structural state then
                       continue (fixpoint ~1)
                     else if #last state > 0 then
                       continue (fixpoint (#last state))
                     else if imp_rebuild then continue rebuild
                     else result
                   end
                 else if #structural state then fixpoint ~1 goal ctxt
                 else if #last state > 0 then fixpoint (#last state) goal ctxt
                 else final_conclusion goal ctxt

               and final_conclusion goal ctxt =
                 let
                   val result = conclusion_tac goal ctxt
                 in
                   if imp_rebuild then then_annotated result rebuild ctxt
                   else result
                 end

               and rebuild (goal as (asl,w)) ctxt =
                 case find_rebuild w (asl,map ASSUME asl) 1 ctxt of
                     NONE => ALL_TAC goal ctxt
                   | SOME (count,eq) =>
                       (ntac count pop_head_mp THEN
                        CONV_TAC (K eq) THEN strip_implications THEN
                        fixpoint ~1) goal ctxt
             in
               if imp_premises then
                 root_first THEN strip_implications THEN fixpoint ~1
               else fixpoint ~1
             end
        )
      )
    )
  end

fun gen_global_simp_tac_with traversal =
  gen_global_simp_tac_with_bound traversal NONE

fun GEN_GLOBAL_SIMP_TAC mode =
  gen_global_simp_tac_with ParentFirst mode

fun GEN_GLOBAL_SIMP_TAC_CHILD_FIRST policy mode cfg ss ths =
  with_child_first_policy policy (fn traversal =>
    gen_global_simp_tac_with traversal mode cfg ss ths)

fun GEN_GLOBAL_SIMP_TAC_CHILD_FIRST_BOUND policy mode cfg ss bundle ths =
  with_child_first_policy policy (fn traversal =>
    gen_global_simp_tac_with_bound traversal (SOME bundle) mode cfg ss ths)

fun global_simp_tac cfg ss0 thl gl =
    if strategy_free ss0 thl then
      markerLib.mk_require_tac (
        markerLib.ABBRS_THEN (
          markerLib.LLABEL_RES_THEN (
            fn thl =>
               let
                 val ss = let val (ss1,thl') = process_tags ss0 thl
                          in ss1 ++ rewrites thl' end
                 val memo = new_memo ()
               in
                 rpt (CHANGED_TAC (allasms0 memo cfg ss)) THEN
                 ASM_SIMP_TAC ss []
               end
          )
        )
      ) thl gl
    else
      GEN_GLOBAL_SIMP_TAC {safe=false}
        {base=cfg,concl_in_fixpoint=false,imp_rebuild=false,
         imp_premises=false} ss0 thl gl

val track = Cond_rewr.with_tracking

(* ----------------------------------------------------------------------
    creating per-type ssdata values
   ---------------------------------------------------------------------- *)

fun tyi_to_ssdata tyinfo =
    let
      val (thy,tyop) = TypeBasePure.ty_name_of tyinfo
      val tyname = thy ^ "$" ^ tyop
      val {rewrs = rws0, convs} = TypeBasePure.simpls_of tyinfo;
      fun name_of th i =
          case DB.revhead th of
              SOME (DB_dtype.Stored {Thy, Name}) => {Thy = Thy, Name = Name}
            | _ => {Thy = "", Name = tyname ^ " simpl. " ^ Int.toString i}
      fun reduce (th, (i,A)) =
          (i + 1, (SOME (name_of th i), th) :: A)
      val (_, rewrs) = liteLib.foldl reduce (1,[]) rws0
      val convs = map (fn c => {thypart=SOME thy,cd=lift_convdata c,
                               legacy= #conv c,source=NONE,
                               prepared=NONE,bound=NONE}) convs
      val rewrs = map source_slot rewrs
    in
      SSFRAG_CON
        {name=SOME ("Datatype "^tyname), convs=convs, rewrs=rewrs, ac=[],
         views=[], filter=NONE, dprocs=[], congs=[], threaded_congs=[],
         relsimps=[], loopers=[], unsafe_solvers=[], safe_solvers=[]}
    end

fun type_ssfrag ty =
    case TypeBase.fetch ty of
        NONE => raise ERR ("type_ssfrag", "No TypeBase info for type")
      | SOME tyi => tyi_to_ssdata tyi


(*---------------------------------------------------------------------------*)
(* Pretty printers for ssfrags and simpsets                                  *)
(*---------------------------------------------------------------------------*)

fun dest_convdata tcd  =
    let
      val {thypart,source,prepared,bound,legacy,
           cd={name,key,...} : contextual_convdata} = tcd
    in
      (thypart,name,Option.map #2 key)
    end

fun pp_text s = HOLPP.add_stringsz (s,UTF8.size s)

(* Keep the outer block that Parse.mlower added to both printers. *)
fun pp_ssfrag (SSFRAG_CON {name,convs,rewrs,ac,views,dprocs,congs,
                         threaded_congs,...}) =
 let val convs = map dest_convdata convs
     val dprocs = map Traverse.reducer_name dprocs
     val thm_blocks = [("Congruence rules",congs),
                       ("Threaded congruence rules",threaded_congs)]
     val ac = map #item ac
     val named_blocks =
         [("Rewrite rules",map #item rewrs),
          ("Rewrite views",
           map (fn (s,th,_) => (#1 (source_rewrite s),th)) views)]
     open HOLPP
     val name = (case name of SOME s => s | NONE => "<anonymous>")
     val dps = case merge_names_by I dprocs
                of NONE => []
                 | SOME n => [n]
     val pp_term = Parse.term_pp_with_delimiters Hol_pp.pp_term
     fun pp_named_thm (nmopt, th) =
         let
           val nmstr = case nmopt of
                           NONE => "<anon>"
                         | SOME {Thy,Name} => if Thy = "" then Name
                                              else Thy ^ "$" ^ Name
         in block CONSISTENT 0
              [pp_text ("[" ^ nmstr ^ "]"), add_break (2,2), Hol_pp.pp_thm th]
         end
     fun pp_thm_pair (th1,th2) =
       block CONSISTENT 0
         [Hol_pp.pp_thm th1, add_break (2,0), Hol_pp.pp_thm th2]
     fun pp_conv_info (thypart,n,SOME tm) =
          block CONSISTENT 0
            [pp_text (opttheory thypart n ^ ", keyed on pattern"),
             add_break (2,0), pp_term tm]
       | pp_conv_info (thypart,n,NONE) = pp_text (opttheory thypart n)
     fun section pr (header,obs) =
       if null obs then []
       else
         [block CONSISTENT 3
            (pp_text (header ^ ":") :: NL :: pr_list pr [NL] obs),
          add_break (1,0)]
     fun sections pr = List.concat o map (section pr)
 in
   block CONSISTENT 0
     [block CONSISTENT 0
        (pp_text ("Simplification set fragment: " ^ name) :: NL ::
         List.concat
           [section pp_conv_info ("Conversions",convs),
            section pp_text ("Decision procedures",dps),
            sections Hol_pp.pp_thm thm_blocks,
            section pp_thm_pair ("AC rewrites",ac),
            sections pp_named_thm named_blocks])]
 end

fun pp_simpset (ss as SS {initial_net,strategy,...}) =
  let
    val {loopers,unsafe_solvers,safe_solvers,...} = strategy
    fun foldthis {thypart, ci = {name,...},...} nms =
      opttheory thypart name::nms
    val keysl = Ho_Net.fold' foldthis initial_net []
    val frag_names = map ssfrag_name (ssfrags_of ss)
    val extra_sections =
        List.filter (not o null o #2)
          [("Loopers:",map looper_display loopers),
           ("Unsafe solvers:",map #name unsafe_solvers),
           ("Safe solvers:",map #name safe_solvers)]
    open HOLPP
    val empty_strset = Binaryset.empty String.compare
    val keys = Listsort.sort String.compare keysl
    val (rewrites0,others0) = Lib.partition (String.isPrefix "rewrite:") keys
    val rewrites = map (fn s => String.extract(s, 8, NONE)) rewrites0
    val (anons, real_rewrites) = Lib.partition (equal "<anonymous>") rewrites
    val anon_string = case length anons of
                          0 => ""
                        | 1 => " (with 1 anonymous rewrite)"
                        | n => " (with " ^ Int.toString n ^
                               " anonymous rewrites)"
    val (fragname_set,anonfrag_count) =
        List.foldl (fn (nmopt,(s,c)) =>
                       case nmopt of
                           NONE => (s,c+1)
                         | SOME n => (Binaryset.add(s,n), c))
                   (empty_strset, 0)
                   frag_names
    fun count n s = case n of 1 => "1" ^ s | n => Int.toString n ^ s ^ "s"
    val anon_fragstring = case anonfrag_count of
                              0 => ":"
                            | c => " (with " ^ count c " anonymous fragment" ^
                                   " [remove using name \"\"]):"
    fun titled_strlist (title, l) =
      block CONSISTENT 0
        [pp_text title, add_break (1,3),
         block INCONSISTENT 0
           (pr_list pp_text [pp_text ",",add_break (1,0)] l)]
    val others =
        Binaryset.listItems (Binaryset.addList (empty_strset, others0))
  in
    block CONSISTENT 0
      [block CONSISTENT 0
         (pr_list titled_strlist [add_break (1,0)]
            ([("Included fragments" ^ anon_fragstring,
               Binaryset.listItems fragname_set),
              ("Rewrites" ^ anon_string, real_rewrites),
              ("Other net names/keys:", others)] @ extra_sections))]
  end;

end (* struct *)
