signature markerLib =
sig
  include Abbrev
  type 'a set = 'a HOLset.set

  val stmark_term     : conv
  val stmark_conjunct : (term -> bool) -> conv
  val stmark_disjunct : (term -> bool) -> conv

  val move_stmarked_conj_left  : conv
  val move_stmarked_conj_right : conv
  val move_stmarked_disj_left  : conv
  val move_stmarked_disj_right : conv

  val move_conj_left  : (term -> bool) -> conv
  val move_conj_right : (term -> bool) -> conv
  val move_disj_left  : (term -> bool) -> conv
  val move_disj_right : (term -> bool) -> conv

  val AC     : thm -> thm -> thm
  val unAC   : thm -> thm * thm

  val Cong   : thm -> thm
  val unCong : thm -> thm

  val genmktagged : thm -> string -> thm
  val gendest_tagged : term -> thm -> string option
  val genCong : thm -> thm -> thm
  val genUnCong : term -> thm -> thm -> thm option

  val Split     : thm -> thm
  val destSplit : thm -> thm

  val Excl   : string -> thm
  val destExcl : thm -> string option
  val ExclSF : string -> thm
  val destExclSF : thm -> string option
  val ExclX  : string -> thm
  val destExclX : thm -> string option

  val FRAG   : string -> thm
  val destFRAG : thm -> string option

  val mk_Req0 : thm -> thm
  val mk_ReqD : thm -> thm
  val dest_Req0 : thm -> thm option
  val dest_ReqD : thm -> thm option
  val mk_require_tac : (thm list -> tactic) -> (thm list -> tactic)
  (* As mk_require_tac, checking the requirements of every theorem *)
  val mk_require_all_tac : (thm list -> tactic) -> (thm list -> tactic)

  (* The theorem-list directive vocabulary: theorems that control the
     tactic or simpset they are passed to instead of being used as facts.
     Every consumer of a theorem list must classify through
     dest_directive, dropping or rejecting a directive it cannot honour
     rather than using it as a rewrite.  Hypothesis-carried wrappers
     (Req0, ReqD, bounds) are reported before the payload's own head.
     Split and ExclX are honoured by simpLib. *)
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
  val dest_directive : thm -> directive option
  val is_directive   : thm -> bool
  (* Removes Req0, ReqD and bound wrappers, however nested *)
  val strip_wrappers : thm -> thm

  val ABB                 : term -> term -> tactic
  val ABB'                : {redex : term, residue : term} -> tactic
  val ABBREV_TAC          : term -> tactic
  val PAT_ABBREV_TAC      : term set -> term -> tactic
  val MATCH_ABBREV_TAC    : term set -> term -> tactic
  val MATCH_ASSUM_ABBREV_TAC : term set -> term -> tactic
  val HO_MATCH_ABBREV_TAC : term set -> term -> tactic
  val UNABBREV_TAC        : string -> tactic
  val UNABBREV_ALL_TAC    : tactic
  val CNTXT_REABBREV_TAC  : term list -> tactic
  val REABBREV_TAC        : tactic
  val WITHOUT_ABBREVS     : tactic -> tactic
  val RM_ABBREV_TAC       : string -> tactic
  val RM_ALL_ABBREVS_TAC  : tactic
  val ABBRS_THEN          : (thm list -> tactic) -> thm list -> tactic
  val TIDY_ABBREV_CONV    : conv
  val TIDY_ABBREV_RULE    : thm -> thm
  val TIDY_ABBREVS        : tactic
  val MK_ABBREVS_OLDSTYLE : tactic
  val Abbr                : term quotation -> thm
  val safe_inst_cmp       : {redex:term,residue:term} Lib.cmp
  val safe_inst_sort      : (term,term) subst -> (term,term) subst

  val L                : string -> thm
  val MK_LABEL         : string * thm -> thm
  val DEST_LABEL       : thm -> thm
  val DEST_LABELS      : thm -> thm
  val DEST_LABEL_CONV  : conv
  val DEST_LABELS_CONV : conv
  val DEST_LABELS_TAC  : tactic

  val find_labelled_assumption : thm -> term list -> thm

  val ASSUME_NAMED_TAC : string -> thm -> tactic
  val assume_named_tac : string -> thm -> tactic
  val mk_asm           : string -> thm -> tactic
  val LABEL_ASSUM      : string -> thm_tactic -> tactic
  val label_assum      : string -> thm_tactic -> tactic
  val asm              : string -> thm_tactic -> tactic
  val LABEL_X_ASSUM    : string -> thm_tactic -> tactic
  val label_x_assum    : string -> thm_tactic -> tactic
  val asm_x            : string -> thm_tactic -> tactic
  val LLABEL_RESOLVE   : thm list -> term list -> thm list
  val LLABEL_RES_THEN  : (thm list -> tactic) -> thm list -> tactic

  val using            : tactic * thm -> tactic
  val usingA           : tactic -> thm_tactic  (* curry of above *)
  val maybe_using      : (unit -> thm list) -> thm_tactic -> tactic

  val mk_hide : string -> term -> term
  val is_hide : term -> bool
  val dest_hide : term -> string * term
  val install_hidepp : unit -> unit (* it starts installed *)
  val remove_hidepp : unit -> unit
  val unignoring_hide : tactic -> tactic

  val MK_HIDE : string -> thm -> thm
  val UNHIDE : thm -> thm
  val hide_tac : string -> thm -> tactic
  val unhide_tac : string -> tactic
  val hide_assum : string -> thm_tactic -> tactic
  val unhide_assum : string -> thm_tactic -> tactic
  val unhide_x_assum : string -> thm_tactic -> tactic
  val use_hidden_assum : string -> thm_tactic -> tactic

  val IgnAsm : 'a quotation -> thm
  val NoAsms : thm

  val process_taclist_then : {arg: thm list} -> (thm list -> tactic) -> tactic
  (* As process_taclist_then, but the continuation is given the theorem
     arguments and the selected assumptions separately, so that it can
     prepare the arguments once, and a function that selects the
     assumptions of a later goal (e.g. a looper's) in the same way.  The
     list's tactics and requirement checks run only once, and every
     argument's checks apply. *)
  val process_taclist_then_bind : {arg : thm list} ->
    (thm list -> ((thm list -> tactic) -> tactic) -> thm list -> tactic) ->
    tactic

  val suspend : string -> tactic
  val prim_resume : (thm * string * tactic) -> {updated_main: thm, subresult:thm}
  val resume : {suspension_name:string, label_name:string} -> tactic ->
               Context.t -> thm
  val prim_set_suspended_goal :
      Manager.tacmodifier -> {suspension_name:string, label_name:string} ->
      proofManagerLib.proofs
  val set_suspended_goal :
      {suspension_name:string, label_name:string} -> proofManagerLib.proofs
      (* provides id_tacm for the tactic modifier value *)
  val finalise_suspended_thm : DB.thm_src_location -> string -> thm
  (* set_finaliser name (SOME f) reserves name in the current theory:
     Resume and Finalise of name look only there, and finalising the
     suspended theorem name passes the assembled theorem to f in place of
     saving it, and returns what f returns.  NONE releases name.  The
     theory cannot be exported while a name is reserved. *)
  val set_finaliser : string -> (thm -> thm) option -> unit

  (* Look up a suspended parent theorem or a resumption proof in the
     suspension AncestryData stores (current theory merged with
     ancestors).  Exposed mainly for selftests. *)
  val lookup_suspension : string -> (string * thm) option
  val lookup_resumption :
      {parent_thy:string, parent_name:string, label:string} -> thm list

  val add_suspension_label : string -> thm -> thm
  val resumption_to_goal : (int * term) list -> (term list * term)
  val extract_suspended_goal : thm list -> string -> (int * term) list
  val RESUME_TAC : tactic

  val PAT_ABBREV_TAC_match_var_const : HOLFlags.bflag

end (* sig *)

(*
   [stmark_term t] wraps term t in a "short term marker".

   [stmark_conjunct P t] finds the first conjunct c amongst the
   conjuncts of term t (conjuncts as returned by strip_conj), for which
   P c returns true and marks it as per stmark_term.  The traversal is
   from left to right.

   [stmark_disjunct P t] finds the first disjunct d amongst the
   disjuncts of term t (disjuncts as returned by strip_disj), for which
   P d returns true and marks it as per stmark_term.  The traversal is
   from left to right.

   [move_stmarked_conj_left t] moves the st-marked conjunct in t to
   the left, so that if t is of the form ... /\ stmark c /\ ..., then
   the returned theorem is of the form
      |- t = c /\ ...
   where c has lost its marker.   The behaviour is undefined if there
   is not exactly one marked conjunct.

   [move_stmarked_conj_right t] moves the st-marked conjunct to the
   right.  Analogous to move_stmarked_conj_left.

   [move_stmarked_disj_left t] moves the st-marked disjunct to the
   left.  Analogous to move_stmarked_conj_left.

   [move_stmarked_disj_right t] moves the st-marked disjunct to the
   right.  Analogous to move_stmarked_conj_left.

   [move_conj_left P t] first looks for a conjunct satisfying P, marks it,
   and then moves it to the left.  Is a composition of stmark_conjunct and
   move_stmarked_conj_left.

   [move_conj_right P t] moves a conjunct satisfying P to the right.
   Analogous to move_conj_left.

   [move_disj_left P t] moves a disjunct satisfying P to the left.
   Analogous to move_conj_left.

   [move_disj_right P t] moves a disjunct satisfying P to the right.
   Analogous to move_conj_left.

*)
