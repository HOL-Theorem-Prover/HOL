signature Thm =
sig

  include FinalThm

  datatype proof =
    Axiom_prf
  | Disk_prf of string * thm_id
  | deleted_prf
  | ABS_prf of term * premise
  | ALPHA_prf of term * term
  | AP_TERM_prf of term * premise
  | AP_THM_prf of premise * term
  | ASSUME_prf of term
  | BETA_CONV_prf of term
  | CCONTR_prf of term * premise
  | CHOOSE_prf of (term, term HOLset.set) ProofLink.with_payload *
      concluded * concluded
  | CONJ_prf of concluded * concluded
  | CONJUNCT1_prf of concluded
  | CONJUNCT2_prf of concluded
  | DISCH_prf of term * concluded
  | DISJ_CASES_prf of concluded * concluded *
      (premise, term HOLset.set) ProofLink.with_payload
  | DISJ1_prf of concluded * term
  | DISJ2_prf of term * concluded
  | EQ_IMP_RULE1_prf of concluded
  | EQ_IMP_RULE2_prf of concluded
  | EQ_MP_prf of premise * premise
  | EXISTS_prf of term * term * premise
  | GEN_prf of term * concluded
  | GENL_prf of term list * concluded
  | GEN_ABS_prf of (term option, term option) ProofLink.with_payload *
      term list * premise
  | INST_TYPE_prf of (hol_type,hol_type)Lib.subst * premise
  | INST_prf of (term,term)Lib.subst * premise
  | MK_COMB_prf of premise * premise
  | MP_prf of concluded * premise
  | NOT_INTRO_prf of concluded
  | NOT_ELIM_prf of concluded
  | REFL_prf of term
  | SPEC_prf of term * concluded
  | SUBST_prf of (term,premise)Lib.subst *
      (term, term) ProofLink.with_payload * concluded
  | SYM_prf of premise
  | TRANS_prf of premise * premise
  | Beta_prf of concluded
  | Def_tyop_prf of hol_type list * concluded * hol_type
  | Def_const_prf of term * term
  | Def_const_list_prf of stated * term list
  | Def_spec_prf of concluded * term list
  | Mk_abs_prf of concluded * term * premise
  | Mk_comb_prf of premise * premise * premise
  | Specialize_prf of term * concluded
  | deductAntisym_prf of premise * premise
  | compute_prf of (proof_compute_args * concluded list) *
      (term, term) ProofLink.with_payload
  | save_dep_prf of premise
  | Exported_prf of string * thm_id
  | Mark_prf of string * premise
  | Sequent_prf of tag * term HOLset.set * term * premise
withtype premise = (thm, proof) ProofLink.premise
and concluded = (thm, proof, term) ProofLink.premise_with
and stated = (thm, proof, term HOLset.set * term) ProofLink.premise_with
and proof_compute_args =
  { cval_terms : (string * term) list,
    cval_type : hol_type,
    num_type : hol_type,
    char_eqns : (string * (thm, proof) ProofLink.premise) list }

  val registered_roles : unit -> (string * term) list
  val proof : thm -> proof
  val delete_proof : thm -> unit
  (* export_stub th (file, id): th with its proof replaced by
     Exported_prf (file, id); th itself is unchanged. *)
  val export_stub : thm -> string * thm_id -> thm
  val mk_proof_thm : proof -> term list * term -> thm

  val deductAntisym : thm -> thm -> thm

  (* A no-op inference wrapper whose only purpose is to leave a named marker
     in the proof trace. Logically an identity on the theorem. *)
  val mark : string -> thm -> thm

  val set_definition_callback   : (thm -> unit) -> unit
  val clear_definition_callback : unit -> unit

end
