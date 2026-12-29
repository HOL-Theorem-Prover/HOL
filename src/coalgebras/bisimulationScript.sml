(* ------------------------------------------------------------------------ *)
(*  Bisimulations defined on general labeled transition ('a->'b->'a->bool)  *)
(* ------------------------------------------------------------------------ *)
Theory bisimulation
Ancestors
  relation arithmetic
Libs
  term_tactic mp_then BasicProvers resolve_then


(*---------------------------------------------------------------------------*)
(*  (Strong) bisimulation                                                    *)
(*---------------------------------------------------------------------------*)

Definition BISIM_def:
  BISIM ts R = ∀p q.
    R p q ==> ∀l.
      (∀p'. ts p l p' ==> ∃q'. ts q l q' ∧ R p' q') ∧
      (∀q'. ts q l q' ==> ∃p'. ts p l p' ∧ R p' q')
End

(* (Strong) bisimilarity, see BISIM_REL_def for an alternative definition *)
CoInductive BISIM_REL :
    ∀p q. (∀l.
            (∀p'. ts p l p' ==> ∃q'. ts q l q' /\ (BISIM_REL ts) p' q') /\
            (∀q'. ts q l q' ==> ∃p'. ts p l p' /\ (BISIM_REL ts) p' q'))
      ==> (BISIM_REL ts) p q
End

Theorem BISIM_ID :
    ∀ts. BISIM ts Id
Proof
    rw[BISIM_def]
QED

Theorem BISIM_INV :
    ∀ts R. BISIM ts R ==> BISIM ts (inv R)
Proof
    rw[BISIM_def, inv_DEF] >> metis_tac[]
QED

Theorem BISIM_O :
    ∀ts R R'. BISIM ts R /\ BISIM ts R' ==> BISIM ts (R' O R)
Proof
    rpt STRIP_TAC
 >> PURE_ONCE_REWRITE_TAC [BISIM_def]
 >> rw[O_DEF]
 >> metis_tac[BISIM_def]
QED

Theorem BISIM_RUNION :
    ∀ts R R'. BISIM ts R /\ BISIM ts R' ==> BISIM ts (R RUNION R')
Proof
    rpt GEN_TAC
 >> PURE_ONCE_REWRITE_TAC [BISIM_def]
 >> rw[RUNION]
 >> metis_tac[]
QED

Theorem BISIM_REL_IS_BISIM :
    ∀ts. BISIM ts (BISIM_REL ts)
Proof
    PURE_ONCE_REWRITE_TAC [BISIM_def]
 >> rpt GEN_TAC >> DISCH_TAC
 >> Q.SPEC_TAC (`l`, `l`)
 >> PURE_ONCE_REWRITE_TAC [GSYM BISIM_REL_cases]
 >> ASM_REWRITE_TAC []
QED

(* (Strong) bisimilarity, the original definition *)
Theorem BISIM_REL_def :
    ∀ts. BISIM_REL ts = \p q. ∃R. BISIM ts R /\ R p q
Proof
    rw[FUN_EQ_THM]
 >> EQ_TAC
 >| [ (* goal 1 (of 2) *)
      DISCH_TAC >> Q.EXISTS_TAC `BISIM_REL ts` \\
      ASM_REWRITE_TAC [BISIM_REL_IS_BISIM],
      (* goal 2 (of 2) *)
      Q.SPEC_TAC (`q`, `q`) \\
      Q.SPEC_TAC (`p`, `p`) \\
      HO_MATCH_MP_TAC BISIM_REL_coind \\ (* co-induction used here∀ *)
      PROVE_TAC [BISIM_def] ]
QED

Theorem BISIM_REL_sym:
  symmetric (BISIM_REL ts)
Proof
  rw[symmetric_def, BISIM_REL_def]
  >> metis_tac[BISIM_INV, inv_DEF]
QED

Theorem BISIM_REL_IS_EQUIV_REL :
    ∀ts. equivalence (BISIM_REL ts)
Proof
    rw[equivalence_def]
 >- (rw[reflexive_def, BISIM_REL_def] \\
     Q.EXISTS_TAC `Id` \\
     REWRITE_TAC [BISIM_ID])
 >- (rw[symmetric_def, BISIM_REL_def] \\
     rw[EQ_IMP_THM] \\
     Q.EXISTS_TAC `SC R` \\
     FULL_SIMP_TAC (srw_ss ()) [BISIM_def, SC_DEF] \\
     metis_tac[])
 >- (rw[transitive_def, BISIM_REL_def] \\
     Q.EXISTS_TAC `R' O R` \\
     metis_tac [O_DEF, BISIM_O])
QED

Theorem BISIM_REL_EQUIV_rules =
  BISIM_REL_IS_EQUIV_REL
  |> SIMP_RULE bool_ss
     [equivalence_def, reflexive_def, symmetric_def, transitive_def];

Theorem BISIM_REL_ts:
  ∀ts.
  (∀p q l p'. BISIM_REL ts p q ∧ ts p l p'
    ==> ∃q'. ts q l q' ∧ BISIM_REL ts p' q') ∧
  (∀p q l q'. BISIM_REL ts p q ∧ ts q l q'
    ==> ∃p'. ts p l p' ∧ BISIM_REL ts p' q')
Proof
  rw[BISIM_REL_def]
  >> metis_tac[BISIM_def]
QED

(*---------------------------------------------------------------------------*)
(*  Weak bisimulation                                                        *)
(*---------------------------------------------------------------------------*)

(* Empty transition: zero or more invisible actions *)
val ETS_def = new_definition ("ETS_def", (* was: EPS *)
  ``ETS ts tau = RTC (\x y. ts x tau y)``);

(* Weak transition *)
val WTS_def = new_definition ("WTS_def",
  ``WTS ts tau =
     \p l q. ∃p' q'. (ETS ts tau) p p' /\ ts p' l q' /\ (ETS ts tau) q' q``);

(* Weak bisimulation *)
val WBISIM_def = new_definition ("WBISIM_def",
  ``WBISIM ts tau R =
     ∀p q. R p q ==>
          (∀l. l <> tau ==>
            (∀p'. ts p l p' ==> ∃q'. (WTS ts tau) q l q' /\ R p' q') /\
            (∀q'. ts q l q' ==> ∃p'. (WTS ts tau) p l p' /\ R p' q')) /\
          (∀p'. ts p tau p' ==> ∃q'. (ETS ts tau) q   q' /\ R p' q') /\
          (∀q'. ts q tau q' ==> ∃p'. (ETS ts tau) p   p' /\ R p' q')``);

(* Weak bisimilarity, see WBISIM_REL_def for an alternative definition *)
CoInductive WBISIM_REL :
  ∀p q.
    (∀l. l <> tau ==>
      (∀p'. ts p l p' ==> ∃q'. WTS ts tau q l q' /\ WBISIM_REL ts tau p' q') /\
      (∀q'. ts q l q' ==> ∃p'. WTS ts tau p l p' /\ WBISIM_REL ts tau p' q')) /\
    (∀p'. ts p tau p' ==> ∃q'. ETS ts tau q   q' /\ WBISIM_REL ts tau p' q') /\
    (∀q'. ts q tau q' ==> ∃p'. ETS ts tau p   p' /\ WBISIM_REL ts tau p' q')
   ==>
    WBISIM_REL ts tau p q
End

Theorem TS_IMP_ETS :
    ∀ts tau p q. ts p tau q ==> (ETS ts tau) p q
Proof
    rw[ETS_def]
 >> MATCH_MP_TAC RTC_SINGLE
 >> BETA_TAC >> ASM_REWRITE_TAC []
QED

Theorem ETS_REFL :
    ∀ts tau p. (ETS ts tau) p p
Proof
    rw[ETS_def, RTC_REFL]
QED

Theorem TS_IMP_WTS :
    ∀ts tau p l q. ts p l q ==> WTS ts tau p l q
Proof
    rw[WTS_def]
 >> Q.EXISTS_TAC `p`
 >> Q.EXISTS_TAC `q`
 >> ASM_REWRITE_TAC [ETS_REFL]
QED

Theorem ETS_TRANS :
    ∀ts tau x y z. (ETS ts tau) x y /\ (ETS ts tau) y z
               ==> (ETS ts tau) x z
Proof
    rw[ETS_def]
 >> MATCH_MP_TAC (REWRITE_RULE [transitive_def] RTC_TRANSITIVE)
 >> Q.EXISTS_TAC `y`
 >> ASM_REWRITE_TAC []
QED

Theorem ETS_CASES:
  ∀ts tau p p'. ETS ts tau p p' <=> p = p' ∨ ∃u. ts p tau u ∧ ETS ts tau u p'
Proof
  rw[ETS_def, Once RTC_CASES1]
QED

Theorem ETS_INDUCT[rule_induction]:
  ∀ts tau P. (∀p. P p p) ∧ (
    (∀p p' q. ts p tau p' ∧ P p' q ⇒ P p q) ∨
    (∀p q' q. P p q' ∧ ts q' tau q ⇒ P p q)
  ) ⇒ ∀p0 q0. ETS ts tau p0 q0 ⇒ P p0 q0
Proof
    STRIP_TAC >> STRIP_TAC >> GEN_TAC >> STRIP_TAC
 >> REWRITE_TAC [ETS_def]
 >| [HO_MATCH_MP_TAC RTC_INDUCT, HO_MATCH_MP_TAC RTC_INDUCT_RIGHT1]
 >> metis_tac []
QED

Theorem lemma1[local]:
    ∀R. (∀p q.   ts p tau q ==> R p q) /\
        (∀p.     R p p) /\
        (∀p q r. R p q /\ R q r ==> R p r)
    ==> ∀p q. (ETS ts tau) p q ==> R p q
Proof
    GEN_TAC >> STRIP_TAC
 >> REWRITE_TAC [ETS_def]
 >> HO_MATCH_MP_TAC RTC_INDUCT
 >> metis_tac []
QED

Theorem ETS_WTS_ETS :
    ∀ts tau p p1 l p2 p'.
        (ETS ts tau) p p1 /\ (WTS ts tau) p1 l p2 /\ (ETS ts tau) p2 p'
    ==> (WTS ts tau) p l p'
Proof
    rw[WTS_def]
 >> Q.EXISTS_TAC `p''`
 >> Q.EXISTS_TAC `q'`
 >> ASM_REWRITE_TAC []
 >> metis_tac [ETS_TRANS]
QED

Theorem WBISIM_INV :
    ∀ts tau R. WBISIM ts tau R ==> WBISIM ts tau (inv R)
Proof
    rw[WBISIM_def, inv_DEF] >> metis_tac []
QED

Theorem lemma2[local]:
  ∀p p'. (ETS ts tau) p p' ==>
         ∀R q. WBISIM ts tau R /\ R p q ==> ∃q'. (ETS ts tau) q q' /\ R p' q'
Proof
    HO_MATCH_MP_TAC lemma1
 >> rw[]
 >| [ (* goal 1 (of 3) *)
      FULL_SIMP_TAC (srw_ss()) [WBISIM_def] \\
      RES_TAC >> Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC [],
      (* goal 2 (of 3) *)
      FULL_SIMP_TAC (srw_ss()) [WBISIM_def] \\
      RES_TAC >> Q.EXISTS_TAC `q` \\
      ASM_REWRITE_TAC [ETS_def, RTC_REFL],
      (* goal 3 (of 3) *)
     `∃q'. ETS ts tau q q' /\ R p' q'` by PROVE_TAC [] \\
     `∃q''. ETS ts tau q' q'' /\ R p'' q''` by PROVE_TAC [] \\
      Q.EXISTS_TAC `q''` >> ASM_REWRITE_TAC [] \\
      FULL_SIMP_TAC (srw_ss()) [ETS_def] \\
      MATCH_MP_TAC (REWRITE_RULE [transitive_def] RTC_TRANSITIVE) \\
      Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC [] ]
QED

Theorem lemma2'[local]:
    ∀q q'. (ETS ts tau) q q' ==>
           ∀R p. WBISIM ts tau R /\ R p q ==>
                 ∃p'. (ETS ts tau) p p' /\ R p' q'
Proof
    rpt STRIP_TAC
 >> MP_TAC (Q.SPECL [`q`, `q'`] lemma2) >> rw[]
 >> POP_ASSUM (MP_TAC o (REWRITE_RULE [inv_DEF]) o (Q.SPECL [`inv R`, `p`]))
 >> IMP_RES_TAC WBISIM_INV
 >> rw[]
QED

(* p ==> p1 -l-> p2 ==> p'
   R     R       R      R
   q ==> q1 =l=> q2 ==> q'
 *)
Theorem lemma3[local]:
    ∀p l p'. (WTS ts tau) p l p' /\ l <> tau ==>
             ∀R q. WBISIM ts tau R /\ R p q ==>
                   ∃q'. (WTS ts tau) q l q' /\ R p' q'
Proof
    rpt STRIP_TAC
 >> `∃p1 p2. (ETS ts tau) p p1 /\ ts p1 l p2 /\ (ETS ts tau) p2 p'`
        by PROVE_TAC [WTS_def]
 >> `∃q1. (ETS ts tau) q q1 /\ R p1 q1` by PROVE_TAC [lemma2]
 >> `∃q2. (WTS ts tau) q1 l q2 /\ R p2 q2` by PROVE_TAC [WBISIM_def]
 >> `∃q'. (ETS ts tau) q2 q' /\ R p' q'` by PROVE_TAC [lemma2]
 >> Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC []
 >> MATCH_MP_TAC ETS_WTS_ETS
 >> Q.EXISTS_TAC `q1`
 >> Q.EXISTS_TAC `q2`
 >> ASM_REWRITE_TAC []
QED

Theorem lemma3'[local]:
    ∀q l q'. (WTS ts tau) q l q' /\ l <> tau ==>
             ∀R p. WBISIM ts tau R /\ R p q ==>
                   ∃p'. (WTS ts tau) p l p' /\ R p' q'
Proof
    rpt STRIP_TAC
 >> MP_TAC (Q.SPECL [`q`, `l`, `q'`] lemma3) >> rw[]
 >> POP_ASSUM (MP_TAC o (REWRITE_RULE [inv_DEF]) o (Q.SPECL [`inv R`, `p`]))
 >> IMP_RES_TAC WBISIM_INV
 >> rw[]
QED

Theorem WBISIM_ID :
    ∀ts tau. WBISIM ts tau Id
Proof
    rw[WBISIM_def]
 >- (MATCH_MP_TAC TS_IMP_WTS >> ASM_REWRITE_TAC [])
 >> MATCH_MP_TAC TS_IMP_ETS >> ASM_REWRITE_TAC []
QED

Theorem WBISIM_O :
    ∀ts tau R R'. WBISIM ts tau R /\ WBISIM ts tau R' ==>
                  WBISIM ts tau (R' O R)
Proof
    rpt STRIP_TAC
 >> PURE_ONCE_REWRITE_TAC [WBISIM_def]
 >> rw[O_DEF]
 >| [ metis_tac [WBISIM_def, lemma3],
      metis_tac [WBISIM_def, lemma3'],
      metis_tac [WBISIM_def, lemma2],
      metis_tac [WBISIM_def, lemma2'] ]
QED

Theorem WBISIM_RUNION :
    ∀ts tau R R'. WBISIM ts tau R /\ WBISIM ts tau R' ==>
                  WBISIM ts tau (R RUNION R')
Proof
    rpt GEN_TAC
 >> PURE_ONCE_REWRITE_TAC [WBISIM_def]
 >> REWRITE_TAC [RUNION] >> BETA_TAC
 >> rpt STRIP_TAC
 >> RES_TAC (* 8 sub-goals here, the same last tactic *)
 >| [ Q.EXISTS_TAC `q'`, Q.EXISTS_TAC `p'`,
      Q.EXISTS_TAC `q'`, Q.EXISTS_TAC `p'`,
      Q.EXISTS_TAC `q'`, Q.EXISTS_TAC `p'`,
      Q.EXISTS_TAC `q'`, Q.EXISTS_TAC `p'` ]
 >> ASM_REWRITE_TAC []
QED

Theorem WBISIM_REL_IS_WBISIM :
    ∀ts tau. WBISIM ts tau (WBISIM_REL ts tau)
Proof
    PURE_ONCE_REWRITE_TAC [WBISIM_def]
 >> rpt GEN_TAC >> DISCH_TAC
 >> PURE_ONCE_REWRITE_TAC [GSYM WBISIM_REL_cases]
 >> ASM_REWRITE_TAC []
QED

(* Weak bisimilarity, the original definition *)
Theorem WBISIM_REL_def :
    ∀ts tau. WBISIM_REL ts tau = \p q. ∃R. WBISIM ts tau R /\ R p q
Proof
    rw[FUN_EQ_THM]
 >> EQ_TAC
 >| [ (* goal 1 (of 2) *)
      DISCH_TAC >> Q.EXISTS_TAC `WBISIM_REL ts tau` \\
      ASM_REWRITE_TAC [WBISIM_REL_IS_WBISIM],
      (* goal 2 (of 2) *)
      Q.SPEC_TAC (`q`, `q`) \\
      Q.SPEC_TAC (`p`, `p`) \\
      HO_MATCH_MP_TAC WBISIM_REL_coind \\ (* co-induction used here∀ *)
      PROVE_TAC [WBISIM_def] ]
QED

Theorem WBISIM_REL_IS_EQUIV_REL :
    ∀ts tau. equivalence (WBISIM_REL ts tau)
Proof
  rw[equivalence_def]
  >- (rw[reflexive_def, WBISIM_REL_def] \\
      Q.EXISTS_TAC `Id` \\
      rw[WBISIM_def, WBISIM_ID])
  >- (rw[symmetric_def, WBISIM_REL_def] \\
      rw[EQ_IMP_THM] \\
      Q.EXISTS_TAC `SC R` \\
      FULL_SIMP_TAC (srw_ss ()) [WBISIM_def, SC_DEF] \\
      metis_tac [])
  >- (rw[transitive_def, WBISIM_REL_def]
>> Q.EXISTS_TAC `R' O R` \\
      metis_tac [WBISIM_O, O_DEF])
QED

Theorem WBISIM_REL_EQUIV_rules =
  WBISIM_REL_IS_EQUIV_REL
  |> SIMP_RULE bool_ss
     [equivalence_def, reflexive_def, symmetric_def, transitive_def];

Theorem WBISIM_REL_ts:
  ∀ts tau.
  (∀p q l p'. WBISIM_REL ts tau p q ∧ ts p l p' ∧ l ≠ tau
    ==> ∃q'. WTS ts tau q l q' ∧ WBISIM_REL ts tau p' q') ∧
  (∀p q l q'. WBISIM_REL ts tau p q ∧ ts q l q' ∧ l ≠ tau
    ==> ∃p'. WTS ts tau p l p' ∧ WBISIM_REL ts tau p' q') ∧
  (∀p q p'. WBISIM_REL ts tau p q ∧ ts p tau p'
    ==> ∃q'. ETS ts tau q q' ∧ WBISIM_REL ts tau p' q') ∧
  (∀p q q'. WBISIM_REL ts tau p q ∧ ts q tau q'
    ==> ∃p'. ETS ts tau p p' ∧ WBISIM_REL ts tau p' q')
Proof
  rw[WBISIM_REL_def]
  >> metis_tac[WBISIM_def]
QED

(*---------------------------------------------------------------------------*)
(*  Relations between strong and weak bisimulations                          *)
(*---------------------------------------------------------------------------*)

Theorem BISIM_IMP_WBISIM :
    ∀ts tau R. BISIM ts R ==> WBISIM ts tau R
Proof
    rw[WBISIM_def] (* 4 goals *)
 >> IMP_RES_TAC BISIM_def
 >| [ (* goal 1 (of 4) *)
      Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC [] \\
      MATCH_MP_TAC TS_IMP_WTS,
      (* goal 2 (of 4) *)
      Q.EXISTS_TAC `p'` >> ASM_REWRITE_TAC [] \\
      MATCH_MP_TAC TS_IMP_WTS,
      (* goal 3 (of 4) *)
      Q.EXISTS_TAC `q'` >> ASM_REWRITE_TAC [] \\
      MATCH_MP_TAC TS_IMP_ETS,
      (* goal 4 (of 4) *)
      Q.EXISTS_TAC `p'` >> ASM_REWRITE_TAC [] \\
      MATCH_MP_TAC TS_IMP_ETS ]
 >> ASM_REWRITE_TAC []
QED

Theorem BISIM_REL_RSUBSET_WBISIM_REL :
    ∀ts tau. (BISIM_REL ts) RSUBSET (WBISIM_REL ts tau)
Proof
    rw[RSUBSET, BISIM_REL_def, WBISIM_REL_def]
 >> Q.EXISTS_TAC `R` >> ASM_REWRITE_TAC []
 >> MATCH_MP_TAC BISIM_IMP_WBISIM
 >> ASM_REWRITE_TAC []
QED

Theorem BISIM_REL_IMP_WBISIM_REL :
    ∀ts tau p q. (BISIM_REL ts) p q ==> (WBISIM_REL ts tau) p q
Proof
    REWRITE_TAC [GSYM RSUBSET, BISIM_REL_RSUBSET_WBISIM_REL]
QED

(* BISIM upto theorems *)

Definition SIM_STEP_def:
  SIM_STEP ts R p q <=> ∀l p'. ts p l p' ==> ∃q'. ts q l q' ∧ R p' q'
End

Theorem rmonotone_SIM_STEP[simp]:
  ∀ts. rmonotone (SIM_STEP ts)
Proof
  rw[rmonotone_def, SIM_STEP_def, RSUBSET] >> metis_tac[]
QED

Theorem SIM_STEP_MONO =
  rmonotone_SIM_STEP
  |> Q.SPEC `ts`
  |> MATCH_MP (iffLR rmonotone_def)
  |> Q.GEN `ts`

Theorem rpreserves_reflexive_SIM_STEP[simp]:
  ∀ts. rpreserves reflexive (SIM_STEP ts)
Proof
  rw[rpreserves_def, reflexive_def, SIM_STEP_def] >> metis_tac[]
QED

Theorem rpreserves_transitive_SIM_STEP[simp]:
  ∀ts. rpreserves transitive (SIM_STEP ts)
Proof
  rw[rpreserves_def, transitive_def, SIM_STEP_def] >> metis_tac[]
QED

val expand_rpreserves = MATCH_MP (iffLR rpreserves_def) o Q.SPEC `ts`
Theorem reflexive_SIM_STEP = expand_rpreserves rpreserves_reflexive_SIM_STEP
Theorem transitive_SIM_STEP = expand_rpreserves rpreserves_transitive_SIM_STEP

Definition BISIM_STEP_def:
  BISIM_STEP ts R = SIM_STEP ts R ∩ᵣ (SIM_STEP ts Rᵀ)ᵀ
End

Theorem BISIM_STEP_thm:
  ∀ts R. BISIM ts R <=> R ⊆ᵣ BISIM_STEP ts R
Proof
  rw[BISIM_def, BISIM_STEP_def, SC_THM, RSUBSET_RINTER]
  >> rw[RSUBSET, EQ_IMP_THM, SIM_STEP_def]
  >> metis_tac[]
QED

Theorem BISIM_STEP_BISIM_REL:
  ∀ts. BISIM_STEP ts (BISIM_REL ts) = BISIM_REL ts
Proof
  rw[FUN_EQ_THM, BISIM_STEP_def, SIM_STEP_def, RINTER, EQ_IMP_THM]
  >> rename [`_ _ p q`] >- (
    rw[BISIM_REL_def]
    >> Q.EXISTS_TAC `(λu v. u = p ∧ v = q) ∪ᵣ BISIM_REL ts`
    >> rw[RUNION, BISIM_def]
    >> metis_tac[BISIM_REL_ts]
  )
  >> metis_tac[BISIM_REL_ts]
QED

Theorem INV_BISIM_STEP[simp]:
  ∀ts R. (BISIM_STEP ts R)ᵀ = BISIM_STEP ts Rᵀ
Proof
  rw[BISIM_STEP_def, INV_RINTER, RINTER_COMM]
QED

Theorem rmonotone_BISIM_STEP[simp]:
  ∀ts. rmonotone (BISIM_STEP ts)
Proof
  rw[rmonotone_def, BISIM_STEP_def, RSUBSET_RINTER]
  >> irule RINTER_RSUBSET
  >> rw[SIM_STEP_MONO, INV_RSUBSET]
QED

Theorem BISIM_STEP_MONO =
  rmonotone_BISIM_STEP
  |> Q.SPEC `ts`
  |> MATCH_MP (iffLR rmonotone_def)
  |> Q.GEN `ts`

Theorem rpreserves_reflexive_BISIM_STEP[simp]:
  ∀ts. rpreserves reflexive (BISIM_STEP ts)
Proof
  rw[rpreserves_def, BISIM_STEP_def]
  >> irule reflexive_RINTER
  >> rw[reflexive_SIM_STEP]
QED

Theorem rpreserves_symmetric_BISIM_STEP[simp]:
  ∀ts. rpreserves symmetric (BISIM_STEP ts)
Proof
  rw[rpreserves_def, BISIM_STEP_def, symmetric_inv_identity]
QED

Theorem rpreserves_transitive_BISIM_STEP[simp]:
  ∀ts. rpreserves transitive (BISIM_STEP ts)
Proof
  rw[rpreserves_def, BISIM_STEP_def]
  >> irule transitive_RINTER
  >> rw[transitive_SIM_STEP]
QED

Theorem reflexive_BISIM_STEP =
  expand_rpreserves rpreserves_reflexive_BISIM_STEP;
Theorem symmetric_BISIM_STEP =
  expand_rpreserves rpreserves_symmetric_BISIM_STEP;
Theorem transitive_BISIM_STEP =
  expand_rpreserves rpreserves_transitive_BISIM_STEP;

Definition BISIM_SOUND_def:
  BISIM_SOUND ts f <=> ∀R. R ⊆ᵣ BISIM_STEP ts (f R) ==> R ⊆ᵣ BISIM_REL ts
End

Theorem BISIM_REL_UPTO_SOUND:
  ∀ts f. BISIM_SOUND ts f ∧ rextensive f ==>
  ∀p q. (BISIM_REL ts p q <=> ∃R. R p q ∧ R ⊆ᵣ BISIM_STEP ts (f R))
Proof
  rw[EQ_IMP_THM, rextensive_def]
  >- metis_tac[BISIM_STEP_MONO, BISIM_STEP_BISIM_REL]
  >> metis_tac[RSUBSET, BISIM_SOUND_def]
QED

Definition BISIM_COMPAT_def:
  BISIM_COMPAT ts f <=>
    rmonotone f ∧
    ∀R. f (BISIM_STEP ts R) ⊆ᵣ BISIM_STEP ts (f R)
End

Theorem BISIM_COMPAT_SOUND:
  ∀ts f. BISIM_COMPAT ts f ==> BISIM_SOUND ts f
Proof
  rw[BISIM_COMPAT_def, BISIM_SOUND_def, BISIM_REL_def, BISIM_STEP_thm]
  >> rw[RSUBSET]
  >> qexists `λp q. ∃n. FUNPOW f n R p q` >> reverse (rw[])
  >- (qexists `0` >> rw[])
  >> first_x_assum mp_tac >> qid_specl_tac [`x`, `y`]
  >> ho_match_mp_tac $ iffLR RSUBSET >> rw[SF ETA_ss]
  >> irule RSUBSET_TRANS
  >> qexists `BISIM_STEP ts (FUNPOW f (SUC n) R)` >> reverse (rw[])
  >- (irule BISIM_STEP_MONO >> rw[RSUBSET] >> metis_tac[])
  >> Induct_on `n` >> gvs[FUNPOW_SUC]
  >> irule RSUBSET_TRANS
  >> first_x_assum $ irule_at (Pos last)
  >> gvs[rmonotone_def]
QED

Theorem BISIM_COMPAT_o:
  ∀ts f g. BISIM_COMPAT ts f ∧ BISIM_COMPAT ts g ==> BISIM_COMPAT ts (f o g)
Proof
  rw[BISIM_COMPAT_def, rmonotone_o, rmonotone_def]
  >> metis_tac[RSUBSET_TRANS]
QED

Theorem BISIM_REL_UPTO_COMPAT_thm:
  ∀ts f. BISIM_COMPAT ts f ∧ rextensive f ==>
    (∀p q. BISIM_REL ts p q <=> ∃R. R p q ∧ R ⊆ᵣ BISIM_STEP ts (f R))
Proof
  rw[EQ_IMP_THM, rextensive_def]
  >- metis_tac[BISIM_STEP_BISIM_REL, BISIM_STEP_MONO]
  >> metis_tac[RSUBSET, BISIM_COMPAT_SOUND, BISIM_SOUND_def]
QED

Theorem BISIM_REL_UPTO_CONTAINS_COMPAT_thm:
  ∀ts f g. (∀R. f R ⊆ᵣ g R) ∧ BISIM_COMPAT ts g ∧ rextensive f ==>
    (∀p q. BISIM_REL ts p q <=> ∃R. R p q ∧ R ⊆ᵣ BISIM_STEP ts (f R))
Proof
  rw[EQ_IMP_THM, rextensive_def]
  >- metis_tac[BISIM_STEP_BISIM_REL, BISIM_STEP_MONO]
  >> metis_tac[RSUBSET, BISIM_COMPAT_SOUND, BISIM_SOUND_def, BISIM_STEP_MONO,
               RSUBSET_TRANS]
QED

Theorem BISIM_REL_UPTO_COMPAT_coind:
  ∀ts f. BISIM_COMPAT ts f ==>
    ∀R. R ⊆ᵣ BISIM_STEP ts (f R)
      ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  metis_tac[RSUBSET, BISIM_COMPAT_SOUND, BISIM_SOUND_def, BISIM_STEP_MONO]
QED

Theorem BISIM_REL_UPTO_CONTAINS_COMPAT_coind:
  ∀ts f g. (∀R. f R ⊆ᵣ g R) ∧ BISIM_COMPAT ts g ==>
    ∀R. R ⊆ᵣ BISIM_STEP ts (f R)
      ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  metis_tac[RSUBSET, BISIM_COMPAT_SOUND, BISIM_SOUND_def, BISIM_STEP_MONO,
            RSUBSET_TRANS]
QED

Theorem BISIM_COMPAT_I[simp]:
  ∀ts. BISIM_COMPAT ts I
Proof
  rw[BISIM_COMPAT_def, rmonotone_def, RSUBSET_REFL]
QED

Theorem BISIM_COMPAT_strong[simp]:
  ∀ts. BISIM_COMPAT ts (λR. R ∪ᵣ BISIM_REL ts)
Proof
  rw[BISIM_COMPAT_def]
  >- rw[rmonotone_def, RSUBSET_RUNION, RUNION_RSUBSET, RSUBSET_REFL]
  >> rw[Once $ GSYM BISIM_STEP_BISIM_REL]
  >> rw[RUNION_RSUBSET]
  >> HO_MATCH_MP_TAC BISIM_STEP_MONO
  >> rw[RSUBSET_RUNION, RSUBSET_REFL]
QED

Theorem rpreserves_symmetric_strong[simp]:
  ∀ts. rpreserves symmetric (λR. R ∪ᵣ BISIM_REL ts)
Proof
  rw[rpreserves_def, symmetric_def, RUNION]
  >> metis_tac[BISIM_REL_sym, symmetric_def]
QED

Theorem rextensive_strong[simp]:
  ∀ts. rextensive (λR. R ∪ᵣ BISIM_REL ts)
Proof
  rw[rextensive_def, RSUBSET_RUNION, RSUBSET_REFL]
QED

Theorem BISIM_COMPAT_CLOSURE:
  ∀f C ts. is_closure_op f C ∧ rpreserves f (BISIM_STEP ts)
    ==> BISIM_COMPAT ts C
Proof
  rw[BISIM_COMPAT_def]
  >- metis_tac[is_closure_op_rmonotone]
  >> metis_tac[RMONOTONE_IMP_CLOSURE_RSUBSET, rmonotone_BISIM_STEP]
QED

fun closure_compat thm =
  gen_resolve_then (Pos hd) thm BISIM_COMPAT_CLOSURE (SRULE[]);
Theorem BISIM_COMPAT_RC[simp] = closure_compat is_closure_op_reflexive_RC;
Theorem BISIM_COMPAT_SC[simp] = closure_compat is_closure_op_symmetric_SC;
Theorem BISIM_COMPAT_TC[simp] = closure_compat is_closure_op_transitive_TC;

Theorem BISIM_COMPAT_EQC[simp]:
  ∀ts. BISIM_COMPAT ts EQC
Proof
  rw[EQC_THM, BISIM_COMPAT_o]
QED

Definition BISIM_BRACKET_def:
  BISIM_BRACKET ts = λR. BISIM_REL ts ∘ᵣ R ∘ᵣ BISIM_REL ts
End

Theorem BISIM_BRACKET_thm:
  ∀p q. BISIM_BRACKET ts R p q <=> ∃u v.
    BISIM_REL ts p u ∧ R u v ∧ BISIM_REL ts v q
Proof
  rw[BISIM_BRACKET_def, O_DEF]
  >> metis_tac[]
QED

Theorem rpreserves_symmetric_bracket[simp]:
  ∀ts. rpreserves symmetric (BISIM_BRACKET ts)
Proof
  rw[BISIM_BRACKET_thm, rpreserves_def, symmetric_def]
  >> metis_tac[BISIM_REL_sym, symmetric_def]
QED

Theorem rextensive_bracket[simp]:
  ∀ts. rextensive (BISIM_BRACKET ts)
Proof
  rw[rextensive_def, BISIM_BRACKET_def, RSUBSET, O_DEF]
  >> metis_tac[BISIM_REL_EQUIV_rules]
QED

Theorem BISIM_BRACKET_RSUBSET_EQC_strong:
  ∀ts R. BISIM_BRACKET ts R ⊆ᵣ EQC (R ∪ᵣ BISIM_REL ts)
Proof
  rw[BISIM_BRACKET_thm, RSUBSET]
  >> metis_tac[EQC_TRANS, RUNION, EQC_R]
QED

Theorem BISIM_COMPAT_EQC_strong:
  ∀ts. BISIM_COMPAT ts (λR. EQC (R ∪ᵣ BISIM_REL ts))
Proof
  `(f o g) x = f (g x)` by rw[]
  >> metis_tac[BISIM_COMPAT_o, BISIM_COMPAT_EQC, BISIM_COMPAT_strong]
QED

Theorem BISIM_STEP_SIM_STEP:
  ∀ts R. symmetric R ==> BISIM_STEP ts R = (SIM_STEP ts R) ∩ᵣ (SIM_STEP ts R)ᵀ
Proof
  rw[BISIM_STEP_def, SIM_STEP_def, symmetric_def, RINTER, FUN_EQ_THM, SC_DEF]
  >> metis_tac[]
QED

Theorem SIM_STEP_IMP_BISIM_STEP:
  ∀ts f R. symmetric R ∧ rpreserves symmetric f ∧ R ⊆ᵣ SIM_STEP ts (f R)
    ==> R ⊆ᵣ BISIM_STEP ts (f R)
Proof
  rw[BISIM_STEP_SIM_STEP, rpreserves_def, RSUBSET_RINTER,
            GSYM INV_RSUBSET, symmetric_inv_identity]
QED

Theorem BISIM_REL_RSUBSET_SIM_STEP:
  ∀ts f. rextensive f ==> BISIM_REL ts ⊆ᵣ SIM_STEP ts (f (BISIM_REL ts))
Proof
   rw[Once $ GSYM BISIM_STEP_BISIM_REL, BISIM_STEP_def]
   >> metis_tac[rextensive_def, RINTER_RSUBSET, SIM_STEP_MONO]
QED

Theorem BISIM_REL_UPTO_COMPAT_sym_thm:
  ∀ts f.
    BISIM_COMPAT ts f ∧ rpreserves symmetric f ∧ rextensive f ==>
      (∀p q. BISIM_REL ts p q <=>
               ∃R. symmetric R ∧ R p q ∧ R ⊆ᵣ SIM_STEP ts (f R))
Proof
  rw[EQ_IMP_THM]
  >- metis_tac[BISIM_REL_sym, BISIM_REL_RSUBSET_SIM_STEP]
  >> metis_tac[BISIM_REL_UPTO_COMPAT_thm, SIM_STEP_IMP_BISIM_STEP]
QED

Theorem BISIM_REL_UPTO_CONTAINS_COMPAT_sym_thm:
  ∀ts f g.
    (∀R. f R ⊆ᵣ g R) ∧ BISIM_COMPAT ts g ∧
    rpreserves symmetric f ∧ rextensive f ==>
      (∀p q. BISIM_REL ts p q <=>
               ∃R. symmetric R ∧ R p q ∧ R ⊆ᵣ SIM_STEP ts (f R))
Proof
  rw[EQ_IMP_THM]
  >- metis_tac[BISIM_REL_sym, BISIM_REL_RSUBSET_SIM_STEP]
  >> metis_tac[BISIM_REL_UPTO_CONTAINS_COMPAT_thm, SIM_STEP_IMP_BISIM_STEP]
QED

Theorem BISIM_REL_UPTO_COMPAT_sym_coind:
  ∀ts f.
    BISIM_COMPAT ts f ∧ rpreserves symmetric f ==>
      ∀R. symmetric R ∧ R ⊆ᵣ SIM_STEP ts (f R)
        ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  metis_tac[RSUBSET, BISIM_REL_UPTO_COMPAT_coind, SIM_STEP_IMP_BISIM_STEP]
QED

Theorem BISIM_REL_UPTO_CONTAINS_COMPAT_sym_coind:
  ∀ts f g.
    (∀R. f R ⊆ᵣ g R) ∧ BISIM_COMPAT ts g ∧ rpreserves symmetric f ==>
      ∀R. symmetric R ∧ R ⊆ᵣ SIM_STEP ts (f R)
        ==> ∀p0 q0. R p0 q0 ==> BISIM_REL ts p0 q0
Proof
  metis_tac[RSUBSET, BISIM_REL_UPTO_CONTAINS_COMPAT_coind,
            SIM_STEP_IMP_BISIM_STEP]
QED

(* --- Template bisimulation theorems --- *)

Theorem BISIM_STEP_full:
  ∀ts R1 R2. R1 ⊆ᵣ BISIM_STEP ts R2 <=> ∀p q. R1 p q ==> ∀l.
    (∀p'. ts p l p' ==> ∃q'. ts q l q' ∧ R2 p' q') ∧
    (∀q'. ts q l q' ==> ∃p'. ts p l p' ∧ R2 p' q')
Proof
  rw[BISIM_STEP_def, SIM_STEP_def, RINTER, RSUBSET] >> metis_tac[]
QED

Theorem SIM_STEP_full:
  ∀ts R1 R2. R1 ⊆ᵣ SIM_STEP ts R2 <=>
    ∀p q. R1 p q ==> ∀l p'. ts p l p' ==> ∃q'. ts q l q' ∧ R2 p' q'
Proof
  rw[SIM_STEP_def, RSUBSET]
QED

fun discharge_compat specs rules {thm, coind, sym_thm, sym_coind} =
  let
    fun d th = th
               |> Q.SPECL (`ts` :: specs)
               |> SRULE (SIM_STEP_full :: BISIM_STEP_full :: rules)
               |> GEN_ALL
  in
    {thm = d thm, coind = d coind, sym_thm = d sym_thm,
     sym_coind = d sym_coind}
  end

val compat_thms =
  {thm = BISIM_REL_UPTO_COMPAT_thm,
   coind = BISIM_REL_UPTO_COMPAT_coind,
   sym_thm = BISIM_REL_UPTO_COMPAT_sym_thm,
   sym_coind = BISIM_REL_UPTO_COMPAT_sym_coind}
val contains_compat_thms =
  {thm = BISIM_REL_UPTO_CONTAINS_COMPAT_thm,
   coind = BISIM_REL_UPTO_CONTAINS_COMPAT_coind,
   sym_thm = BISIM_REL_UPTO_CONTAINS_COMPAT_sym_thm,
   sym_coind = BISIM_REL_UPTO_CONTAINS_COMPAT_sym_coind}

(* The four variants, writing STEP R for the transfer condition on R:
     thm        BISIM_REL ts p q ⇔ ∃R. R p q ∧ STEP R
     coind      STEP R ⇒ ∀p0 q0. R p0 q0 ⇒ BISIM_REL ts p0 q0
     sym_thm    as thm, but R symmetric and STEP R only the forward half
     sym_coind  as coind, likewise *)

(* Up to bisimilarity, so proofs can step into BISIM_REL ts
   E.g. BISIM_REL_sym_strong_thm:
     ⊢ ∀ts p q.
         BISIM_REL ts p q ⇔
         ∃R. symmetric R ∧ R p q ∧
             ∀p q. R p q ⇒ ∀l p'. ts p l p' ⇒
               ∃q'. ts q l q' ∧ (R p' q' ∨ BISIM_REL ts p' q') *)
val strong_thms =
  compat_thms |> discharge_compat
  [`λR. R ∪ᵣ BISIM_REL ts`]
  [RUNION]

Theorem BISIM_REL_strong_thm       = #thm strong_thms
Theorem BISIM_REL_strong_coind     = #coind strong_thms
Theorem BISIM_REL_sym_strong_thm   = #sym_thm strong_thms
Theorem BISIM_REL_sym_strong_coind = #sym_coind strong_thms

(* Up to bisimilarity on either side, so proofs can rely on bisimulation
   rewrites on either side
   E.g. BISIM_REL_sym_bracket_thm:
     ⊢ ∀ts p q.
         BISIM_REL ts p q ⇔
         ∃R. symmetric R ∧ R p q ∧
             ∀p q. R p q ⇒ ∀l p'. ts p l p' ⇒
               ∃q'. ts q l q' ∧
                    ∃u v. BISIM_REL ts p' u ∧ R u v ∧ BISIM_REL ts v q' *)
val bracket_thms =
  contains_compat_thms |> discharge_compat
  [`BISIM_BRACKET ts`, `λR. EQC (R ∪ᵣ BISIM_REL ts)`]
  [BISIM_BRACKET_RSUBSET_EQC_strong, BISIM_COMPAT_EQC_strong, BISIM_BRACKET_thm]

Theorem BISIM_REL_bracket_thm       = #thm bracket_thms
Theorem BISIM_REL_bracket_coind     = #coind bracket_thms
Theorem BISIM_REL_sym_bracket_thm   = #sym_thm bracket_thms
Theorem BISIM_REL_sym_bracket_coind = #sym_coind bracket_thms

(* Plain bisimulation (up to I), only the symmetric variants are new.
   E.g. BISIM_REL_sym_thm:
     ⊢ ∀ts p q.
         BISIM_REL ts p q ⇔
         ∃R. symmetric R ∧ R p q ∧
             ∀p q. R p q ⇒ ∀l p'. ts p l p' ⇒ ∃q'. ts q l q' ∧ R p' q' *)
val regular_thms = compat_thms |> discharge_compat [`I`] []

Theorem BISIM_REL_sym_thm   = #sym_thm regular_thms
Theorem BISIM_REL_sym_coind = #sym_coind regular_thms
