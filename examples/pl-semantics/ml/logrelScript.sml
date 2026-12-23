Theory logrel

(* Based on material presented by Amal Ahmed at the
   ANU Logic Summer School, 2026.
*)

Ancestors
  string finite_map

Datatype:
  ty = boolT | funT ty ty | pairT ty ty | sumT ty ty
End

Datatype:
  tm = App tm tm | Lam string tm | If tm tm tm
     | trueTm | falseTm
     | Comma tm tm | fstTm tm | sndTm tm
     | Inl tm | Inr tm | Match tm tm tm
     | Var string
End

Definition fv_def[simp]:
  fv (App t1 t2) = fv t1 ∪ fv t2 ∧
  fv (Lam v t) = fv t DELETE v ∧
  fv (If g t e) = fv g ∪ fv t ∪ fv e ∧
  fv (Var v) = {v} ∧
  fv (Comma t1 t2) = fv t1 ∪ fv t2 ∧
  fv (fstTm t) = fv t ∧
  fv (sndTm t) = fv t ∧
  fv (Inl t) = fv t ∧
  fv (Inr t) = fv t ∧
  fv (Match g t1 t2) = fv g ∪ fv t1 ∪ fv t2 ∧
  fv _ = {}
End

Theorem FINITE_fv[simp]:
  ∀t. FINITE (fv t)
Proof
  Induct >> simp[]
QED


Definition isvalue_def[simp]:
  isvalue (Lam _ _) = T ∧
  isvalue trueTm = T ∧
  isvalue falseTm = T ∧
  isvalue (Comma t1 t2) = (isvalue t1 ∧ isvalue t2) ∧
  isvalue (Inl t) = isvalue t ∧
  isvalue (Inr t) = isvalue t ∧
  isvalue _ = F
End

(* recursive contexts are a mistake: they need a base case that looks like
   ctxt (λx. x), and then you end up with a eval rule that forces you to
   consider ctxt E ∧ e0 ~> e ⇒ E e0 ~> E e, and then "think" about the
   E = id case, which turns into the useless rule e0 ~> e ⇒ e0 ~> e *)
Inductive ctxt:
[~gd:] ∀t1 t2. ctxt (λx. If x t1 t2)
[~appL:] ∀t. ctxt (λx. App x t)
[~appR:] ∀v. isvalue v ⇒ ctxt (λx. App v x)
[~fst:] ctxt (λx. fstTm x)
[~snd:] ctxt (λx. sndTm x)
[~commaL:] ∀t2. ctxt (λx. Comma x t2)
[~commaR:] ∀t1. isvalue t1 ⇒ ctxt (λx. Comma t1 x)
[~inl:] ctxt (λx. Inl x)
[~inr:] ctxt (λx. Inr x)
[~match:] ∀t1 t2. ctxt (λx. Match x t1 t2)
End

Definition subst_def[simp]:
  (subst var val (Var s) = if s = var then val else Var s) ∧
  (subst var val (App t1 t2) = App (subst var val t1) (subst var val t2)) ∧
  (subst var val (Lam v e) = if var = v then Lam v e
                             else Lam v (subst var val e)) ∧
  (subst var val trueTm = trueTm) ∧
  (subst var val falseTm = falseTm) ∧
  (subst var val (If tm1 tm2 tm3) =
   If (subst var val tm1) (subst var val tm2) (subst var val tm3)) ∧
  (subst var val (fstTm t) = fstTm (subst var val t)) ∧
  (subst var val (sndTm t) = sndTm (subst var val t)) ∧
  (subst var val (Comma t1 t2) = Comma (subst var val t1) (subst var val t2)) ∧
  (subst var val (Inl t) = Inl (subst var val t)) ∧
  (subst var val (Inr t) = Inr (subst var val t)) ∧
  (subst var val (Match g t1 t2) =
     Match (subst var val g)
           (subst var val t1)
           (subst var val t2))
End

val _ = set_mapped_fixity {term_name = "eval", tok = "~>",
                           fixity = Infix(NONASSOC, 450)}

val _ = set_mapped_fixity {term_name = "evalstar", tok = "~>*",
                           fixity = Infix(NONASSOC, 450)}


Inductive eval:
[~ifT:] If trueTm e1 e2 ~> e1
[~ifF:] If falseTm e1 e2 ~> e2
[~beta:] isvalue val ⇒ App (Lam var e1) val ~> subst var val e1
[~ctxt:] ctxt E ∧ e0 ~> e ⇒ E e0 ~> E e
[~fst:] isvalue v1 ∧ isvalue v2 ⇒ fstTm (Comma v1 v2) ~> v1
[~snd:] isvalue v1 ∧ isvalue v2 ⇒ sndTm (Comma v1 v2) ~> v2
[~matchL:] isvalue lv ⇒ Match (Inl lv) f g ~> App f lv
[~matchR:] isvalue rv ⇒ Match (Inr rv) f g ~> App g rv
End

Overload evalstar = “RTC eval”

Inductive typing:
[~if:]
  typing Γ g boolT ∧ typing Γ e1 τ ∧ typing Γ e2 τ
    ⇒
  typing Γ (If g e1 e2) τ
[~lam:]
  typing (Γ⟨var ↦ τ₁⟩) e τ₂
    ⇒
  typing Γ (Lam var e) (funT τ₁ τ₂)
[~app:]
  typing Γ e1 (funT τ₁ τ₂) ∧ typing Γ e2 τ₁
    ⇒
  typing Γ (App e1 e2) τ₂
[~var:] ∀v. v ∈ FDOM Γ ⇒ typing Γ (Var v) Γ⟨v⟩
[~true:] ∀Γ. typing Γ trueTm boolT
[~false:] ∀Γ. typing Γ falseTm boolT
[~comma:] ∀Γ e1 ty1 e2 ty2. typing Γ e1 ty1 ∧ typing Γ e2 ty2 ⇒
                            typing Γ (Comma e1 e2) (pairT ty1 ty2)
[~fst:] ∀Γ e ty1 ty2. typing Γ e (pairT ty1 ty2) ⇒ typing Γ (fstTm e) ty1
[~snd:] ∀Γ e ty1 ty2. typing Γ e (pairT ty1 ty2) ⇒ typing Γ (sndTm e) ty2
[~inl:] ∀Γ e lty rty. typing Γ e lty ⇒ typing Γ (Inl e) (sumT lty rty)
[~inr:] ∀Γ e lty rty. typing Γ e rty ⇒ typing Γ (Inr e) (sumT lty rty)
[~match:]
  ∀Γ e lty rty ty lf rf.
    typing Γ e (sumT lty rty) ∧ typing Γ lf (funT lty ty) ∧
    typing Γ rf (funT rty ty) ⇒
    typing Γ (Match e lf rf) ty
End

(*   values(bool) = { true, false }

  values( τ₁ → τ₂ ) =
    { λx:τ₁. e | ∀v. v ∈ values(τ₁) ⇒ e[x:=v] ∈ exprs(τ₂) }

  exprs(τ) = { e | ∀e'. e ↦꙳ e' ∧ irred(e') ⇒ e' ∈ values(τ) }
*)

Definition irreducible_def:
  irreducible e ⇔ ∀e'. ¬(e ~> e')
End

Definition values_def[simp]:
  values boolT = { trueTm; falseTm } ∧
  values (funT t1 t2) =
    { Lam x e |
       fv e ⊆ {x} ∧ ∀v. v ∈ values t1 ⇒ subst x v e ∈ exprs t2 } ∧
  values (pairT t1 t2) =
    { Comma v1 v2 | v1 ∈ values t1 ∧ v2 ∈ values t2} ∧
  values (sumT t1 t2) =
    { Inl v | v ∈ values t1 } ∪ { Inr v | v ∈ values t2} ∧
  exprs t = { e | ∀e'. e ~>* e' ∧ irreducible e' ⇒ e' ∈ values t }
Termination
  WF_REL_TAC ‘measure
    (λs. case s of INL t => 2 * ty_size t
                 | INR t => 2 * ty_size t + 1)’
End

Definition fmsubst_def[simp]:
  (fmsubst fm (Var v) = if v ∈ FDOM fm then fm⟨v⟩ else Var v) ∧
  (fmsubst fm (App t1 t2) = App (fmsubst fm t1) (fmsubst fm t2)) ∧
  (fmsubst fm (Lam v tm) = Lam v (fmsubst (fm \\ v) tm)) ∧
  (fmsubst fm (If g t e) =
    If (fmsubst fm g) (fmsubst fm t) (fmsubst fm e)) ∧
  (fmsubst fm trueTm = trueTm) ∧
  (fmsubst fm falseTm = falseTm) ∧
  (fmsubst fm (Comma t1 t2) = Comma (fmsubst fm t1) (fmsubst fm t2)) ∧
  (fmsubst fm (fstTm t) = fstTm (fmsubst fm t)) ∧
  (fmsubst fm (sndTm t) = sndTm (fmsubst fm t)) ∧
  (fmsubst fm (Inl t) = Inl (fmsubst fm t)) ∧
  (fmsubst fm (Inr t) = Inr (fmsubst fm t)) ∧
  (fmsubst fm (Match g lf rf) =
     Match (fmsubst fm g) (fmsubst fm lf) (fmsubst fm rf))
End

Definition gammas_def:
  gammas Γ ⇔ {g | FDOM g = FDOM Γ ∧ ∀k. k ∈ FDOM g ⇒ g⟨k⟩ ∈ values Γ⟨k⟩}
End

Theorem values_all_values:
  ∀ty v. v ∈ values ty ⇒ isvalue v
Proof
  Induct >>
  simp[values_def, DISJ_IMP_THM, FORALL_AND_THM, PULL_EXISTS]
QED

Theorem gammas_all_values:
  ∀g k. g ∈ gammas G ∧ k ∈ FDOM g ⇒ isvalue g⟨k⟩
Proof
  simp[gammas_def] >> rw[] >> first_x_assum drule >>
  metis_tac[values_all_values]
QED

Definition semtyping_def:
  semtyping G e ty ⇔
    ∀g. g ∈ gammas G ⇒ fmsubst g e ∈ exprs ty
End

Theorem ctxt_eq_Tvalue:
  (ctxt E ∧ E x = trueTm ⇒ x = trueTm) ∧
  (ctxt E ∧ E x = falseTm ⇒ x = falseTm)
Proof
  conj_tac >> Induct_on ‘ctxt’ >> simp[]
QED


Theorem Tvalues_dontreduce[simp]:
  ¬(trueTm ~> M) ∧ ¬(falseTm ~> M)
Proof
  conj_tac >> Induct_on ‘eval’ >> simp[] >> rw[] >>
  metis_tac[ctxt_eq_Tvalue]
QED

Theorem Tvalues_stop[simp]:
  (trueTm ~>* M ⇔ M = trueTm)  ∧
  (falseTm ~>* M ⇔ M = falseTm)
Proof
  conj_tac >> iff_tac >> simp[] >>
  ONCE_REWRITE_TAC [relationTheory.RTC_CASES1] >> simp[]
QED


Theorem Tvalues_exprs:
  trueTm ∈ exprs boolT ∧ falseTm ∈ exprs boolT
Proof
  simp[]
QED

Definition safe_def:
  safe e ⇔ ∀e'. e ~>* e' ⇒ isvalue(e') ∨ ∃e''. e' ~> e''
End

Theorem fmsubst_EMPTY[simp]:
  fmsubst FEMPTY t = t
Proof
  Induct_on ‘t’ >> simp[]
QED

(* adequacy *)
Theorem semtyping_imp_safe:
  semtyping FEMPTY e ty ⇒ safe e
Proof
  rw[semtyping_def] >> gvs[gammas_def, FDOM_EQ_EMPTY, safe_def] >>
  rw[] >> first_x_assum drule >> rename [‘t0 ~>* t’] >>
  Cases_on ‘irreducible t’ >> simp[values_all_values, SF SFY_ss] >>
  gvs[irreducible_def] >> metis_tac[]
QED

Theorem isvalue_doesnt_reduce:
  isvalue v ⇒ ¬(v ~> v')
Proof
  Induct_on ‘eval’ >> simp[] >> Induct_on ‘ctxt’ >> simp[] >>
  rw[] >> metis_tac[]
QED

Theorem isvalue_irreducible:
  isvalue v ⇒ irreducible v
Proof
  metis_tac[isvalue_doesnt_reduce, irreducible_def]
QED

Theorem isvalue_evalstar:
  isvalue v ⇒ (v ~>* v' ⇔ v' = v)
Proof
  simp[EQ_IMP_THM] >> ONCE_REWRITE_TAC[relationTheory.RTC_CASES1] >>
  simp[isvalue_doesnt_reduce]
QED

Theorem values_irreducible:
  v ∈ values ty ∧ v ~>* v' ⇒ v' = v
Proof
  dsimp [Once relationTheory.RTC_CASES1, DISJ_IMP_THM] >>
  rpt strip_tac >> drule_then assume_tac values_all_values >>
  gvs[isvalue_doesnt_reduce]
QED

Theorem ctxt_eq_If:
  ∀E x g t e.
    ctxt E ⇒
    (E x = If g t e ⇔
     E = (λg₀. If g₀ t e) ∧ g = x)
Proof
  rw[SimpL “$==>”, Once ctxt_cases] >> rpt strip_tac >>
  simp[FUN_EQ_THM] >> metis_tac[]
QED

Theorem If_eval:
  If g t e ~> M ⇔
  (∃g'. g ~> g' ∧ M = If g' t e) ∨
  g = trueTm ∧ M = t ∨
  g = falseTm ∧ M = e
Proof
  iff_tac
  >- (qid_specl_tac [‘g’, ‘t’, ‘e’, ‘M’] >> Induct_on ‘eval’ >>
      simp[] >> rw[] >>
      drule_all_then strip_assume_tac (GSYM ctxt_eq_If ) >> gvs[] >>
      metis_tac[eval_ctxt]) >>
  rw[] >~
  [‘g0 ~> g (* a *)’]
  >- (drule_at_then Any assume_tac eval_ctxt >>
      pop_assum (resolve_then Any mp_tac ctxt_gd) >> simp[]) >>
  metis_tac[eval_ifT, eval_ifF]
QED

Theorem irreducible_If[simp]:
  irreducible (If g t e) ⇔ irreducible g ∧ g ≠ trueTm ∧ g ≠ falseTm
Proof
  dsimp[irreducible_def, If_eval]
QED


Theorem If_evalstar:
  ∀g t e M.
    If g t e ~>* M ⇒
    (∃g'. g ~>* g' ∧ M = If g' t e) ∨
    (∃t'. g ~>* trueTm ∧ t ~>* t' ∧ M = t') ∨
    (∃e'. g ~>* falseTm ∧ e ~>* e' ∧ M = e')
Proof
  Induct_on ‘RTC eval’ >> rw[] >> gvs[If_eval] >>
  metis_tac[relationTheory.RTC_RULES]
QED

Theorem ctxt_tm_size:
  ∀E. ctxt E ⇒ tm_size x < tm_size (E x)
Proof
  Induct_on ‘ctxt’ >> simp[]
QED

Theorem App_acyclic[simp]:
  ∀x M. App x M ≠ x ∧ App M x ≠ x
Proof
  Induct_on ‘x’ >> simp[]
QED

Theorem FORALL_tm_SIMP[simp]:
  (∀t:tm. t = u) = F
Proof
  simp[] >> qexists ‘App ARB u’ >> simp[]
QED

Theorem App_ctxt:
  ∀E. ctxt E ⇒
      ∀t1 t2 M.
        App t1 t2 = E M ⇔
           (E = (λt. App t t2) ∧ M = t1) ∨
           (E = (λt. App t1 t) ∧ t2 = M ∧ isvalue t1)
Proof
  rw[SimpL “$==>”, Once ctxt_cases] >> rw[] >>
  gvs[FUN_EQ_THM] >> simp[FORALL_AND_THM] >> metis_tac[]
QED

Theorem App_eval:
  App t1 t2 ~> M ⇔
  (∃t1'. t1 ~> t1' ∧ M = App t1' t2) ∨
  (∃t2'. isvalue t1 ∧ t2 ~> t2' ∧ M = App t1 t2') ∨
  (∃var body. t1 = Lam var body ∧ isvalue t2 ∧ M = subst var t2 body)
Proof
  iff_tac
  >- (qid_specl_tac [‘t1’, ‘t2’, ‘M’] >> Induct_on ‘eval’ >> simp[] >>
      rw[] >> drule_all_then strip_assume_tac App_ctxt >>
      gvs[] >> metis_tac[]) >>
  rw[] >~
  [‘M ~> N’, ‘App M P ~> App N P’]
  >- (drule_at Any eval_ctxt >>
      disch_then $ qspec_then ‘λt. App t P’ mp_tac >> simp[] >>
      disch_then irule >> simp[ctxt_appL]) >~
  [‘M ~> N’, ‘App P M ~> App P N’]
  >- (drule_at Any eval_ctxt >>
      disch_then $ qspec_then ‘λt. App P t’ mp_tac >>
      simp[ctxt_appR]) >>
  simp[eval_beta]
QED

Theorem App_evalstar:
  ∀t1 t2 M.
    App t1 t2 ~>* M ⇒
    (∃t1'. t1 ~>* t1' ∧ M = App t1' t2) ∨
    (∃v t2'. t1 ~>* v ∧ isvalue v ∧ t2 ~>* t2' ∧ M = App v t2') ∨
    (∃v e v2. t1 ~>* Lam v e ∧ t2 ~>* v2 ∧ isvalue v2 ∧
              subst v v2 e ~>* M)
Proof
  Induct_on ‘RTC eval’ >> rw[] >> gvs[App_eval, isvalue_evalstar]
  >- metis_tac[relationTheory.RTC_RULES]
  >- metis_tac[relationTheory.RTC_RULES]
  >- metis_tac[relationTheory.RTC_RULES]
  >- metis_tac[relationTheory.RTC_RULES]
  >- metis_tac[relationTheory.RTC_RULES]
QED

Theorem irreducible_App:
  irreducible (App M N) ⇔
    irreducible M ∧ (isvalue M ⇒ irreducible N) ∧
    (isvalue N ⇒ ∀var b. M ≠ Lam var b)
Proof
  simp[irreducible_def] >> simp[App_eval, FORALL_AND_THM] >>
  metis_tac[]
QED

Theorem irreducible_Lam[simp]:
  irreducible (Lam v b)
Proof
  irule isvalue_irreducible >> simp[]
QED

Theorem Lam_stops[simp] = REWRITE_RULE[irreducible_def] irreducible_Lam


Theorem Lam_evalstar[simp]:
  Lam v bod ~>* M ⇔ M = Lam v bod
Proof
  ONCE_REWRITE_TAC [relationTheory.RTC_CASES1] >>
  simp[] >> metis_tac[]
QED

Theorem values_closed:
  ∀v t. v ∈ values t ⇒ fv v = {}
Proof
  Induct_on ‘t’ >> simp[DISJ_IMP_THM, PULL_EXISTS] >> rw[] >> ASM_SET_TAC[]
QED

Theorem lemma14a:
  ∀t. var ∉ fv t ⇒ subst var val t = t
Proof
  Induct >> simp[] >> rw[]
QED

Theorem subst_fmsubst:
  ∀t var val fm.
    var ∉ FDOM fm ∧ (∀k. k ∈ FDOM fm ⇒ fv fm⟨k⟩ = ∅) ⇒
    subst var val (fmsubst fm t) = fmsubst fm⟨var ↦ val⟩ t
Proof
  Induct >> simp[] >> rw[]
  >- (‘fm⟨var ↦ val⟩ \\ s = (fm \\ s)⟨var ↦ val⟩’
        by (simp[fmap_EXT] >> rw[] >- ASM_SET_TAC[]
            >- simp[DOMSUB_FAPPLY_THM]
            >> simp[DOMSUB_FAPPLY_THM, FAPPLY_FUPDATE_THM]) >>
      simp[] >> first_x_assum irule >> simp[] >>
      simp[DOMSUB_FAPPLY_THM])
  >- (simp[FAPPLY_FUPDATE_THM] >> rw[] >> gvs[] >> simp[lemma14a])
  >> gvs[]
QED

Theorem typing_fvs:
  ∀G e t. typing G e t ⇒ fv e ⊆ FDOM G
Proof
  Induct_on ‘typing’ >> rw[] >> ASM_SET_TAC[]
QED

Theorem fv_fmsubst:
  ∀t fm.
    (∀k. k ∈ FDOM fm ⇒ fv fm⟨k⟩ = ∅) ⇒
    fv (fmsubst fm t) = fv t DIFF FDOM fm
Proof
  Induct_on ‘t’ >> rw[] >~
  [‘fmsubst (fm \\ bv) tm’]
  >- (‘∀k. k ∈ FDOM (fm \\ bv) ⇒ fv (fm \\ bv)⟨k⟩ = ∅’
        by simp[DOMSUB_FAPPLY_THM] >> simp[] >> ASM_SET_TAC[]) >>
  ASM_SET_TAC[]
QED

val th = subst_fmsubst

Theorem Comma_acyclic[simp]:
  ∀e. Comma e x ≠ x ∧ Comma x e ≠ x
Proof
  Induct_on ‘x’ >> simp[]
QED

Theorem If_ctxt_acyclic:
  ctxt E ⇒
  ∀x t e. If (E x) t e ≠ x
Proof
  rpt strip_tac >>
  pop_assum (mp_tac o Q.AP_TERM ‘tm_size’) >>
  simp[] >>
  drule_then (qspec_then ‘x’ mp_tac) ctxt_tm_size >> simp[]
QED

Theorem App_ctxt_acyclic:
  ctxt E ⇒ ∀t1 t2 x. App (E x) t2 ≠ x ∧ App t1 (E x) ≠ x
Proof
  rpt strip_tac >>
  pop_assum (mp_tac o Q.AP_TERM ‘tm_size’) >>
  simp[] >>
  drule_then (qspec_then ‘x’ mp_tac) ctxt_tm_size >> simp[]
QED

Theorem Comma_ctxt_acyclic:
  ctxt E ⇒ ∀t1 t2 x. Comma (E x) t2 ≠ x ∧ Comma t1 (E x) ≠ x
Proof
  rpt strip_tac >>
  pop_assum (mp_tac o Q.AP_TERM ‘tm_size’) >>
  simp[] >>
  drule_then (qspec_then ‘x’ mp_tac) ctxt_tm_size >> simp[]
QED

Theorem fstsndTm_ctxt_acyclic:
  ctxt E ⇒ ∀x. fstTm (E x) ≠ x ∧ sndTm (E x) ≠ x
Proof
  rpt strip_tac >>
  pop_assum (mp_tac o Q.AP_TERM ‘tm_size’) >>
  simp[] >>
  drule_then (qspec_then ‘x’ mp_tac) ctxt_tm_size >> simp[]
QED

Theorem ctxt_eq_Comma:
  ctxt E ⇒
  (E x = Comma e1 e2 ⇔
     (E = (λt. Comma t e2) ∧ x = e1) ∨
     (e2 = x ∧ isvalue e1 ∧ E = λt. Comma e1 t)
  )
Proof
  simp[Once ctxt_cases] >> rw[] >>
  simp[FUN_EQ_THM, FORALL_AND_THM] >> metis_tac[]
QED

Theorem Comma_eval:
  Comma e1 e2 ~> M ⇔
  (∃e1'. e1 ~> e1' ∧ M = Comma e1' e2) ∨
  (∃e2'. e2 ~> e2' ∧ isvalue e1 ∧ M = Comma e1 e2')
Proof
  simp[SimpLHS, Once eval_cases] >>
  simp[SF CONJ_ss, ctxt_eq_Comma] >> dsimp[] >>
  metis_tac[ctxt_commaL, ctxt_commaR]
QED

Theorem Comma_evalstar:
  ∀e1 e2 M.
  Comma e1 e2 ~>* M ⇒
    (∃e1'. e1 ~>* e1' ∧ M = Comma e1' e2) ∨
    (∃v1 e2'. e1 ~>* v1 ∧ isvalue v1 ∧ e2 ~>* e2' ∧
              M = Comma v1 e2')
Proof
  Induct_on ‘RTC’ >> rw[] >> gvs[Comma_eval] >>
  metis_tac[relationTheory.RTC_RULES, isvalue_evalstar]
QED

Theorem fstTm_eval:
  fstTm e0 ~> e ⇔
  (∃v1 v2.
    e0 = Comma v1 v2 ∧ e = v1 ∧ isvalue v1 ∧ isvalue v2) ∨
  (∃e1. e0 ~> e1 ∧ e = fstTm e1)
Proof
  simp[Once eval_cases, SimpLHS] >>
  simp[Once ctxt_cases] >> dsimp[] >> metis_tac[]
QED

Theorem sndTm_eval:
  sndTm e0 ~> e ⇔
  (∃v1 v2.
     e0 = Comma v1 v2 ∧ e = v2 ∧ isvalue v1 ∧ isvalue v2) ∨
  (∃e1. e0 ~> e1 ∧ e = sndTm e1)
Proof
  simp[Once eval_cases, SimpLHS] >>
  simp[Once ctxt_cases] >> dsimp[] >> metis_tac[]
QED

Theorem fstTm_evalstar:
  ∀e0 e.
    fstTm e0 ~>* e ⇒
    (∃e1. e0 ~>* e1 ∧ e = fstTm e1) ∨
    (∃v1 v2. e0 ~>* Comma v1 v2 ∧ isvalue v1 ∧ isvalue v2 ∧ e = v1)
Proof
  Induct_on ‘RTC’ >> rw[] >> gvs[fstTm_eval] >>
  metis_tac[isvalue_evalstar, relationTheory.RTC_RULES]
QED

Theorem sndTm_evalstar:
  ∀e0 e.
    sndTm e0 ~>* e ⇒
    (∃e1. e0 ~>* e1 ∧ e = sndTm e1) ∨
    (∃v1 v2. e0 ~>* Comma v1 v2 ∧ isvalue v1 ∧ isvalue v2 ∧ e = v2)
Proof
  Induct_on ‘RTC’ >> rw[] >> gvs[sndTm_eval] >>
  metis_tac[isvalue_evalstar, relationTheory.RTC_RULES]
QED

Theorem irreducible_Comma[simp]:
  irreducible (Comma e1 e2) ⇔
    irreducible e1 ∧ (isvalue e1 ⇒ irreducible e2)
Proof
  simp[irreducible_def] >> simp[Comma_eval, FORALL_AND_THM] >>
  metis_tac[]
QED

Theorem irreducile_fstTm[simp]:
  irreducible (fstTm e) ⇔
    irreducible e ∧
    (∀v1 v2. e = Comma v1 v2 ⇒ ~isvalue v1 ∨ ~isvalue v2)
Proof
  simp[irreducible_def] >> simp[fstTm_eval, FORALL_AND_THM] >>
  metis_tac[]
QED

Theorem irreducible_sndTm[simp]:
  irreducible (sndTm e) ⇔
    irreducible e ∧
    (∀v1 v2. e = Comma v1 v2 ⇒ ~isvalue v1 ∨ ~isvalue v2)
Proof
  simp[irreducible_def] >> simp[sndTm_eval, FORALL_AND_THM] >>
  metis_tac[]
QED

Theorem Inl_eval:
  Inl e0 ~> e ⇔ ∃e1. e0 ~> e1 ∧ e = Inl e1
Proof
  simp[Once eval_cases, SimpLHS] >>
  simp[Once ctxt_cases] >> dsimp[FUN_EQ_THM] >>
  csimp[] >> metis_tac[]
QED

Theorem Inr_eval:
  Inr e0 ~> e ⇔ ∃e1. e0 ~> e1 ∧ e = Inr e1
Proof
  simp[Once eval_cases, SimpLHS] >>
  simp[Once ctxt_cases] >> dsimp[FUN_EQ_THM] >>
  csimp[] >> metis_tac[]
QED

Theorem Inl_evalstar:
  ∀e0 e. Inl e0 ~>* e ⇔ ∃e1. e0 ~>* e1 ∧ e = Inl e1
Proof
  simp[FORALL_AND_THM, EQ_IMP_THM, PULL_EXISTS] >> conj_tac >>
  Induct_on ‘RTC’ >> rw[] >~
  [‘Inl e1 ~>* Inl M (* a *)’, ‘e0 ~> e1’]
  >- (‘Inl e0 ~> Inl e1’ suffices_by metis_tac[relationTheory.RTC_RULES] >>
      simp[Inl_eval]) >>
  gvs[Inl_eval] >> metis_tac[relationTheory.RTC_RULES]
QED

Theorem Inr_evalstar:
  ∀e0 e. Inr e0 ~>* e ⇔ ∃e1. e0 ~>* e1 ∧ e = Inr e1
Proof
  simp[FORALL_AND_THM, EQ_IMP_THM, PULL_EXISTS] >> conj_tac >>
  Induct_on ‘RTC’ >> rw[] >~
  [‘Inr e1 ~>* Inr M (* a *)’, ‘e0 ~> e1’]
  >- (‘Inr e0 ~> Inr e1’ suffices_by metis_tac[relationTheory.RTC_RULES] >>
      simp[Inr_eval]) >>
  gvs[Inr_eval] >> metis_tac[relationTheory.RTC_RULES]
QED

Theorem irreducible_Inlr[simp]:
  irreducible (Inl e1) = irreducible e1 ∧ irreducible (Inr e2) = irreducible e2
Proof
  simp[Inl_eval, Inr_eval, irreducible_def]
QED

Theorem Match_eq_ctxt:
  ctxt E ⇒
  (Match g b1 b2 = E x ⇔
     g = x ∧ E = λt. Match t b1 b2)
Proof
  simp[ctxt_cases] >> rw[] >> simp[FUN_EQ_THM] >> metis_tac[]
QED

Theorem Match_eval:
  Match g b1 b2 ~> M ⇔
    (∃lv. g = Inl lv ∧ isvalue lv ∧ M = App b1 lv) ∨
    (∃rv. g = Inr rv ∧ isvalue rv ∧ M = App b2 rv) ∨
    (∃g'. g ~> g' ∧ M = Match g' b1 b2)
Proof
  simp[Once eval_cases, SimpLHS] >>
  simp[SF CONJ_ss, Match_eq_ctxt, ctxt_match] >> iff_tac >> rw[]
QED

Theorem Match_evalstar:
  ∀g b1 b2 M.
    Match g b1 b2 ~>* M ⇔
    (∃g'. g ~>* g' ∧ M = Match g' b1 b2) ∨
    (∃lv. g ~>* Inl lv ∧ isvalue lv ∧ App b1 lv ~>* M) ∨
    (∃rv. g ~>* Inr rv ∧ isvalue rv ∧ App b2 rv ~>* M)
Proof
  simp[EQ_IMP_THM, FORALL_AND_THM, DISJ_IMP_THM, PULL_EXISTS] >>
  rpt conj_tac >> Induct_on ‘RTC’ >> rw[] >~
  [‘Match g b1 b2 ~> M0’, ‘M0 ~>* M’]
  >- (gvs[Match_eval] >> metis_tac[relationTheory.RTC_RULES]) >~
  [‘g0 ~> g1’, ‘g1 ~>* G’, ‘Match g0 b1 b2 ~>* Match G b1 b2 (* g *)’]
  >- (irule $ cj 2 relationTheory.RTC_RULES >> first_x_assum $ irule_at Any >>
      simp[Match_eval]) >~
  [‘Match (Inl lv) b1 b2 ~>* M’, ‘App b1 lv ~>* M’]
  >- (irule $ cj 2 relationTheory.RTC_RULES >> simp[Match_eval] >>
      metis_tac[]) >~
  [‘Match (Inr rv) b1 b2 ~>* M’, ‘App b2 rv ~>* M’]
  >- (irule $ cj 2 relationTheory.RTC_RULES >> simp[Match_eval] >>
      metis_tac[]) >>
  irule $ cj 2 relationTheory.RTC_RULES >>
  simp[Match_eval] >> metis_tac[]
QED

Theorem irreducible_Match[simp]:
  irreducible (Match g b1 b2) ⇒ irreducible g
Proof
  simp[irreducible_def, Match_eval, FORALL_AND_THM]
QED

Theorem fundamental_property:
  ∀G e ty. typing G e ty ⇒ semtyping G e ty
Proof
  Induct_on ‘typing’ >> simp[semtyping_def] >>
  rw[] >> simp[] >~
  [‘v ∈ FDOM Γ’]
  >- (gvs[gammas_def] >> first_x_assum $ drule_then assume_tac >>
      metis_tac[values_irreducible]) >~
  [‘If (fmsubst fm g) (fmsubst fm t) (fmsubst fm e) ~>* E’]
  >- (drule_then strip_assume_tac If_evalstar >> gvs[] >>
      metis_tac[]) >~
  [‘App (fmsubst g e1) (fmsubst g e2) ~>* M’]
  >- (drule_then strip_assume_tac App_evalstar
      >- (gvs[irreducible_App] >> first_x_assum drule_all >> rw[] >>
          gvs[] >>
          last_assum (qpat_assum ‘irreducible (fmsubst _ _)’ o
                      mp_then Any mp_tac) >>
          metis_tac[values_all_values, relationTheory.RTC_RULES])
      >- (gvs[irreducible_App] >>
          rpt (first_x_assum $ drule_all) >> rw[] >>
          metis_tac[values_all_values]) >~
      [‘isvalue v2 (* a *)’, ‘_ ~>* Lam var body’]
      >- (‘irreducible v2’ by metis_tac[isvalue_irreducible] >>
          ‘irreducible (Lam var body)’ by simp[] >>
          rpt (first_x_assum $ drule_all) >> rw[] >>
          metis_tac[])) >~
  [‘fv (fmsubst (g \\ var) e ) SUBSET {var}’]
  >- (drule_then assume_tac typing_fvs >> gvs[] >>
      ‘∀k. k ∈ FDOM (g \\ var) ⇒ fv (g \\ var)⟨k⟩ = ∅’
        by (simp[DOMSUB_FAPPLY_THM] >>
            gvs[gammas_def] >> rw[] >>
            metis_tac[values_closed]) >>
      simp[fv_fmsubst] >> ‘FDOM Γ = FDOM g’ by gvs[gammas_def] >>
      ASM_SET_TAC[]) >~
  [‘typing Γ⟨vr ↦ _⟩ e _’, ‘subst vr v _ ~>* M’]
  >- (‘subst vr v (fmsubst (g \\ vr) e) = fmsubst g⟨vr ↦ v⟩ e’
      by (‘subst vr v (fmsubst (g \\ vr) e) = fmsubst (g\\vr)⟨vr ↦ v⟩ e’
          by (irule subst_fmsubst >> simp[DOMSUB_FAPPLY_THM] >>
              gvs[gammas_def] >> metis_tac[values_closed]) >>
          simp[]) >>
      gvs[] >>
      first_x_assum $ drule_at (Pat ‘fmsubst _ _ ~>* _’) >> gvs[gammas_def] >>
      simp[FAPPLY_FUPDATE_THM, DISJ_IMP_THM] >> rw[] >>
      pop_assum irule >> rw[]) >~
  [‘Comma _ _ ~>* M’]
  >- (drule_then strip_assume_tac Comma_evalstar >>
      simp[] >> gvs[] >>
      metis_tac[values_all_values, irreducible_def,
                relationTheory.RTC_RULES]) >~
  [‘fstTm _ ~>* M’]
  >- (drule_then strip_assume_tac fstTm_evalstar >>
      gvs[] >~
      [‘fstTm _ ~>* fstTm e0’]
      >- (first_x_assum drule_all >> rw[] >>
          metis_tac[values_all_values]) >~
      [‘fmsubst g e ~>* Comma v1 v2’]
      >- (first_x_assum $ drule_then drule >> simp[] >>
          metis_tac[isvalue_irreducible])) >~
  [‘sndTm _ ~>* M’]
  >- (drule_then strip_assume_tac sndTm_evalstar >>
      gvs[] >~
      [‘sndTm _ ~>* sndTm e0’]
      >- (first_x_assum drule_all >> rw[] >>
          metis_tac[values_all_values]) >~
      [‘fmsubst g e ~>* Comma v1 v2’]
      >- (first_x_assum $ drule_then drule >> simp[] >>
          metis_tac[isvalue_irreducible])) >~
  [‘Inl _ ~>* M’]
  >- (gvs[Inl_evalstar] >> metis_tac[]) >~
  [‘Inr _ ~>* M’]
  >- (gvs[Inr_evalstar] >> metis_tac[]) >~
  [‘Match _ _ _ ~>* M’]
  >- (gvs[Match_evalstar] >~
      [‘irreducible (Match _ _ _)’]
      >- (drule_then assume_tac irreducible_Match >>
          first_x_assum $ drule_all_then strip_assume_tac >>
          gvs[irreducible_def, Match_eval, FORALL_AND_THM] >>
          metis_tac[values_all_values]) >>
      drule_then strip_assume_tac App_evalstar >>
      gvs[irreducible_App] >>~-
      ([‘App f _ ∈ values _’, ‘fmsubst g f0 ~>* f’],
       gvs[isvalue_evalstar] >>
       first_x_assum
         (qpat_assum ‘fmsubst g f0 ~>* _’ o mp_then Any mp_tac) >> rw[]) >~
      [‘fmsubst g e ~>* Inl lv’, ‘fmsubst g lf ~>* Lam v bd’]
      >- (first_x_assum
            (qpat_assum ‘fmsubst g lf ~>* _’ o mp_then Any mp_tac) >> rw[] >>
          first_x_assum
            (qpat_assum ‘fmsubst g e ~>* Inl lv’ o mp_then Any mp_tac) >>
          rw[isvalue_irreducible] >> gvs[isvalue_evalstar] >> metis_tac[]) >~
      [‘fmsubst g e ~>* Inr rv’, ‘fmsubst g rf ~>* Lam v bd’]
      >- (first_x_assum
            (qpat_assum ‘fmsubst g rf ~>* _’ o mp_then Any mp_tac) >> rw[] >>
          first_x_assum
            (qpat_assum ‘fmsubst g e ~>* Inr rv’ o mp_then Any mp_tac) >>
          rw[isvalue_irreducible] >> gvs[isvalue_evalstar] >> metis_tac[]))
QED

Theorem type_soundness:
  typing FEMPTY e t ⇒ safe e
Proof
  metis_tac[fundamental_property, semtyping_imp_safe]
QED
