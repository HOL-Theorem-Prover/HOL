Theory cv_word_fmap
Ancestors
  cv_std cv_prim cv_type cv words sptree finite_map alist list option pred_set
  arithmetic
Libs
  dep_rewrite cv_transLib

Overload Num[local] = “cv$Num”

Definition from_word_fmap_def:
  from_word_fmap (f : 'v -> cv) (m : 'w word |-> 'v) =
    from_fmap f (MAP_KEYS w2n m)
End

Definition to_word_fmap_def:
  to_word_fmap (g : cv -> 'v) d : 'w word |-> 'v =
    alist_to_fmap (MAP (λ(k,v). (n2w k,v)) (toAList (to_sptree_spt g d)))
End

Triviality INJ_w2n[simp]:
  INJ (w2n : 'w word -> num) s UNIV
Proof
  simp[INJ_DEF]
QED

Triviality INJ_n2w_image[simp]:
  INJ (n2w : num -> 'w word) (IMAGE w2n (s : 'w word set)) UNIV
Proof
  simp[INJ_DEF, PULL_EXISTS, LESS_MOD, w2n_lt]
QED

Triviality MAP_KEYS_n2w_w2n:
  ∀m. MAP_KEYS (n2w : num -> 'w word) (MAP_KEYS w2n m) = m
Proof
  ho_match_mp_tac fmap_INDUCT >>
  simp[MAP_KEYS_FUPDATE] >>
  rpt strip_tac >>
  DEP_REWRITE_TAC[MAP_KEYS_FUPDATE] >>
  simp[] >>
  PURE_REWRITE_TAC[CONJUNCT1 (SPEC_ALL MAP_KEYS_def)] >>
  ONCE_REWRITE_TAC[GSYM IMAGE_INSERT] >>
  irule INJ_n2w_image
QED

Theorem from_to_word_fmap[cv_from_to]:
  from_to (f : 'v -> cv) g ==>
  from_to (from_word_fmap f : ('w word |-> 'v) -> cv) (to_word_fmap g)
Proof
  strip_tac >>
  drule from_to_fmap >>
  rw[from_to_def, from_word_fmap_def, to_word_fmap_def] >>
  qmatch_goalsub_abbrev_tac `MAP _ al` >>
  `alist_to_fmap al = MAP_KEYS w2n x` by simp[Abbr`al`, GSYM to_fmap_def] >>
  `set (MAP FST al) = IMAGE w2n (FDOM x)` by
    metis_tac[FDOM_alist_to_fmap, MAP_KEYS_def] >>
  qspecl_then [`n2w : num -> 'w word`, `λx : 'v. x`, `al`] mp_tac
    alist_to_fmap_MAP >>
  simp[MAP_KEYS_n2w_w2n]
QED

Triviality FLOOKUP_w2n[simp]:
  FLOOKUP (MAP_KEYS w2n m) (w2n k) = FLOOKUP m k
Proof
  simp[FLOOKUP_MAP_KEYS_MAPPED]
QED

Triviality FLOOKUP_word_keys:
  FLOOKUP (MAP_KEYS w2n (m : 'w word |-> 'v)) n =
    if ∃k : 'w word. n = w2n k then FLOOKUP m (n2w n) else NONE
Proof
  rw[] >>
  simp[FLOOKUP_DEF, MAP_KEYS_def, IN_IMAGE] >> metis_tac[]
QED

Theorem cv_rep_word_FEMPTY[cv_rep]:
  from_word_fmap f FEMPTY = Num 0
Proof
  simp[from_word_fmap_def, cv_rep_FEMPTY]
QED

Theorem cv_rep_word_FLOOKUP[cv_rep]:
  from_option f (FLOOKUP m k) = cv_lookup (from_word k) (from_word_fmap f m)
Proof
  simp[from_word_fmap_def, from_word_def, GSYM cv_rep_FLOOKUP]
QED

Theorem cv_rep_word_FUPDATE[cv_rep]:
  from_word_fmap f (m |+ (k,v)) =
    cv_insert (from_word k) (f v) (from_word_fmap f m)
Proof
  simp[from_word_fmap_def, from_word_def, MAP_KEYS_FUPDATE, cv_rep_FUPDATE]
QED

Theorem cv_rep_word_DOMSUB[cv_rep]:
  from_word_fmap f ((m : 'w word |-> 'v) \\ k) =
    cv_delete (from_word k) (from_word_fmap f m)
Proof
  simp[from_word_fmap_def, from_word_def, GSYM cv_rep_DOMSUB] >>
  AP_TERM_TAC >>
  rw[fmap_eq_flookup] >>
  rename1 `FLOOKUP _ i = _` >>
  Cases_on `∃w : 'w word. i = w2n w` >-
    (pop_assum strip_assume_tac >> simp[DOMSUB_FLOOKUP_THM]) >>
  simp[FLOOKUP_word_keys, DOMSUB_FLOOKUP_THM]
QED

Theorem cv_rep_word_FUNION[cv_rep]:
  from_word_fmap f (FUNION m n) =
    cv_union (from_word_fmap f m) (from_word_fmap f n)
Proof
  simp[from_word_fmap_def, GSYM cv_rep_FUNION] >>
  AP_TERM_TAC >>
  rw[fmap_eq_flookup, FLOOKUP_word_keys, FLOOKUP_FUNION] >>
  IF_CASES_TAC >> simp[]
QED

Theorem cv_inline_word_DRESTRICT[cv_inline]:
  DRESTRICT (m : 'w word |-> 'v) (FDOM n) = FINTER m n
Proof
  simp[FINTER_def]
QED

Theorem cv_rep_word_FINTER[cv_rep]:
  from_word_fmap f (FINTER m n) =
    cv_inter (from_word_fmap f m) (from_word_fmap g n)
Proof
  simp[from_word_fmap_def, from_fmap_def, GSYM cv_stdTheory.cv_inter_thm] >>
  AP_TERM_TAC >>
  DEP_REWRITE_TAC[spt_eq_thm] >>
  simp[wf_fromAList, lookup_inter, lookup_fromAList, ALOOKUP_EQ_FLOOKUP] >>
  rw[FLOOKUP_word_keys, FLOOKUP_FINTER] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED
