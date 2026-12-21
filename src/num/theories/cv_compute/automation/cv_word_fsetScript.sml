Theory cv_word_fset
Ancestors
  cv_std cv_prim cv_type cv words sptree finite_set pred_set list
Libs
  cv_transLib

Overload Num[local] = “cv$Num”

Definition from_word_fset_def:
  from_word_fset (s : 'w word fset) = from_num_fset (fIMAGE w2n s)
End

Definition to_word_fset_def:
  to_word_fset d : 'w word fset =
    fset_ABS (MAP n2w (domain_list (to_sptree_spt to_unit d)))
End

Triviality to_word_fset_fIMAGE:
  to_word_fset d = fIMAGE n2w (to_num_fset d)
Proof
  simp[to_word_fset_def, to_num_fset_def, GSYM set_domain_list,
       fromSet_set, GSYM fset_ABS_MAP]
QED

Theorem from_to_word_fset[cv_from_to]:
  from_to from_word_fset to_word_fset
Proof
  mp_tac from_to_num_fset >>
  rw[from_to_def, from_word_fset_def, to_word_fset_fIMAGE] >>
  gvs[GSYM fIMAGE_COMPOSE, combinTheory.o_DEF]
QED

Triviality from_list_from_word_MAP_w2n:
  from_list from_word l = from_list Num (MAP w2n l)
Proof
  Induct_on ‘l’ >> simp[from_list_def, from_word_def]
QED

Theorem fset_ABS_word_cv_rep[cv_rep]:
  from_word_fset (fset_ABS l) = cv_list_to_num_set (from_list from_word l)
Proof
  simp[from_word_fset_def, GSYM fset_ABS_MAP, fset_ABS_num_cv_rep,
       from_list_from_word_MAP_w2n]
QED

Theorem fINSERT_word_cv_rep[cv_rep]:
  from_word_fset (fINSERT e s) =
    cv_insert (from_word e) (Num 0) (from_word_fset s)
Proof
  simp[from_word_fset_def, fINSERT_num_cv_rep, from_word_def]
QED

Theorem fIN_word_cv_rep[cv_rep]:
  b2c (fIN e s) = cv_ispair (cv_lookup (from_word e) (from_word_fset s))
Proof
  simp[from_word_fset_def, GSYM fIN_num_cv_rep, from_word_def]
QED

Theorem fUNION_word_cv_rep[cv_rep]:
  from_word_fset (fUNION s1 s2) =
    cv_union (from_word_fset s1) (from_word_fset s2)
Proof
  simp[from_word_fset_def, fIMAGE_fUNION, fUNION_num_cv_rep]
QED

Theorem fEMPTY_word_cv_rep[cv_rep]:
  from_word_fset fEMPTY = Num 0
Proof
  simp[from_word_fset_def, fEMPTY_num_cv_rep]
QED

Theorem fCARD_word_cv_rep[cv_rep]:
  Num (fCARD s) = cv_size' (from_word_fset s)
Proof
  rw[from_word_fset_def, GSYM fCARD_num_cv_rep, GSYM CARD_toSet,
     toSet_fIMAGE] >>
  irule EQ_SYM >>
  irule CARD_INJ_IMAGE >>
  simp[]
QED
