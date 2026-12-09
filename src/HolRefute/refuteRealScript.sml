Theory refuteReal
Ancestors
  refute intreal real realax frac integer
Libs
  RealField intLib

(* The real replacement rows of Refute_Real.sml: each real operation on
   fractions read as num q / denom q is the frac operation's value. *)

Theorem rof_frac[local]:
  real_of_int (num (frac a b)) / real_of_int (denom (frac a b)) =
  real_of_int a / real_of_int b
Proof
  rw[num_frac, denom_frac] >> Cases_on `b = 0`
  >- simp[norm_frac_def, real_div, REAL_INV_0] >>
  `0 < SND (norm_frac a b)` by simp[norm_frac_dnm_pos] >>
  drule_then (qspec_then `a` assume_tac) norm_frac_mul >>
  qabbrev_tac `n = FST (norm_frac a b)` >>
  qabbrev_tac `d = SND (norm_frac a b)` >>
  `real_of_int n * real_of_int b = real_of_int a * real_of_int d`
    by asm_rewrite_tac[GSYM real_of_int_mul] >>
  `real_of_int d <> 0` by (simp[] >> ARITH_TAC) >>
  `real_of_int b <> 0` by simp[] >>
  rpt (qpat_x_assum `real_of_int _ <> 0` mp_tac) >>
  qpat_x_assum `_ = real_of_int a * _` mp_tac >>
  REAL_FIELD_TAC
QED

Theorem denom_pos[local]:
  0 < real_of_int (denom q)
Proof
  `(0:real) = real_of_int 0` by simp[] >> pop_assum SUBST1_TAC >>
  REWRITE_TAC[real_of_int_lt, denom_def, FRAC_DNMPOS]
QED

Theorem rof_0:
  real_0 = real_of_int (num zero_frac) / real_of_int (denom zero_frac)
Proof
  simp[zero_frac_def, rof_frac, REAL_0]
QED

Theorem rof_1:
  real_1 = real_of_int (num one_frac) / real_of_int (denom one_frac)
Proof
  simp[one_frac_def, rof_frac, REAL_1]
QED

Theorem rof_neg:
  real_neg (real_of_int (num q) / real_of_int (denom q)) =
  real_of_int (num (uminus_frac q)) / real_of_int (denom (uminus_frac q))
Proof
  REWRITE_TAC[uminus_frac_def, rof_frac] >> simp[real_div]
QED

Theorem rof_inv:
  inv (real_of_int (num q) / real_of_int (denom q)) =
  real_of_int (num (inverse_frac q)) / real_of_int (denom (inverse_frac q))
Proof
  REWRITE_TAC[inverse_frac_def, rof_frac, REAL_INV_DIV'] >>
  REWRITE_TAC[real_div]
QED

Theorem rof_add:
  $real_add (real_of_int (num q) / real_of_int (denom q))
           (real_of_int (num r) / real_of_int (denom r)) =
  real_of_int (num (plus_frac q r)) / real_of_int (denom (plus_frac q r))
Proof
  `0 < denom q /\ 0 < denom r` by simp[denom_def, FRAC_DNMPOS] >>
  `0 < nat_lcm (Num (denom q)) (Num (denom r))` by metis_tac[nat_lcm_pos] >>
  mp_tac (Q.INST [`x` |-> `denom q`, `y` |-> `denom r`] nat_lcm_div_mul) >>
  impl_tac >- simp[] >> strip_tac >>
  qabbrev_tac `L = nat_lcm (Num (denom q)) (Num (denom r))` >>
  `real_of_int (&L / denom q) * real_of_int (denom q) = &L /\
   real_of_int (&L / denom r) * real_of_int (denom r) = &L`
    by asm_rewrite_tac[GSYM real_of_int_mul, real_of_int_num] >>
  `(&L:real) <> 0` by simp[] >>
  `real_of_int (denom q) <> 0 /\ real_of_int (denom r) <> 0`
    by metis_tac[denom_pos, REAL_LT_IMP_NE] >>
  simp[plus_frac_def, rof_frac] >>
  rpt (qpat_x_assum `_ <> 0` mp_tac) >>
  rpt (qpat_x_assum `real_of_int _ * _ = _` mp_tac) >>
  REAL_FIELD_TAC
QED

Theorem rof_sub:
  $real_sub (real_of_int (num q) / real_of_int (denom q))
           (real_of_int (num r) / real_of_int (denom r)) =
  real_of_int (num (subtract_frac q r)) /
  real_of_int (denom (subtract_frac q r))
Proof
  REWRITE_TAC[real_sub, subtract_frac_def, GSYM rof_add, GSYM rof_neg]
QED

Theorem rof_mul:
  $real_mul (real_of_int (num q) / real_of_int (denom q))
           (real_of_int (num r) / real_of_int (denom r)) =
  real_of_int (num (times_frac q r)) / real_of_int (denom (times_frac q r))
Proof
  simp[times_frac_def, rof_frac] >>
  `real_of_int (denom q) <> 0 /\ real_of_int (denom r) <> 0`
    by metis_tac[denom_pos, REAL_LT_IMP_NE] >>
  rpt (qpat_x_assum `_ <> 0` mp_tac) >>
  REAL_FIELD_TAC
QED

Theorem rof_div:
  (real_of_int (num q) / real_of_int (denom q)) /
  (real_of_int (num r) / real_of_int (denom r)) =
  real_of_int (num (divide_frac q r)) / real_of_int (denom (divide_frac q r))
Proof
  REWRITE_TAC[divide_frac_def, GSYM rof_mul, GSYM rof_inv] >>
  REWRITE_TAC[real_div]
QED

Theorem rof_lt0[local]:
  real_of_int (num s) / real_of_int (denom s) < 0 <=> num s < 0
Proof
  simp[REAL_LT_LDIV_EQ, denom_pos] >>
  `(0:real) = real_of_int 0` by simp[] >> pop_assum SUBST1_TAC >>
  REWRITE_TAC[real_of_int_lt]
QED

Theorem rof_le0[local]:
  real_of_int (num s) / real_of_int (denom s) <= 0 <=> num s <= 0
Proof
  simp[REAL_LE_LDIV_EQ, denom_pos] >>
  `(0:real) = real_of_int 0` by simp[] >> pop_assum SUBST1_TAC >>
  REWRITE_TAC[real_of_int_le]
QED

Theorem rof_lt:
  $real_lt (real_of_int (num q) / real_of_int (denom q))
          (real_of_int (num r) / real_of_int (denom r)) <=> less_frac q r
Proof
  rw[less_frac_def, GSYM subtract_frac_def, GSYM rof_sub, GSYM rof_lt0] >>
  REAL_ARITH_TAC
QED

Theorem rof_le:
  $real_lte (real_of_int (num q) / real_of_int (denom q))
           (real_of_int (num r) / real_of_int (denom r)) <=>
  less_eq_frac q r
Proof
  rw[less_eq_frac_def, GSYM subtract_frac_def, GSYM rof_sub,
     GSYM rof_le0] >>
  REAL_ARITH_TAC
QED

Theorem rof_of_num:
  real_of_num n =
  real_of_int (num (of_num_frac n)) / real_of_int (denom (of_num_frac n))
Proof
  simp[of_num_frac_def, rof_frac]
QED
