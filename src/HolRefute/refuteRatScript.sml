Theory refuteRat
Ancestors
  refute rat frac integer intExtension
Libs
  intLib

Definition of_frac_def:
  of_frac q = rat$abs_rat q
End

Theorem of_frac_frac[compute]:
  of_frac (frac a b) = rat$abs_rat (frac$abs_frac (norm_frac a b))
Proof
  simp [of_frac_def, frac_def]
QED

Theorem dnm_nz[local]:
  frac_dnm q <> 0
Proof
  metis_tac[FRAC_DNMPOS, INT_LT_IMP_NE]
QED

Theorem frac_eq[local]:
  b <> 0 /\ 0 < y /\ a * y = x * b ==>
  abs_rat (frac a b) = abs_rat (abs_frac (x, y))
Proof
  rw[RAT_EQ_CALCULATE, NMR, DNM, GSYM num_def, GSYM denom_def,
     num_frac, denom_frac] >>
  mp_tac (Q.INST [`a` |-> `a`, `b` |-> `b`] norm_frac_mul) >>
  simp[] >> strip_tac >>
  irule INT_EQ_RMUL_IMP >> qexists_tac `b` >> simp[] >>
  metis_tac[INT_RING ``!n d a b x y:int.
    n * b = a * d /\ a * y = x * b ==> n * y * b = x * d * b``]
QED

Theorem rat_0_of_frac:
  rat_0 = of_frac zero_frac
Proof
  rw[rat_0_def, frac_0_def, zero_frac_def, of_frac_def] >>
  irule EQ_SYM >> irule frac_eq >> simp[]
QED

Theorem rat_1_of_frac:
  rat_1 = of_frac one_frac
Proof
  rw[rat_1_def, frac_1_def, one_frac_def, of_frac_def] >>
  irule EQ_SYM >> irule frac_eq >> simp[]
QED

Theorem rat_ainv_of_frac:
  rat_ainv (of_frac q) = of_frac (uminus_frac q)
Proof
  rw[of_frac_def, RAT_AINV_CALCULATE, frac_ainv_def, uminus_frac_def,
     num_def, denom_def] >>
  irule EQ_SYM >> irule frac_eq >> simp[dnm_nz, FRAC_DNMPOS]
QED

Theorem rat_add_of_frac:
  rat_add (of_frac q) (of_frac r) = of_frac (plus_frac q r)
Proof
  rw[of_frac_def, RAT_ADD_CALCULATE, frac_add_def, plus_frac_def,
     num_def, denom_def] >>
  `0 < frac_dnm q /\ 0 < frac_dnm r` by simp[FRAC_DNMPOS] >>
  `0 < nat_lcm (Num (frac_dnm q)) (Num (frac_dnm r))`
    by metis_tac[nat_lcm_pos] >>
  mp_tac (Q.INST [`x` |-> `frac_dnm q`, `y` |-> `frac_dnm r`]
            nat_lcm_div_mul) >>
  simp[] >> strip_tac >>
  qabbrev_tac `L = nat_lcm (Num (frac_dnm q)) (Num (frac_dnm r))` >>
  irule EQ_SYM >> irule frac_eq >> simp[INT_MUL_POS_SIGN] >>
  metis_tac[INT_RING ``!nq nr dq dr m1 m2 l:int.
    m1 * dq = l /\ m2 * dr = l ==>
    (nq * m1 + nr * m2) * (dq * dr) = (nq * dr + nr * dq) * l``]
QED

Theorem rat_sub_of_frac:
  rat_sub (of_frac q) (of_frac r) = of_frac (subtract_frac q r)
Proof
  rw[RAT_SUB_ADDAINV, rat_ainv_of_frac, rat_add_of_frac,
     subtract_frac_def]
QED

Theorem rat_mul_of_frac:
  rat_mul (of_frac q) (of_frac r) = of_frac (times_frac q r)
Proof
  rw[of_frac_def, RAT_MUL_CALCULATE, frac_mul_def, times_frac_def,
     num_def, denom_def] >>
  irule EQ_SYM >> irule frac_eq >>
  simp[INT_MUL_POS_SIGN, FRAC_DNMPOS, dnm_nz]
QED

Theorem rat_les_of_frac:
  rat_les (of_frac q) (of_frac r) <=> less_frac q r
Proof
  `rat_les (of_frac q) (of_frac r) <=>
   rat_les (rat_sub (of_frac q) (of_frac r)) 0`
    by simp[RAT_LSUB_LES] >>
  rw[rat_sub_of_frac, less_frac_def, GSYM subtract_frac_def] >>
  simp[of_frac_def, rat_0, frac_0_def, RAT_LES_CALCULATE, NMR, DNM,
       num_def]
QED

Theorem rat_leq_of_frac:
  rat_leq (of_frac q) (of_frac r) <=> less_eq_frac q r
Proof
  `rat_leq (of_frac q) (of_frac r) <=>
   rat_leq (rat_sub (of_frac q) (of_frac r)) 0`
    by simp[RAT_LSUB_LEQ] >>
  rw[rat_sub_of_frac, less_eq_frac_def, GSYM subtract_frac_def] >>
  simp[of_frac_def, rat_0, frac_0_def, RAT_LEQ_CALCULATE, NMR, DNM,
       num_def]
QED

Theorem rat_of_num_of_frac:
  rat_of_num n = of_frac (of_num_frac n)
Proof
  rw[RAT_OF_NUM_CALCULATE, of_num_frac_def, of_frac_def] >>
  irule EQ_SYM >> irule frac_eq >> simp[]
QED

Theorem frac_rep_abs[local] = BETA_RULE (CONJUNCT2 frac_bij)

(* Nothing about frac fixes abs_frac (0, 0): it may be abs_frac (0, 1). *)
Theorem abs_frac_admits_zero:
  ?a. (!f. a (rep_frac f) = f) /\
      (!r. 0 < SND r <=> rep_frac (a r) = r) /\
      a (0, 0) = abs_frac (0, 1)
Proof
  `rep_frac (abs_frac (0, 1)) = (0, 1)` by simp[GSYM frac_rep_abs] >>
  qexists_tac `\r. if r = (0, 0) then abs_frac (0, 1) else abs_frac r` >>
  rw[frac_rep_abs, frac_bij] >>
  metis_tac[FRAC_DNMPOS, frac_dnm_def, pairTheory.SND, INT_LT_REFL]
QED

Theorem rat_minv_of_frac:
  abs_frac (0, 0) = abs_frac (0, 1) ==>
  rat_minv (of_frac q) = of_frac (inverse_frac q)
Proof
  rw[of_frac_def, inverse_frac_def, num_def, denom_def] >>
  Cases_on `frac_nmr q = 0`
  >- (`frac_nmr (rep_rat (abs_rat q)) = 0` by
        (mp_tac (Q.INST [`f` |-> `q`] rat_equiv_rep_abs) >>
         simp[rat_equiv_def, INT_ENTIRE, dnm_nz]) >>
      fs[rat_minv_def, frac_minv_def, frac_sgn_def, frac_def,
         norm_frac_def, SGN_def]) >>
  `rat_minv (abs_rat q) = abs_rat (frac_minv q)`
    by metis_tac[RAT_MINV_CALCULATE] >>
  simp[frac_minv_def, frac_sgn_def] >>
  irule EQ_SYM >> irule frac_eq >> simp[ABS_EQ_MUL_SGN] >>
  INT_RING_TAC
QED

Theorem rat_div_of_frac:
  abs_frac (0, 0) = abs_frac (0, 1) ==>
  rat_div (of_frac q) (of_frac r) = of_frac (divide_frac q r)
Proof
  rw[RAT_DIV_MULMINV, rat_minv_of_frac, rat_mul_of_frac, divide_frac_def]
QED

Theorem rat_cons_of_frac:
  abs_frac (0, 0) = abs_frac (0, 1) ==>
  rat_cons a b = of_frac (frac a b)
Proof
  rw[rat_cons_def, of_frac_def] >> Cases_on `b = 0`
  >- fs[frac_def, norm_frac_def, SGN_def] >>
  irule EQ_SYM >> irule frac_eq >> simp[] >>
  metis_tac[MUL_ABS_SGN, ABS_EQ_MUL_SGN,
    INT_RING ``!a b sa sb aa ab:int.
      aa * sa = a /\ ab = b * sb ==> a * ab = sa * sb * aa * b``]
QED
