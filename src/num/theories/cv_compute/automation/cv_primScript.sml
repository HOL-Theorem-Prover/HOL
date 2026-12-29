(*
  Prove theorems cv_transLib uses for its operation
*)
Theory cv_prim
Ancestors
  cv_type cv arithmetic words cv_rep integer rat list rich_list
  bitstring integer_word
Libs
  dep_rewrite cv_typeLib cv_repLib

Overload c2n[local] = “cv$c2n”
Overload c2b[local] = “cv$c2b”
Overload Num[local] = “cv$Num”
Overload Pair[local] = “cv$Pair”

(*----------------------------------------------------------*
   bool
 *----------------------------------------------------------*)

Theorem cv_rep_T[cv_rep]:
  b2c T = Num 1
Proof
  fs []
QED

Theorem cv_rep_F[cv_rep]:
  b2c F = Num 0
Proof
  fs []
QED

Theorem cv_rep_not[cv_rep]:
  b2c (~b1) = cv_sub (Num 1) (b2c b1)
Proof
  Cases_on ‘b1’ \\ fs []
QED

Theorem cv_rep_and[cv_rep]:
  b2c (b1 /\ b2) = cv_if (b2c b1) (b2c b2) (Num 0)
Proof
  Cases_on ‘b1’ \\ Cases_on ‘b2’ \\ fs []
QED

Theorem cv_rep_or[cv_rep]:
  b2c (b1 \/ b2) = cv_if (b2c b1) (Num 1) (b2c b2)
Proof
  Cases_on ‘b1’ \\ Cases_on ‘b2’ \\ fs [cv_rep_def]
QED

Theorem cv_inline_imp[cv_rep]:
  b2c (a ==> b) = cv_if (b2c a) (b2c b) (Num 1)
Proof
  Cases_on `a` >> Cases_on `b` >> gvs[cvTheory.b2c_def]
QED

(*----------------------------------------------------------*
   num
 *----------------------------------------------------------*)

Theorem cv_rep_suc[cv_rep]:
  Num (SUC n) = cv_add (Num n) (Num 1)
Proof
  fs []
QED

Theorem cv_rep_sub1[cv_rep]:
  Num (PRE n) = cv_sub (Num n) (Num 1)
Proof
  fs []
QED

Theorem cv_rep_add[cv_rep]:
  Num (n + m) = cv_add (Num n) (Num m)
Proof
  fs []
QED

Theorem cv_rep_sub[cv_rep]:
  Num (n - m) = cv_sub (Num n) (Num m)
Proof
  fs []
QED

Theorem cv_rep_mul[cv_rep]:
  Num (n * m) = cv_mul (Num n) (Num m)
Proof
  fs [cv_rep_def]
QED

Theorem cv_rep_div[cv_rep]:
  Num (n DIV m) = cv_div (Num n) (Num m)
Proof
  fs [cv_rep_def]
QED

Theorem cv_rep_mod[cv_rep]:
  Num (n MOD m) = cv_mod (Num n) (Num m)
Proof
  fs [cv_rep_def]
QED

Theorem cv_rep_exp[cv_rep]:
  Num (n ** m) = cv_exp (Num n) (Num m)
Proof
  fs [cv_rep_def,cvTheory.cv_exp_def]
QED

Theorem cv_rep_odd[cv_rep]:
  b2c (ODD n) = cv_mod (Num n) (Num 2)
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [bitTheory.ODD_MOD2_LEM]
  \\ ‘n MOD 2 < 2’ by fs []
  \\ Cases_on ‘n MOD 2’ \\ fs []
QED

Theorem cv_rep_even[cv_rep]:
  b2c (EVEN n) = cv_sub (Num 1) (cv_mod (Num n) (Num 2))
Proof
  simp [cv_rep_odd,cv_rep_not,arithmeticTheory.EVEN_ODD]
QED

Theorem cv_rep_lt[cv_rep]:
  b2c (n < m) = cv_lt (Num n) (Num m)
Proof
  fs [cv_rep_def] \\ rw []
QED

Theorem cv_rep_le[cv_rep]:
  b2c (n <= m) = cv_sub (Num 1) (cv_lt (Num m) (Num n))
Proof
  fs [cv_rep_def] \\ rw []
QED

Theorem cv_rep_gt[cv_rep]:
  b2c (n > m) = cv_lt (Num m) (Num n)
Proof
  fs [cv_rep_def] \\ rw []
QED

Theorem cv_rep_ge[cv_rep]:
  b2c (n >= m) = cv_sub (Num 1) (cv_lt (Num n) (Num m))
Proof
  fs [cv_rep_def] \\ rw []
QED

Theorem cv_rep_num_case[cv_rep]:
  cv_rep p1 c1 Num x /\
  cv_rep p2 c2 (a:'a->cv) y /\
  (!v:num. cv_rep (p3 v) (c3 (Num v)) (a:'a->cv) (z v)) ==>
  cv_rep (p1 /\ (x = 0 ==> p2) /\ !n. x = SUC n ==> p3 n)
         (cv_if (cv_lt (Num 0) c1) (let y = cv_sub c1 (Num 1) in c3 y) c2)
         a (num_CASE x y z)
Proof
  rw [] \\ gvs [cv_rep_def] \\ rw [] \\ gvs []
  \\ Cases_on ‘x’ \\ gvs []
QED

Definition cv_min_def:
  cv_min x y = cv_if (cv_lt x y) x y
End

Definition cv_max_def:
  cv_max x y = cv_if (cv_lt x y) y x
End

Theorem cv_min_thm[cv_rep]:
  Num (MIN m n) = cv_min (Num m) (Num n)
Proof
  fs [cv_min_def] \\ rw []
  \\ BasicProvers.every_case_tac \\ fs []
  \\ gvs [arithmeticTheory.MIN_DEF]
QED

Theorem cv_max_thm[cv_rep]:
  Num (MAX m n) = cv_max (Num m) (Num n)
Proof
  fs [cv_max_def] \\ rw []
  \\ BasicProvers.every_case_tac \\ fs []
  \\ gvs [arithmeticTheory.MAX_DEF]
QED

Definition cv_gcd_def:
  cv_gcd a b = cv_if a (cv_gcd (cv_mod b a) a) b
Termination
  WF_REL_TAC `measure $ λ(a,b). c2n a + c2n b + (c2n a - c2n b)` >>
  rpt gen_tac >> strip_tac >>
  simp[] >> gvs[c2b_def] >>
  Cases_on `b` >> gvs[cv_mod_def] >>
  `m MOD SUC k - SUC k = 0` by (
    simp[] >> irule LESS_IMP_LESS_OR_EQ >> simp[]) >>
  `m MOD SUC k < SUC k` by simp[] >>
  simp[] >> DECIDE_TAC
End

Theorem cv_gcd_thm[cv_rep]:
  Num (gcd a b) = cv_gcd (Num a) (Num b)
Proof
  qsuff_tac `!c d a b. c = Num a /\ d = Num b ==> Num (gcd a b) = cv_gcd c d`
  >- rw[] >>
  ho_match_mp_tac cv_gcd_ind >> rw[] >>
  rw[Once gcdTheory.GCD_EFFICIENTLY, Once cv_gcd_def] >> gvs[] >>
  gvs[c2b_def] >> Cases_on `a` >> gvs[]
QED

Definition cv_log2_def:
  cv_log2 acc n =
    cv_if (cv_lt (Num 1) n)
      (cv_log2 (cv_add acc (Num 1)) (cv_div n (Num 2)))
      acc
Termination
  WF_REL_TAC `measure $ λ(_,n). cv$c2n n` >> Cases >> rw[]
End

Theorem cv_rep_LOG2[cv_rep]:
  n <> 0 ==> Num (LOG2 n) = cv_log2 (Num 0) (Num n)
Proof
  qsuff_tac `!acc. n <> 0 ==> cv_log2 (Num acc) (Num n) = Num (LOG2 n + acc)`
  >- rw[] >>
  simp[bitTheory.LOG2_def] >>
  completeInduct_on `n` >> rw[] >>
  once_rewrite_tac[numeral_bitTheory.LOG_compute] >> simp[] >>
  once_rewrite_tac[cv_log2_def] >>
  simp[cvTheory.cv_lt_def] >>
  IF_CASES_TAC >> gvs[cvTheory.c2b_def, AllCaseEqs()] >>
  first_x_assum $ qspec_then `n DIV 2` mp_tac >>
  simp[DIV_LT_X, DIV_EQ_X]
QED

(*----------------------------------------------------------*
   int
 *----------------------------------------------------------*)

Theorem cv_int_of_num[cv_rep]:
  from_int (&n) = Num n
Proof
  gvs[from_int_def]
QED

Definition cv_abs_def:
  cv_abs i = cv_if (cv_ispair i) (cv_fst i) i
End

Theorem cv_Num[cv_rep]:
  Num (integer$Num i) = cv_abs (from_int i)
Proof
  gvs[from_int_def, cv_abs_def] >>
  rw[] >> gvs[cv_ispair_def]
QED

Definition cv_int_neg_def:
  cv_int_neg x =
    cv_if (cv_eq x (Num 0)) x $
          cv_if (cv_ispair x) (cv_fst x) (Pair x (Num 0))
End

Theorem cv_neg_int[cv_rep]:
  from_int (- x) = cv_int_neg (from_int x)
Proof
  gvs[from_int_def]
  \\ Cases_on ‘x = 0’ \\ gvs [cv_int_neg_def]
  \\ Cases_on ‘x’ \\ gvs []
QED

Definition cv_int_lt_def:
  cv_int_lt i j =
    cv_if (cv_ispair i) (* if i < 0 *)
      (cv_if (cv_ispair j) (* if j < 0 *)
        (cv_lt (cv_abs j) (cv_abs i))
        (Num 1))
      (cv_if (cv_ispair j) (* if j < 0 *)
        (Num 0)
        (cv_lt i j))
End

Theorem cv_int_lt[cv_rep]:
  b2c (int_lt i j) = cv_int_lt (from_int i) (from_int j)
Proof
  simp[cv_int_lt_def, from_int_def, cv_abs_def] >>
  IF_CASES_TAC >>
  gvs[COND_RAND] >> rw[] >> gvs[c2b_def] >>
  Cases_on `i` >> gvs[] >> Cases_on `j` >> gvs[]
QED

Theorem cv_int_le[cv_rep]:
  b2c (int_le i j) = cv_if (cv_int_lt (from_int j) (from_int i))
                      (Num 0) (Num 1)
Proof
  simp[int_le, GSYM cv_int_lt] >> Cases_on `j < i` >> simp[]
QED

Theorem cv_int_gt[cv_rep]:
  b2c (int_gt i j) = cv_int_lt (from_int j) (from_int i)
Proof
  simp[int_gt, GSYM cv_int_lt]
QED

Theorem cv_int_ge[cv_rep]:
  b2c (int_ge i j) = cv_if (cv_int_lt (from_int i) (from_int j))
                      (Num 0) (Num 1)
Proof
  simp[int_ge, int_le, GSYM cv_int_lt] >> Cases_on `i < j` >> gvs[]
QED

Definition cv_int_add_def:
  cv_int_add i j =
    cv_if (cv_ispair i) (* if i < 0 *)
      (cv_if (cv_ispair j) (* if j < 0 *)
        (Pair (cv_add (cv_fst i) (cv_fst j)) (Num 0))
        (cv_if (cv_int_lt j (cv_fst i)) (* i < 0 /\ ~(j < 0); if j < |i| *)
          (Pair (cv_sub (cv_fst i) j) (Num 0))
          (cv_sub j (cv_fst i))))
      (cv_if (cv_ispair j) (* if j < 0 *)
        (cv_if (cv_int_lt i (cv_fst j)) (* ~(i < 0) /\ j < 0; if i < |j| *)
          (Pair (cv_sub (cv_fst j) i) (Num 0))
          (cv_sub i (cv_fst j)))
        (cv_add i j))
End

Theorem cv_int_add[cv_rep]:
  from_int (i + j) = cv_int_add (from_int i) (from_int j)
Proof
  simp[from_int_def, cv_int_add_def, cv_int_lt_def, cv_sub_def] >>
  Cases_on `i < 0` >> Cases_on `j < 0` >> gvs[] >>
  namedCases_on `i` ["ni","ni",""] >> namedCases_on `j` ["nj","nj",""] >>
  gvs[INT_ADD_CALCULATE]
  >- (Cases_on `ni <= nj` >> gvs[])
  >- (Cases_on `nj <= ni` >> gvs[])
QED

Theorem cv_int_sub[cv_rep]:
  from_int (i - j) = cv_int_add (from_int i) (cv_int_neg (from_int j))
Proof
  simp[int_sub, GSYM cv_neg_int, GSYM cv_int_add]
QED

Theorem int_div[local]:
  j <> 0 ==>
  int_div i j =
    if j < 0 then
      if i < 0 then &(Num i DIV Num j)
      else -&(Num i DIV Num j) + if Num i MOD Num j = 0 then 0 else -1
    else if i < 0 then
      -&(Num i DIV Num j) + if Num i MOD Num j = 0 then 0 else -1
    else &(Num i DIV Num j)
Proof
  strip_tac >> simp[int_div] >>
  Cases_on `j < 0` >> Cases_on `i < 0` >> gvs[] >>
  namedCases_on `i` ["ni","ni",""] >> gvs[] >>
  namedCases_on `j` ["nj","nj",""] >> gvs[]
QED

Definition cv_int_div_def:
  cv_int_div i j =
    cv_if (cv_ispair j) (* if j < 0 *)
      (cv_if (cv_ispair i) (* if i < 0 *)
        (cv_div (cv_fst i) (cv_fst j))
        (cv_int_add
          (Pair (cv_div i (cv_fst j)) (Num 0))
          (cv_if (cv_mod i (cv_fst j))
            (Pair (Num 1) (Num 0)) (Num 0))))
      (cv_if (cv_ispair i) (* if i < 0 *)
        (cv_int_add
          (Pair (cv_div (cv_fst i) j) (Num 0))
          (cv_if (cv_mod (cv_fst i) j)
            (Pair (Num 1) (Num 0)) (Num 0)))
        (cv_div i j))
End

Definition total_int_div_def:
  total_int_div i j = if j = 0 then 0 else int_div i j
End

Definition cv_total_int_div_def:
  cv_total_int_div i j =
    cv_if (cv_eq j (Num 0)) (Num 0) (cv_int_div i j)
End

Theorem cv_int_div[cv_rep]:
  j <> 0 ==> from_int (int_div i j) = cv_int_div (from_int i) (from_int j)
Proof
  simp[int_div, cv_int_div_def, from_int_def] >>
  Cases_on `j = 0` >> gvs[] >>
  Cases_on `j < 0` >> Cases_on `i < 0` >> gvs[] >>
  Cases_on `i = 0` >> gvs[] >>
  reverse $ Cases_on `Num i MOD Num j` >> gvs[] >>
  simp[INT_ADD_CALCULATE, cv_int_add_def, cv_int_lt_def] >>
  Cases_on `Num i DIV Num j` >> gvs[]
QED

Theorem cv_total_int_div[cv_rep]:
  from_int (total_int_div i j) = cv_total_int_div (from_int i) (from_int j)
Proof
  simp[total_int_div_def, cv_total_int_div_def] >>
  Cases_on `j = 0` >> gvs[] >- simp[from_int_def] >>
  rw[GSYM cv_int_div] >> Cases_on `j` >> gvs[from_int_def]
QED

Definition cv_int_mul_def:
  cv_int_mul i j =
    cv_if (cv_eq i (Num 0)) (Num 0) $
    cv_if (cv_eq j (Num 0)) (Num 0) $
    cv_if (cv_ispair i)
      (cv_if (cv_ispair j)
        (cv_mul (cv_fst i) (cv_fst j))
        (Pair (cv_mul (cv_fst i) j) (Num 0)))
      (cv_if (cv_ispair j)
        (Pair (cv_mul i (cv_fst j)) (Num 0))
        (cv_mul i j))
End

Theorem cv_int_mul[cv_rep]:
  from_int (i * j) = cv_int_mul (from_int i) (from_int j)
Proof
  simp[cv_int_mul_def, from_int_def, cv_eq_def] >>
  namedCases_on `i` ["ni","ni",""] >> gvs[] >>
  namedCases_on `j` ["nj","nj",""] >> gvs[] >>
  gvs[INT_MUL_CALCULATE]
QED

Definition cv_int_mod_def:
  cv_int_mod i j = cv_int_add i (cv_int_neg (cv_int_mul (cv_int_div i j) j))
End

Definition total_int_mod_def:
  total_int_mod i j = if j = 0 then i else int_mod i j
End

Definition cv_total_int_mod_def:
  cv_total_int_mod i j = cv_if (cv_eq j (Num 0)) i (cv_int_mod i j)
End

Theorem cv_int_mod[cv_rep]:
  j <> 0 ==>
  from_int (int_mod i j) = cv_int_mod (from_int i) (from_int j)
Proof
  strip_tac >> simp[cv_int_mod_def] >>
  simp[GSYM cv_int_div, GSYM cv_int_mul, GSYM cv_int_sub] >>
  simp[Once int_mod]
QED

Theorem cv_total_int_mod[cv_rep]:
  from_int (total_int_mod i j) = cv_total_int_mod (from_int i) (from_int j)
Proof
  simp[total_int_mod_def, cv_total_int_mod_def] >>
  Cases_on `j = 0` >> gvs[] >- simp[from_int_def] >>
  rw[GSYM cv_int_mod] >> Cases_on `j` >> gvs[from_int_def]
QED

(*----------------------------------------------------------*
   rat
 *----------------------------------------------------------*)

Theorem cv_rat_of_int[cv_rep]:
  from_rat (rat_of_int i) = Pair (from_int i) (Num 1)
Proof
  rw[from_rat_def]
QED

Definition cv_rat_neg_def:
  cv_rat_neg r = Pair (cv_int_neg (cv_fst r)) (cv_snd r)
End

Theorem cv_rat_neg[cv_rep]:
  from_rat (-r) = cv_rat_neg (from_rat r)
Proof
  simp[from_rat_def, cv_rat_neg_def, cv_neg_int]
QED

Definition cv_rat_reciprocal_def:
  cv_rat_reciprocal r =
    cv_if (cv_int_lt (cv_fst r) (Num 0))
      (Pair (Pair (cv_snd r) (Num 0)) (cv_fst (cv_fst r)))
      (Pair (cv_snd r) (cv_fst r))
End

Theorem cv_rat_reciprocal[cv_rep]:
  r <> 0 ==> from_rat (rat_minv r) = cv_rat_reciprocal (from_rat r)
Proof
  rw[] >> simp[RAT_MINV_RATND] >> simp[cv_rat_reciprocal_def] >>
  `Num 0 = from_int 0` by gvs[from_int_def] >> simp[] >> pop_assum kall_tac >>
  reverse $ rw[] >> gvs[c2b_def] >> pop_assum mp_tac >>
  simp[Once from_rat_def, GSYM cv_int_lt] >>
  strip_tac >> gvs[] >> Cases_on `r < 0` >> gvs[]
  >- (
    `rat_sgn r = 1` by (CCONTR_TAC >> gvs[RAT_LEQ_LES, RAT_LEQ_ANTISYM]) >>
    `rat_of_int (ABS (RATN r)) = &Num (RATN r)`
      by (Cases_on `RATN r` >> gvs[]) >>
    simp[from_rat_def] >>
    qspecl_then [`int_of_num $ RATD r`,`Num (RATN r)`]
      mp_tac $ GEN_ALL RATND_suff_eq >>
    simp[Once gcdTheory.GCD_SYM] >> strip_tac >> simp[from_int_def]
    )
  >- (
    `rat_sgn r = -1` by gvs[] >> simp[] >>
    simp[rat_of_int_ainv, from_rat_def, from_int_def] >>
    DEP_REWRITE_TAC[RAT_LDIV_LES_POS] >> simp[] >> conj_tac
    >- (
      `0 = rat_of_int 0` by gvs[] >> pop_assum SUBST1_TAC >>
      rewrite_tac[rat_of_int_LT] >> simp[]
      ) >>
    simp[RAT_MUL_NUM_CALCULATE] >>
    simp[GSYM RAT_DIV_AINV, Num_neg] >>
    `rat_of_int (ABS (RATN r)) = &Num (RATN r)`
      by (Cases_on `RATN r` >> gvs[]) >>
    qspecl_then [`int_of_num $ RATD r`,`Num (RATN r)`]
      mp_tac $ GEN_ALL RATND_suff_eq >>
    simp[Once gcdTheory.GCD_SYM]
    )
QED

Definition cv_rat_norm_def:
  cv_rat_norm r =
    let d = cv_gcd (cv_abs (cv_fst r)) (cv_snd r) in
    cv_if (cv_lt d (Num 2))
      r
      (Pair (cv_total_int_div (cv_fst r) d) (cv_div (cv_snd r) d))
End

Theorem cv_rat_norm_div_gcd:
  (λ(x,y). Pair (from_int x) (Num y)) (div_gcd a b) =
  cv_rat_norm (Pair (from_int a) (Num b))
Proof
  simp[div_gcd_def, cv_rat_norm_def] >>
  simp[GSYM cv_Num, GSYM cv_gcd_thm, c2b_def] >>
  ntac 3 $ simp[Once COND_RAND] >> simp[COND_RATOR] >>
  `Num (gcd (Num a) b) = from_int (&(gcd (Num a) b))` by simp[from_int_def] >>
  simp[GSYM cv_total_int_div] >>
  simp[wordsTheory.NUMERAL_LESS_THM] >>
  Cases_on `a = 0 /\ b = 0 \/ gcd (Num a) b = 1` >> gvs[] >>
  IF_CASES_TAC >> gvs[] >> simp[total_int_div_def] >> IF_CASES_TAC >> gvs[]
QED

Theorem from_rat_eq_cv_rat_norm_suff[local]:
  r = rat_of_int n / &d /\ d <> 0 /\
  from_int n = x /\
  Num d = y
  ==> from_rat r = cv_rat_norm (Pair x y)
Proof
  rw[] >> simp[GSYM cv_rat_norm_div_gcd] >>
  pairarg_tac >> gvs[from_rat_def] >>
  drule_all div_gcd_correct >> rw[]
QED

Definition cv_rat_add_def:
  cv_rat_add r1 r2 =
    cv_rat_norm $ Pair
      (cv_int_add (cv_int_mul (cv_fst r1) (cv_snd r2))
                  (cv_int_mul (cv_fst r2) (cv_snd r1)))
      (cv_mul (cv_snd r1) (cv_snd r2))
End

Theorem cv_rat_add[cv_rep]:
  from_rat (r1 + r2) = cv_rat_add (from_rat r1) (from_rat r2)
Proof
  simp[cv_rat_add_def] >> irule from_rat_eq_cv_rat_norm_suff >>
  qexistsl [`RATD r1 * RATD r2`,`(RATN r1 * &RATD r2) + (RATN r2 * &RATD r1)`]>>
  simp[from_rat_def] >> rw[]
  >- (
    simp[cv_int_add] >> rpt MK_COMB_TAC >> simp[] >>
    simp[cv_int_mul] >> rpt MK_COMB_TAC >> simp[from_int_def]
    ) >>
  qspecl_then [`&RATD r1`,`rat_of_int $ RATN r1`,`&RATD r2`,
               `rat_of_int $ RATN r2`]
    mp_tac $ GEN_ALL $ GSYM RAT_DIVDIV_ADD >> simp[] >>
  once_rewrite_tac[GSYM rat_of_int_of_num] >>
  rewrite_tac[rat_of_int_MUL, rat_of_int_ADD, INT_MUL_CALCULATE] >> simp[]
QED

Theorem cv_rat_sub[cv_rep]:
  from_rat (r1 - r2) = cv_rat_add (from_rat r1) (cv_rat_neg (from_rat r2))
Proof
  simp[RAT_SUB_ADDAINV, GSYM cv_rat_neg, GSYM cv_rat_add]
QED

Definition cv_rat_mul_def:
  cv_rat_mul r1 r2 =
    cv_rat_norm $ Pair
      (cv_int_mul (cv_fst r1) (cv_fst r2))
      (cv_mul (cv_snd r1) (cv_snd r2))
End

Theorem cv_rat_mul[cv_rep]:
  from_rat (r1 * r2) = cv_rat_mul (from_rat r1) (from_rat r2)
Proof
  simp[cv_rat_mul_def] >> irule from_rat_eq_cv_rat_norm_suff >>
  qexistsl [`RATD r1 * RATD r2`,`RATN r1 * RATN r2`] >>
  simp[from_rat_def, cv_int_mul] >>
  qspecl_then [`&RATD r2`,`rat_of_int $ RATN r2`,`&RATD r1`,
               `rat_of_int $ RATN r1`]
    mp_tac $ GEN_ALL $ GSYM RAT_DIVDIV_MUL >>
  simp[rat_of_int_MUL, RAT_MUL_NUM_CALCULATE]
QED

Theorem cv_rat_div[cv_rep]:
  r2 <> 0 ==> from_rat (r1 / r2) =
            cv_rat_mul (from_rat r1) (cv_rat_reciprocal (from_rat r2))
Proof
  simp[RAT_DIV_MULMINV, GSYM cv_rat_reciprocal, GSYM cv_rat_mul]
QED

Definition cv_rat_lt_def:
  cv_rat_lt r1 r2 =
    cv_int_lt (cv_int_mul (cv_fst r1) (cv_snd r2))
              (cv_int_mul (cv_fst r2) (cv_snd r1))
End

Theorem cv_rat_lt[cv_rep]:
  b2c (r1 < r2) = cv_rat_lt (from_rat r1) (from_rat r2)
Proof
  rw[cv_rat_lt_def, from_rat_def] >>
  `!n. Num n = from_int (&n)` by simp[from_int_def] >>
  simp[] >> pop_assum kall_tac >>
  simp[GSYM cv_int_mul, GSYM cv_int_lt] >> AP_TERM_TAC >>
  qspec_then `r1` mp_tac $ GEN_ALL RATN_RATD_EQ_THM >>
  disch_then $ rewrite_tac o single o Once >>
  qspec_then `r2` mp_tac $ GEN_ALL RATN_RATD_EQ_THM >>
  disch_then $ rewrite_tac o single o Once >>
  `0 < RATD r1` by gvs[] >> `0 < RATD r2` by gvs[] >>
  rename1 `rat_of_int n1 / &d1 < rat_of_int n2 / &d2` >>
  simp[RAT_LDIV_LES_POS, RDIV_MUL_OUT, RAT_RDIV_LES_POS] >>
  once_rewrite_tac[GSYM rat_of_int_of_num] >> rewrite_tac[rat_of_int_MUL] >>
  simp[AC INT_MUL_ASSOC INT_MUL_COMM]
QED

Theorem cv_rat_le[cv_rep]:
  b2c (r1 <= r2) = cv_if (cv_rat_lt (from_rat r2) (from_rat r1))
                        (Num 0) (Num 1)
Proof
  simp[GSYM RAT_LEQ_LES, GSYM cv_rat_lt] >> Cases_on `r2 < r1` >> gvs[]
QED

Theorem cv_rat_gt[cv_rep]:
  b2c (r1 > r2) = cv_rat_lt (from_rat r2) (from_rat r1)
Proof
  simp[rat_gre_def, GSYM cv_rat_lt]
QED

Theorem cv_rat_ge[cv_rep]:
  b2c (r1 >= r2) = cv_if (cv_rat_lt (from_rat r1) (from_rat r2))
                        (Num 0) (Num 1)
Proof
  simp[rat_geq_def, GSYM RAT_LEQ_LES, GSYM cv_rat_lt] >>
  Cases_on `r1 < r2` >> gvs[]
QED

(*----------------------------------------------------------*
   char
 *----------------------------------------------------------*)

Theorem cv_chr_thm[cv_rep]:
  n < 256 ==> from_char (CHR n) = Num n
Proof
  gvs [from_char_def]
QED

Theorem cv_ord_thm[cv_rep]:
  Num (ORD c) = from_char c
Proof
  gvs [from_char_def]
QED

Theorem cv_rep_char_lt[cv_rep]:
  b2c (n < m) = cv_lt (from_char n) (from_char m)
Proof
  fs [cv_rep_def] \\ rw [from_char_def,stringTheory.char_lt_def]
QED

Theorem cv_rep_char_le[cv_rep]:
  b2c (n <= m) = cv_sub (Num 1) (cv_lt (from_char m) (from_char n))
Proof
  fs [cv_rep_def] \\ rw [from_char_def,stringTheory.char_le_def]
QED

Theorem cv_rep_char_gt[cv_rep]:
  b2c (n > m) = cv_lt (from_char m) (from_char n)
Proof
  fs [cv_rep_def] \\ rw [from_char_def,stringTheory.char_gt_def]
QED

Theorem cv_rep_char_ge[cv_rep]:
  b2c (n >= m) = cv_sub (Num 1) (cv_lt (from_char n) (from_char m))
Proof
  fs [cv_rep_def] \\ rw [from_char_def,stringTheory.char_ge_def]
QED

(*----------------------------------------------------------*
   if, let, arb, =
 *----------------------------------------------------------*)

Theorem cv_rep_if[cv_rep]:
  cv_rep p1 c1 b2c b /\
  cv_rep p2 c2 f t /\
  cv_rep p3 c3 f e ==>
  cv_rep (p1 /\ (b ==> p2) /\ (~b ==> p3))
         (cv_if c1 c2 c3) f (if b then t else e)
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs []
QED

Theorem cv_rep_let[cv_rep]:
  cv_rep p1 c1 (a:'a->cv) x /\
  (!v. cv_rep (p2 v) (c2 (a v)) (b:'b->cv) (y v)) ==>
  cv_rep (p1 /\ !v. v = x ==> p2 v) (LET c2 c1) b (LET y x)
Proof
  fs [cv_rep_def]
QED

Theorem cv_rep_arb[cv_rep]:
  F ==> f ARB = Num 0
Proof
  fs []
QED

Theorem cv_rep_eq[cv_rep]:
  cv_rep p1 c1 f x /\
  cv_rep p2 c2 f y /\
  from_to f t ==>
  cv_rep (p1 /\ p2) (cv_eq c1 c2) b2c (x = y)
Proof
  fs [cv_rep_def,cv_eq_def]
  \\ Cases_on ‘x = y’ \\ fs []
  \\ rw [] \\ gvs []
  \\ fs [from_to_def]
  \\ metis_tac []
QED

(*----------------------------------------------------------*
   word conversions
 *----------------------------------------------------------*)

Theorem cv_rep_word_w2n[cv_rep]:
  Num (w2n w) = from_word (w :'a word)
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def]
QED

Theorem cv_rep_word_n2w[cv_rep]:
  from_word (n2w n : 'a word) = (cv_mod (Num n) (Num (2 ** dimindex (:'a))))
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def,dimword_def]
QED

Theorem cv_rep_word_w2w[cv_rep]:
  from_word ((w2w (w:'a word)) : 'b word)
  =
  if dimindex (:'a) <= dimindex (:'b) then from_word w else
    cv_mod (from_word w) (Num (2 ** dimindex (:'b)))
Proof
  fs [cv_rep_def] \\ rw []
  \\ gvs [from_word_def,GSYM dimword_def,w2w_def]
  \\ irule LESS_LESS_EQ_TRANS
  \\ irule_at Any w2n_lt
  \\ gvs [dimword_def]
QED

Theorem cv_inline_word_sw2sw[cv_inline]:
 sw2sw (w : 'a word) =
  let v = w
  in
    (if word_msb v then -1w << dimindex (:'a) else 0w) + w2w v : 'b word
Proof
  rw[sw2sw_w2w_add]
QED

Theorem cv_rep_dimindex[cv_rep]:
  Num (dimindex (:'a)) = Num (dimindex (:'a))
Proof
  simp[]
QED

Theorem cv_inline_w2i[cv_inline]:
  w2i w = let v = w in if word_msb v then -&w2n (-v) else &w2n v
Proof
  simp[w2i_def]
QED

Definition v2n_custom_def:
  v2n_custom acc [] = acc /\
  v2n_custom acc (T::rest) = v2n_custom (2 * acc + 1n) rest /\
  v2n_custom acc (F::rest) = v2n_custom (2 * acc) rest
End

Theorem v2n_custom_thm:
  v2n_custom 0 = v2n
Proof
  qsuff_tac `!acc l. v2n_custom acc l = v2n l + acc * (2 ** LENGTH l)`
  >- rw[FUN_EQ_THM] >>
  recInduct v2n_custom_ind >> rw[v2n_custom_def, v2n] >>
  simp[RIGHT_ADD_DISTRIB, EXP]
QED

Theorem cv_inline_v2n[cv_inline] = GSYM v2n_custom_thm;

Theorem cv_inline_v2w[cv_inline] =
  REWRITE_RULE [GSYM v2n_custom_thm] $ GSYM n2w_v2n;

Theorem cv_inline_w2v[cv_inline]:
  w2v (w:'a word) = let d = dimindex (:'a) in
                      GENLIST (λi. word_bit (d - 1 - i) w) d
Proof
  simp[w2v_def, GENLIST_FUN_EQ, word_bit_def]
QED

(*----------------------------------------------------------*
   word arithmetic
 *----------------------------------------------------------*)

Theorem cv_rep_word_add[cv_rep]:
  from_word (w1 + w2)
  =
  cv_mod (cv_add (from_word (w1 :'a word)) (from_word w2)) (Num (dimword (:'a)))
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def]
  \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ gvs [wordsTheory.word_add_n2w]
QED

Definition cv_word_sub_def:
  cv_word_sub x y d =
    cv_if (cv_lt x y)
      (cv_sub (cv_add x d) y)
      (cv_sub x y)
End

Theorem cv_rep_word_sub[cv_rep]:
  from_word (w1 - w2 :'a word)
  =
  cv_word_sub (from_word w1) (from_word w2) (Num (dimword (:'a)))
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def,cv_word_sub_def]
  \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ gvs []
  \\ reverse $ Cases_on ‘n < n'’ \\ gvs []
  >- gvs [arithmeticTheory.NOT_LESS,GSYM wordsTheory.n2w_sub]
  \\ gvs [wordsTheory.word_sub_def,wordsTheory.word_2comp_n2w]
  \\ gvs [wordsTheory.word_add_n2w]
QED

Theorem cv_rep_word_neg[cv_rep]:
  from_word (- w1 :'a word)
  =
  cv_word_sub (Num 0) (from_word w1) (Num (dimword (:'a)))
Proof
  rewrite_tac [GSYM wordsTheory.WORD_SUB_LZERO,cv_rep_word_sub]
  \\ fs [from_word_def]
QED

Theorem cv_rep_word_mul[cv_rep]:
  from_word (w1 * w2 :'a word)
  =
  cv_mod (cv_mul (from_word w1) (from_word w2)) (Num (dimword (:'a)))
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def]
  \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ gvs [wordsTheory.word_mul_n2w]
QED

Theorem cv_rep_word_div[cv_rep]:
  from_word (word_div w1 w2)
  =
  cv_div (from_word w1) (from_word w2)
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def]
  \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ gvs [word_div_def]
  \\ rename [‘n DIV m’] \\ Cases_on ‘m’ \\ fs []
  \\ gvs [DIV_LT_X] \\ gvs [MULT_CLAUSES]
QED

Theorem cv_rep_word_mod[cv_rep]:
  from_word (word_mod w1 w2)
  =
  cv_mod (from_word w1) (from_word w2)
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def]
  \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ gvs [word_mod_def]
  \\ rename [‘n MOD m’] \\ Cases_on ‘m’ \\ fs []
  \\ irule LESS_EQ_LESS_TRANS
  \\ last_x_assum $ irule_at Any
  \\ irule arithmeticTheory.MOD_LESS_EQ \\ fs []
QED

Theorem cv_inline_word_log2[cv_inline] = word_log2_def;

(*----------------------------------------------------------*
   word_msb, unit_max, word shifts
 *----------------------------------------------------------*)

Theorem cv_rep_word_msb[cv_rep]:
  b2c (word_msb w)
  =
  cv_div (from_word (w :'a word)) (Num (2 ** (dimindex (:'a) - 1)))
Proof
  rw [Once EQ_SYM_EQ] \\ gvs [from_word_def]
  \\ Cases_on ‘w’ \\ gvs [wordsTheory.word_msb_def]
  \\ gvs [wordsTheory.n2w_def,fcpTheory.FCP_BETA,bitTheory.BIT_def,
          bitTheory.BITS_THM,wordsTheory.dimword_def]
  \\ ‘0 < dimindex (:'a)’ by fs [fcpTheory.DIMINDEX_GT_0]
  \\ Cases_on ‘dimindex (:'a)’ \\ gvs []
  \\ rename [‘SUC l’]
  \\ ‘0 < 2:num’ by fs []
  \\ drule arithmeticTheory.DIVISION
  \\ disch_then $ qspec_then ‘n DIV (2 ** l)’
       (strip_assume_tac o ONCE_REWRITE_RULE [CONJ_COMM])
  \\ pop_assum (fn th => simp [Once th])
  \\ simp [arithmeticTheory.DIV_DIV_DIV_MULT]
  \\ ‘n DIV (2 * 2 ** l) = 0’ by gvs [DIV_EQ_X,GSYM EXP]
  \\ asm_rewrite_tac [] \\ simp []
  \\ drule (DECIDE “n < 2 ==> n = 0 \/ n = 1:num”)
  \\ strip_tac \\ gvs []
QED

Theorem cv_rep_word_uint_max[cv_rep]:
  from_word (UINT_MAXw:'a word)
  =
  Num (2 ** dimindex (:'a) - 1)
Proof
  rw [cv_rep_def,from_word_def] \\ EVAL_TAC
  \\ gvs [w2n_n2w,dimword_def]
QED

Theorem cv_rep_word_lsl:
  from_word (word_lsl (w:'a word) n)
  =
  cv_mod (cv_mul (from_word w) (cv_exp (Num 2) (Num n)))
         (Num (2 ** dimindex (:'a)))
Proof
  gvs [cv_rep_def] \\ rw [] \\ gvs []
  \\ gvs [from_word_def,cv_exp_def]
  \\ Cases_on ‘w’ \\ gvs [word_lsl_n2w]
  \\ rw [] \\ gvs [dimword_def]
  \\ ‘0n < 2 ** dimindex (:'a)’ by gvs []
  \\ once_rewrite_tac [GSYM MOD_TIMES2]
  \\ qsuff_tac ‘2 ** n MOD 2 ** dimindex (:'a) = 0’ \\ gvs []
  \\ ‘dimindex (:'a) <= n’ by fs []
  \\ gvs [LESS_EQ_EXISTS,EXP_ADD]
QED

Theorem cv_rep_word_lsl_bounded[cv_rep]:
  from_word (word_lsl (w:'a word) n) =
  cv_if (cv_lt (Num n) (Num (dimindex (:'a))))
    (cv_mod (cv_mul (from_word w) (cv_exp (Num 2) (Num n)))
            (Num (2 ** dimindex (:'a))))
    (Num 0)
Proof
  Cases_on ‘n < dimindex (:'a)’
  >- simp [cv_rep_word_lsl]
  \\ ‘word_lsl w n = 0w’ by (irule LSL_LIMIT \\ simp [])
  \\ simp [from_word_def]
QED

Theorem cv_rep_word_lsr[cv_rep]:
  from_word (word_lsr (w:'a word) n)
  =
  let k = Num n in
  cv_if (cv_lt k (Num (dimindex (:'a))))
    (cv_div (from_word w) (cv_exp (Num 2) k))
    (Num 0)
Proof
  gvs [cv_rep_def] \\ rw [] \\ gvs []
  >- gvs [from_word_def,cv_exp_def,w2n_lsr]
  \\ gvs[from_word_def]
  \\ irule LSR_LIMIT
  \\ pop_assum mp_tac \\ rw[]
QED

Theorem word_asr_add[cv_inline]:
  w >> n =
  let x = w in
  if word_msb (x :'a word) then
    (dimindex (:'a) - 1 '' dimindex (:'a) - n) UINT_MAXw + (x >>> n)
  else x >>> n
Proof
  simp []
  \\ dep_rewrite.DEP_REWRITE_TAC [WORD_ADD_OR]
  \\ conj_tac >-
   (gvs [fcpTheory.CART_EQ,word_and_def,word_bits_def,
          wordsTheory.word_0,fcpTheory.FCP_BETA,word_slice_def]
    \\ rpt strip_tac \\ CCONTR_TAC \\ gvs [word_T,word_lsr_def]
    \\ gvs [fcpTheory.FCP_BETA])
  \\ rw [word_asr]
QED

Theorem cv_inline_word_ror[cv_inline]:
  !r a. (a : 'a word) #>> r =
    let a = a;
        d = dimindex (:'a);
        r = r MOD d
    in a << (d - r) || a >>> r
Proof
  rw[word_ror_alt]
QED

(*----------------------------------------------------------*
   word comparisons (unsigned and signed)
 *----------------------------------------------------------*)

Theorem cv_word_lo_thm[cv_rep]:
  b2c (word_lo w1 w2) = cv_lt (from_word w1) (from_word w2)
Proof
  fs [from_word_def] \\ rw [WORD_LO]
QED

Theorem cv_word_hi_thm[cv_rep]:
  b2c (word_hi w2 w1) = cv_lt (from_word w1) (from_word w2)
Proof
  fs [from_word_def] \\ rw [WORD_HI]
QED

Theorem cv_word_hs_thm[cv_rep]:
  b2c (word_hs w1 w2) = cv_sub (Num 1) (cv_lt (from_word w1) (from_word w2))
Proof
  simp [GSYM cv_word_hi_thm,GSYM cv_rep_not,WORD_HS,WORD_HI,
        GREATER_EQ,GREATER_DEF,NOT_LESS]
QED

Theorem cv_word_ls_thm[cv_rep]:
  b2c (word_ls w1 w2) = cv_sub (Num 1) (cv_lt (from_word w2) (from_word w1))
Proof
  simp [GSYM cv_word_hi_thm,GSYM cv_rep_not]
  \\ rw [WORD_HI,WORD_LS,NOT_LESS,arithmeticTheory.GREATER_DEF]
QED

Definition cv_word_lt_def:
  cv_word_lt w1 w2 msb1 msb2 =
    cv_if (cv_eq msb1 msb2)
          (cv_lt w1 w2)
          (cv_if msb1 (Num 1) (cv_sub (Num 1) msb2))
End

Theorem cv_word_lt_thm[cv_rep]:
  b2c (word_lt w1 w2)
  =
  cv_word_lt (from_word w1) (from_word (w2:'a word))
             (cv_div (from_word w1) (Num (2 ** (dimindex (:'a) - 1))))
             (cv_div (from_word w2) (Num (2 ** (dimindex (:'a) - 1))))
Proof
  rewrite_tac [GSYM cv_rep_word_msb] \\ simp [Once EQ_SYM_EQ]
  \\ gvs [cv_word_lt_def]
  \\ ‘!b1 b2. (c2b (cv_eq (b2c b1) (b2c b2)) ⇔ b1 = b2) ∧ c2b (b2c b1) = b1’ by
    (Cases \\ Cases \\ gvs [])
  \\ simp [GSYM cv_word_lo_thm,GSYM cv_rep_not,wordsTheory.WORD_LT,WORD_LO]
  \\ rw [] \\ gvs []
QED

Theorem cv_word_gt_thm[cv_rep]:
  b2c (word_gt w2 w1)
  =
  cv_word_lt (from_word w1) (from_word (w2:'a word))
             (cv_div (from_word w1) (Num (2 ** (dimindex (:'a) - 1))))
             (cv_div (from_word w2) (Num (2 ** (dimindex (:'a) - 1))))
Proof
  rewrite_tac [wordsTheory.WORD_GREATER,cv_word_lt_thm]
QED

Theorem cv_word_le_thm[cv_rep]:
  b2c (word_le w2 w1)
  =
  cv_sub (Num 1)
         (cv_word_lt (from_word w1) (from_word (w2:'a word))
                     (cv_div (from_word w1) (Num (2 ** (dimindex (:'a) - 1))))
                     (cv_div (from_word w2) (Num (2 ** (dimindex (:'a) - 1)))))
Proof
  rewrite_tac [GSYM cv_word_lt_thm,GSYM cv_rep_not,WORD_NOT_LESS]
QED

Theorem cv_word_ge_thm[cv_rep]:
  b2c (word_ge w1 w2)
  =
  cv_sub (Num 1)
         (cv_word_lt (from_word w1) (from_word (w2:'a word))
                     (cv_div (from_word w1) (Num (2 ** (dimindex (:'a) - 1))))
                     (cv_div (from_word w2) (Num (2 ** (dimindex (:'a) - 1)))))
Proof
  rewrite_tac [cv_word_le_thm,wordsTheory.WORD_GREATER_EQ]
QED

(*----------------------------------------------------------*
   word bits, slice, extract, concat
 *----------------------------------------------------------*)

Theorem cv_word_bit_thm[cv_rep]:
  b2c (word_bit b w) =
    cv_mod (cv_div (from_word w) (cv_exp (Num 2) (Num b))) (Num 2)
Proof
  Cases_on `w` >> simp[word_bit_n2w] >>
  simp[GSYM cv_rep_exp, from_word_def] >>
  simp[bitTheory.BIT_DEF] >>
  simp[LE_LT1] >> `dimindex (:'a) <> 0` by gvs[] >> simp[] >>
  Cases_on `b < dimindex (:'a)` >> gvs[]
  >- (
    simp[oneline b2c_def] >> rw[] >> gvs[] >>
    qspecl_then [`n DIV 2 ** b`,`2`] assume_tac MOD_LESS >> simp[]
    ) >>
  gvs[dimword_def] >>
  qsuff_tac `n DIV 2 ** b = 0` >> gvs[] >>
  irule LESS_DIV_EQ_ZERO >> gvs[NOT_LESS] >>
  irule LESS_LESS_EQ_TRANS >> goal_assum drule >> simp[]
QED

Theorem MIN_lemma[local]:
  l <> 0 ==> MIN k (l - 1) + 1 = MIN (k+1) l
Proof
  rw [MIN_DEF] \\ gvs []
QED

Theorem cv_word_bits_thm[cv_rep]:
  from_word (word_bits h l (w:'a word))
  =
  cv_div (cv_mod (from_word w)
                 (cv_exp (Num 2) (cv_min (cv_add (Num h) (Num 1))
                                         (Num (dimindex (:'a))))))
         (cv_exp (Num 2) (Num l))
Proof
  simp [Once EQ_SYM_EQ]
  \\ ‘w = n2w (w2n w)’ by fs []
  \\ pop_assum (fn th => once_rewrite_tac [th])
  \\ rewrite_tac [word_bits_n2w,bitTheory.BITS_THM2,cv_add_def,GSYM cv_min_thm,
                  cv_exp_def,c2n_def]
  \\ gvs [from_word_def,ADD1,MIN_lemma,w2n_lt]
  \\ gvs [DIV_LT_X]
  \\ match_mp_tac LESS_EQ_LESS_TRANS
  \\ irule_at (Pos hd) arithmeticTheory.MOD_LESS_EQ
  \\ gvs []
  \\ match_mp_tac LESS_LESS_EQ_TRANS
  \\ irule_at (Pos hd) w2n_lt
  \\ gvs []
QED

Theorem cv_word_slice_thm[cv_rep]:
  from_word (word_slice h l (w:'a word))
  =
  cv_mod (cv_mul
    (cv_div (cv_mod (from_word w)
                    (cv_exp (Num 2)
                            (cv_min (cv_add (Num h) (Num 1))
                                    (Num (dimindex (:'a))))))
            (cv_exp (Num 2) (Num l)))
    (cv_exp (Num 2) (Num l))) (Num (dimword (:'a)))
Proof
  rewrite_tac [GSYM cv_word_bits_thm,wordsTheory.WORD_SLICE_THM]
  \\ rewrite_tac [cv_rep_word_lsl,cv_exp_def] \\ fs []
  \\ simp [from_word_def,dimword_def]
QED

Theorem cv_word_extract[cv_rep] =
  “from_word (word_extract h l (w:'a word) : 'b word)”
  |> SIMP_CONV std_ss [word_extract_def,cv_rep_word_w2w,cv_word_bits_thm];

Theorem word_join_add[local]:
  FINITE univ(:'a) /\ FINITE univ(:'b) ==>
  word_join (v:'a word) (w:'b word) =
  (w2w v << dimindex (:'b)) + w2w w
Proof
  simp [word_join_def]
  \\ once_rewrite_tac [EQ_SYM_EQ] \\ rw []
  \\ irule WORD_ADD_OR
  \\ gvs [fcpTheory.CART_EQ,word_and_def,fcpTheory.FCP_BETA,word_lsl_def,w2w]
  \\ gvs [fcpTheory.index_sum,wordsTheory.word_0,NOT_LESS]
  \\ metis_tac []
QED

Theorem cv_word_join_thm[cv_rep]:
  FINITE univ(:'a) /\ FINITE univ(:'b) ==>
  from_word (word_join (w1:'a word) (w2:'b word))
  =
  cv_add (cv_mul (from_word w1) (cv_exp (Num 2) (Num (dimindex (:'b)))))
         (from_word w2)
Proof
  simp [word_join_add, cv_rep_word_add, cv_rep_word_lsl, cv_rep_word_w2w]
  \\ gvs [fcpTheory.index_sum]
  \\ gvs [from_word_def,cv_add_def,cv_mod_def,cv_mul_def,cv_exp_def]
  \\ gvs [GSYM dimword_def]
  \\ ‘(dimword (:'b) * w2n w1) < 2 ** (dimindex (:'a) + dimindex (:'b))’ by
   (once_rewrite_tac [ADD_COMM]
    \\ rewrite_tac [EXP_ADD,dimword_def,LT_MULT_LCANCEL]
    \\ simp [GSYM dimword_def,w2n_lt])
  \\ rpt strip_tac \\ gvs []
  \\ qsuff_tac ‘(w2n w2 + dimword (:'b) * w2n w1) < dimword (:'a + 'b)’ >- fs []
  \\ simp [dimword_def] \\ gvs [fcpTheory.index_sum,EXP_ADD]
  \\ irule LESS_LESS_EQ_TRANS
  \\ rewrite_tac [GSYM dimword_def]
  \\ qexists_tac ‘SUC (w2n w1) * dimword (:'b)’
  \\ gvs [LE_MULT_RCANCEL] \\ gvs [DECIDE “SUC n <= k <=> n < k”, w2n_lt]
  \\ gvs [MULT_CLAUSES,w2n_lt]
QED

Theorem cv_word_concat_thm[cv_rep] =
  “from_word (((w1:'a word) @@ (w2:'b word)) :'c word)”
    |> REWRITE_CONV [word_concat_def,cv_rep_word_w2w,
                     UNDISCH cv_word_join_thm]
    |> DISCH_ALL
    |> SIMP_RULE std_ss [fcpTheory.index_sum];

(*----------------------------------------------------------*
   word or, and, xor
 *----------------------------------------------------------*)

val cv_and_chunk_body =
  let
    val x = “x:cv”
    val y = “y:cv”
    val cv_num = cvSyntax.mk_cv_num o numSyntax.term_of_int
    fun tree key leaf lo hi =
      if hi = lo + 1 then leaf lo else
        let
          val mid = (lo + hi) div 2
          val below = tree key leaf lo mid
          val above = tree key leaf mid hi
        in
          if aconv below above then below
          else cvSyntax.mk_cv_if
            (cvSyntax.mk_cv_lt (key, cv_num mid), below, above)
        end
    fun row 0 = cv_num 0
      | row 15 = x
      | row b = tree x
          (fn a => cv_num (Word.toInt (Word.andb (Word.fromInt a,
                                                  Word.fromInt b)))) 0 16
  in
    tree y row 0 16
  end

Definition cv_word_and_chunk_def[nocompute]:
  cv_word_and_chunk x y = ^cv_and_chunk_body
End

Definition cv_word_and_loop_def[nocompute]:
  cv_word_and_loop x y =
    cv_if (cv_lt (Num 0) x)
      (cv_add (cv_mul (Num 16)
                      (cv_word_and_loop (cv_div x (Num 16))
                                        (cv_div y (Num 16))))
              (cv_word_and_chunk (cv_mod x (Num 16)) (cv_mod y (Num 16))))
      (Num 0)
Termination
  WF_REL_TAC ‘measure (c2n o FST)’ \\ Cases \\ rw []
  \\ irule arithmeticTheory.DIV_LESS \\ simp []
End

Definition cv_word_and_def:
  cv_word_and x y =
    cv_if (cv_lt x y)
      (cv_word_and_loop x y)
      (cv_word_and_loop y x)
End

Definition cv_word_or_loop_def[nocompute]:
  cv_word_or_loop x y =
    cv_if (cv_lt (Num 0) x)
      (cv_sub (cv_add x y) (cv_word_and_loop x y))
      y
End

Definition cv_word_or_def:
  cv_word_or x y =
    cv_if (cv_lt x y)
      (cv_word_or_loop x y)
      (cv_word_or_loop y x)
End

Definition cv_word_xor_loop_def[nocompute]:
  cv_word_xor_loop x y =
    cv_if (cv_lt (Num 0) x)
      (cv_sub (cv_add x y) (cv_mul (Num 2) (cv_word_and_loop x y)))
      y
End

Definition cv_word_xor_def:
  cv_word_xor x y =
    cv_if (cv_lt x y)
      (cv_word_xor_loop x y)
      (cv_word_xor_loop y x)
End

Theorem BITWISE_ADD:
  !l k m n b.
    BITWISE (l + k) b m n =
    BITWISE l b m n +
    BITWISE k b (m DIV 2 ** l) (n DIV 2 ** l) * 2 ** l
Proof
  Induct_on ‘k’
  \\ fs [bitTheory.BITWISE_def,arithmeticTheory.ADD_CLAUSES]
  \\ rw []
  \\ rewrite_tac [arithmeticTheory.ADD_ASSOC,arithmeticTheory.EQ_ADD_RCANCEL]
  \\ simp_tac std_ss [AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]
  \\ simp_tac std_ss [AC arithmeticTheory.MULT_ASSOC arithmeticTheory.MULT_COMM]
  \\ simp_tac std_ss [arithmeticTheory.LEFT_ADD_DISTRIB]
  \\ simp_tac std_ss [AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]
  \\ simp_tac std_ss [AC arithmeticTheory.MULT_ASSOC arithmeticTheory.MULT_COMM]
  \\ simp [DECIDE “m + n = n + k <=> m = k:num”]
  \\ simp_tac std_ss [Once arithmeticTheory.MULT_COMM]
  \\ rewrite_tac [GSYM bitTheory.SBIT_MULT]
  \\ rewrite_tac [GSYM bitTheory.BIT_SHIFT_THM4]
QED

Theorem BITWISE:
  BITWISE 0 b m n = 0 /\
  BITWISE (SUC k) b m n =
  (if b (ODD m) (ODD n) then 1 else 0) + 2 * BITWISE k b (m DIV 2) (n DIV 2)
Proof
  rewrite_tac [DECIDE “SUC n = 1 + n”,BITWISE_ADD] \\ gvs []
  \\ rewrite_tac [DECIDE “1 = SUC 0”,bitTheory.BITWISE_def] \\ gvs []
  \\ gvs [bitTheory.SBIT_def,bitTheory.BIT0_ODD]
QED

Triviality cv_word_and_chunk_thm:
  !m. m < 16 ==> !n. n < 16 ==>
    cv_word_and_chunk (Num m) (Num n) = Num (BITWISE 4 $/\ m n)
Proof
  let
    fun bounded conv = REPEATC (numLib.BOUNDED_FORALL_CONV conv)
                       THENC REWRITE_CONV [boolTheory.FORALL_SIMP]
    val width = SYM (EVAL “SUC (SUC (SUC (SUC 0)))”)
    val bitwise4 = AP_TERM “\k. BITWISE k $/\ m n” width
                     |> CONV_RULE (BINOP_CONV BETA_CONV)
                     |> REWRITE_RULE [BITWISE]
    val eval = SIMP_CONV (srw_ss ()) [cv_word_and_chunk_def, bitwise4]
                 THENC EVAL
  in
    CONV_TAC (bounded (bounded eval))
  end
QED

Triviality BITWISE_AND_chunk:
  BITWISE (k + 4) $/\ m n =
  BITWISE 4 $/\ (m MOD 16) (n MOD 16) +
  16 * BITWISE k $/\ (m DIV 16) (n DIV 16)
Proof
  once_rewrite_tac [DECIDE “k + 4n = 4 + k”]
  \\ once_rewrite_tac [BITWISE_ADD]
  \\ simp [Q.SPEC ‘3’ bitTheory.BITWISE_BITS
             |> SIMP_RULE (srw_ss ()) [bitTheory.BITS_THM2],
           Once arithmeticTheory.MULT_COMM]
QED

Triviality cv_word_and_loop_chunks:
  !k m n. m < 2 ** (4 * k) /\ n < 2 ** (4 * k) ==>
    cv_word_and_loop (Num m) (Num n) = Num (BITWISE (4 * k) $/\ m n)
Proof
  Induct_on ‘k’
  >- simp [Once cv_word_and_loop_def, BITWISE, DECIDE “n < 1n <=> n = 0”]
  \\ rpt strip_tac
  \\ Cases_on ‘m = 0’ >- simp [Once cv_word_and_loop_def]
  \\ ‘4 * SUC k = 4 + 4 * k’ by decide_tac
  \\ ‘2 ** (4 * SUC k) = 2 ** (4 * k) * 16’ by
    simp [DECIDE “4 * SUC k = 4 * k + 4”, arithmeticTheory.EXP_ADD]
  \\ ‘m DIV 16 < 2 ** (4 * k) /\ n DIV 16 < 2 ** (4 * k)’ by
    fs [arithmeticTheory.DIV_LT_X]
  \\ simp [Once cv_word_and_loop_def, cv_word_and_chunk_thm,
           arithmeticTheory.MOD_LESS]
  \\ once_rewrite_tac [BITWISE_AND_chunk] \\ simp []
QED

Triviality BITWISE_AND_sums:
  !k m n. m < 2 ** k /\ n < 2 ** k ==>
    BITWISE k $\/ m n + BITWISE k $/\ m n = m + n /\
    BITWISE k (\a b. ~(a = b)) m n + 2 * BITWISE k $/\ m n = m + n
Proof
  Induct_on ‘k’ >- simp [BITWISE, DECIDE “n < 1n <=> n = 0”]
  \\ ntac 2 gen_tac \\ strip_tac
  \\ ‘m DIV 2 < 2 ** k /\ n DIV 2 < 2 ** k’ by
    fs [arithmeticTheory.DIV_LT_X, arithmeticTheory.EXP,
        Once arithmeticTheory.MULT_COMM]
  \\ qpat_x_assum ‘!m n. _’ (qspecl_then [‘m DIV 2’, ‘n DIV 2’] mp_tac)
  \\ impl_tac >- simp []
  \\ strip_tac
  \\ map_every (fn t => qspecl_then [‘1’, t] assume_tac
                         bitTheory.TWOEXP_DIVISION) [‘m’, ‘n’]
  \\ Cases_on ‘ODD m’ \\ Cases_on ‘ODD n’
  \\ gvs [BITWISE, bitTheory.ODD_MOD2_LEM, bitTheory.NOT_MOD2_LEM2]
  \\ decide_tac
QED

Theorem cv_word_and_loop_thm:
  !m n.
    m <= n /\ n < dimword (:'a) ==>
    cv_word_and_loop (Num m) (Num n) = Num (w2n (n2w m && n2w n :'a word))
Proof
  simp [wordsTheory.word_and_n2w, wordsTheory.dimword_def,
        bitTheory.BITWISE_LT_2EXP]
  \\ Q.SPEC_TAC (‘dimindex (:'a)’, ‘l’)
  \\ rpt strip_tac
  \\ ‘m < 2 ** l’ by decide_tac
  \\ ‘2 ** l <= 2 ** (4 * l)’ by
    simp [arithmeticTheory.EXP_BASE_LE_MONO, DECIDE “n <= 4n * n”]
  \\ ‘m DIV 2 ** l = 0 /\ n DIV 2 ** l = 0’ by
    simp [arithmeticTheory.DIV_EQ_X, bitTheory.ZERO_LT_TWOEXP]
  \\ ‘BITWISE (4 * l) $/\ m n = BITWISE l $/\ m n’ by
    (‘l + (4 * l - l) = 4 * l’ by decide_tac
     \\ qspecl_then [‘l’, ‘4 * l - l’, ‘m’, ‘n’, ‘$/\’] mp_tac BITWISE_ADD
     \\ simp [])
  \\ ‘m < 2 ** (4 * l) /\ n < 2 ** (4 * l)’ by
    (conj_tac \\ irule arithmeticTheory.LESS_LESS_EQ_TRANS
     \\ qexists_tac ‘2 ** l’ \\ simp [])
  \\ qspecl_then [‘l’, ‘m’, ‘n’] mp_tac cv_word_and_loop_chunks
  \\ simp []
QED

Theorem cv_word_or_loop_thm:
  !m n.
    m <= n /\ n < dimword (:'a) ==>
    cv_word_or_loop (Num m) (Num n) = Num (w2n (n2w m || n2w n :'a word))
Proof
  rpt strip_tac
  \\ Cases_on ‘m = 0’ >- simp [cv_word_or_loop_def, WORD_OR_CLAUSES]
  \\ drule_all_then assume_tac cv_word_and_loop_thm
  \\ ‘m < 2 ** dimindex (:'a) /\ n < 2 ** dimindex (:'a)’ by
    fs [wordsTheory.dimword_def, arithmeticTheory.LESS_EQ_LESS_TRANS]
  \\ qspecl_then [‘dimindex (:'a)’, ‘m’, ‘n’] mp_tac BITWISE_AND_sums
  \\ simp [cv_word_or_loop_def, wordsTheory.word_and_n2w,
           wordsTheory.word_or_n2w, wordsTheory.dimword_def,
           bitTheory.BITWISE_LT_2EXP]
  \\ decide_tac
QED

Theorem cv_word_xor_loop_thm:
  !m n.
    m <= n /\ n < dimword (:'a) ==>
    cv_word_xor_loop (Num m) (Num n) =
    Num (w2n (word_xor (n2w m) (n2w n) :'a word))
Proof
  rpt strip_tac
  \\ Cases_on ‘m = 0’ >- simp [cv_word_xor_loop_def, WORD_XOR_CLAUSES]
  \\ drule_all_then assume_tac cv_word_and_loop_thm
  \\ ‘m < 2 ** dimindex (:'a) /\ n < 2 ** dimindex (:'a)’ by
    fs [wordsTheory.dimword_def, arithmeticTheory.LESS_EQ_LESS_TRANS]
  \\ qspecl_then [‘dimindex (:'a)’, ‘m’, ‘n’] mp_tac BITWISE_AND_sums
  \\ simp [cv_word_xor_loop_def, wordsTheory.word_and_n2w,
           wordsTheory.word_xor_n2w, wordsTheory.dimword_def,
           bitTheory.BITWISE_LT_2EXP]
  \\ decide_tac
QED

Theorem cv_rep_word_and[cv_rep]:
  from_word (w1 && w2)
  =
  cv_word_and (from_word w1) (from_word w2)
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def]
  \\ rw [cv_word_and_def]
  \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ gvs []
  \\ Cases_on ‘n < n'’ \\ gvs []
  >-
   (‘n <= n'’ by fs [] \\ pop_assum mp_tac \\ pop_assum kall_tac \\ rw []
    \\ drule_all cv_word_and_loop_thm
    \\ strip_tac \\ gvs [])
  \\ gvs [arithmeticTheory.NOT_LESS]
  \\ drule_all cv_word_and_loop_thm
  \\ strip_tac \\ gvs []
  \\ simp [Once wordsTheory.WORD_AND_COMM]
QED

Theorem cv_rep_word_or[cv_rep]:
  from_word (w1 || w2)
  =
  cv_word_or (from_word w1) (from_word w2)
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def]
  \\ rw [cv_word_or_def]
  \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ gvs []
  \\ Cases_on ‘n < n'’ \\ gvs []
  >-
   (‘n <= n'’ by fs [] \\ pop_assum mp_tac \\ pop_assum kall_tac \\ rw []
    \\ drule_all cv_word_or_loop_thm
    \\ strip_tac \\ gvs [])
  \\ gvs [arithmeticTheory.NOT_LESS]
  \\ drule_all cv_word_or_loop_thm
  \\ strip_tac \\ gvs []
  \\ simp [Once wordsTheory.WORD_OR_COMM]
QED

Theorem cv_rep_word_xor[cv_rep]:
  from_word (word_xor w1 w2)
  =
  cv_word_xor (from_word w1) (from_word w2)
Proof
  fs [cv_rep_def] \\ rw [] \\ gvs [from_word_def]
  \\ rw [cv_word_xor_def]
  \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ gvs []
  \\ Cases_on ‘n < n'’ \\ gvs []
  >-
   (‘n <= n'’ by fs [] \\ pop_assum mp_tac \\ pop_assum kall_tac \\ rw []
    \\ drule_all cv_word_xor_loop_thm
    \\ strip_tac \\ gvs [])
  \\ gvs [arithmeticTheory.NOT_LESS]
  \\ drule_all cv_word_xor_loop_thm
  \\ strip_tac \\ gvs []
  \\ simp [Once wordsTheory.WORD_XOR_COMM]
QED

Theorem cv_rep_word_not[cv_rep]:
  from_word (~ w :'a word)
  =
  cv_word_xor (from_word w) (Num (2 ** dimindex (:'a) - 1))
Proof
  ‘~w = w ?? UINT_MAXw’ by fs [WORD_XOR_CLAUSES]
  \\ asm_rewrite_tac [cv_rep_word_xor, cv_rep_word_uint_max]
QED
