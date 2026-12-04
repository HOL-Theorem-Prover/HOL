Theory int_bitwise
Ancestors
  integer arithmetic bit list
Libs
  intLib

Definition int_not_def:
  int_not i = 0 - i - 1
End

Theorem int_not_not:
  ∀i. int_not (int_not i) = i
Proof
  srw_tac [] [int_not_def] \\ fs [] \\ intLib.COOPER_TAC
QED

Definition int_bit_def:
  int_bit b (i:int) =
    if i < 0 then ~(BIT b (Num (int_not i))) else BIT b (Num i)
End

Theorem int_bit_not:
    !b i. int_bit b (int_not i) = ~(int_bit b i)
Proof
  srw_tac [] [int_bit_def,int_not_not]
  \\ fs [int_not_def] \\ ‘F’ by intLib.COOPER_TAC
QED

Definition bits_of_num_def:
  bits_of_num (n:num) =
    if n = 0 then []
    else ODD n :: bits_of_num (n DIV 2)
End

Definition bits_of_int_def:
  bits_of_int i =
    if i < 0 then
      (MAP (~) (bits_of_num (Num (int_not i))),T)
    else
      (bits_of_num (Num i), F)
End

Definition num_of_bits_def:
  (num_of_bits [] = 0:num) ∧
  (num_of_bits (F::bs) = 2 * num_of_bits bs) ∧
  (num_of_bits (T::bs) = 1 + 2 * num_of_bits bs)
End

Definition int_of_bits_def:
  int_of_bits (bs,rest) =
    if rest then
      int_not (& (num_of_bits (MAP (~) bs)))
    else & (num_of_bits bs)
End

Definition bits_bitwise_def:
  (bits_bitwise f ([],r1) ([],r2) = ([],f r1 r2)) ∧
  (bits_bitwise f ([],r1) (b2::bs2,r2) =
     let (bs,r) = bits_bitwise f ([],r1) (bs2,r2) in
       (f r1 b2 :: bs, r)) ∧
  (bits_bitwise f (b1::bs1,r1) ([],r2) =
     let (bs,r) = bits_bitwise f (bs1,r1) ([],r2) in
       (f b1 r2 :: bs, r)) ∧
  (bits_bitwise f (b1::bs1,r1) (b2::bs2,r2) =
     let (bs,r) = bits_bitwise f (bs1,r1) (bs2,r2) in
       (f b1 b2 :: bs, r))
End

Definition int_bitwise_def:
  int_bitwise f i j =
    int_of_bits (bits_bitwise f (bits_of_int i) (bits_of_int j))
End

Definition int_and_def:
  int_and = int_bitwise (/\)
End

Definition int_or_def:
  int_or = int_bitwise (\/)
End

Definition int_xor_def:
  int_xor = int_bitwise (<>)
End

Theorem MOD2[local]:
  ∀n. n MOD 2 = if ODD n then 1 else 0
Proof
  srw_tac [] [] \\ fs [ODD_EVEN,EVEN_MOD2]
  \\ strip_assume_tac (Q.SPEC ‘n’ (MATCH_MP DIVISION (DECIDE “0<2:num”)))
  \\ decide_tac
QED

Theorem num_of_bits_bits_of_num[local]:
  ∀n. num_of_bits (bits_of_num n) = n
Proof
  completeInduct_on ‘n’
  \\ once_rewrite_tac [bits_of_num_def]
  \\ Cases_on ‘n = 0’ \\ fs [num_of_bits_def]
  \\ Cases_on ‘ODD n’ \\ fs [num_of_bits_def]
  \\ ‘n DIV 2 < n’ by (fs [DIV_LT_X] \\ decide_tac)
  \\ res_tac \\ fs []
  \\ strip_assume_tac (Q.SPEC ‘n’ (MATCH_MP DIVISION (DECIDE “0<2:num”)))
  \\ qpat_x_assum ‘n = kkk:num’ (fn th => CONV_TAC
       (RAND_CONV (ONCE_REWRITE_CONV [th])))
  \\ assume_tac MOD2
  \\ fs []
QED

Theorem bits_bitwise_NIL[local]:
    !xs rest f. bits_bitwise f ([],F) (xs,rest) = (MAP (f F) xs,f F rest)
Proof
  Induct \\ fs [bits_bitwise_def,LET_DEF]
QED

Theorem int_not:
  int_not = int_bitwise (\x y. ~y) 0
Proof
  fs [int_bitwise_def,FUN_EQ_THM,EVAL “bits_of_int 0”]
  \\ fs [bits_of_int_def] \\ srw_tac [] [bits_bitwise_NIL]
  \\ fs [MAP_MAP_o,combinTheory.o_DEF,int_of_bits_def,num_of_bits_bits_of_num]
  \\ fs [int_not_def] \\ intLib.COOPER_TAC
QED

Definition int_shift_left_def:
  int_shift_left n i =
    let (bs,r) = bits_of_int i in
      int_of_bits (GENLIST (K F) n ++ bs,r)
End

Definition int_shift_right_def:
  int_shift_right n i =
    let (bs,r) = bits_of_int i in
      int_of_bits (DROP n bs,r)
End

Definition int_shift_def:
  int_shift (i:int) (n:int) =
    if 0 ≤ n then i * 2 ** Num n else i / 2 ** Num n
End

Theorem int_not_lemma[local]:
    !n. int_not (& n) < 0
Proof
  fs [int_not_def] \\ intLib.COOPER_TAC
QED

Theorem BIT_lemmas[local]:
  (BIT 0 (2 * k) = F) ∧
  (BIT 0 (1 + 2 * k) = T) ∧
  (BIT (SUC n) (2 * k) = BIT n k) ∧
  (BIT (SUC n) (1 + 2 * k) = BIT n k)
Proof
  simp_tac (srw_ss()) [GSYM BIT_DIV2]
  \\ once_rewrite_tac [ADD_COMM]
  \\ once_rewrite_tac [MULT_COMM]
  \\ simp_tac (srw_ss()) [DIV_MULT,MULT_DIV]
  \\ simp_tac (srw_ss()) [BIT_def,BITS_THM]
  \\ rw [MOD_TIMES,MOD_EQ_0]
QED

Theorem BIT_num_of_bits[local]:
  ∀bs n. BIT n (num_of_bits bs) ⇔ n < LENGTH bs ∧ EL n bs
Proof
  Induct \\ srw_tac [] [num_of_bits_def,BIT_ZERO]
  \\ Cases_on ‘h’ \\ srw_tac [] [num_of_bits_def]
  \\ Cases_on ‘n’ \\ fs [BIT_lemmas]
QED

Theorem int_bit_int_of_bits:
  int_bit n (int_of_bits b) =
    if n < LENGTH (FST b) then EL n (FST b) else SND b
Proof
  Cases_on ‘b’ \\ Cases_on ‘r’ \\ fs [int_of_bits_def]
  \\ fs [int_bit_def,int_not_not]
  \\ fs [int_not_def,int_not_lemma,BIT_num_of_bits]
  \\ Cases_on ‘n < LENGTH q’ \\ fs [EL_MAP]
QED

Theorem int_of_bits_bits_of_int:
  ∀i. int_of_bits (bits_of_int i) = i
Proof
  srw_tac [] [int_of_bits_def,bits_of_int_def]
  \\ fs [MAP_MAP_o,combinTheory.o_DEF,int_of_bits_def,num_of_bits_bits_of_num]
  \\ fs [int_not_def] \\ intLib.COOPER_TAC
QED

Theorem int_bit_bitwise:
  ∀n f i j. int_bit n (int_bitwise f i j) = f (int_bit n i) (int_bit n j)
Proof
  fs [int_bitwise_def,int_bit_int_of_bits] \\ rpt strip_tac
  \\ CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM int_of_bits_bits_of_int]))
  \\ fs [int_bit_int_of_bits]
  \\ qspec_tac (‘n’,‘n’)
  \\ qspec_tac (‘f’,‘f’)
  \\ qspec_tac (‘bits_of_int j’,‘ys’)
  \\ qspec_tac (‘bits_of_int i’,‘xs’)
  \\ fs [pairTheory.FORALL_PROD]
  \\ Induct >-
   (fs [LENGTH] \\ Induct_on ‘p_1'’ \\ fs [bits_bitwise_def]
    \\ rpt strip_tac
    \\ Cases_on ‘bits_bitwise f ([],p_2) (p_1',p_2')’
    \\ fs [LET_DEF] \\ Cases_on ‘n’ \\ fs []
    \\ first_x_assum (mp_tac o Q.SPECL [‘p_2’,‘p_2'’,‘f’,‘n'’])
    \\ fs [])
  \\ Cases_on ‘p_1'’
  \\ fs [bits_bitwise_def] \\ rpt strip_tac >-
   (Cases_on ‘bits_bitwise f (p_1,p_2) ([],p_2')’
    \\ fs [LET_DEF] \\ Cases_on ‘n’ \\ fs []
    \\ first_x_assum (mp_tac o Q.SPECL [‘p_2’,‘[]’,‘p_2'’,‘f’,‘n'’]) \\ fs [])
  >-
   (Cases_on ‘bits_bitwise f (p_1,p_2) (t,p_2')’
    \\ fs [LET_DEF] \\ Cases_on ‘n’ \\ fs []
    \\ first_x_assum (mp_tac o Q.SPECL [‘p_2’,‘t’,‘p_2'’,‘f’,‘n'’]) \\ fs [])
QED

Theorem int_bit_and =
  “int_bit n (int_and i j)”
  |> SIMP_CONV std_ss [int_and_def,int_bit_bitwise] |> Q.GENL [‘j’,‘i’,‘n’];

Theorem int_bit_or =
  “int_bit n (int_or i j)”
  |> SIMP_CONV std_ss [int_or_def,int_bit_bitwise] |> Q.GENL [‘j’,‘i’,‘n’];

Theorem int_bit_xor =
  “int_bit n (int_xor i j)”
  |> SIMP_CONV std_ss [int_xor_def,int_bit_bitwise] |> Q.GENL [‘j’,‘i’,‘n’];

Theorem LAST_bits_of_num[local]:
  ∀n. LENGTH (bits_of_num n) <> 0 ==>
      EL (LENGTH (bits_of_num n) - 1) (bits_of_num n)
Proof
  ho_match_mp_tac (fetch "-" "bits_of_num_ind")
  \\ rpt strip_tac \\ once_rewrite_tac [bits_of_num_def]
  \\ Cases_on ‘n = 0’ \\ fs [EVAL “bits_of_num 0”]
  \\ Cases_on ‘bits_of_num (n DIV 2)’ \\ fs []
  \\ Cases_on ‘n = 1’ \\ fs []
  \\ fs[Once bits_of_num_def]
  \\ ‘~(n < 2)’ by decide_tac
  \\ fs [DIV_EQ_X]
QED

Theorem int_not_lemma[local]:
  (int_not (& n) <> & m) ∧ ((int_not i = int_not j) <=> (i = j))
Proof
  fs [int_not_def] \\ COOPER_TAC
QED

Theorem int_of_bits_11_lemma[local]:
  (int_of_bits (bits_of_int i) = int_of_bits (bits_of_int j)) <=>
  (bits_of_int i = bits_of_int j)
Proof
  eq_tac \\ srw_tac [] [] \\ fs [bits_of_int_def]
  \\ srw_tac [] [] \\ fs [] \\ fs [int_of_bits_def,int_not_lemma]
  \\ fs [MAP_MAP_o,combinTheory.o_DEF,int_of_bits_def,num_of_bits_bits_of_num]
QED

Theorem bits_of_int_LAST[local]:
   ∀i bs r. (bits_of_int i = (bs,r)) ∧ (bs <> []) ==>
            EL (LENGTH bs - 1) bs <> r
Proof
  srw_tac [] [bits_of_int_def,EL_MAP,LENGTH_MAP]
  \\ fs [MAP_EQ_NIL] \\ full_simp_tac std_ss [GSYM LENGTH_NIL]
  \\ imp_res_tac (DECIDE “n <> 0 ==> n - 1 < n:num”)
  \\ fs [bits_of_int_def,EL_MAP,LENGTH_MAP]
  \\ match_mp_tac LAST_bits_of_num \\ fs []
QED

Theorem int_bit_equiv:
   ∀i j. (i = j) <=> !n. int_bit n i = int_bit n j
Proof
  once_rewrite_tac [GSYM int_of_bits_bits_of_int]
  \\ fs [int_bit_int_of_bits,int_of_bits_11_lemma]
  \\ srw_tac [] [] \\ Cases_on ‘bits_of_int i’ \\ Cases_on ‘bits_of_int j’
  \\ fs [] \\ eq_tac \\ reverse (srw_tac [] [])
  \\ ‘r' = r’ by (pop_assum (mp_tac o Q.SPEC ‘LENGTH (q:bool list) +
                                              LENGTH (q':bool list)’)
         \\ fs [DECIDE “~(m+n<n) ∧ ~(m+n<m:num)”])
  \\ srw_tac [] []
  \\ ‘LENGTH q' = LENGTH q’ suffices_by
  (strip_tac THEN fs [] \\ match_mp_tac LIST_EQ
         \\ fs [] \\ rpt strip_tac
         \\ first_x_assum (mp_tac o Q.SPEC ‘x’)
         \\ fs [])
  \\ CCONTR_TAC
  \\ qmatch_assum_rename_tac ‘LENGTH bs2 <> LENGTH bs1’
  \\ ‘LENGTH bs1 < LENGTH bs2 \/ LENGTH bs2 < LENGTH bs1’ by decide_tac
  \\ imp_res_tac bits_of_int_LAST
  >- (Cases_on ‘bs2 = []’ \\ fs [LENGTH]
    \\ first_x_assum (mp_tac o Q.SPEC ‘LENGTH (bs2:bool list) - 1’)
    \\ fs [] \\ srw_tac [] [] \\ ‘F’ by intLib.COOPER_TAC)
  >- (Cases_on ‘bs1 = []’ \\ fs [LENGTH]
    \\ first_x_assum (mp_tac o Q.SPEC ‘LENGTH (bs1:bool list) - 1’)
    \\ fs [] \\ srw_tac [] [] \\ ‘F’ by intLib.COOPER_TAC)
QED

Theorem int_bit_shift_left_lemma1[local]:
  ∀b n i. int_bit (b + n) (int_shift_left n i) = int_bit b i
Proof
  fs [int_shift_left_def] \\ rpt strip_tac
  \\ Cases_on ‘bits_of_int i’
  \\ CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM int_of_bits_bits_of_int]))
  \\ fs [LET_DEF,int_bit_int_of_bits]
  \\ srw_tac [] [LENGTH_GENLIST,rich_listTheory.EL_APPEND2]
QED

Theorem int_bit_shift_left_lemma2[local]:
  ∀b n i. b < n ==> ~int_bit b (int_shift_left n i)
Proof
  fs [int_shift_left_def] \\ rpt strip_tac
  \\ Cases_on ‘bits_of_int i’
  \\ fs [LET_DEF,int_bit_int_of_bits]
  \\ ‘b < n + LENGTH q’ by decide_tac \\ fs []
  \\ qpat_x_assum ‘EL _ _’ mp_tac
  \\ fs [rich_listTheory.EL_APPEND1,LENGTH_GENLIST]
QED

Theorem int_bit_shift_left:
  ∀b n i. int_bit b (int_shift_left n i) ⇔ n ≤ b ∧ int_bit (b - n) i
Proof
  rpt strip_tac \\ Cases_on ‘b < n’
  \\ asm_simp_tac (srw_ss()) [int_bit_shift_left_lemma2] >- decide_tac
  \\ fs [NOT_LESS] \\ imp_res_tac LESS_EQUAL_ADD
  \\ fs [] \\ once_rewrite_tac [ADD_COMM]
  \\ simp_tac (srw_ss()) [int_bit_shift_left_lemma1]
QED

Theorem int_bit_shift_right:
  ∀b n i. int_bit b (int_shift_right n i) = int_bit (b + n) i
Proof
  fs [int_shift_right_def] \\ rpt strip_tac
  \\ Cases_on ‘bits_of_int i’
  \\ CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM int_of_bits_bits_of_int]))
  \\ fs [LET_DEF,int_bit_int_of_bits]
  \\ srw_tac [] [rich_listTheory.EL_DROP]
  \\ fs [NOT_LESS] \\ ‘F’ by decide_tac
QED

Theorem int_cases_bit[local]:
  ∀i. (∃m. i = &m) ∨ (∃m. i = -&m - 1)
Proof
  intLib.COOPER_TAC
QED

Theorem int_bit_num[local]:
  int_bit b (&m) = BIT b m ∧ int_bit b (-&m - 1) = ¬BIT b m
Proof
  have ‘-&m − 1 < 0 ∧ int_not (-&m − 1) = &m’
  >- (simp [int_not_def] \\ intLib.COOPER_TAC)
  \\ simp [int_bit_def]
QED

Theorem int_bit_double[local]:
  ¬int_bit 0 (2 * i) ∧ (int_bit (SUC b) (2 * i) ⇔ int_bit b i)
Proof
  have ‘∀m. 2 * (-&m − 1) = -&(2 * m + 1) − 1’ >- intLib.COOPER_TAC
  \\ Cases_on ‘i’ using int_cases_bit
  \\ simp [int_bit_num,INT_MUL,BIT0_ODD, GSYM BIT_DIV2, ODD_ADD,ODD_MULT]
QED

Theorem int_bit_mul_exp[local]:
  ∀n b i. int_bit b (i * &(2 ** n)) ⇔ n ≤ b ∧ int_bit (b − n) i
Proof
  Induct >- simp []
  \\ rpt gen_tac
  \\ have ‘i * &(2 ** SUC n) = 2 * (i * &(2 ** n))’
  >- (rewrite_tac [EXP,GSYM INT_MUL] \\ intLib.ARITH_TAC)
  \\ Cases_on ‘b’ \\ simp [int_bit_double]
QED

Theorem int_bit_div_exp[local]:
  ∀n b i. int_bit b (i / &(2 ** n)) ⇔ int_bit (b + n) i
Proof
  rpt gen_tac \\ Cases_on ‘i’ using int_cases_bit
  >- simp [INT_DIV, int_bit_num, BIT_SHIFT_THM4]
  \\ suff ‘(-&m − 1) / &(2 ** n) = -&(m DIV 2 ** n) − 1’
  >- simp [int_bit_num, BIT_SHIFT_THM4]
  \\ irule INT_DIV_UNIQUE
  \\ have ‘0n < 2 ** n’ >- simp []
  \\ drule_then (qspec_then ‘m’ strip_assume_tac) DIVISION
  \\ qabbrev_tac ‘k = 2n ** n’ \\ qabbrev_tac ‘q = m DIV k’
  \\ qabbrev_tac ‘r = m MOD k’
  \\ qexists ‘&k − 1 − &r’
  \\ have ‘&m = &q * &k + &r:int’ >- simp [INT_MUL, INT_ADD]
  \\ simp [INT_SUB_RDISTRIB, INT_MUL_LNEG]
  \\ intLib.COOPER_TAC
QED

Theorem int_shift_thm:
  int_shift i (&n) = int_shift_left n i ∧
  int_shift i (-&n) = int_shift_right n i
Proof
  rw [int_shift_def] \\ once_rewrite_tac [int_bit_equiv]
  \\ simp [int_bit_mul_exp,int_bit_div_exp,int_bit_shift_left,int_bit_shift_right]
QED
