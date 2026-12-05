
Theory multiword
Ancestors
  pred_set res_quan arithmetic words bit pair list rich_list
  relation pair integer fcp ASCIInumbers int_bitwise
Libs
  wordsLib dep_rewrite

val _ = HOLFlags.set_bflag (Parse.avoid_unicode, true);

val _ = numLib.temp_prefer_num();

val RW = REWRITE_RULE;
val RW1 = ONCE_REWRITE_RULE;

val _ = temp_delsimps ["TAKE1_DROP"];

(* general *)

Definition b2n_def:   (b2n T = 1) /\ (b2n F = 0:num)
End
Definition b2w_def:   b2w c = n2w (b2n c)
End

Theorem MULT_ADD_LESS_MULT[local]:
  ∀m n k l j. m < l /\ n < k /\ j <= k ==> m * j + n < l * k:num
Proof
  rpt strip_tac
  \\ ‘SUC m <= l’ by asm_rewrite_tac [GSYM LESS_EQ]
  \\ ‘m * k + k <= l * k’ by asm_simp_tac bool_ss [LE_MULT_RCANCEL,GSYM MULT]
  \\ ‘m * j <= m * k’ by asm_simp_tac bool_ss [LE_MULT_LCANCEL]
  \\ decide_tac
QED

Theorem MULT_ADD_LESS_MULT_ADD[local]:
  ∀m n k l p. m < l /\ n < k /\ p < k ==> m * k + n < l * k + p:num
Proof
  rpt strip_tac
  \\ ‘SUC m <= l’ by asm_rewrite_tac [GSYM LESS_EQ]
  \\ ‘m * k + k <= l * k’ by asm_simp_tac bool_ss [LE_MULT_RCANCEL,GSYM MULT]
  \\ decide_tac
QED

Theorem SPLIT_LET2[local]:
  ∀x y z P. (let (x,y) = z in P x y (x,y)) =
              (let x = FST z in let y = SND z in P x y (x,y))
Proof
  Cases_on ‘z’ \\ simp_tac std_ss [LET_THM]
QED

Theorem MOD_EXP_SPLIT:
  ∀A B P M. A < P ∧ 0 < M ⇒ (A + P * B) MOD (P * M) = A + P * (B MOD M)
Proof
  rpt strip_tac \\ irule MOD_UNIQUE \\ qexists ‘B DIV M’
  \\ ‘B = B DIV M * M + B MOD M ∧ B MOD M < M’ by metis_tac [DIVISION]
  \\ qabbrev_tac ‘d = B DIV M’ \\ qabbrev_tac ‘e = B MOD M’
  \\ qpat_x_assum ‘B = _’ SUBST1_TAC
  \\ simp [LEFT_ADD_DISTRIB]
  \\ irule LESS_LESS_EQ_TRANS \\ qexists ‘P * (e + 1)’
  \\ simp [LEFT_ADD_DISTRIB]
  \\ ‘P * (e + 1) ≤ P * M’ by simp []
  \\ pop_assum mp_tac \\ rewrite_tac [LEFT_ADD_DISTRIB, MULT_CLAUSES]
  \\ ‘M * P = P * M’ by simp [MULT_COMM]
  \\ pop_assum SUBST1_TAC \\ decide_tac
QED

Theorem int_div_neg:
  ∀m p. 0 < p ⇒
        (-&m / &p):int = -&(m DIV p + if m MOD p = 0 then 0 else 1)
Proof
  rpt strip_tac \\ irule INT_DIV_UNIQUE
  \\ ‘m = m DIV p * p + m MOD p ∧ m MOD p < p’ by metis_tac [DIVISION]
  \\ qabbrev_tac ‘d = m DIV p’
  \\ qabbrev_tac ‘e = m MOD p’
  \\ qpat_x_assum ‘m = _’ SUBST1_TAC
  \\ rw []
  >- (qexists ‘0’ \\ rewrite_tac [GSYM INT_ADD, GSYM INT_MUL, ADD_CLAUSES]
      \\ intLib.ARITH_TAC)
  \\ qexists ‘&p - &e’
  \\ rewrite_tac [GSYM INT_ADD, GSYM INT_MUL, INT_RDISTRIB, GSYM INT_NEG_LMUL,
                  INT_MUL_LID]
  \\ qabbrev_tac ‘dp = &d * &p : int’
  \\ intLib.ARITH_TAC
QED

Theorem word_or_eq_0:
  ∀x y:'a word. x ‖ y = 0w ⇔ x = 0w ∧ y = 0w
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss] [] \\ metis_tac []
QED

(* adding a carry of 0w or 1w; the carry out is c iff the sum is 0w *)
Theorem w2n_add_carry:
  ∀a c:'a word.
    c = 0w ∨ c = 1w ⇒
    w2n (a + c) + dimword (:'a) * w2n (if a + c = 0w then c else 0w) =
    w2n a + w2n c
Proof
  rpt strip_tac \\ gvs []
  \\ Cases_on ‘a = UINT_MAXw’
  \\ gvs [w2n_plus1, word_T_not_zero, WORD_ADD_EQ_SUB]
QED


(* multiword related general *)

Definition dimwords_def:   dimwords k n = (2:num) ** (k * dimindex n)
End

Definition k2mw_def:
  (k2mw 0 n = []:('a word) list) /\
  (k2mw (SUC l) n = n2w n :: k2mw l (n DIV dimword(:'a)))
End

Definition mw2n_def:
  (mw2n [] = 0) /\
  (mw2n (x::xs) = w2n (x:'a word) + dimword (:'a) * mw2n xs)
End

Definition mw2i_def:
  (mw2i (F,xs) = (& (mw2n xs)):int) /\
  (mw2i (T,xs) = - & (mw2n xs))
End

val n2mw_def = tDefine "n2mw" ‘
  n2mw n = if n = 0 then []:'a word list else
             n2w (n MOD dimword (:'a)) :: n2mw (n DIV dimword(:'a))’
   (WF_REL_TAC ‘measure I’
    \\ simp_tac std_ss [MATCH_MP DIV_LT_X ZERO_LT_dimword,ONE_LT_dimword]
    \\ decide_tac);

val n2mw_ind = fetch "-" "n2mw_ind"

Definition i2mw_def:
  i2mw i = (i < 0,n2mw (Num (ABS i)))
End

Definition mw_ok_def:
  mw_ok xs <=> ~(xs = []) ==> ~(LAST xs = 0w)
End

Theorem n2mw_0[local]:
  (n2mw 0 = [])
Proof
  metis_tac [n2mw_def]
QED

Theorem n2mw_thm[local]:
  ~(n = 0) ==> (n2mw n = (n2w (n MOD dimword (:'a)):'a word) ::
                           n2mw (n DIV dimword(:'a)))
Proof
  metis_tac [n2mw_def]
QED

Theorem k2mw_SUC[local] = REWRITE_CONV [k2mw_def] “k2mw (SUC n) m”;

Theorem ZERO_LT_dimwords:
  ∀k. 0 < dimwords k (:'a)
Proof
  Cases \\ simp_tac std_ss [dimwords_def,EVAL “0<2”,ZERO_LT_EXP]
QED

Theorem dimwords_SUC[local] =
  (REWRITE_CONV [dimwords_def,MULT,EXP_ADD] THENC
   REWRITE_CONV [GSYM dimwords_def,GSYM dimword_def]) “dimwords (SUC k) (:'a)”;

Theorem dimwords_thm[local]:
  (dimwords 0 (:'a) = 1) /\
    (dimwords (SUC k) (:'a) = dimword (:'a) * dimwords k (:'a))
Proof
  full_simp_tac std_ss [dimwords_def,MULT,EXP_ADD,dimword_def,AC MULT_COMM MULT_ASSOC]
QED

Theorem mw_ok_CLAUSES[local]:
  mw_ok [] /\ (mw_ok (x::xs) <=> ((xs = []) ==> ~(x = 0w)) /\ mw_ok xs)
Proof
  simp_tac std_ss [mw_ok_def,NOT_NIL_CONS]
  \\ ‘(xs = []) \/ ∃y ys. xs = SNOC y ys’ by metis_tac [SNOC_CASES]
  \\ asm_simp_tac std_ss [LAST_DEF,LAST_SNOC,NOT_SNOC_NIL]
QED

Theorem k2mw_SNOC:
    ∀k n. k2mw (SUC k) n = SNOC ((n2w (n DIV dimwords k (:'a))):'a word) (k2mw k n)
Proof
  Induct >- rewrite_tac [k2mw_def,SNOC,dimwords_def,MULT_CLAUSES,EXP,DIV_1]
  \\ once_rewrite_tac [k2mw_def] \\ asm_rewrite_tac [SNOC]
  \\ simp_tac bool_ss [dimwords_def,dimword_def,MULT,EXP_ADD,
       AC MULT_COMM MULT_ASSOC,DIV_DIV_DIV_MULT,EVAL “0<2”,ZERO_LT_EXP,ZERO_LT_dimword]
QED

Theorem k2mw_mw2n[local]:
  ∀xs. (k2mw (LENGTH xs) (mw2n xs) = xs)
Proof
  Induct >- EVAL_TAC
  \\ full_simp_tac std_ss [LENGTH,mw2n_def,k2mw_def,CONS_11]
  \\ full_simp_tac (srw_ss()) []
  \\ Cases \\ full_simp_tac (srw_ss()) []
  \\ once_rewrite_tac [ADD_COMM] \\ once_rewrite_tac [MULT_COMM]
  \\ full_simp_tac std_ss [MOD_MULT,DIV_MULT]
QED

Theorem LENGTH_k2mw:
    ∀k n. LENGTH (k2mw k n) = k
Proof
  Induct \\ asm_rewrite_tac [k2mw_def,LENGTH]
QED

Theorem k2mw_mod[local]:
  ∀k m. k2mw k (m MOD dimwords k (:'a)):('a word) list = k2mw k m
Proof
  Induct \\ rewrite_tac [k2mw_def,dimwords_def,MULT,CONS_11]
  \\ rewrite_tac [GSYM dimwords_def,EXP_ADD,GSYM dimword_def]
  \\ once_rewrite_tac [MULT_COMM]
  \\ asm_simp_tac bool_ss [GSYM DIV_MOD_MOD_DIV,ZERO_LT_dimword,ZERO_LT_dimwords]
  \\ once_rewrite_tac [GSYM n2w_mod]
  \\ asm_simp_tac bool_ss [MOD_MULT_MOD,ZERO_LT_dimword,ZERO_LT_dimwords]
QED

Theorem mw2n_APPEND:
    ∀xs ys. mw2n (xs ++ ys) = mw2n xs + dimwords (LENGTH xs) (:'a) * mw2n (ys:'a word list)
Proof
  Induct \\ asm_simp_tac std_ss [dimwords_thm,LENGTH,APPEND,mw2n_def] \\ decide_tac
QED

Theorem mw2n_DROP:
  ∀n xs:'a word list.
    mw2n (DROP n xs) = mw2n xs DIV 2 ** (n * dimindex (:'a))
Proof
  Induct \\ Cases_on ‘xs’ \\ simp [mw2n_def]
  \\ simp [MULT_CLAUSES, EXP_ADD, GSYM DIV_DIV_DIV_MULT]
  \\ ‘(w2n h + dimword (:'a) * mw2n t) DIV 2 ** dimindex (:'a) = mw2n t’
    suffices_by simp []
  \\ irule DIV_UNIQUE \\ qexists ‘w2n h’
  \\ simp [GSYM dimword_def, w2n_lt]
QED

Theorem mw2n_LT_EXP:
  ∀xs:'a word list n.
    LENGTH xs ≤ n DIV dimindex (:'a) ⇒ mw2n xs < 2 ** n
Proof
  rpt strip_tac
  \\ qspecl_then [‘n DIV dimindex (:'a)’,‘xs’] mp_tac mw2n_DROP
  \\ simp [DROP_LENGTH_TOO_LONG, mw2n_def] \\ strip_tac
  \\ irule LESS_LESS_EQ_TRANS
  \\ qexists ‘2 ** (dimindex (:'a) * (n DIV dimindex (:'a)))’
  \\ ‘0 < 2 ** (dimindex (:'a) * (n DIV dimindex (:'a)))’ by simp []
  \\ gvs [DIV_EQ_X]
  \\ ‘n DIV dimindex (:'a) * dimindex (:'a) ≤ n’ by simp [dividesTheory.DIV_MULT_LE]
  \\ simp []
QED

Theorem FOLDL_word_or_eq_0:
  ∀ys (acc:'a word).
    FOLDL word_or acc ys = 0w ⇔ acc = 0w ∧ mw2n ys = 0
Proof
  assume_tac word_or_eq_0
  \\ Induct \\ simp [mw2n_def, ZERO_LT_dimword, NOT_ZERO_LT_ZERO, CONJ_ASSOC]
QED

Theorem k2mw_APPEND[local]:
  ∀k l m n.
      k2mw k m ++ k2mw l n =
      k2mw (k+l) (m MOD dimwords k (:'a) + dimwords k (:'a) * n) :('a word) list
Proof
  Induct
  >- rewrite_tac [k2mw_def,APPEND_NIL,ADD_CLAUSES,dimwords_def,MULT_CLAUSES,EXP,MOD_1]
  \\ asm_rewrite_tac [ADD,k2mw_def,APPEND,CONS_11] \\ rpt strip_tac
  >- (
    once_rewrite_tac [ADD_COMM] \\ once_rewrite_tac [MULT_COMM]
    \\ simp_tac bool_ss [dimwords_SUC,MULT_ASSOC,n2w_11,MOD_TIMES,ZERO_LT_dimword]
    \\ once_rewrite_tac [MULT_COMM]
    \\ simp_tac bool_ss [MOD_MULT_MOD,ZERO_LT_dimword,ZERO_LT_dimwords])
  \\ rewrite_tac [dimwords_SUC,DECIDE “m+k*p*q:num=k*q*p+m”]
  \\ simp_tac bool_ss [ADD_DIV_ADD_DIV,ZERO_LT_dimword,ZERO_LT_dimwords,DIV_MOD_MOD_DIV]
  \\ metis_tac [MULT_COMM,ADD_COMM]
QED

Theorem dimwords_ADD[local] =
  (REWRITE_CONV [dimwords_def,RIGHT_ADD_DISTRIB,EXP_ADD] THENC
   REWRITE_CONV [GSYM dimwords_def]) “dimwords (i+j) (:'a)”;

Theorem TWO_dimwords_LE_dinwords_SUC[local]:
  ∀i. 2 * dimwords i (:'a) <= dimwords (SUC i) (:'a)
Proof
  rewrite_tac [dimwords_def,MULT,EXP_ADD] \\ strip_tac
  \\ assume_tac (MATCH_MP LESS_OR DIMINDEX_GT_0)
  \\ qspec_tac (‘2 ** (i * dimindex (:'a))’,‘x’)
  \\ imp_res_tac LESS_EQUAL_ADD
  \\ asm_rewrite_tac [EXP_ADD,EXP,MULT_CLAUSES,DECIDE “n*(m*k)=m*n*k:num”]
  \\ ‘0 < 2**p’ by asm_rewrite_tac [ZERO_LT_EXP,EVAL “0<2”]
  \\ rewrite_tac [RW [MULT_CLAUSES] (Q.SPECL [‘m’,‘1’] LE_MULT_LCANCEL)]
  \\ decide_tac
QED

Theorem k2mw_MOD_ADD[local]:
  ∀i m n. k2mw i (m MOD dimwords i (:'a) + n) = k2mw i (m + n) :('a word)list
Proof
  rpt strip_tac
  \\ qspec_then ‘m’ strip_assume_tac (MATCH_MP DA (Q.SPEC ‘i’ ZERO_LT_dimwords))
  \\ asm_simp_tac bool_ss [GSYM ADD_ASSOC,MOD_MULT]
  \\ once_rewrite_tac [GSYM k2mw_mod]
  \\ asm_simp_tac bool_ss [MOD_TIMES,ZERO_LT_dimwords]
QED

Theorem mw2n_lt[local]:
  ∀xs. mw2n xs < dimwords (LENGTH (xs:'a word list)) (:'a)
Proof
  Induct \\ simp_tac std_ss [NOT_NIL_CONS,LENGTH,dimwords_thm,mw2n_def]
  \\ rpt strip_tac \\ once_rewrite_tac [ADD_COMM] \\ once_rewrite_tac [MULT_COMM]
  \\ match_mp_tac MULT_ADD_LESS_MULT \\ asm_simp_tac std_ss [w2n_lt]
QED

Theorem k2mw_EXISTS:
    ∀xs:('a word) list. ∃k. (xs = k2mw (LENGTH xs) k) /\ k < dimwords (LENGTH xs) (:'a)
Proof
  Induct \\ rewrite_tac [k2mw_def,LENGTH]
  >- (qexists_tac ‘0’ \\ rewrite_tac [dimwords_def,EXP,MULT_CLAUSES] \\ EVAL_TAC)
  \\ pop_assum (strip_assume_tac o GSYM) \\ rpt strip_tac
  \\ qexists_tac ‘k * dimword (:'a) + w2n h’
  \\ once_rewrite_tac [GSYM n2w_mod]
  \\ asm_simp_tac bool_ss [DIV_MULT,w2n_lt,MOD_MULT,n2w_w2n,dimwords_SUC]
  \\ match_mp_tac MULT_ADD_LESS_MULT \\ asm_rewrite_tac [w2n_lt,LESS_EQ_REFL]
QED

Theorem mw2n_MAP_ZERO[local]:
  ∀xs ys. mw2n (xs ++ MAP (\x.0w) ys) = mw2n xs
Proof
  Induct >- (simp_tac std_ss [APPEND] \\ Induct
    \\ full_simp_tac std_ss [MAP,mw2n_def,w2n_n2w,ZERO_LT_dimword])
  \\ asm_simp_tac std_ss [APPEND,mw2n_def]
QED

Theorem EXISTS_k2mw[local]:
  ∀(xs:'a word list).
      ∃n k. (xs = k2mw k n) /\ (LENGTH xs = k) /\ n < dimwords k (:'a)
Proof
  Induct \\ full_simp_tac std_ss [k2mw_def,LENGTH,CONS_11] \\ rpt strip_tac
  >- (qexists_tac ‘0’ \\ simp_tac std_ss [ZERO_LT_dimwords])
  \\ qexists_tac ‘n * dimword (:'a) + w2n h’
  \\ asm_simp_tac std_ss [MATCH_MP DIV_MULT (SPEC_ALL w2n_lt)]
  \\ once_rewrite_tac [GSYM n2w_mod]
  \\ simp_tac std_ss [MOD_TIMES]
  \\ simp_tac std_ss [n2w_mod,n2w_w2n,dimwords_thm]
  \\ CONV_TAC (RATOR_CONV (ONCE_REWRITE_CONV [MULT_COMM]))
  \\ once_rewrite_tac [MULT_COMM] \\ match_mp_tac MULT_ADD_LESS_MULT
  \\ asm_simp_tac std_ss [w2n_lt]
QED

Theorem mw2n_k2mw[local]:
  ∀k n. n < dimwords k (:'a) ==> (mw2n ((k2mw k n):'a word list) = n)
Proof
  Induct \\ simp_tac std_ss [dimwords_thm,DECIDE “n<1 <=> (n = 0)”,
   k2mw_def,mw2n_def,RW1[MULT_COMM](GSYM DIV_LT_X),ZERO_LT_dimwords,ZERO_LT_dimword]
  \\ rpt strip_tac \\ res_tac \\ asm_simp_tac std_ss [w2n_n2w]
  \\ metis_tac [DIVISION,ZERO_LT_dimword,ADD_COMM,MULT_COMM]
QED

Theorem mw2n_gt[local]:
  ∀xs. mw_ok xs /\ ~(xs = []) ==> dimwords (LENGTH xs - 1) (:'a) <= mw2n (xs:'a word list)
Proof
  Induct \\ simp_tac std_ss [NOT_NIL_CONS,LENGTH,ADD1,mw2n_def]
  \\ Cases_on ‘xs’ >-
   (simp_tac std_ss [mw_ok_def,LAST_CONS,NOT_NIL_CONS,LENGTH,mw2n_def,dimwords_thm]
    \\ Cases_word \\ asm_simp_tac std_ss [n2w_11,w2n_n2w,ZERO_LT_dimword] \\ decide_tac)
  \\ full_simp_tac std_ss [NOT_NIL_CONS] \\ rpt strip_tac
  \\ ‘mw_ok (h::t)’ by full_simp_tac std_ss [mw_ok_def,LAST_CONS,NOT_NIL_CONS]
  \\ res_tac \\ full_simp_tac std_ss [LENGTH,dimwords_thm,mw2n_def]
  \\ ‘0 < dimword (:'a)’ by metis_tac [ZERO_LT_dimword]
  \\ ‘~(dimword (:'a) = 0)’ by decide_tac
  \\ match_mp_tac (DECIDE “m <= k ==> m <= n + k:num”)
  \\ asm_simp_tac std_ss [LE_MULT_LCANCEL]
QED

Theorem mw2n_LESS:
    ∀(xs:'a word list) (ys:'a word list).
       mw_ok xs /\ mw_ok ys /\ mw2n xs <= mw2n ys ==> LENGTH xs <= LENGTH ys
Proof
  rpt strip_tac \\ Cases_on ‘xs = []’ \\ asm_simp_tac std_ss [LENGTH]
  \\ Cases_on ‘ys = []’ >-
   (imp_res_tac mw2n_gt
    \\ ‘0 < dimwords (LENGTH xs - 1) (:'a)’ by full_simp_tac std_ss [ZERO_LT_dimwords]
    \\ full_simp_tac std_ss [LENGTH,mw2n_def] \\ decide_tac)
  \\ imp_res_tac mw2n_gt
  \\ ‘mw2n xs < dimwords (LENGTH xs) (:'a)’ by metis_tac [mw2n_lt]
  \\ ‘mw2n ys < dimwords (LENGTH ys) (:'a)’ by metis_tac [mw2n_lt]
  \\ ‘dimwords (LENGTH xs - 1) (:'a) < dimwords (LENGTH ys) (:'a)’ by decide_tac
  \\ full_simp_tac std_ss [dimwords_def] \\ decide_tac
QED

Theorem mw_ok_n2mw:
    ∀n. mw_ok ((n2mw n):'a word list)
Proof
  ho_match_mp_tac n2mw_ind \\ rpt strip_tac \\ once_rewrite_tac [n2mw_def]
  \\ Cases_on ‘n = 0’ >- asm_simp_tac std_ss [mw_ok_def] \\ res_tac
  \\ Cases_on ‘n < dimword (:'a)’ \\ asm_simp_tac std_ss [LESS_DIV_EQ_ZERO]
  >- (once_rewrite_tac [n2mw_def]
    \\ asm_simp_tac std_ss [mw_ok_def,LAST_DEF,n2w_11,ZERO_LT_dimword])
  \\ full_simp_tac std_ss [mw_ok_def,NOT_NIL_CONS,LAST_DEF]
  \\ reverse (sg ‘~(n2mw (n DIV dimword (:'a)) = ([]:'a word list))’)
  >- metis_tac []
  \\ ‘0 < n DIV dimword (:'a)’ by (full_simp_tac std_ss [X_LT_DIV,ZERO_LT_dimword] \\ decide_tac)
  \\ once_rewrite_tac [n2mw_def] \\ full_simp_tac std_ss [DECIDE “0<n <=> ~(n = 0)”]
  \\ full_simp_tac std_ss [NOT_NIL_CONS]
QED

Theorem mw_ok_i2mw:
  ∀i x xs. (i2mw i = (x,xs)) ==> mw_ok xs
Proof
  simp_tac std_ss [i2mw_def,mw_ok_n2mw]
QED

Theorem n2mw_EQ_k2mw[local]:
  ∀n. n2mw n = k2mw (LENGTH ((n2mw n):'a word list)) n :'a word list
Proof
  ho_match_mp_tac n2mw_ind \\ rpt strip_tac \\ Cases_on ‘n = 0’
  \\ full_simp_tac std_ss [] \\ once_rewrite_tac [n2mw_def]
  \\ asm_simp_tac std_ss [LENGTH,k2mw_def,CONS_11,n2w_11,MOD_MOD,ZERO_LT_dimword]
QED

Theorem LESS_dimwords_n2mw[local]:
  ∀n. n < dimwords (LENGTH ((n2mw n):'a word list)) (:'a)
Proof
  ho_match_mp_tac n2mw_ind \\ rpt strip_tac \\ Cases_on ‘n = 0’
  \\ full_simp_tac std_ss [ZERO_LT_dimwords] \\ once_rewrite_tac [n2mw_def]
  \\ asm_simp_tac std_ss [LENGTH,dimwords_SUC]
  \\ CONV_TAC (RATOR_CONV (ONCE_REWRITE_CONV [MATCH_MP DIVISION ZERO_LT_dimword]))
  \\ match_mp_tac MULT_ADD_LESS_MULT
  \\ asm_simp_tac std_ss [ZERO_LT_dimword,MOD_LESS]
QED

Theorem mw2n_n2mw:
  ∀n. mw2n (n2mw n) = n
Proof
  once_rewrite_tac [n2mw_EQ_k2mw] \\ rpt strip_tac
  \\ match_mp_tac mw2n_k2mw \\ asm_simp_tac std_ss [LESS_dimwords_n2mw]
QED

Theorem mw2i_i2mw:
  ∀i. mw2i (i2mw i) = i
Proof
  rpt strip_tac \\ Cases_on ‘i < 0’ \\ asm_simp_tac std_ss [mw2i_def,i2mw_def]
  \\ asm_simp_tac std_ss [INT_ABS,mw2n_n2mw] \\ intLib.COOPER_TAC
QED

Theorem n2mw_11:
    ∀m n. (n2mw m = n2mw n) = (m = n)
Proof
  ho_match_mp_tac n2mw_ind
  \\ rpt strip_tac \\ Cases_on ‘m = 0’ \\ Cases_on ‘n = 0’
  \\ once_rewrite_tac [n2mw_def] \\ full_simp_tac std_ss [NOT_CONS_NIL,CONS_11]
  \\ Cases_on ‘m = n’ \\ asm_simp_tac std_ss []
  \\ CCONTR_TAC \\ full_simp_tac std_ss [n2w_11,ZERO_LT_dimword]
  \\ metis_tac [DIVISION,ZERO_LT_dimword]
QED

Theorem i2mw_11:
    ∀i j. (i2mw i = i2mw j) = (i = j)
Proof
  simp_tac std_ss [i2mw_def,n2mw_11] \\ rpt strip_tac
  \\ Cases_on ‘i = j’ \\ asm_simp_tac std_ss [] \\ intLib.COOPER_TAC
QED

Theorem mw_ok_IMP_EXISTS_n2mw[local]:
  ∀xs. mw_ok xs ==> ∃n. xs = n2mw n
Proof
  Induct >- metis_tac [n2mw_def] \\ simp_tac std_ss [mw_ok_CLAUSES]
  \\ rpt strip_tac \\ res_tac \\ asm_simp_tac std_ss []
  \\ qexists_tac ‘n * dimword (:'a) + w2n h’
  \\ CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [n2mw_def]))
  \\ simp_tac std_ss [DIV_MULT,w2n_lt,MOD_MULT,n2w_w2n,
       MATCH_MP (DECIDE “0<n ==> ~(n = 0)”) ZERO_LT_dimword]
  \\ Cases_on ‘n = 0’ \\ asm_simp_tac std_ss []
  \\ ‘xs = []’ by metis_tac [n2mw_def] \\ full_simp_tac std_ss []
  \\ qpat_x_assum ‘h <> 0w’ mp_tac \\ qspec_tac (‘h’,‘h’) \\ Cases
  \\ full_simp_tac std_ss [n2w_11,ZERO_LT_dimword,w2n_n2w]
QED

Theorem IMP_EQ_n2mw:
  ∀xs i. mw_ok xs /\ (mw2n xs = i) ==> (xs = n2mw i)
Proof
  rpt strip_tac \\ imp_res_tac mw_ok_IMP_EXISTS_n2mw
  \\ full_simp_tac std_ss [n2mw_11,mw2n_n2mw]
QED

Theorem IMP_EQ_n2mw_ALT:
  ∀xs ys. mw_ok xs /\ mw_ok ys /\ (mw2n xs = mw2n ys) ==> (xs = ys)
Proof
  metis_tac [IMP_EQ_n2mw]
QED

Theorem mw_ok_n2mw_mw2n:
  ∀xs:'a word list. mw_ok xs ⇒ xs = n2mw (mw2n xs)
Proof
  rpt strip_tac \\ drule mw_ok_IMP_EXISTS_n2mw \\ rw [] \\ simp [mw2n_n2mw]
QED

Theorem mw_ok_DROP:
  ∀n xs:'a word list. mw_ok xs ⇒ mw_ok (DROP n xs)
Proof
  Induct \\ Cases_on ‘xs’ \\ fs [mw_ok_CLAUSES]
QED

Theorem EXISTS_i2mw:
  ∀x. mw_ok (SND x) /\ ~(x = (T,[])) ==> ∃y. x = i2mw y
Proof
  Cases \\ simp_tac std_ss [Excl "lift_disj_eq"] \\ rpt strip_tac
  \\ imp_res_tac mw_ok_IMP_EXISTS_n2mw >-
   (qexists_tac ‘(& n)’ \\ asm_simp_tac std_ss [i2mw_def,n2mw_11]
    \\ rpt (pop_assum (K all_tac)) \\ intLib.COOPER_TAC)
  \\ ‘~(n = 0)’ by metis_tac [n2mw_def]
  \\ qexists_tac ‘if q then -(& n) else (& n)’ \\ pop_assum mp_tac
  \\ Cases_on ‘q’ \\ full_simp_tac std_ss [i2mw_def,n2mw_11]
  \\ rpt (pop_assum (K all_tac)) \\ intLib.COOPER_TAC
QED

Theorem mw2i_EQ_IMP_EQ_i2mw[local]:
  ∀x. mw_ok (SND x) /\ ~(x = (T,[])) /\ (mw2i x = i) ==> (x = i2mw i)
Proof
  rpt strip_tac \\ imp_res_tac EXISTS_i2mw \\ full_simp_tac std_ss [mw2i_i2mw]
QED

Theorem LENGTH_n2mw_LESS_LENGTH_n2mw:
  ∀m n. m <= n ==>
        LENGTH (n2mw m:'a word list) <= LENGTH (n2mw n:'a word list)
Proof
  ho_match_mp_tac n2mw_ind
  \\ rpt strip_tac \\ Cases_on ‘m = 0’ \\ Cases_on ‘n = 0’
  \\ once_rewrite_tac [n2mw_def] \\ asm_simp_tac std_ss [LENGTH] >- decide_tac
  \\ reverse (sg ‘m DIV dimword (:'a) <= n DIV dimword (:'a)’) >- metis_tac []
  \\ simp_tac std_ss [X_LE_DIV,ZERO_LT_dimword]
  \\ match_mp_tac (DECIDE “∀p. m + p <= n ==> m <= n”)
  \\ qexists_tac ‘m MOD dimword (:'a)’
  \\ asm_simp_tac std_ss [GSYM DIVISION,ZERO_LT_dimword]
QED

Theorem mw2n_EQ_IMP_EQ[local]:
  ∀xs ys. (LENGTH xs = LENGTH ys) /\ (mw2n xs = mw2n ys) ==> (xs = ys)
Proof
  rpt strip_tac
  \\ qspec_then ‘xs’ strip_assume_tac EXISTS_k2mw
  \\ qspec_then ‘ys’ strip_assume_tac EXISTS_k2mw
  \\ full_simp_tac std_ss [mw2n_k2mw]
QED

(* fix and zerofix *)

val mw_fix_def = tDefine "mw_fix" ‘
  mw_fix xs = if xs = [] then [] else
                   if LAST xs = 0w then mw_fix (BUTLAST xs) else xs’
  (WF_REL_TAC ‘measure LENGTH’ \\ Cases
   \\ simp_tac std_ss [LENGTH_BUTLAST,NOT_NIL_CONS,LENGTH]);

val mw_fix_ind = fetch "-" "mw_fix_ind"

Definition mw_zerofix_def:
  mw_zerofix x = if x = (T,[]) then (F,[]) else x
End

Theorem mw_ok_fix:
  ∀xs. mw_ok (mw_fix xs)
Proof
  ho_match_mp_tac mw_fix_ind \\ Cases \\ rpt strip_tac
  \\ once_rewrite_tac [mw_fix_def]
  \\ full_simp_tac std_ss [mw_ok_CLAUSES,NOT_CONS_NIL]
  \\ Cases_on ‘LAST (h::t) = 0w’ \\ res_tac \\ asm_simp_tac std_ss []
  \\ asm_simp_tac std_ss [mw_ok_def]
QED

Theorem mw_ok_mw_fix_ID:
  ∀xs. mw_ok xs ==> (mw_fix xs = xs)
Proof
  Cases \\ asm_simp_tac std_ss [mw_ok_def,Once mw_fix_def,NOT_NIL_CONS]
QED

Theorem mw2n_mw_fix[local]:
  ∀xs. mw2n (mw_fix xs) = mw2n xs
Proof
  ho_match_mp_tac mw_fix_ind \\ rpt strip_tac
  \\ once_rewrite_tac [mw_fix_def]
  \\ ‘(xs = []) \/ ∃y ys. xs = SNOC y ys’ by metis_tac [SNOC_CASES]
  \\ full_simp_tac std_ss [NOT_SNOC_NIL,LAST_SNOC,FRONT_SNOC]
  \\ Cases_on ‘y = 0w’ \\ asm_simp_tac std_ss [SNOC_APPEND]
  \\ asm_simp_tac std_ss [mw2n_APPEND,mw2n_def,w2n_n2w,ZERO_LT_dimword]
QED

Theorem mw2i_mw_zerofix[local]:
  ∀x. mw2i (mw_zerofix x) = mw2i x
Proof
  srw_tac [] [mw_zerofix_def,mw2i_def,mw2n_def]
QED

Theorem mw_zerofix_thm[local]:
  ∀x b xs. ~(mw_zerofix x = (T,[])) /\ mw_ok (SND (mw_zerofix (b, mw_fix xs)))
Proof
  srw_tac [] [mw_zerofix_def,mw_ok_CLAUSES,mw_ok_fix]
QED

Theorem mw_fix_NIL:
  ∀xs. (mw_fix xs = []) = (mw2n xs = 0)
Proof
  Induct using SNOC_INDUCT \\ rpt strip_tac
  \\ once_rewrite_tac [mw_fix_def]
  \\ simp_tac std_ss [mw2n_def,NOT_SNOC_NIL,LAST_SNOC,FRONT_SNOC,
                      Excl "lift_disj_eq"]
  \\ Cases_on ‘x = 0w’ \\ asm_simp_tac std_ss [SNOC_APPEND,mw2n_APPEND,mw2n_def]
  \\ asm_simp_tac std_ss [w2n_n2w,ZERO_LT_dimword,GSYM SNOC_APPEND,NOT_SNOC_NIL,
                          Excl "lift_disj_eq"]
  \\ ‘0 < dimwords (LENGTH xs) (:'a)’ by metis_tac [ZERO_LT_dimwords]
  \\ disj2_tac \\ rpt strip_tac >- decide_tac \\ Cases_on ‘x’
  \\ full_simp_tac std_ss [n2w_11,w2n_n2w,ZERO_LT_dimword]
QED

Theorem mw_fix_LENGTH_ZERO[local]:
  ∀xs. (LENGTH (mw_fix xs) = 0) = (mw2n xs = 0)
Proof
  full_simp_tac std_ss [LENGTH_NIL,mw_fix_NIL]
QED

Theorem mw_fix_NIL[local]:
  ∀xs. (mw_fix xs = []) = (mw2n xs = 0)
Proof
  full_simp_tac std_ss [LENGTH_NIL,mw_fix_NIL]
QED

Theorem mw_fix_EQ_n2mw[local] =
  Q.SPEC ‘mw_fix xs’ mw_ok_IMP_EXISTS_n2mw |> RW [mw_ok_fix] |> GEN_ALL;

Theorem n2mw_mw2n[local]:
  ∀xs. (mw_fix xs = n2mw (mw2n xs))
Proof
  rpt strip_tac
  \\ ‘∃n. mw_fix xs = n2mw n’ by metis_tac [mw_fix_EQ_n2mw]
  \\ once_rewrite_tac [GSYM mw2n_mw_fix] \\ full_simp_tac std_ss [mw2n_n2mw]
QED

Theorem mw_ok_mw_mw2n[local]:
  ∀xs. mw_ok xs ==> (xs = n2mw (mw2n xs))
Proof
  metis_tac [n2mw_mw2n,mw_ok_fix,mw_ok_mw_fix_ID]
QED

Theorem LENGTH_mw_fix:
    ∀xs. LENGTH (mw_fix xs) <= LENGTH xs
Proof
  ho_match_mp_tac SNOC_INDUCT \\ rpt strip_tac
  \\ simp_tac (srw_ss()) [Once mw_fix_def] \\ srw_tac [] []
  \\ decide_tac
QED

Theorem REPLICATE_SNOC:
    ∀n x. REPLICATE (SUC n) x = SNOC x (REPLICATE n x)
Proof
  Induct \\ full_simp_tac (srw_ss()) [REPLICATE]
QED

Theorem mw_fix_thm:
    ∀xs. mw_fix xs ++ REPLICATE (LENGTH xs - LENGTH (mw_fix xs)) 0x0w = xs
Proof
  ho_match_mp_tac SNOC_INDUCT \\ strip_tac >- EVAL_TAC
  \\ rpt strip_tac \\ once_rewrite_tac [mw_fix_def]
  \\ full_simp_tac std_ss [NOT_SNOC_NIL,LAST_SNOC,FRONT_SNOC]
  \\ Cases_on ‘x = 0w’ \\ full_simp_tac std_ss [EVAL “REPLICATE 0 x”,APPEND_NIL]
  \\ ‘REPLICATE (LENGTH (SNOC 0x0w xs) - LENGTH (mw_fix xs)) (0x0w:'a word) =
      SNOC 0w (REPLICATE (LENGTH xs - LENGTH (mw_fix xs)) 0x0w)’ by
   (‘LENGTH (SNOC 0x0w xs) - LENGTH (mw_fix xs) =
     SUC (LENGTH xs - LENGTH (mw_fix xs))’ by
     (‘LENGTH (mw_fix xs) <= LENGTH xs’ by metis_tac [LENGTH_mw_fix]
      \\ full_simp_tac std_ss [LENGTH_SNOC] \\ decide_tac)
    \\ full_simp_tac std_ss [REPLICATE_SNOC])
  \\ full_simp_tac std_ss []
  \\ full_simp_tac std_ss [SNOC_APPEND,APPEND_ASSOC]
QED

Theorem mw2n_REPLICATE[local]:
  ∀n. mw2n (REPLICATE n 0x0w) = 0
Proof
  Induct >- EVAL_TAC
  \\ asm_simp_tac std_ss [REPLICATE,mw2n_def,w2n_n2w,ZERO_LT_dimword]
QED

Theorem mw_ok_REPLICATE_APPEND:
  ∀n ys:'a word list. mw_ok ys ∧ ys ≠ [] ⇒ mw_ok (REPLICATE n 0w ++ ys)
Proof
  Induct \\ simp [REPLICATE, mw_ok_CLAUSES]
QED

(* add/sub *)

Definition single_add_def:
  single_add (x:'a word) (y:'a word) c =
    (x + y + b2w c, dimword (:'a) <= w2n x + w2n y + b2n c)
End

Definition mw_add_def:
  (mw_add [] ys c = ([],c)) /\
  (mw_add (x::xs) ys c =
    let (z,c1) = single_add x (HD ys) c in
    let (zs,c2) = mw_add xs (TL ys) c1 in (z::zs,c2))
End

Definition single_sub_def:
  single_sub (x:'a word) (y:'a word) c = single_add x (~y) c
End

Definition mw_sub_def:
  (mw_sub [] ys c = ([],c)) /\
  (mw_sub (x::xs) [] c =
    let (z,c1) = single_sub x 0w c in
    let (zs,c2) = mw_sub xs [] c1 in (z::zs,c2)) /\
  (mw_sub (x::xs) (y::ys) c =
    let (z,c1) = single_sub x y c in
    let (zs,c2) = mw_sub xs ys c1 in (z::zs,c2))
End

Theorem single_add_thm:
    ∀(x:'a word) y z c d.
      (single_add x y c = (z,d)) ==>
      (w2n z + dimword (:'a) * b2n d = w2n x + w2n y + b2n c)
Proof
  ntac 2 Cases_word \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ asm_simp_tac std_ss [single_add_def,w2n_n2w,LESS_MOD,b2w_def] \\ strip_tac
  \\ Cases_on ‘dimword (:'a) <= n + n' + b2n c’
  \\ full_simp_tac std_ss [word_add_n2w,GSYM NOT_LESS,w2n_n2w,b2n_def]
  \\ reverse (sg ‘(n + n' + b2n c) DIV dimword (:'a) = 1’)
  >- metis_tac [DIVISION,MULT_CLAUSES,ADD_COMM,ZERO_LT_dimword]
  \\ ‘b2n c < 2’ by (Cases_on ‘c’ \\ simp_tac std_ss [b2n_def])
  \\ ‘n + n' + b2n c - dimword (:'a) < dimword (:'a)’ by decide_tac
  \\ ‘n + n' + b2n c = dimword (:'a) + (n + n' + b2n c - dimword (:'a))’ by decide_tac
  \\ metis_tac [bitTheory.DIV_MULT_1]
QED

Theorem b2n_thm[local]:
  ∀c. b2n c = if c then 1 else 0
Proof
  Cases \\ simp_tac std_ss [b2n_def]
QED

Theorem single_add_eq:
    single_add x y c = (FST (add_with_carry (x,y:'a word,c)),
                        FST (SND (add_with_carry (x,y,c))))
Proof
  simp_tac std_ss [single_add_def,add_with_carry_def,LET_DEF,GSYM b2n_thm]
  \\ simp_tac std_ss [GSYM word_add_n2w,n2w_w2n,b2w_def]
  \\ Cases_on ‘x’ \\ Cases_on ‘y’ \\ asm_simp_tac std_ss [w2n_n2w,LESS_MOD]
  \\ simp_tac std_ss [word_add_n2w,w2n_n2w]
  \\ Cases_on ‘n + n' + b2n c < dimword (:'a)’
  \\ asm_simp_tac std_ss [LESS_MOD,DECIDE “(n <= m) = ~(m < n:num)”]
  \\ CONV_TAC ((RAND_CONV o RAND_CONV)
       (ONCE_REWRITE_CONV [MATCH_MP DIVISION ZERO_LT_dimword]))
  \\ simp_tac std_ss [DECIDE “((m = n + m:num) = (0 = n)) /\ (~(n=0) <=> 0<n)”]
  \\ simp_tac std_ss [X_LT_DIV,ZERO_LT_dimword] \\ decide_tac
QED

Theorem mw_add_thm[local]:
  ∀xs ys c (zs:'a word list) d.
    (mw_add xs ys c = (zs,d)) /\ (LENGTH xs = LENGTH ys) ==>
    (mw2n zs + dimwords (LENGTH xs) (:'a) * b2n d =
     mw2n xs + mw2n ys + b2n c)
Proof
  Induct \\ Cases_on ‘ys’ \\ simp_tac std_ss
    [mw_add_def,LENGTH,dimwords_thm,mw2n_def,DECIDE “~(SUC n = 0)”,HD,TL]
  \\ BasicProvers.LET_ELIM_TAC
  \\ qpat_x_assum ‘bb = (zs,d)’ (assume_tac o GSYM)
  \\ full_simp_tac std_ss [mw2n_def]
  \\ imp_res_tac single_add_thm
  \\ qpat_x_assum ‘∀ys. bbb’ (qspecl_then [‘t’,‘c1’] (mp_tac o RW []))
  \\ asm_simp_tac std_ss [] \\ rpt strip_tac
  \\ full_simp_tac std_ss [GSYM ADD_ASSOC,GSYM LEFT_ADD_DISTRIB,GSYM MULT_ASSOC]
  \\ decide_tac
QED

Theorem single_sub_thm[local]:
  ∀(x:'a word) y z c d.
    (single_sub x y c = (z,d)) ==>
    (w2n z + dimword (:'a) * b2n d + w2n y = w2n x + b2n c + (dimword(:'a) - 1))
Proof
  simp_tac std_ss [single_sub_def] \\ rpt strip_tac
  \\ imp_res_tac single_add_thm \\ asm_simp_tac std_ss []
  \\ simp_tac std_ss [DECIDE “(x+yy+c+y=x+c+d)=(yy+y=d:num)”]
  \\ qspec_tac (‘y’,‘y’) \\ Cases
  \\ ‘dimword (:'a) - 1 - n < dimword (:'a)’ by decide_tac
  \\ asm_simp_tac std_ss [w2n_n2w,word_1comp_n2w] \\ decide_tac
QED

Theorem mw_sub_lemma:
  ∀xs ys c (zs:'a word list) d.
    (mw_sub xs ys c = (zs,d)) /\ (LENGTH xs = LENGTH ys) ==>
    (mw2n zs + mw2n ys + dimwords (LENGTH xs) (:'a) * b2n d =
     mw2n xs + b2n c + (dimwords (LENGTH xs) (:'a) - 1)) /\
    (LENGTH zs = LENGTH xs)
Proof
  Induct \\ Cases_on ‘ys’ \\ simp_tac std_ss
    [mw_sub_def,LENGTH,dimwords_thm,mw2n_def,DECIDE “~(SUC n = 0)”,HD,TL]
  \\ BasicProvers.LET_ELIM_TAC \\ imp_res_tac single_sub_thm
  \\ qpat_x_assum ‘bb = (zs,d)’ (assume_tac o GSYM)
  \\ full_simp_tac std_ss [mw2n_def]
  \\ qpat_x_assum ‘∀ys. bbb’ (qspecl_then [‘t’,‘c1’] (mp_tac o RW []))
  \\ asm_simp_tac std_ss [] \\ rpt strip_tac
  \\ simp_tac std_ss [DECIDE “z+d*zs+(h+d*t)+d*kk*c2 = z+h+d*zs+d*t+d*kk*c2:num”]
  \\ full_simp_tac std_ss [GSYM ADD_ASSOC,GSYM LEFT_ADD_DISTRIB,GSYM MULT_ASSOC]
  \\ full_simp_tac std_ss [LEFT_ADD_DISTRIB,ADD_ASSOC,MULT_ASSOC,LENGTH]
  \\ asm_simp_tac std_ss [DECIDE “z+h+d*xs+d*c1+dd:num = (z+d*c1+h)+d*xs+dd”]
  \\ ‘0 < dimwords (LENGTH t) (:'a)’ by full_simp_tac std_ss [ZERO_LT_dimwords]
  \\ Cases_on ‘dimwords (LENGTH t) (:'a)’ \\ full_simp_tac std_ss [MULT_CLAUSES]
  \\ ‘0 < dimword (:'a)’ by full_simp_tac std_ss [ZERO_LT_dimword] \\ decide_tac
QED

Theorem mw_sub_thm[local]:
  ∀xs ys c zs d.
    (LENGTH xs = LENGTH ys) /\ mw2n ys <= mw2n xs ==>
    (mw2n (FST (mw_sub xs ys T)) = mw2n xs - mw2n ys)
Proof
  once_rewrite_tac [EQ_SYM_EQ] \\ rpt strip_tac
  \\ ‘∃zs d. mw_sub xs ys T = (zs,d)’ by metis_tac [PAIR]
  \\ imp_res_tac mw_sub_lemma \\ asm_simp_tac std_ss []
  \\ ‘0 < dimwords (LENGTH xs) (:'a)’ by full_simp_tac std_ss [ZERO_LT_dimwords]
  \\ Cases_on ‘d’ \\ full_simp_tac std_ss [b2n_def] >- decide_tac
  \\ ‘mw2n zs + mw2n ys = mw2n xs + dimwords (LENGTH xs) (:'a)’ by decide_tac
  \\ ‘mw2n zs < dimwords (LENGTH xs) (:'a)’ by metis_tac [mw2n_lt]
  \\ ‘mw2n ys < dimwords (LENGTH xs) (:'a)’ by metis_tac [mw2n_lt]
  \\ ‘F’ by decide_tac
QED

Definition mw_addv_def:
  (mw_addv [] ys c = if c then [1w] else []) /\
  (mw_addv (x::xs) ys c =
     let (y,ys2) = if ys = [] then (0w,ys) else (HD ys, TL ys) in
     let (z,c1) = single_add x y c in
       z :: mw_addv xs ys2 c1)
End

Theorem WORD_NOT_ZERO_ONE[local]:
  ~(0w = 1w)
Proof
  simp_tac std_ss [n2w_11,ZERO_LT_dimword,ONE_LT_dimword]
QED

Theorem mw_addv_thm[local]:
  ∀xs (ys:'a word list) c.
    (LENGTH ys <= LENGTH xs) ==>
    (mw2n (mw_addv xs ys c) = mw2n xs + mw2n ys + b2n c)
Proof
  Induct \\ Cases_on ‘ys’ \\ simp_tac std_ss [LENGTH] >-
   (Cases_on ‘c’ \\ simp_tac std_ss [mw_addv_def,b2n_def,
      mw2n_def,w2n_n2w,ONE_LT_dimword,mw_ok_def,LAST_DEF])
  \\ simp_tac std_ss [mw_addv_def,LET_DEF] \\ rpt strip_tac >-
   (pop_assum (qspec_then ‘[]’ assume_tac) \\ full_simp_tac std_ss [LENGTH]
    \\ ‘∃z3 c3. single_add h 0w c = (z3,c3)’ by metis_tac [PAIR]
    \\ imp_res_tac single_add_thm
    \\ full_simp_tac std_ss [mw2n_def,w2n_n2w,ZERO_LT_dimword] \\ decide_tac)
  \\ res_tac \\ full_simp_tac std_ss [HD,TL,NOT_CONS_NIL]
  \\ ‘∃z3 c3. single_add h' h c = (z3,c3)’ by metis_tac [PAIR]
  \\ imp_res_tac single_add_thm \\ full_simp_tac std_ss [mw2n_def] \\ decide_tac
QED

Theorem mw_ok_addv[local]:
  ∀xs ys c. mw_ok xs /\ mw_ok ys ==> mw_ok (mw_addv xs (ys:'a word list) c)
Proof
  Induct >- (Cases_on ‘c’
    \\ simp_tac std_ss [mw_addv_def,mw_ok_def,LAST_DEF,WORD_NOT_ZERO_ONE])
  \\ simp_tac std_ss [mw_addv_def,SPLIT_LET2] \\ simp_tac std_ss [LET_DEF]
  \\ full_simp_tac std_ss [mw_ok_CLAUSES] \\ ntac 4 strip_tac
  \\ full_simp_tac std_ss []
  \\ qabbrev_tac ‘ys2 = SND (if ys = [] then (0w,[]) else (HD ys,TL (ys:'a word list)))’
  \\ ‘mw_ok ys2’ by (qunabbrev_tac ‘ys2’
     \\ Cases_on ‘ys’ \\ full_simp_tac std_ss [NOT_CONS_NIL,TL,mw_ok_CLAUSES])
  \\ full_simp_tac std_ss []
  \\ reverse (Cases_on ‘xs’) \\ full_simp_tac std_ss [mw_addv_def,SPLIT_LET2]
  \\ simp_tac std_ss [LET_DEF,NOT_CONS_NIL]
  \\ qabbrev_tac ‘h2 = FST (if ys = [] then (0w,[]) else (HD ys,TL ys))’
  \\ qpat_x_assum ‘h <> 0w’ mp_tac \\ qspec_tac (‘h’,‘h’) \\ Cases
  \\ asm_simp_tac std_ss [n2w_11,ZERO_LT_dimword]
  \\ ‘∃z d. single_add (n2w n) h2 c = (z,d)’ by metis_tac [PAIR]
  \\ imp_res_tac single_add_thm
  \\ pop_assum mp_tac \\ asm_simp_tac std_ss [w2n_n2w]
  \\ Cases_on ‘d’ \\ asm_simp_tac std_ss [NOT_CONS_NIL,b2n_def]
  \\ qspec_tac (‘z’,‘z’) \\ Cases
  \\ asm_simp_tac std_ss [n2w_11,ZERO_LT_dimword,w2n_n2w]
QED

Theorem mw_addv_EQ_mw_add:
  ∀xs1 xs2 ys c1.
    (LENGTH ys = LENGTH xs1) ==>
    (mw_addv (xs1 ++ xs2) ys c1 =
     let (zs1,c2) = mw_add xs1 ys c1 in
     let (zs2,c3) = mw_add xs2 (MAP (\x.0w) xs2) c2 in
       zs1 ++ zs2 ++ if c3 then [1w] else [])
Proof
  Induct >-
   (Induct \\ full_simp_tac std_ss [APPEND,LENGTH,LENGTH_NIL,mw_addv_def,mw_add_def]
    >- simp_tac std_ss [LET_DEF,APPEND] \\ rpt strip_tac
    \\ full_simp_tac std_ss [MAP,HD,TL,LET_DEF] \\ Cases_on ‘single_add h 0x0w c1’
    \\ full_simp_tac std_ss [APPEND]
    \\ ‘∃ts t. mw_add xs2 (MAP (\x. 0x0w) xs2) r = (ts,t)’ by metis_tac [PAIR]
    \\ asm_simp_tac std_ss [APPEND])
  \\ Cases_on ‘ys’ \\ full_simp_tac std_ss [LENGTH,DECIDE “~(SUC n = 0)”]
  \\ full_simp_tac std_ss [APPEND,LENGTH,LENGTH_NIL,mw_addv_def,mw_add_def,
       NOT_NIL_CONS,LET_DEF,TL,HD] \\ rpt strip_tac
  \\ Cases_on ‘single_add h' h c1’ \\ asm_simp_tac std_ss []
  \\ Cases_on ‘mw_add xs1 t r’ \\ asm_simp_tac std_ss []
  \\ Cases_on ‘mw_add xs2 (MAP (\x. 0x0w) xs2) r'’
  \\ asm_simp_tac std_ss [APPEND]
QED

Theorem mw_sub_APPEND:
  ∀xs1 xs2 ys c.
    (LENGTH xs1 = LENGTH ys) ==>
    (mw_sub (xs1 ++ xs2) ys c =
     let (ts1,c) = mw_sub xs1 ys c in
     let (ts2,c) = mw_sub xs2 [] c in
       (ts1 ++ ts2,c))
Proof
  Induct \\ Cases_on ‘ys’
  \\ asm_simp_tac std_ss [mw_sub_def,APPEND,LET_DEF,LENGTH,ADD1]
  \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV)
  \\ asm_simp_tac std_ss [CONS_11,APPEND]
QED

Definition mw_subv_def:
  mw_subv xs ys = mw_fix (FST (mw_sub xs ys T))
End

Theorem mw_sub_SNOC_0[local]:
  ∀xs ys c. mw_sub xs (SNOC 0w ys) c = mw_sub xs ys c
Proof
  Induct \\ simp_tac std_ss [mw_sub_def] \\ Cases_on ‘ys’
  \\ full_simp_tac std_ss [SNOC_APPEND,APPEND,mw_sub_def]
QED

Theorem mw_sub_APPEND_0[local]:
  ∀n xs ys c. mw_sub xs (ys ++ REPLICATE n 0w) c = mw_sub xs ys c
Proof
  Induct \\ asm_simp_tac std_ss [REPLICATE_SNOC,APPEND_SNOC,mw_sub_SNOC_0]
  \\ simp_tac std_ss [REPLICATE,APPEND_NIL]
QED

Theorem mw_sub_mw_fix:
  ∀xs ys. mw_sub xs (mw_fix ys) c = mw_sub xs (ys:'a word list) c
Proof
  metis_tac [mw_sub_APPEND_0,mw_fix_thm]
QED

Theorem mw2n_APPEND_REPLICATE[local]:
  ∀ys n. mw2n ys = mw2n (ys ++ REPLICATE n 0w)
Proof
  simp_tac std_ss [mw2n_APPEND,mw2n_REPLICATE]
QED

Theorem mw_subv_thm[local]:
  ∀xs ys. mw2n ys <= mw2n xs /\ (LENGTH ys <= LENGTH xs) ==>
          (mw2n (mw_subv xs ys) = mw2n xs - mw2n ys)
Proof
  simp_tac std_ss [mw_subv_def,mw2n_mw_fix] \\ rpt strip_tac
  \\ once_rewrite_tac [(GSYM mw_sub_APPEND_0)
       |> Q.SPECL [‘(LENGTH (xs:'a word list) - LENGTH (ys:'a word list))’,
                   ‘xs’,‘ys’,‘T’]] \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ qspecl_then [‘ys’,
     ‘(LENGTH (xs:'a word list) - LENGTH (ys:'a word list))’]
     assume_tac mw2n_APPEND_REPLICATE
  \\ pop_assum (fn th => simp_tac std_ss [Once th])
  \\ match_mp_tac (GSYM mw_sub_thm) \\ full_simp_tac std_ss []
  \\ asm_simp_tac std_ss [GSYM mw2n_APPEND_REPLICATE,LENGTH_APPEND,LENGTH_REPLICATE]
  \\ decide_tac
QED

Definition mwi_add_def:
  mwi_add (s,xs) (t,ys) =
    if s = t then
      if LENGTH ys <= LENGTH xs then (s, mw_addv xs ys F) else (s, mw_addv ys xs F)
    else
      if mw2n ys = mw2n xs then (F,[]) else
      if mw2n ys <= mw2n xs then (s,mw_subv xs ys) else (~s,mw_subv ys xs)
End

Definition mwi_sub_def:
  mwi_sub (s,xs) (t,ys) = mwi_add (s,xs) (~t,ys)
End

Theorem mwi_add_lemma[local]:
  ∀s t xs ys.
    mw_ok xs /\ mw_ok ys ==>
    (mw2i (mwi_add (s,xs) (t,ys)) = mw2i (s,xs) + mw2i (t,ys))
Proof
  rpt strip_tac \\ Cases_on ‘s’ \\ Cases_on ‘t’ \\ Cases_on ‘mw2n ys <= mw2n xs’
  \\ Cases_on ‘LENGTH ys <= LENGTH xs’
  \\ imp_res_tac (DECIDE “~(m<=n) ==> n <= m:num”)
  \\ imp_res_tac mw2n_LESS \\ Cases_on ‘mw2n xs = mw2n ys’
  \\ imp_res_tac (DECIDE “m<=n/\~(m=n) ==> ~(n<=m:num)”)
  \\ full_simp_tac std_ss [mwi_add_def,mw2i_def,mw_addv_thm,INT_ADD_CALCULATE,
       AC ADD_COMM ADD_ASSOC,mw_subv_thm,INT_ADD_REDUCE,mw2n_def,b2n_def]
QED

Theorem mwi_add_lemma2[local] = RW [mw_ok_n2mw,GSYM i2mw_def,mw2i_i2mw]
  (Q.SPECL [‘i<0:int’,‘j<0:int’,‘n2mw (Num (ABS i))’,‘n2mw (Num (ABS j))’] mwi_add_lemma);

Theorem mw_addv_IMP_NIL[local]:
  ∀xs ys. (mw_addv xs ys c = []) ==> (xs = [])
Proof
  Induct \\ simp_tac std_ss [mw_addv_def,SPLIT_LET2]
  \\ simp_tac std_ss [LET_DEF,NOT_CONS_NIL]
QED

Theorem n2mw_NIL:
  ∀n. (n2mw n = []) = (n = 0)
Proof
  rpt strip_tac \\ Cases_on ‘n = 0’ \\ once_rewrite_tac [n2mw_def]
  \\ asm_simp_tac std_ss [NOT_CONS_NIL]
QED

Theorem mw_ok_mw2n_0:
  ∀xs:'a word list. mw_ok xs ⇒ (mw2n xs = 0 ⇔ xs = [])
Proof
  rpt strip_tac \\ drule mw_ok_IMP_EXISTS_n2mw \\ rw []
  \\ simp [mw2n_n2mw, n2mw_NIL]
QED

Theorem n2mw_1:
  n2mw 1 = [1w]
Proof
  rw[Once n2mw_def]
  \\ ‘1 DIV dimword(:'a) = 0’
  by (
    match_mp_tac LESS_DIV_EQ_ZERO
    \\ rw[dimword_def] )
  \\ rw[n2mw_NIL]
QED

Theorem mwi_add_thm:
  ∀i j. mwi_add (i2mw i) (i2mw j) = i2mw (i + j)
Proof
  rpt strip_tac \\ match_mp_tac mw2i_EQ_IMP_EQ_i2mw
  \\ full_simp_tac std_ss [mwi_add_lemma2]
  \\ simp_tac std_ss [mwi_add_def,i2mw_def,mw2n_n2mw] \\ strip_tac
  >- srw_tac [] [mw_ok_addv,mw_ok_n2mw,mw_subv_def,mw_ok_fix,mw_ok_CLAUSES]
  \\ srw_tac [] [] \\ CCONTR_TAC \\ full_simp_tac std_ss []
  \\ imp_res_tac mw_addv_IMP_NIL \\ full_simp_tac std_ss [LENGTH,LENGTH_NIL]
  >- (full_simp_tac std_ss [mw_addv_def,n2mw_NIL] \\ intLib.COOPER_TAC)
  \\ imp_res_tac (METIS_PROVE [] “(xs = ys) ==> (mw2n xs = mw2n ys)”)
  \\ full_simp_tac std_ss [mw2n_def]
  \\ imp_res_tac (SIMP_RULE std_ss [mw2n_n2mw,GSYM AND_IMP_INTRO,
       LENGTH_n2mw_LESS_LENGTH_n2mw] (Q.SPECL [‘n2mw n’,‘n2mw m’] mw_subv_thm))
  >- (full_simp_tac std_ss [] \\ decide_tac)
  \\ ‘Num (ABS i) <= Num (ABS j)’ by intLib.COOPER_TAC
  \\ imp_res_tac (SIMP_RULE std_ss [mw2n_n2mw,GSYM AND_IMP_INTRO,
       LENGTH_n2mw_LESS_LENGTH_n2mw] (Q.SPECL [‘n2mw n’,‘n2mw m’] mw_subv_thm))
  \\ intLib.COOPER_TAC
QED

Theorem mwi_sub_lemma[local]:
  ∀s t xs ys.
      mw_ok xs /\ mw_ok ys ==>
      (mw2i (mwi_sub (s,xs) (t,ys)) = mw2i (s,xs) - mw2i (t,ys))
Proof
  asm_simp_tac std_ss [mwi_add_lemma,mwi_sub_def] \\ Cases_on ‘t’
  \\ asm_simp_tac std_ss [mw2i_def,INT_ADD_REDUCE,INT_ADD_CALCULATE,
      INT_SUB_REDUCE,INT_SUB_CALCULATE]
QED

Theorem mwi_sub_lemma2[local] = RW [mw_ok_n2mw,GSYM i2mw_def,mw2i_i2mw]
  (Q.SPECL [‘i<0:int’,‘j<0:int’,‘n2mw (Num (ABS i))’,‘n2mw (Num (ABS j))’]
    mwi_sub_lemma);

Theorem mwi_sub_thm:
    ∀i j. mwi_sub (i2mw i) (i2mw j) = i2mw (i - j)
Proof
  rpt strip_tac \\ match_mp_tac mw2i_EQ_IMP_EQ_i2mw
  \\ full_simp_tac std_ss [mwi_sub_lemma2]
  \\ simp_tac std_ss [mwi_sub_def,mwi_add_def,i2mw_def,mw2n_n2mw] \\ strip_tac
  >- srw_tac [] [mw_ok_addv,mw_ok_n2mw,mw_subv_def,mw_ok_fix,mw_ok_CLAUSES]
  \\ srw_tac [] [] \\ CCONTR_TAC \\ full_simp_tac std_ss []
  \\ imp_res_tac mw_addv_IMP_NIL \\ full_simp_tac std_ss [LENGTH,LENGTH_NIL]
  >- (full_simp_tac std_ss [mw_addv_def,n2mw_NIL] \\ intLib.COOPER_TAC)
  \\ imp_res_tac (METIS_PROVE [] “(xs = ys) ==> (mw2n xs = mw2n ys)”)
  \\ full_simp_tac std_ss [mw2n_def]
  \\ imp_res_tac (SIMP_RULE std_ss [mw2n_n2mw,GSYM AND_IMP_INTRO,
       LENGTH_n2mw_LESS_LENGTH_n2mw] (Q.SPECL [‘n2mw n’,‘n2mw m’] mw_subv_thm))
  \\ full_simp_tac std_ss [] >- decide_tac
  \\ ‘Num (ABS i) <= Num (ABS j)’ by intLib.COOPER_TAC
  \\ imp_res_tac (SIMP_RULE std_ss [mw2n_n2mw,GSYM AND_IMP_INTRO,
       LENGTH_n2mw_LESS_LENGTH_n2mw] (Q.SPECL [‘n2mw n’,‘n2mw m’] mw_subv_thm))
  \\ decide_tac
QED


(* mul *)

Definition single_mul_def:
  single_mul (x:'a word) (y:'a word) (c:'a word) =
    (x * y + c, n2w ((w2n x * w2n y + w2n c) DIV dimword (:'a)):'a word)
End

Definition single_mul_add_def:
  single_mul_add p q k s =
    let (x,kc) = single_mul p q k in
    let (zs,c) = mw_add [x;kc] [s;0w] F in
      (HD zs, HD (TL zs))
End

Definition mw_mul_pass_def:
  (mw_mul_pass x [] zs k = [k]) /\
  (mw_mul_pass x (y::ys) zs k =
    let (y1,k1) = single_mul_add x y k (HD zs) in
      y1 :: mw_mul_pass x ys (TL zs) k1)
End

Definition mw_mul_def:
  (mw_mul [] ys zs = zs) /\
  (mw_mul (x::xs) ys zs =
    let zs2 = mw_mul_pass x ys zs 0w in
      HD zs2 :: mw_mul xs ys (TL zs2))
End

Definition mwi_mul_def:
  mwi_mul (s,xs) (t,ys) =
    if (xs = []) \/ (ys = []) then (F,[]) else
      (~(s = t), mw_fix (mw_mul xs ys (MAP (\x.0w) ys)))
End

Theorem single_mul_thm[local]:
  ∀(x:'a word) y k z l.
      (single_mul x y k = (z,l)) ==>
      (w2n z + dimword (:'a) * w2n l = w2n x * w2n y + w2n k)
Proof
  ntac 3 Cases_word \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ asm_simp_tac std_ss [single_mul_def,w2n_n2w,LESS_MOD,b2w_def]
  \\ ‘(n * n' + n'') DIV dimword (:'a) < dimword (:'a)’ by
      (simp_tac std_ss [DIV_LT_X,ZERO_LT_dimword]
       \\ match_mp_tac MULT_ADD_LESS_MULT \\ decide_tac)
  \\ asm_simp_tac std_ss [word_add_n2w,word_mul_n2w,w2n_n2w]
  \\ metis_tac [DIVISION,MULT_COMM,ADD_COMM,ZERO_LT_dimword]
QED

Theorem ADD_LESS_MULT[local]:
  ∀n. 1 < n ==> n + (n - 1) < n * n
Proof
  Induct \\ simp_tac std_ss [MULT_CLAUSES] \\ rpt strip_tac
  \\ Cases_on ‘1<n’ \\ res_tac >- decide_tac
  \\ ‘n = 1’ by decide_tac \\ asm_simp_tac std_ss []
QED

Theorem single_mul_add_thm:
    ∀(p:'a word) q k1 k2 x1 x2.
      (single_mul_add p q k1 k2 = (x1,x2)) ==>
      (w2n x1 + dimword (:'a) * w2n x2 = w2n p * w2n q + w2n k1 + w2n k2)
Proof
  simp_tac std_ss [single_mul_add_def] \\ BasicProvers.LET_ELIM_TAC
  \\ pop_assum (assume_tac o GSYM) \\ full_simp_tac std_ss []
  \\ imp_res_tac mw_add_thm \\ full_simp_tac bool_ss [LENGTH,dimwords_thm]
  \\ full_simp_tac std_ss [mw2n_def,w2n_n2w,ZERO_LT_dimword,b2n_def]
  \\ ‘∃z1 z2. zs = [z1;z2]’ by
   (qpat_x_assum ‘mw_add _ _ _ = _’ mp_tac \\ full_simp_tac std_ss [mw_add_def]
    \\ BasicProvers.LET_ELIM_TAC \\ full_simp_tac std_ss [] \\ metis_tac [])
  \\ full_simp_tac std_ss [HD,TL,mw2n_def]
  \\ imp_res_tac single_mul_thm \\ full_simp_tac std_ss []
  \\ Cases_on ‘c’ \\ full_simp_tac std_ss [b2n_def] \\ CCONTR_TAC
  \\ ‘dimword (:'a) * dimword (:'a) <= w2n p * w2n q + w2n k1 + w2n k2’ by decide_tac
  \\ pop_assum mp_tac \\ asm_simp_tac std_ss [GSYM NOT_LESS]
  \\ ‘w2n p < dimword (:'a) /\ w2n k1 < dimword (:'a)’ by metis_tac [w2n_lt]
  \\ ‘w2n q < dimword (:'a) /\ w2n k2 < dimword (:'a)’ by metis_tac [w2n_lt]
  \\ ‘w2n p <= dimword (:'a) - 1’ by decide_tac
  \\ ‘w2n q <= dimword (:'a) - 1’ by decide_tac
  \\ ‘w2n p * w2n q <= (dimword (:'a) - 1) * (dimword (:'a) - 1)’ by metis_tac [LESS_MONO_MULT2]
  \\ full_simp_tac std_ss [LEFT_SUB_DISTRIB,RIGHT_SUB_DISTRIB,GSYM SUB_PLUS]
  \\ assume_tac (MATCH_MP ADD_LESS_MULT ONE_LT_dimword)
  \\ qabbrev_tac ‘d = dimword(:'a)’ \\ decide_tac
QED

Theorem mw_mul_pass_thm[local]:
  ∀ys zs (x:'a word) k.
      (LENGTH ys = LENGTH zs) ==>
      (mw2n (mw_mul_pass x ys zs k) = w2n x * mw2n ys + mw2n zs + w2n k) /\
      (LENGTH (mw_mul_pass x ys zs k) = LENGTH ys + 1)
Proof
  Induct \\ Cases_on ‘zs’ \\ simp_tac std_ss
    [mw_mul_pass_def,LENGTH,dimwords_thm,mw2n_def,DECIDE “~(SUC n = 0)”,HD,TL]
  \\ pop_assum (qspec_then ‘t’ assume_tac) \\ rpt strip_tac
  \\ BasicProvers.LET_ELIM_TAC
  \\ full_simp_tac std_ss [mw2n_def,LEFT_ADD_DISTRIB,LENGTH,ADD1,TL]
  \\ imp_res_tac single_mul_add_thm \\ decide_tac
QED

Theorem mw_mul_thm:
    ∀xs ys (zs:'a word list).
      (LENGTH ys = LENGTH zs) ==>
      (mw2n (mw_mul xs ys zs) = mw2n xs * mw2n ys + mw2n zs)
Proof
  Induct \\ simp_tac std_ss [mw_mul_def,mw2n_def] \\ rpt strip_tac
  \\ simp_tac std_ss [LET_DEF,mw2n_def]
  \\ qspecl_then [‘ys’,‘zs’,‘h’,‘0w’] (strip_assume_tac o UNDISCH) mw_mul_pass_thm
  \\ qabbrev_tac ‘qs = mw_mul_pass h ys zs (0w:'a word)’ \\ pop_assum (K all_tac)
  \\ Cases_on ‘qs’ \\ full_simp_tac std_ss [LENGTH,DECIDE “~(0 = SUC n)”,ADD1]
  \\ full_simp_tac std_ss [TL,HD,mw2n_def,w2n_n2w,ZERO_LT_dimword]
  \\ decide_tac
QED

Theorem Num_ABS_EQ_0[local]:
  ∀i. (Num (ABS i) = 0) = (i = 0)
Proof
  intLib.COOPER_TAC
QED

Theorem NUM_EXISTS[local]:
  ∀i. ∃n. ABS i = & n
Proof
  gen_tac \\ qexists_tac ‘Num (ABS i)’ \\ simp [INT_OF_NUM, INT_ABS_POS]
QED

Theorem mwi_mul_thm:
    ∀i j. mwi_mul (i2mw i) (i2mw j) = i2mw (i * j)
Proof
  rpt strip_tac
  \\ simp_tac std_ss [i2mw_def,mwi_mul_def,n2mw_NIL,Num_ABS_EQ_0]
  \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ Cases_on ‘i = 0’
  >- asm_simp_tac std_ss [n2mw_NIL,Num_ABS_EQ_0,INT_MUL_REDUCE,INT_LT_REFL]
  \\ Cases_on ‘j = 0’
  >- asm_simp_tac std_ss [n2mw_NIL,Num_ABS_EQ_0,INT_MUL_REDUCE,INT_LT_REFL]
  \\ ‘i * j < 0 <=> ~(i < 0 <=> j < 0)’ by
        (simp_tac std_ss [INT_MUL_SIGN_CASES] \\ intLib.COOPER_TAC)
  \\ asm_simp_tac std_ss [] \\ srw_tac [] [] \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ match_mp_tac IMP_EQ_n2mw \\ asm_simp_tac std_ss [mw_ok_fix]
  \\ asm_simp_tac std_ss [mw2n_mw_fix,LENGTH_MAP,mw_mul_thm,mw2n_n2mw,
       RW [APPEND,mw2n_def] (Q.SPEC ‘[]’ mw2n_MAP_ZERO),GSYM INT_ABS_MUL]
  \\ qspec_then ‘i’ strip_assume_tac NUM_EXISTS
  \\ qspec_then ‘j’ strip_assume_tac NUM_EXISTS
  \\ asm_simp_tac std_ss [INT_MUL,NUM_OF_INT,AC MULT_COMM MULT_ASSOC]
QED


(* div by 2 *)

Definition mw_shift_def:
  (mw_shift [] = []) /\
  (mw_shift [w] = [w >>> 1]) /\
  (mw_shift ((w:'a word)::x::xs) =
     (w >>> 1 !! x << (dimindex (:'a) - 1)) :: mw_shift (x::xs))
End

Theorem w2n_add[local]:
  ∀x y. w2n (x + y) = (w2n x + w2n (y:'a word)) MOD dimword (:'a)
Proof
  rpt Cases \\ simp_tac std_ss [word_add_n2w,w2n_n2w,MOD_PLUS,ZERO_LT_dimword]
QED

Theorem word_LSL_n2w[local]:
  ∀m k. ((n2w m):'a word) << k = n2w (m * 2 ** k)
Proof
  simp_tac std_ss [AC MULT_ASSOC MULT_COMM,WORD_MUL_LSL,word_mul_n2w]
QED

Theorem mw_shift_thm:
  ∀xs. mw2n (mw_shift xs) = mw2n (xs:'a word list) DIV 2
Proof
  Induct \\ simp_tac std_ss [mw_shift_def,mw2n_def]
  \\ Cases_on ‘xs’ \\ asm_simp_tac std_ss [mw_shift_def,mw2n_def,w2n_lsr]
  \\ CONV_TAC (RAND_CONV (ALPHA_CONV “w:'a word”)) \\ rpt strip_tac
  \\ ‘w >>> 1 && h << (dimindex (:'a) - 1) = 0w’ by
   (simp_tac std_ss [fcpTheory.CART_EQ,word_and_def,fcpTheory.FCP_BETA,
      word_lsr_def,word_lsl_def,word_0]
    \\ rpt strip_tac \\ CCONTR_TAC
    \\ full_simp_tac std_ss [] \\ decide_tac)
  \\ imp_res_tac WORD_ADD_OR \\ pop_assum (fn th => simp_tac std_ss [GSYM th])
  \\ rpt (pop_assum (K all_tac))
  \\ qspec_tac (‘h’,‘h’) \\ qspec_tac (‘w’,‘w’) \\ Cases \\ Cases
  \\ asm_simp_tac std_ss [w2n_add,w2n_lsr,word_LSL_n2w,w2n_n2w]
  \\ full_simp_tac std_ss [dimword_def]
  \\ ‘0 < dimindex (:'a)’ by metis_tac [DIMINDEX_GT_0]
  \\ ‘dimindex (:'a) = (dimindex (:'a) - 1) + 1’ by decide_tac
  \\ qabbrev_tac ‘d = dimindex (:'a) - 1’
  \\ full_simp_tac std_ss [GSYM ADD1,EXP]
  \\ simp_tac std_ss [RW1 [MULT_COMM] (GSYM MOD_COMMON_FACTOR)]
  \\ ‘n DIV 2 + n' MOD 2 * 2 ** d < 2 * 2 ** d’ by
    (once_rewrite_tac [ADD_COMM] \\ match_mp_tac MULT_ADD_LESS_MULT
     \\ full_simp_tac std_ss [DIV_LT_X,AC MULT_COMM MULT_ASSOC,EXP])
  \\ asm_simp_tac std_ss [GSYM MULT_ASSOC]
  \\ asm_simp_tac std_ss [RW1 [ADD_COMM] (RW1 [MULT_COMM] ADD_DIV_ADD_DIV)]
  \\ simp_tac std_ss [LEFT_ADD_DISTRIB,MULT_ASSOC,ADD_ASSOC]
  \\ ‘n' = n' DIV 2 * 2 + n' MOD 2’ by metis_tac [DIVISION,DECIDE “0<2”]
  \\ pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th])))
  \\ simp_tac std_ss [LEFT_ADD_DISTRIB,MULT_ASSOC,ADD_ASSOC]
  \\ simp_tac std_ss [AC ADD_COMM ADD_ASSOC, AC MULT_COMM MULT_ASSOC]
QED

Theorem LENGTH_mw_shift:
    ∀xs. LENGTH (mw_shift xs) = LENGTH xs
Proof
  Induct \\ simp_tac std_ss [LENGTH,mw_shift_def]
  \\ Cases_on ‘xs’ \\ asm_simp_tac std_ss [LENGTH,mw_shift_def]
QED


(* compare *)

val mw_cmp_def = tDefine "mw_cmp" ‘
  mw_cmp xs ys = if xs = [] then NONE else
                 if LAST xs = LAST ys then
                   mw_cmp (BUTLAST xs) (BUTLAST ys)
                 else SOME (LAST xs <+ LAST ys)’
  (WF_REL_TAC ‘measure (LENGTH o FST)’ \\ Cases \\ Cases
   \\ simp_tac std_ss [LENGTH_BUTLAST,NOT_NIL_CONS,LENGTH])

Definition mw_compare_def:
  mw_compare xs ys =
    if LENGTH xs < LENGTH ys then SOME (0 < 1) else
    if LENGTH ys < LENGTH xs then SOME (1 < 0) else mw_cmp xs ys
End

Definition option_eq_def:
  (option_eq b NONE = NONE) /\
  (option_eq b (SOME x) = SOME (~(b = x)))
End

Definition mwi_compare_def:
  mwi_compare (s,xs) (t,ys) =
    if s = t then option_eq s (mw_compare xs ys) else SOME s
End

Definition mwi_lt_def:
  mwi_lt s_xs t_ys = (mwi_compare s_xs t_ys = SOME T)
End

Definition mwi_eq_def:
  mwi_eq s_xs t_ys = (mwi_compare s_xs t_ys = NONE)
End

Theorem LAST_IMP_mw2n_LESS_mw2n[local]:
  ∀xs ys. (LENGTH xs = LENGTH ys) /\ (LAST xs <+ LAST ys) /\ ~(xs = []) ==>
            mw2n xs < mw2n ys
Proof
  strip_tac \\ ‘(xs = []) \/ ∃x xs1. xs = SNOC x xs1’ by metis_tac [SNOC_CASES]
  \\ strip_tac \\ ‘(ys = []) \/ ∃y ys1. ys = SNOC y ys1’ by metis_tac [SNOC_CASES]
  \\ asm_simp_tac std_ss [LENGTH_SNOC,LENGTH,DECIDE “~(SUC n = 0)”,LAST_SNOC]
  \\ simp_tac std_ss [SNOC_APPEND,mw2n_APPEND,mw2n_def] \\ rpt strip_tac
  \\ once_rewrite_tac [ADD_COMM] \\ once_rewrite_tac [MULT_COMM]
  \\ match_mp_tac MULT_ADD_LESS_MULT_ADD
  \\ full_simp_tac std_ss [mw2n_lt,WORD_LO] \\ metis_tac [mw2n_lt]
QED

Theorem mw_cmp_thm:
    ∀xs ys. (LENGTH ys = LENGTH xs) ==>
            (mw_cmp xs ys = if mw2n xs = mw2n ys then NONE else
                              SOME (mw2n xs < mw2n ys))
Proof
  ho_match_mp_tac SNOC_INDUCT \\ rpt strip_tac \\ once_rewrite_tac [mw_cmp_def]
  >- full_simp_tac std_ss [LENGTH,LENGTH_NIL]
  \\ ‘(ys = []) \/ ∃z zs. ys = SNOC z zs’ by metis_tac [SNOC_CASES]
  \\ full_simp_tac std_ss [LENGTH,DECIDE “~(0 = SUC n)”,LENGTH_SNOC]
  \\ full_simp_tac std_ss [LAST_SNOC,NOT_NIL_SNOC]
  \\ Cases_on ‘x = z’ \\ asm_simp_tac std_ss [FRONT_SNOC]
  >- asm_simp_tac std_ss [SNOC_APPEND,mw2n_APPEND]
  \\ Cases_on ‘x <+ z’ \\ asm_simp_tac std_ss [] >-
   (reverse (sg ‘mw2n (SNOC x xs) < mw2n (SNOC z zs)’) >- decide_tac
    \\ metis_tac [LAST_IMP_mw2n_LESS_mw2n,LENGTH_SNOC,LAST_SNOC,NOT_NIL_SNOC])
  \\ match_mp_tac (DECIDE “n < m ==> m <> n /\ ~(m < n:num)”)
  \\ metis_tac [LAST_IMP_mw2n_LESS_mw2n,LENGTH_SNOC,LAST_SNOC,NOT_NIL_SNOC,
                 WORD_LOWER_LOWER_CASES]
QED

Theorem LENGTH_LESS_IMP_mw2n_LESS:
    ∀(xs:'a word list) (ys:'a word list).
      mw_ok xs /\ mw_ok ys /\ LENGTH xs < LENGTH ys ==> mw2n xs < mw2n ys
Proof
  rpt strip_tac \\ Q.ISPEC_THEN ‘ys:'a word list’ strip_assume_tac SNOC_CASES
  \\ full_simp_tac std_ss [LENGTH,mw_ok_def,NOT_SNOC_NIL,LAST_SNOC,LENGTH_SNOC]
  \\ simp_tac std_ss [SNOC_APPEND,mw2n_APPEND,mw2n_def]
  \\ qpat_x_assum ‘~(x = 0w)’ mp_tac \\ qspec_tac (‘x’,‘x’)
  \\ Cases \\ asm_simp_tac std_ss [n2w_11,w2n_n2w,ZERO_LT_dimword]
  \\ rpt strip_tac \\ Q.ISPEC_THEN ‘xs:'a word list’ assume_tac mw2n_lt
  \\ ‘dimwords (LENGTH xs) (:'a) <= dimwords (LENGTH l) (:'a)’ by
       (simp_tac std_ss [dimwords_def] \\ decide_tac)
  \\ ‘0 < dimwords (LENGTH l) (:'a)’ by full_simp_tac std_ss [ZERO_LT_dimwords]
  \\ Cases_on ‘n’ \\ full_simp_tac std_ss [MULT_CLAUSES] \\ decide_tac
QED

Theorem mw2n_LESS_IMP_LENGTH_LESS_EQ:
    ∀xs:'a word list ys:'a word list.
      mw_ok xs /\ mw_ok ys /\ mw2n xs < mw2n ys ==> LENGTH xs <= LENGTH ys
Proof
  simp_tac std_ss [GSYM NOT_LESS] \\ rpt strip_tac
  \\ imp_res_tac LENGTH_LESS_IMP_mw2n_LESS \\ decide_tac
QED

Theorem mw_compare_thm:
    ∀xs ys. mw_ok xs /\ mw_ok ys ==>
            (mw_compare xs ys = if mw2n xs = mw2n ys then NONE else
                                  SOME (mw2n xs < mw2n ys))
Proof
  rpt strip_tac \\ asm_simp_tac std_ss [mw_compare_def]
  \\ Cases_on ‘LENGTH xs = LENGTH ys’ \\ asm_simp_tac std_ss [mw_cmp_thm]
  \\ ‘LENGTH xs < LENGTH ys \/ LENGTH ys < LENGTH xs’ by decide_tac
  \\ imp_res_tac LENGTH_LESS_IMP_mw2n_LESS
  \\ imp_res_tac (DECIDE “m < n ==> ~(n < m) /\ ~(m = n:num)”)
  \\ asm_simp_tac std_ss []
QED

Theorem mwi_compare_thm:
    ∀i j. mwi_compare (i2mw i) (i2mw j) = if i = j then NONE else SOME (i < j)
Proof
  simp_tac std_ss [i2mw_def,mwi_compare_def,mw_compare_thm,mw_ok_n2mw,mw2n_n2mw]
  \\ rpt strip_tac \\ Cases_on ‘i = j’ \\ asm_simp_tac std_ss [option_eq_def]
  \\ reverse (Cases_on ‘i < 0 <=> j < 0’) \\ asm_simp_tac std_ss [] >- intLib.COOPER_TAC
  \\ Cases_on ‘i < 0’ \\ Cases_on ‘j < 0’ \\ srw_tac [] [option_eq_def,INT_ABS]
  \\ intLib.COOPER_TAC
QED

Theorem mw_subv_NOT_NIL:
    ∀xs ys. mw_ok xs /\ mw_ok ys /\ mw2n xs < mw2n ys ==> ~(mw_subv ys xs = [])
Proof
  rpt strip_tac \\ imp_res_tac mw2n_LESS_IMP_LENGTH_LESS_EQ
  \\ ‘mw2n xs <= mw2n ys’ by decide_tac \\ imp_res_tac mw_subv_thm
  \\ pop_assum mp_tac \\ asm_simp_tac std_ss [mw2n_def] \\ decide_tac
QED


(* alternative compare *)

Definition mw_cmp_alt_def:
  (mw_cmp_alt [] ys b = b) /\
  (mw_cmp_alt (x::xs) ys b =
     mw_cmp_alt xs (TL ys) (if x = HD ys then b else
                            if x <+ HD ys then SOME T else SOME F))
End

Theorem mw_cmp_CONS[local]:
  ∀xs ys.
      (LENGTH xs = LENGTH ys) ==>
      (mw_cmp (x::xs) (y::ys) =
        case mw_cmp xs ys of NONE => mw_cmp [x] [y] | t => t)
Proof
  ho_match_mp_tac (fetch "-" "mw_cmp_ind") \\ rpt strip_tac
  \\ ‘(xs = []) \/ ∃x1 l1. xs = SNOC x1 l1’ by metis_tac [SNOC_CASES]
  \\ ‘(ys = []) \/ ∃x2 l2. ys = SNOC x2 l2’ by metis_tac [SNOC_CASES]
  \\ full_simp_tac (srw_ss()) [EVAL “mw_cmp [] []”]
  \\ simp_tac (srw_ss()) [Once mw_cmp_def,LAST_DEF,FRONT_DEF]
  \\ full_simp_tac std_ss [GSYM SNOC_APPEND,FRONT_SNOC]
  \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ simp_tac (srw_ss()) [Once mw_cmp_def,LAST_SNOC,FRONT_SNOC]
  \\ Cases_on ‘x1 = x2’ \\ full_simp_tac std_ss []
QED

Theorem mw_cmp_alt_lemma[local]:
  ∀xs ys res.
      (LENGTH xs = LENGTH ys) ==>
      (mw_cmp_alt xs ys res =
         case mw_cmp xs ys of NONE => res | SOME t => SOME t)
Proof
  Induct \\ Cases_on ‘ys’ \\ full_simp_tac (srw_ss()) []
  \\ simp_tac (srw_ss()) [mw_cmp_alt_def,HD,TL]
  >- (strip_tac \\ EVAL_TAC)
  \\ rpt strip_tac \\ Cases_on ‘h = h'’ \\ full_simp_tac std_ss []
  \\ qpat_x_assum ‘∀xx.bb’ (qspec_then ‘t’ mp_tac)
  \\ full_simp_tac std_ss [] \\ rpt strip_tac
  \\ asm_simp_tac std_ss [Once mw_cmp_CONS]
  \\ Cases_on ‘mw_cmp xs t’ \\ full_simp_tac std_ss []
  \\ EVAL_TAC \\ Cases_on ‘h = h'’ \\ full_simp_tac (srw_ss()) []
  \\ srw_tac [] []
QED

Theorem mw_cmp_alt_thm:
    (LENGTH xs = LENGTH ys) ==>
    (mw_cmp xs ys = mw_cmp_alt xs ys NONE)
Proof
  Cases_on ‘mw_cmp xs ys’ \\ asm_simp_tac std_ss [mw_cmp_alt_lemma]
QED


(* Division *)

(* Following will be a definition of a division algorithm miming that
   described by Donald E. Knuth in "The Art of Computer
   Programming". (Found in "Volume II: Seminumerical Algorithms", on
   pages 270-273 in the most recent edition (3rd edition, 1997)).

   It is meant to compute the quotient of a word list x_{1}...x_{m+n}
   by a word list y_{1}...y{n} where n and m are natural numbers, and
   the words have arbitrary dimension b = 2 ^ k, for some given
   natural k.

   For this section, the digits of the word-list inputs are ordered in
   reverse - that is, with the most significant bit as head *)

(* General Definitions *)

Definition mw_mul_by_single_def:
  mw_mul_by_single (x:'a word) (ys:'a word list) =
    mw_mul_pass x ys (k2mw (LENGTH ys) 0) 0w
End

Theorem LENGTH_mw_mul_pass:
    ∀ys zs (x:'a word) k.
      (LENGTH (mw_mul_pass x ys zs k) = LENGTH ys + 1)
Proof
  Induct \\ Cases_on ‘zs’
  \\ full_simp_tac (srw_ss()) [mw_mul_pass_def,single_mul_add_def,LET_DEF,
       single_mul_def,mw_add_def,single_add_def] \\ decide_tac
QED

Theorem LENGTH_mw_mul_by_single:
    (LENGTH (mw_mul_by_single x ys) = LENGTH ys + 1)
Proof
  simp_tac std_ss [LENGTH_mw_mul_pass,mw_mul_by_single_def]
QED

Theorem PULL_CONJ[local] = METIS_PROVE [] “∀a b c.( a ==> b /\ c) ==>(a ==> b) /\ (a ==> c)”;

(*   Two theorems and corresponding tactics for handling equations
     in a more "high-level" way, compared with the ones I know.          *)

Theorem EQ_M_R_S_i[local] =
  GEN_ALL (CONJUNCT2
   (MP (Q.SPECL [‘m*n < p*n’,‘0<n’,‘m<p’] PULL_CONJ)
        ((fn (x,y) => x) (EQ_IMP_RULE (SPEC_ALL LT_MULT_RCANCEL)))));

val EQT_M_R_S_i = fn x => (match_mp_tac (Q.SPECL [‘xxx’,x,‘yyy’] EQ_M_R_S_i))

Theorem EQ_A_S_R_2:
    ∀c d a b. d <= c /\ a + c < b + d ==> a < b
Proof
  rpt strip_tac  >> rw_tac arith_ss[]
QED

val EQT_A_S_R_2 =
  (* If the goal is ‘a < b’ and ‘c <= d’ is an assumption, transforms current goal into ‘a + c < b + d’ *)
  fn (c,d) =>
    (match_mp_tac
    (Q.SPECL [c,d,‘xxx’,‘yyy’] EQ_A_S_R_2)
    >> strip_tac >- metis_tac[]);

(* division arithmetic lemmas*)

Theorem DIV_thm2:
    0 < b /\ a < c * b ==> a DIV b < c
Proof
  strip_tac >> metis_tac[DIV_LT_X]
QED

Theorem DIV_thm3:
    ∀a b. 0 < b ==> (a DIV b * b <= a)
Proof
  rpt strip_tac >> imp_res_tac DIVISION >> metis_tac[LESS_EQ_ADD]
QED

Theorem DIV_thm4:
    ∀a b. 0 < b ==> (a - a DIV b * b < b)
Proof
  rpt strip_tac >> imp_res_tac DIVISION >>
  metis_tac[MOD_LESS_EQ,DIV_thm3,CANCEL_SUB,ADD_SUB,ADD_COMM]
QED

Theorem DIV_thm4_bis:
    ∀a b. 0 < b ==> a < b + a DIV b * b
Proof strip_tac >>
  metis_tac[DIV_EQ_X,MULT,ADD_COMM]
QED

Theorem DIV_thm1:
    0 < b /\ b <= c ==> a DIV c <= a DIV b
Proof
  strip_tac >> qsuff_tac ‘a < (a DIV b + 1) * c’ >- (
  strip_tac >> metis_tac[LESS_LESS_EQ_TRANS,DIV_LE_X]) >>
  match_mp_tac LESS_LESS_EQ_TRANS >> exists_tac “(a DIV b + 1)*b” >> strip_tac >-
  metis_tac[DIV_thm4_bis,RIGHT_ADD_DISTRIB,MULT_LEFT_1,ADD_COMM] >>
  metis_tac[MULT_COMM,LESS_MONO_MULT]
QED

Theorem DIV_thm5:
    0 < b /\ a - q*b < b ==> (q >= a DIV b)
Proof
  rw[GREATER_EQ] >> rw[DIV_LE_X] >> srw_tac[ARITH_ss][]
QED

(* word & multiWord general *)

Theorem NOT_0w_bis:
    w <> 0w ==> 0 < w2n w
Proof
  Cases_on ‘w’>> fs [] >> decide_tac
QED

Theorem dimwords_dimword:
    ∀n. dimwords n (:'a) = dimword(:'a) ** n
Proof
  rw[dimwords_def,dimword_def,Once MULT_COMM] >>
  Induct_on ‘n’ >- rw[] >>
  metis_tac[MULT_COMM,MULT,EXP,EXP_ADD]
QED

Theorem mw2n_msf:
    ∀(x:'a word) xs. mw2n (xs++[x]) = mw2n xs + dimwords (LENGTH xs) (:'a) * w2n x
Proof
  Induct_on ‘xs’ >>
  lrw[mw2n_def, EXP,dimwords_def,dimword_def,LEFT_ADD_DISTRIB] >>
  rewrite_tac[MULT,DECIDE “z * dimindex (:'a) = dimindex (:'a) * z”] >>
  metis_tac[MULT_ASSOC,EXP_ADD,ADD_COMM]
QED

Theorem mw2n_msf_NIL:
    ∀(xs:'a word list). (xs <> []) /\
                        (mw2n xs < dimwords (LENGTH (FRONT xs)) (:'a)) ==>
                        (mw2n xs = mw2n (FRONT xs))
Proof
  rpt strip_tac >>
  ‘mw2n xs = mw2n (FRONT xs ++ [LAST xs])’ by metis_tac[APPEND_FRONT_LAST] >>
  pop_assum (fn x => full_simp_tac std_ss [x,mw2n_msf]) >>
  metis_tac[LESS_EQ_ADD,ADD_COMM,LESS_EQ_LESS_TRANS,LT_MULT_CANCEL_RBARE]
QED

Theorem mw2n_k2mw_0:
    ∀x. mw2n ((k2mw x 0):'a word list) = 0
Proof
  Induct_on ‘x’ >- metis_tac[k2mw_def,mw2n_def] >>
  ‘0 DIV dimword(:'a) = 0’ by metis_tac[ZERO_LT_dimword,ZERO_DIV] >>
  rw_tac std_ss [word_0_n2w,k2mw_def,mw2n_def]
QED

Theorem mw_mul_by_single_lemma:
    ∀(x:'a word) (ys:'a word list).
    (mw2n (mw_mul_by_single x ys) = w2n x * mw2n ys) /\
    (LENGTH (mw_mul_by_single x ys) = LENGTH ys + 1)
Proof
  rpt strip_tac >>
  rewrite_tac[mw_mul_by_single_def] >>
  ‘LENGTH (ys:'a word list) = LENGTH ((k2mw (LENGTH ys) 0): 'a word list)’
  by metis_tac[LENGTH_k2mw] >>
  imp_res_tac (SPEC_ALL mw_mul_pass_thm) >> lrw[mw2n_k2mw_0]
QED

Theorem word_reverse_lsl[local]:
  ∀w n. word_reverse (w << n) = (word_reverse w >>> n):'a word
Proof
  full_simp_tac std_ss [word_reverse_def,word_lsl_def,word_lsr_def,
    fcpTheory.CART_EQ,fcpTheory.FCP_BETA] \\ rpt strip_tac
  \\ ‘(dimindex (:'a) - 1 - i) < dimindex (:'a)’ by decide_tac
  \\ Cases_on ‘i + n < dimindex (:'a)’
  \\ full_simp_tac std_ss [fcpTheory.FCP_BETA]
  \\ ‘i + n < dimindex (:'a) <=> n <= dimindex (:'a) - 1 - i’ by decide_tac
  \\ full_simp_tac std_ss [fcpTheory.FCP_BETA,SUB_PLUS]
QED

Theorem word_reverse_EQ_ZERO[local]:
  ∀w:'a word. (word_reverse w = 0w) = (w = 0w)
Proof
  full_simp_tac std_ss
   [fcpTheory.CART_EQ,fcpTheory.FCP_BETA,word_reverse_def,word_0]
  \\ rpt strip_tac \\ eq_tac \\ rpt strip_tac
  \\ ‘dimindex (:'a) - 1 - i < dimindex (:'a)’ by decide_tac \\ res_tac
  \\ ‘dimindex (:'a) - 1 - (dimindex (:'a) - 1 - i) = i’ by decide_tac
  \\ full_simp_tac std_ss []
QED

val calc_d_def = tDefine "calc_d" ‘

(* Following is an algorithm that computes the normalisation factor
   (named d in Knuth's discussion) by which both xs and ys are multiplied
   to ensure that the most significant figure of ys in greater or equal to
   b / 2

   Since we are working with word-size b = 2 ^ k for some natural k,
   we produce the factor by multiplying the mentioned figure by 2
   successively until b / 2 is reached.  *)

  calc_d (v1:'a word, d:'a word) =
    if (v1 = 0w) \/ word_msb(v1) then d else
      calc_d (v1 * 2w, d * 2w)’
  (WF_REL_TAC ‘measure (\(v1,d). w2n (word_reverse v1))’
   \\ simp_tac std_ss [WORD_MUL_LSL |> Q.SPECL [‘w’,‘1’] |>
          SIMP_RULE std_ss [Once WORD_MULT_COMM] |> GSYM]
   \\ full_simp_tac std_ss [word_reverse_lsl,w2n_lsr]
   \\ rpt strip_tac
   \\ ‘~(word_reverse v1 = 0w)’ by full_simp_tac std_ss [word_reverse_EQ_ZERO]
   \\ Cases_on ‘word_reverse v1’
   \\ full_simp_tac (srw_ss()) [DIV_LT_X] \\ decide_tac);

val calc_d_ind = fetch "-" "calc_d_ind"

(* Definition *)

Definition single_div_def:
  (single_div (x1:'a word) (x2:'a word) (y:'a word) =
  (n2w ((w2n x1 * dimword (:'a) + w2n x2) DIV w2n y): 'a word,
   n2w ((w2n x1 * dimword (:'a) + w2n x2) MOD w2n y): 'a word))
End

val mw_div_by_single_def = tDefine "mw_div_by_single" ‘

(* This algorithm forms the quotient of a multi-word number
   x_{1}x_{2}x_{3}...x_{n} by a single word y using the classic
   Euclidean division algorithm *)

  (mw_div_by_single [] (y:'a word) = [0w]:'a word list) /\
  (mw_div_by_single ([x]:'a word list) (y:'a word) = (\(a,b).if w2n x < w2n y then [b] else a::[b]) (single_div 0w x y)) /\
  (mw_div_by_single (x1::x2::xs:'a word list) (y:'a word) =
    if (w2n x1 < w2n y) \/ (w2n y = 0)
      then let (q,r) = single_div x1 x2 y in
      q::(mw_div_by_single (r::xs) y)
      else let (q,r) = single_div 0w x1 y in
      q::(mw_div_by_single (r::x2::xs) y))’

  (WF_REL_TAC‘measure(\(xs,y). if w2n (HD xs) < w2n y
                             then 2 * LENGTH xs
                             else 2 * LENGTH xs + 1)’ >>
   lrw[single_div_def] >>
   Cases_on ‘y = 0w’ >- metis_tac[] >>
   ‘0 < w2n y’ by metis_tac[w2n_eq_0,NOT_ZERO_LT_ZERO] >>
   metis_tac[MOD_LESS,MOD_LESS_EQ,ZERO_LT_dimword,LESS_EQ_LESS_TRANS])

val mw_div_by_single_ind = fetch "-" "mw_div_by_single_ind"

Definition mw_simple_div_def:
  (mw_simple_div x [] y = ([],x,T)) /\
  (mw_simple_div x (x1::xs) y =
     let c1 = (x <+ y) in
     let (q,r) = single_div x x1 y in
     let (qs,r,c) = mw_simple_div r xs y in
       (q::qs,r,c /\ c1))
End

val mw_div_test_def = tDefine "mw_div_test" ‘

(* This function encloses the 3rd step "D3" of Knuth's algorithm.  It
   is meant to take input q = u_{1}u_{2} / v_{1}, and either outputs Q
   or Q + 1, where Q = U / V, U = u_{1}u_{2}u_{3}...u_{n+1},
   V = v_{1}v_{2}...v_{n} are word lists with word-size b for some
   n > 1, and Q < b.

   Both if statements rephrase Knuth's tests, replacing the value of
   the remainder r of the division u1u2 / v1 by r = u1u2 - u1u2 / v1,
   and adding values on both sides of each equation to avoid
   substractions.  *)

  mw_div_test (q:'a word) (u1:'a word) (u2:'a word) (u3:'a word) (v1:'a word) (v2:'a word)  =
    if (mw_cmp [u3;u2;u1] (mw_mul_by_single q [v2;v1])) = SOME T
    then let q2 = n2w (w2n q - 1) in
         let s = single_mul q2 v1 0w in
          if (mw_cmp [u2;u1] (FST (mw_add [FST s; SND s] [0w;1w] F))) = SOME T
          then mw_div_test q2 u1 u2 u3 v1 v2
          else q2
    else q’

  (WF_REL_TAC ‘measure (\(q,u1,u2,u3,v1,v2). w2n q)’ >>
  rpt strip_tac >>
  Cases_on ‘w2n q’ >- (
  qsuff_tac ‘mw_cmp [u3; u2; u1] (mw_mul_by_single 0w [v2; v1]) <> SOME T’ >- fs[] >>
  qpat_abbrev_tac ‘x = mw_mul_by_single 0w [v2;v1]’ >>
  qpat_abbrev_tac ‘u = [u3;u2;u1]’ >>
  ‘LENGTH x = LENGTH u’ by fs[mw_mul_by_single_lemma,Abbr‘x’,Abbr‘u’] >>
  ‘~(mw2n u < mw2n x)’ by rw[mw_mul_by_single_lemma,Abbr‘x’] >>
  fs[mw_cmp_thm]) >>
  rw[SUC_SUB1] >>
  ‘n < dimword(:'a)’ by metis_tac[w2n_lt,DECIDE “n < SUC n”,LESS_TRANS] >>
  rw[]);

val mw_div_test_ind = fetch "-" "mw_div_test_ind"

val mw_div_loop_def = tDefine "mw_div_loop"

(* This algorithm encloses the steps between the 3rd "D3" and the
   seventh "D7" which are repeated m + 1 times, where the initial
   inputs are dividend xs = x_{1}...x_{m+n} and divisor ys =
   y_{1}...y_{n}, and the normalised dividend is x_{1}...x_{m+n+1}. *)

(*     Inputs are:

       zs = x_{1}...{j+n+1}
       us = x_{j}...x_{j+n+1}   ( j = m, m-1,..., 0 )
       q = x1x2 / y1

       q is then modified through mw_div_test.

       if us < q * ys,   quotient digit is q - 1
                         and input X becomes X - (q-1) * ys
       else              quotient digit is q
                         and input X's becomes X's - q * ys     *)

 ‘mw_div_loop (zs:'a word list) (ys:'a word list) =

  if LENGTH ys < LENGTH zs
  then let (us:'a word list) = TAKE (SUC(LENGTH ys)) zs in
       let q = if w2n (HD us) < w2n (HD ys)
               then FST (single_div (HD us) (HD (TL us)) (HD ys))
               else (n2w (dimword(:'a) - 1):'a word) in
       let q2 = mw_div_test q (HD us) (HD (TL us)) (HD (TL (TL us))) (HD ys) (HD (TL ys)) in
       let q2ys = mw_mul_by_single q2 (REVERSE ys) in

       if mw_cmp (REVERSE us) q2ys = SOME T
       then let q3 = (n2w (w2n q2 - 1):'a word) in
            let q3ys = mw_mul_by_single q3 (REVERSE ys) in
            let zs2 = (REVERSE (FRONT (FST(mw_sub (REVERSE us) q3ys T)))) ++ DROP (SUC(LENGTH ys)) zs in
            q3::(mw_div_loop zs2 ys)
       else let zs2 = (REVERSE (FRONT (FST(mw_sub (REVERSE us) q2ys T)))) ++ DROP (SUC(LENGTH ys)) zs in
            q2::(mw_div_loop zs2 ys)
  else zs’

(WF_REL_TAC ‘measure (LENGTH o FST)’ >>
 rpt strip_tac >>
 qpat_abbrev_tac ‘us = (TAKE (SUC (LENGTH ys)) zs)’ >>
 qpat_abbrev_tac ‘q = (if w2n (HD us) < w2n (HD ys) then
                          FST (single_div (HD us) (HD (TL us)) (HD ys))
                        else
                          n2w (dimword (:'a) - 1))’ >>
 qpat_abbrev_tac ‘q2 =(mw_div_test q (HD us) (HD (TL us))
                       (HD (TL (TL us))) (HD ys) (HD (TL ys)))’ >>
  ‘LENGTH us = SUC (LENGTH ys)’ by metis_tac[LENGTH_TAKE,LESS_EQ] >>
 qpat_abbrev_tac ‘qys = (mw_mul_by_single _ (REVERSE ys))’ >>
 ‘LENGTH (REVERSE us) = LENGTH qys’ by metis_tac[LENGTH_REVERSE,Abbr‘qys’,mw_mul_by_single_lemma,ADD1] >>
 qpat_abbrev_tac ‘ws = FST (mw_sub (REVERSE us) qys T)’ >>

 ‘LENGTH ws = LENGTH (REVERSE us)’ by metis_tac[PAIR,mw_sub_lemma,Abbr‘ws’] >>
 lrw[] >>
 qsuff_tac ‘ws <> []’ >- metis_tac[rich_listTheory.LENGTH_BUTLAST,LENGTH_REVERSE,prim_recTheory.PRE,DECIDE “n < SUC n”] >-
 metis_tac[NULL,rich_listTheory.LENGTH_NOT_NULL,DECIDE “0 < SUC n”,LENGTH_REVERSE] >-
 metis_tac[rich_listTheory.LENGTH_BUTLAST,LENGTH_REVERSE,prim_recTheory.PRE,DECIDE “n < SUC n”] >>
 metis_tac[NULL,rich_listTheory.LENGTH_NOT_NULL,DECIDE “0 < SUC n”,LENGTH_REVERSE])

val mw_div_loop_ind = fetch "-" "mw_div_loop_ind"

(* calc_d Lemmas  *)

Theorem d_word_msb:
  ∀(a:'a word). word_msb a <=> dimword(:'a) DIV 2 <= w2n a
Proof
  Cases \\ ‘0 < dimindex (:'a)’ by full_simp_tac std_ss [DIMINDEX_GT_0]
  \\ ‘(dimindex(:'a)) - 1 < (dimindex (:'a))’ by decide_tac
  \\ ‘2 ** SUC (dimindex(:'a) - 1) = dimword (:'a)’ by
         (full_simp_tac std_ss [dimword_def] \\ decide_tac)
  \\ full_simp_tac std_ss [w2n_n2w,word_msb_def,word_index,bitTheory.BIT_def,
         bitTheory.BITS_THM2,DIV_LE_X,DIV_EQ_X,GSYM EXP]
  \\ full_simp_tac std_ss [dimword_def] \\ Cases_on ‘dimindex (:'a)’
  \\ full_simp_tac std_ss [EXP] \\ decide_tac
QED

Theorem d_lemma1:
  ∀(v1:'a word) (d:'a word) (x:'a word).
   calc_d (FST(v1,d),SND(v1,d)*x) = calc_d(v1,d) * x
Proof
  ho_match_mp_tac calc_d_ind >> rpt strip_tac >>
  rw[Once calc_d_def] >- rw[Once calc_d_def] >- rw[Once calc_d_def] >>
  fs[FST,SND] >>
  ‘∀(x1:'a word) (x2:'a word). x1 * x2 = x2 * x1’ by rw[] >>
  metis_tac[calc_d_def]
QED

Theorem d_lemma2:
  ∀(v1:'a word) (d:'a word).
  FST(v1,d) <> 0w ==>
  dimword(:'a) DIV 2 <= w2n ((calc_d (FST(v1,d),1w:'a word)) * (FST (v1,d)))
Proof

  ho_match_mp_tac calc_d_ind >> rpt strip_tac >>
  rw[Once calc_d_def] >- metis_tac[d_word_msb] >>
  fs[FST] >>
  ‘w2n d < dimword(:'a) DIV 2’ by metis_tac[d_word_msb,NOT_LESS_EQUAL] >>
  ‘0 < 2’ by decide_tac >>
  ‘(2 * w2n d) < dimword(:'a)’ by metis_tac[MULT_COMM,DIV_thm3,LESS_LESS_EQ_TRANS,LT_MULT_RCANCEL] >>
  Cases_on ‘dimword(:'a) = 2’ >- (‘w2n d = 0’ by decide_tac >> metis_tac[w2n_eq_0]) >>
  assume_tac ONE_LT_dimword >> ‘2 < dimword(:'a)’ by decide_tac >>
  ‘2w * d <> 0w’ by rw[word_mul_def] >>
  ‘2w = 1w * 2w’ by rw[] >>
  ‘calc_d(2w *d, 2w) = calc_d(2w*d,1w) * 2w’ by metis_tac[d_lemma1,FST,SND] >> pop_assum SUBST1_TAC >>
  res_tac >>rw[]
QED

Theorem d_lemma2_bis:
  ∀(v1:'a word) (d:'a word).
  FST(v1,d) <> 0w ==> calc_d (FST(v1,d),1w) <> 0w
Proof
  rpt strip_tac >> imp_res_tac d_lemma2 >>
  ‘w2n (calc_d (FST (v1,d),1w)) = 0’ by metis_tac[word_0_n2w] >>
  fs[FST,word_mul_def] >>
  metis_tac[TWO,LESS_EQ,ONE_LT_dimword,DECIDE“0<2”,prim_recTheory.LESS_NOT_EQ,DIV_GT0]
QED

Theorem d_lemma3:
  ∀(v1:'a word) (d:'a word).
  w2n (calc_d (FST(v1,d),1w:'a word)) * w2n (FST (v1,d)) < dimword(:'a)
Proof

  ho_match_mp_tac calc_d_ind >> rpt strip_tac >>
  srw_tac[][Once calc_d_def,w2n_lt] >>
  assume_tac d_lemma1 >>
  res_tac >> full_simp_tac (srw_ss())[FST,SND] >>
  ‘2w = 1w*2w’ by srw_tac[][] >>
  ‘calc_d (2w * d,2w) = 2w * (calc_d (2w * d,1w))’ by metis_tac[] >> pop_assum SUBST1_TAC >>
  qpat_abbrev_tac‘ X = calc_d (2w * d,1w)’ >>
  full_simp_tac (srw_ss())[word_mul_def] >>
  Cases_on ‘dimword(:'a) = 2’ >- full_simp_tac (srw_ss())[] >>
  assume_tac ONE_LT_dimword >>
  ‘2 < dimword(:'a)’ by decide_tac >>
  ‘2 MOD dimword(:'a) = 2’ by metis_tac[LESS_MOD] >>
  pop_assum (fn x => full_simp_tac (srw_ss())[x]) >>
  ‘w2n d < dimword(:'a) DIV 2’ by metis_tac[d_word_msb,NOT_LESS_EQUAL] >>
  ‘0 < 2’ by decide_tac >>
  ‘(2 * w2n d) < dimword(:'a)’ by metis_tac[MULT_COMM,DIV_thm3,LESS_LESS_EQ_TRANS,LT_MULT_RCANCEL] >>
  ‘(2 * w2n d) MOD dimword(:'a) = (2 * w2n d)’ by srw_tac[][LESS_MOD] >> pop_assum (fn x => full_simp_tac (srw_ss())[x]) >>
  ‘(2 * w2n X) * w2n d < dimword(:'a)’ by rw_tac arith_ss[] >>
  metis_tac[MOD_LESS_EQ,ZERO_LT_dimword,LESS_EQ_LESS_TRANS,LESS_MONO_MULT]
QED

val ENC = Excl "NORMEQ_CONV"
Theorem d_lemma4:
  ∀(v1:'a word) (d:'a word).
    ∃n. w2n (calc_d (FST(v1,d),1w)) = 2 ** n
Proof
  ho_match_mp_tac calc_d_ind >> rpt strip_tac >>
  srw_tac[][Once calc_d_def] >> res_tac >>
  full_simp_tac (srw_ss())[FST] >>
  ‘2w = 1w * 2w’ by srw_tac[][] >>
  ‘calc_d (2w * d,2w) = calc_d (2w * d,1w) * 2w’ by metis_tac[d_lemma1,FST,SND] >>
  pop_assum SUBST1_TAC >> srw_tac[][word_mul_def] >>
  rewrite_tac[dimword_def] >> assume_tac dimword_def >>  qpat_abbrev_tac ‘m = dimindex(:'a)’ >> markerLib.RM_ABBREV_TAC "m" >>
  Cases_on ‘m = 1’ >- (
  ‘w2n d < 1’ by metis_tac[d_word_msb,NOT_LESS_EQUAL,EVAL “2 ** 1 DIV 2”] >>
  ‘w2n d = 0’ by decide_tac >>
  metis_tac[w2n_eq_0]) >>
  Cases_on ‘m’ >- metis_tac[EXP,ONE_LT_dimword,prim_recTheory.LESS_NOT_EQ] >>
  ‘2 < dimword(:'a)’
    by (srw_tac[][] >> decide_tac) >>
  qpat_x_assum ‘dimword(:'a) = xxx’ (fn x => rewrite_tac [GSYM x] \\ (assume_tac x)) >>
  srw_tac[][LESS_MOD,DECIDE “2 ** n * 2 = 2 * 2 ** n”,GSYM EXP] >>
  ‘SUC n < SUC n'’
    by (qspecl_then [‘(2w:'a word)*(d:'a word)’,‘x’] assume_tac d_lemma3 >>
        qpat_x_assum ‘2 < xxx’
          (fn x => full_simp_tac (srw_ss())[FST, ENC] \\ assume_tac x) >>
        qsuff_tac ‘w2n (calc_d (2w * d, 1w)) < dimword(:'a) DIV 2’ >-
          (strip_tac >>
           ‘dimword(:'a) DIV 2 = 2 ** SUC n' DIV 2 ** 1’ by srw_tac[][] >>
           ‘dimword(:'a) DIV 2 = 2 ** n'’
               by metis_tac[SUC_SUB1,EXP_SUB,
                            DECIDE “(0 < 2) /\ (1 <= SUC n')” ] >>
           ‘ 2 ** n < 2 ** n'’ by metis_tac[] >>
           full_simp_tac (srw_ss())[]) >>
        ‘w2n (2w * d) = 2 * w2n d’
           by (srw_tac[][word_mul_def] >>
               ‘w2n d < dimword(:'a) DIV 2’
                 by metis_tac[d_word_msb,NOT_LESS_EQUAL] >>
               ‘0 < 2’ by decide_tac >>
                metis_tac[MULT_COMM,DIV_thm3,LESS_LESS_EQ_TRANS,
                          LT_MULT_RCANCEL]) >>
        pop_assum (fn x => full_simp_tac (srw_ss())[x,EXP,ENC]) >>
        pop_assum (K all_tac) >>
        pop_assum (fn x => assume_tac (RW [DECIDE “a*(b*c) = a*c*b”] x)) >>
        ‘0 < w2n d’ by metis_tac[NOT_0w_bis] >>
        once_rewrite_tac[MULT_COMM] >> srw_tac[][MULT_DIV] >>
        metis_tac[LE_MULT_CANCEL_LBARE,LESS_EQ_LESS_TRANS,MULT_COMM,
                  EQ_M_R_S_i,EXP_BASE_LT_MONO,DECIDE “1 < 2”]) >>
  imp_res_tac TWOEXP_MONO >> srw_tac[][LESS_MOD]
QED

Theorem d_lemma5:
  ∀(v1:'a word) (d:'a word).
  2 <= w2n (calc_d (FST(v1,d),1w:'a word)) ==>
  w2n (calc_d (FST(v1,d),1w:'a word)) * SUC (w2n (FST (v1,d))) <= dimword(:'a)
Proof

  rpt strip_tac >>
  rewrite_tac[dimword_def] >> assume_tac dimword_def >>  qpat_abbrev_tac ‘m = dimindex(:'a)’ >> markerLib.RM_ABBREV_TAC "m" >>
  qspecl_then [‘v1:'a word’, ‘d:'a word’] assume_tac d_lemma4 >>
  full_simp_tac (srw_ss())[] >>
  ‘n < m’ by metis_tac[EXP_BASE_LT_MONO,DECIDE “1 < 2”,w2n_lt] >>
  ‘∃p. m = n + p’ by metis_tac[LESS_EQ_EXISTS,LESS_IMP_LESS_OR_EQ] >>
  ‘w2n v1 * 2 ** n < 2 ** p * 2 ** n’ by metis_tac[d_lemma3,FST,EXP_ADD,MULT_COMM] >>
  pop_assum (fn x => assume_tac (MP (Q.SPECL [‘2 ** p’,‘2 ** n’,‘w2n (v1:'a word)’] EQ_M_R_S_i) x)) >>
  ‘2 ** p = 2 ** m DIV 2 ** n’ by metis_tac[EXP_ADD,MULT_COMM,MULT_DIV,ZERO_LT_EXP,DECIDE “0 < 2”] >>
  metis_tac[ZERO_LT_EXP,DECIDE “0<2”,ADD1,X_LT_DIV,MULT_COMM]
QED

Theorem d_clauses:
  ∀(vs:'a word list) (v1:'a word).
  (0 < w2n v1) ==>
  (0 < w2n (calc_d (v1,1w))) /\
  (mw2n (mw_mul_by_single (calc_d (v1,1w)) (REVERSE (v1::vs))) = mw2n (FRONT (mw_mul_by_single (calc_d (v1,1w)) (REVERSE (v1::vs))))) /\
  (dimword(:'a) DIV 2 <= w2n (LAST (FRONT (mw_mul_by_single (calc_d (v1,1w)) (REVERSE (v1::vs))))))
Proof

  rpt gen_tac >> strip_tac >>
  qsuff_tac ‘0 < w2n (calc_d (v1,1w))’
  >-( strip_tac >> strip_tac >- decide_tac >>
         qpat_abbrev_tac ‘X = mw_mul_by_single (calc_d (v1,1w)) (REVERSE (v1::vs))’ >>
         ‘0 < mw2n X’ by( markerLib.UNABBREV_TAC "X" >>
                rewrite_tac[mw_mul_by_single_lemma] >>
                match_mp_tac ((fn (x,y) => y) (EQ_IMP_RULE (SPEC_ALL (ZERO_LESS_MULT)))) >>
                strip_tac >- decide_tac >>
                lrw[mw2n_msf] >>
                metis_tac[ZERO_LT_EXP,ZERO_LT_dimword,ADD_COMM,LESS_EQ_ADD,LESS_LESS_EQ_TRANS,ZERO_LESS_MULT,dimwords_dimword]) >>
         ‘X <> []’ by metis_tac[mw2n_def,NOT_ZERO_LT_ZERO] >>
         qsuff_tac ‘mw2n X = mw2n (FRONT X)’
         >-( qsuff_tac ‘dimword(:'a) DIV 2 * dimwords (LENGTH vs) (:'a) <= mw2n X’
                >-( rpt strip_tac >- decide_tac >>
                       full_simp_tac std_ss [] >>
                       ‘FRONT X <> []’ by metis_tac[NOT_ZERO_LT_ZERO,mw2n_def] >>
                       ‘mw2n (FRONT X) = mw2n (FRONT (FRONT X) ++  [LAST (FRONT X)])’ by metis_tac[APPEND_FRONT_LAST] >>
                       pop_assum (fn x => full_simp_tac std_ss [x,mw2n_msf]) >>
                       ‘LENGTH (FRONT (FRONT X)) = LENGTH (vs:'a word list)’ by metis_tac[rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE,
                        LENGTH,LENGTH_REVERSE,mw_mul_by_single_lemma,ADD1,Abbr‘X’] >>
                        pop_assum (fn x => full_simp_tac std_ss [x] \\ assume_tac x) >>
                       ‘mw2n (FRONT (FRONT X)) < dimwords (LENGTH (vs:'a word list)) (:'a) ’ by metis_tac[mw2n_lt]>>
                       ‘mw2n (FRONT (FRONT X)) + dimwords (LENGTH vs) (:'a) * w2n (LAST (FRONT X))
                        < dimwords (LENGTH vs) (:'a) * (1 + w2n (LAST (FRONT X)))’
                        by metis_tac [LESS_MONO_ADD,MULT_RIGHT_1,LEFT_ADD_DISTRIB] >>
                       ‘dimword(:'a) DIV 2 < SUC (w2n (LAST (FRONT X)))’ by metis_tac[EQ_M_R_S_i,MULT_COMM,LESS_EQ_LESS_TRANS,ADD1,ADD_COMM] >>
                       decide_tac) >>
                ‘mw2n X = w2n (calc_d (v1,1w)) * mw2n (REVERSE (v1::vs))’ by metis_tac[mw_mul_by_single_lemma,Abbr‘X’] >>
                pop_assum SUBST1_TAC >>
                srw_tac[][mw2n_msf,LEFT_ADD_DISTRIB] >>
                rewrite_tac[DECIDE “a*b + a * (c * d) = a*d*c + a*b”] >>
                ‘v1 <> 0w’ by (Cases_on ‘v1 = 0w’ >> full_simp_tac (srw_ss())[]) >>
                ‘∀(a:'a word) (b:'a word).w2n (a * b) <= w2n a * w2n b’ by srw_tac[][word_mul_def,MOD_LESS_EQ] >>
                metis_tac[d_lemma2,FST,LESS_MONO_MULT,LESS_EQ_ADD,LESS_EQ_TRANS]) >>
         match_mp_tac mw2n_msf_NIL >> strip_tac >- metis_tac[] >>
         srw_tac[][rich_listTheory.LENGTH_BUTLAST] >>
         markerLib.UNABBREV_TAC "X" >>
         rewrite_tac[mw_mul_by_single_lemma,GSYM ADD1,prim_recTheory.PRE] >>
         qpat_abbrev_tac ‘Z = w2n (calc_d (v1,1w))’ >>
         Cases_on ‘Z = 1’ >- metis_tac[mw2n_lt,DECIDE“1*x = x”] >>
         full_simp_tac (srw_ss())[mw2n_msf,LEFT_ADD_DISTRIB] >>
         rewrite_tac[DECIDE “x*y + x*(z*w) = x*w*z + x*y”,EXP] >>
         qpat_abbrev_tac ‘Y = Z * w2n v1 * dimwords (LENGTH vs) (:'a)’ >>
         Cases_on ‘v1 = 0w’ >- metis_tac[word_0_n2w,DECIDE “~(0<0)”] >>
         ‘0 < Z’ by metis_tac[FST,d_lemma2_bis,NOT_0w_bis] >>
         ‘2 <= Z’ by decide_tac >>
         match_mp_tac LESS_LESS_EQ_TRANS >>
         exists_tac “Y + Z * dimwords (LENGTH (vs:'a word list)) (:'a)” >> strip_tac >-
         metis_tac[LESS_MONO_ADD,ADD_COMM,MULT_COMM,mw2n_lt,LENGTH_REVERSE,LT_MULT_RCANCEL] >>
         markerLib.UNABBREV_TAC "Y" >>
         rewrite_tac[dimwords_SUC,DECIDE “z*v*l + z*l = z*(v+1)*l”,DECIDE “x * dimword(:'a) = dimword(:'a) * x”] >>
         match_mp_tac LESS_MONO_MULT >> metis_tac[Abbr‘Z’,ADD1,d_lemma5,FST,MULT_COMM]) >>
  Cases_on ‘v1 = 0w’ >- full_simp_tac (srw_ss())[] >> metis_tac[d_lemma2_bis,FST,NOT_0w_bis]
QED

Theorem LAST_FRONT_mw_mul_by_single_NOT_ZERO:
    mw_ok ys /\ ys <> [] /\ 2 < dimword (:'a)  ==>
    LAST (FRONT (mw_mul_by_single (calc_d (LAST ys,0x1w:'a word)) ys)) <> 0x0w
Proof
  strip_tac
  \\ qspecl_then [‘TL (REVERSE ys)’,‘HD (REVERSE ys)’] mp_tac d_clauses
  \\ ‘~(NULL (REVERSE ys))’ by full_simp_tac std_ss [NULL_EQ,REVERSE_EQ_NIL]
  \\ full_simp_tac std_ss [CONS,NULL_DEF,REVERSE_REVERSE]
  \\ full_simp_tac std_ss [HD_REVERSE]
  \\ Cases_on ‘LAST (FRONT (mw_mul_by_single (calc_d (LAST ys,0x1w)) ys))’
  \\ full_simp_tac std_ss [w2n_n2w,DIV_LE_X,n2w_11,ZERO_LT_dimword,mw_ok_def]
  \\ Cases_on ‘LAST ys’
  \\ full_simp_tac std_ss [w2n_n2w,DIV_LE_X,n2w_11,ZERO_LT_dimword,mw_ok_def]
  \\ Cases_on ‘n'’ \\ full_simp_tac std_ss [] \\ rpt strip_tac
  \\ full_simp_tac std_ss []
  \\ decide_tac
QED

(* Single Division: x1x2 / y *)

Theorem single_div_lemma1:
   w2n (x1:'a word) < w2n (y:'a word) ==>
   (w2n (x2:'a word) +  dimword(:'a) * w2n x1) DIV w2n y < dimword(:'a)
Proof
  strip_tac >> match_mp_tac DIV_thm2 >> strip_tac >- decide_tac >>
  ‘w2n x2 < dimword(:'a)’ by metis_tac[w2n_lt] >>
  ‘w2n x2 + dimword(:'a) * w2n x1 < dimword(:'a) * SUC (w2n x1)’
  by metis_tac[LESS_MONO_ADD,MULT_RIGHT_1,LEFT_ADD_DISTRIB,ADD1,ADD_COMM] >>
  metis_tac[LESS_EQ,LESS_LESS_EQ_TRANS,LESS_MONO_MULT,MULT_COMM]
QED

Theorem single_div_lemma2:
    y <> 0w ==> w2n (SND (single_div x1 x2 y)) < w2n y
Proof
  lrw[single_div_def] >>
  ‘ 0 < w2n y’ by prove_tac [NOT_0w_bis] >>
  ‘0 < dimword(:'a)’ by prove_tac[ZERO_LT_dimword] >>
  qpat_abbrev_tac‘x = w2n x2 + dimword (:'a) * w2n x1’ >>
  qpat_abbrev_tac‘z = x MOD w2n y’ >>
  ‘z < w2n y’ by prove_tac[MOD_LESS] >>
  ‘z MOD dimword(:'a) <= z’ by prove_tac[MOD_LESS_EQ] >>
  decide_tac
QED

Theorem single_div_thm:
    ∀(x1:'a word) (x2:'a word) y q r. (single_div x1 x2 y = (q,r))
    ==>(((w2n x1 * dimword(:'a) + w2n x2) DIV w2n y < dimword(:'a) /\
          y <> 0w)
    ==> ((w2n q = (w2n x1 * dimword(:'a) + w2n x2) DIV w2n y) /\
         (w2n r = (w2n x1 * dimword(:'a) + w2n x2) MOD w2n y)))
Proof

  lrw[single_div_def] >> full_simp_tac (srw_ss()) [] >> lrw[w2n_n2w] >>
  ‘∀w. w <> 0w ==> 0 < w2n w’ by (Cases_on ‘w’>> full_simp_tac (srw_ss()) [] >> decide_tac) >>
  ‘w2n y < dimword(:'a)’ by lrw[w2n_lt] >>
  metis_tac[MOD_LESS,LESS_TRANS]
QED

Theorem single_div_thm_bis:
    ∀(x1:'a word) (x2:'a word) y q r. (single_div x1 x2 y = (q,r)) /\
    (w2n x1 < w2n y) ==>
    (w2n q * w2n y + w2n r = w2n x1 * dimword(:'a) + w2n x2)
Proof

    rpt strip_tac >> imp_res_tac single_div_lemma1 >>
    qpat_x_assum ‘∀xs. xxx’ (fn x => (assume_tac (RW[Once ADD_COMM,Once MULT_COMM] (SPEC “x2:'a word” x)))) >>
    Cases_on ‘y = 0w’ >- full_simp_tac (srw_ss())[word_0_n2w] >>
    imp_res_tac single_div_thm >> ‘0 < w2n y’ by decide_tac >>
    metis_tac[DIVISION]
QED

(* Division by single: x_{1}x_{2}...x_{n} / y  *)

Theorem mw_div_by_single_LENGTH:
  ∀x xs y. w2n x < w2n y ==>
    (LENGTH (mw_div_by_single (x::xs) y) = SUC (LENGTH xs))
Proof

  rpt gen_tac >>
  completeInduct_on ‘LENGTH (x::xs)’>>
  rpt strip_tac >>
  Cases_on ‘xs’ >- lrw[Once mw_div_by_single_def,single_div_def] >>
  lrw[Once mw_div_by_single_def,single_div_def] >>
  qpat_abbrev_tac ‘w:'a word = n2w ((w2n h + dimword (:'a) * w2n x) MOD w2n y)’ >>
  ‘w2n w < w2n y’ by (markerLib.UNABBREV_TAC "w" >>
         rewrite_tac[w2n_n2w] >>
         metis_tac[DECIDE “∀a. 0 <= a”,LESS_EQ_LESS_TRANS,MOD_LESS_EQ,MOD_LESS,ZERO_LT_dimword]) >>
  metis_tac[LENGTH, DECIDE “n < SUC n”]
QED

Theorem mw_div_by_single_thm:
  ∀xs y. 0 < w2n y ==> (mw2n (REVERSE xs) = mw2n (mw_mul_by_single y (REVERSE (FRONT (mw_div_by_single xs y)))) + w2n (LAST (mw_div_by_single xs y)))
Proof

  ho_match_mp_tac mw_div_by_single_ind >>
  rpt strip_tac
  >- (srw_tac[][Once mw_div_by_single_def] >> srw_tac[][mw_div_by_single_def,mw_mul_by_single_def,mw_mul_pass_def,mw2n_def])
  >- (srw_tac[][single_div_def,mw_mul_by_single_lemma,mw_div_by_single_def,mw2n_def] >>
         metis_tac[MULT_COMM,DIVISION,w2n_lt,LESS_MOD,MOD_LESS_EQ,DIV_LESS_EQ,LESS_EQ_LESS_TRANS]) >>
  Cases_on ‘(w2n x1 < w2n y \/ (w2n y = 0))’ >>
  qpat_abbrev_tac ‘rxs = REVERSE (x1::x2::xs)’ >>
  srw_tac[][Once mw_div_by_single_def]
  >~ [‘0 < w2n 0w’] >- full_simp_tac (srw_ss())[]
  >- (‘(mw2n (REVERSE (r::xs)) = mw2n (mw_mul_by_single y (REVERSE (FRONT (mw_div_by_single (r::xs) y)))) + w2n (LAST (mw_div_by_single (r::xs) y)))’ by metis_tac[] >>
         rpt (qpat_x_assum ‘∀q r. xxx’ (K all_tac)) >>
         srw_tac[][Once mw_div_by_single_def] >>
         ‘w2n r < w2n y’ by ( full_simp_tac (srw_ss())[single_div_def] >>
               qpat_x_assum ‘xxx=r’ (fn x => rewrite_tac[GSYM x]) >>
               srw_tac[][w2n_n2w] >>
               metis_tac[LESS_EQ_LESS_TRANS,MOD_LESS_EQ,MOD_LESS,ZERO_LT_dimword]) >>
         ‘mw_div_by_single (r::xs) y <> []’ by
         metis_tac[mw_div_by_single_LENGTH,NOT_NIL_EQ_LENGTH_NOT_0,DECIDE “0 < SUC n”] >>
         srw_tac[][LAST_DEF,FRONT_DEF,mw2n_msf,mw_mul_by_single_lemma] >>
         ‘mw2n rxs = mw2n (REVERSE (r::xs)) + w2n q * w2n y * dimwords (LENGTH xs) (:'a)’ by(markerLib.UNABBREV_TAC "rxs" >>
               qpat_x_assum ‘mw2n (REVERSE xx) = yy’ (K all_tac) >>
               lrw[mw2n_msf] >>
               rewrite_tac[dimwords_dimword] >>
               rewrite_tac[GSYM ADD1, EXP,
                 DECIDE “a1 * (d * l) + a2 * l = (a1 * d + a2)*l”,
                 DECIDE “b * l + d * e * l = (d * e + b)*l”] >>
               metis_tac[single_div_thm_bis]) >>
         asm_simp_tac std_ss [mw_mul_by_single_lemma] >>
         ‘LENGTH (FRONT (mw_div_by_single (r::xs) y)) = LENGTH xs’ by
         metis_tac[mw_div_by_single_LENGTH,DECIDE “0 < SUC n”,NOT_NIL_EQ_LENGTH_NOT_0,rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE] >>
         rw_tac arith_ss[]) >>
  ‘mw2n (REVERSE (r::x2::xs)) = mw2n (mw_mul_by_single y (REVERSE (FRONT (mw_div_by_single (r::x2::xs) y)))) + w2n (LAST (mw_div_by_single (r::x2::xs) y))’ by metis_tac[] >>
  rpt (qpat_x_assum ‘∀q r. xxx’ (K all_tac)) >>
  ‘mw2n rxs = mw2n (REVERSE (r::x2::xs)) + w2n q * w2n y * dimwords (SUC(LENGTH xs)) (:'a)’ by (markerLib.UNABBREV_TAC "rxs" >>
         qpat_x_assum ‘mw2n (REVERSE xx) = yy’ (K all_tac) >>
         lrw[mw2n_msf,GSYM ADD1,EXP] >>
         ‘w2n x1 = w2n r + w2n q * w2n y’ by (imp_res_tac single_div_thm_bis >> assume_tac word_0_n2w >>
                full_simp_tac arith_ss []) >>
  rw_tac arith_ss[]) >>
  ‘(mw_div_by_single (x1::x2::xs) y) = q::mw_div_by_single (r::x2::xs) y’ by srw_tac[][Once mw_div_by_single_def] >>
  pop_assum SUBST1_TAC >>
  ‘w2n r < w2n y’ by ( full_simp_tac (srw_ss())[single_div_def] >>
        qpat_x_assum ‘xxx=r’ (fn x => rewrite_tac[GSYM x]) >>
        srw_tac[][w2n_n2w] >>
        metis_tac[LESS_EQ_LESS_TRANS,MOD_LESS_EQ,MOD_LESS,ZERO_LT_dimword]) >>
  ‘mw_div_by_single (r::x2::xs) y <> []’ by
  metis_tac[mw_div_by_single_LENGTH,NOT_NIL_EQ_LENGTH_NOT_0,DECIDE “0 < SUC n”] >>
  lrw[mw_mul_by_single_lemma,FRONT_DEF,LAST_DEF,mw2n_msf] >>
  ‘LENGTH (FRONT (mw_div_by_single (r::x2::xs) y)) = SUC (LENGTH xs)’ by
  metis_tac[mw_div_by_single_LENGTH,DECIDE “0 < SUC n”,LENGTH,NOT_NIL_EQ_LENGTH_NOT_0,rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE] >>
  rw_tac arith_ss[]
QED

Theorem mw_div_by_single_thm_bis:
  ∀xs y.
    0 < w2n y ==>
    (mw2n (REVERSE (FRONT (mw_div_by_single xs y))) =
     mw2n (REVERSE xs) DIV w2n y) /\
    (w2n (LAST (mw_div_by_single xs y)) = mw2n (REVERSE xs) MOD w2n y)
Proof
  qsuff_tac ‘∀ (xs:'a word list) (y:'a word). 0 < w2n y ==>
               w2n (LAST (mw_div_by_single xs y)) < w2n y’
  >-( rpt strip_tac >>
         imp_res_tac mw_div_by_single_thm >>
         pop_assum (qspec_then ‘xs’ assume_tac) >>
         full_simp_tac std_ss [mw_mul_by_single_lemma] >>
         once_rewrite_tac[MULT_COMM] >>
         srw_tac[][MOD_TIMES,ADD_DIV_ADD_DIV] >>
         match_mp_tac LESS_DIV_EQ_ZERO >> metis_tac[]) >>

  ho_match_mp_tac mw_div_by_single_ind >>
  rpt strip_tac
   >- lrw[mw_div_by_single_def]
  >-( lrw[mw_div_by_single_def,single_div_def] >>
         metis_tac[MOD_LESS,LESS_EQ_LESS_TRANS,MOD_LESS_EQ,ZERO_LT_dimword]) >>
  srw_tac[][Once mw_div_by_single_def]
  THENL[
    qpat_abbrev_tac ‘w = r::xs’,
    metis_tac[word_0_n2w,NOT_ZERO_LT_ZERO],
    qpat_abbrev_tac ‘w = r::x2::xs’
  ] >>
  ‘w2n r < w2n y’
    by ( full_simp_tac std_ss [single_div_def] >>
         pop_assum (fn x => rewrite_tac[GSYM x]) >>
         srw_tac[][] >>
         metis_tac[MOD_LESS,LESS_EQ_LESS_TRANS,MOD_LESS_EQ,ZERO_LT_dimword]) >>
  ‘mw_div_by_single w y <> []’
    by metis_tac[DECIDE “0 < SUC x”,NOT_NIL_EQ_LENGTH_NOT_0,
                 mw_div_by_single_LENGTH] >>
  markerLib.UNABBREV_TAC "w" >>
  srw_tac[][listTheory.LAST_CONS_cond,word_0_n2w] >>
  metis_tac[w2n_eq_0]
QED

Theorem mw_simple_div_lemma[local]:
  ∀xs x y qs (r:'a word) c.
      (mw_simple_div x xs y = (qs,r,c)) /\ 0w <+ y /\ x <+ y ==>
      (mw_div_by_single (x::xs) y = SNOC r qs) /\ c
Proof
  Induct >-
   (full_simp_tac std_ss [mw_simple_div_def,mw_div_by_single_def,WORD_LO]
    \\ rpt strip_tac
    \\ Cases_on ‘single_div 0x0w x y’ \\ full_simp_tac std_ss [SNOC,CONS_11]
    \\ imp_res_tac single_div_thm_bis
    \\ full_simp_tac (srw_ss()) [w2n_n2w]
    \\ Cases_on ‘w2n q’ \\ full_simp_tac std_ss [MULT_CLAUSES]
    \\ Cases_on ‘r’ \\ Cases_on ‘x’ \\ full_simp_tac (srw_ss()) [w2n_n2w]
    \\ decide_tac)
  \\ simp_tac std_ss [Once mw_simple_div_def,Once mw_div_by_single_def,WORD_LO]
  \\ ntac 5 strip_tac
  \\ Cases_on ‘single_div x h y’ \\ simp_tac std_ss [LET_DEF]
  \\ ‘∃qs r1 c1. mw_simple_div r' xs y = (qs,r1,c1)’ by metis_tac [PAIR]
  \\ asm_rewrite_tac [] \\ simp_tac std_ss [] \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ simp_tac std_ss [SNOC,CONS_11] \\ strip_tac \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ qpat_x_assum ‘∀x.bb’ match_mp_tac
  \\ full_simp_tac std_ss [WORD_LO]
  \\ ‘y <> 0w’ by (Cases_on ‘y’ \\ full_simp_tac (srw_ss()) [] \\ decide_tac)
  \\ ‘(w2n x * dimword (:'a) + w2n h) DIV w2n y < dimword (:'a)’ by
   (full_simp_tac (srw_ss()) [DIV_LT_X]
    \\ match_mp_tac LESS_LESS_EQ_TRANS
    \\ qexists_tac ‘SUC (w2n x) * dimword (:'a)’ \\ strip_tac >-
     (full_simp_tac std_ss [MULT_CLAUSES] \\ Cases_on ‘h’
      \\ full_simp_tac (srw_ss()) [DIV_LT_X])
    \\ simp_tac std_ss [Once MULT_COMM]
    \\ decide_tac)
  \\ imp_res_tac single_div_thm \\ full_simp_tac (srw_ss()) []
QED

Theorem mw2n_SNOC_0[local]:
  ∀xs. mw2n (SNOC 0w xs) = mw2n xs
Proof
  Induct \\ full_simp_tac (srw_ss()) [mw2n_def,SNOC]
QED

Theorem mw_simple_div_thm:
    ∀xs y qs (r:'a word) c.
      (mw_simple_div 0w xs y = (qs,r,c)) /\ 0w <+ y ==>
      (mw2n (REVERSE qs) = mw2n (REVERSE xs) DIV w2n y) /\
      (w2n r = mw2n (REVERSE xs) MOD w2n y) /\ c
Proof
  rpt strip_tac \\ imp_res_tac mw_simple_div_lemma
  \\ full_simp_tac (srw_ss()) [WORD_LO]
  \\ imp_res_tac mw_div_by_single_thm_bis
  \\ rpt (qpat_x_assum ‘∀xs.bbb’ (qspec_then ‘0w::xs’ mp_tac))
  \\ full_simp_tac (srw_ss()) []
  \\ full_simp_tac std_ss [GSYM SNOC_APPEND,FRONT_SNOC,mw2n_SNOC_0]
QED


(* multiWord Division: x_{1}_x{2}...x_{m+n} / y_{1}...y_{n} *)

(* Following the proof on p.271 *)

Theorem mw_div_range1:
    ∀ (u1:'a word) u2 us (v1:'a word) vs.
    (LENGTH us = LENGTH vs) /\
    0 < w2n v1 /\
    mw2n (REVERSE (u1::u2::us)) DIV mw2n (REVERSE (v1::vs))
    < dimword(:'a) ==>
    MIN ((w2n u1 * dimword(:'a) + w2n u2) DIV w2n v1) (dimword(:'a)-1)
    >= mw2n (REVERSE (u1::u2::us)) DIV mw2n (REVERSE (v1::vs))
Proof

    rpt gen_tac >>
    qpat_abbrev_tac‘Q = (w2n u1 * dimword (:'a) + w2n u2) DIV w2n v1’ >>
    qpat_abbrev_tac‘X = mw2n (REVERSE (u1::u2::us)) DIV mw2n (REVERSE (v1::vs))’ >>
    rpt strip_tac >>
    Cases_on ‘Q < (dimword(:'a) - 1)’ >> lrw[MIN_DEF] >>
    markerLib.UNABBREV_TAC"X">>
    ‘0 < mw2n (REVERSE (v1::vs))’ by
    (full_simp_tac (srw_ss())[mw2n_msf] >> metis_tac[dimwords_dimword,ZERO_LT_dimword,ZERO_LT_EXP,LE_MULT_CANCEL_LBARE,LESS_LESS_EQ_TRANS,ADD_COMM,LESS_EQ_ADD,LESS_EQ_TRANS]) >>
    match_mp_tac DIV_thm5 >> strip_tac >- decide_tac >>
    markerLib.UNABBREV_TAC "Q" >>
    qpat_abbrev_tac‘a=(w2n u1) * dimword(:'a) + w2n u2’>>
    lrw[mw2n_msf,dimwords_dimword] >>
    qpat_abbrev_tac‘V1= w2n v1’ >>
    qpat_abbrev_tac‘U1 = w2n u1’ >>
    qpat_abbrev_tac‘U2 = w2n u2’ >>
    full_simp_tac (srw_ss())[] >>
    ‘a + 1 <= V1 + a DIV V1 * V1’
    by metis_tac[DIV_thm4,LESS_MONO_ADD,DIV_thm3,SUB_ADD,LESS_EQ,ADD1] >>
    qpat_abbrev_tac‘q=a DIV V1’ >>
    rewrite_tac[GSYM ADD1,EXP] >>
    qpat_abbrev_tac‘offset= dimword(:'a) ** (LENGTH t)’ >>
    match_mp_tac (METIS_PROVE [ADD_COMM,LESS_EQ_ADD,LESS_LESS_EQ_TRANS] “(a < b) ==> (a < c + b)”) >>
    rewrite_tac[RIGHT_ADD_DISTRIB] >>
    once_rewrite_tac[METIS_PROVE [ADD_ASSOC,ADD_COMM] “a + (b + c) = b + (a + c)”] >>
    match_mp_tac (METIS_PROVE [ADD_COMM,LESS_EQ_ADD,LESS_LESS_EQ_TRANS] “(a < b) ==> (a < c + b)”) >>
    rw_tac arith_ss [] >>
    once_rewrite_tac[DECIDE “a*b*c = a*c*b”] >> rewrite_tac[GSYM RIGHT_ADD_DISTRIB] >>
    ‘offset * (a + 1) <= offset * (V1 + q * V1)’ by metis_tac[LESS_MONO_MULT,MULT_COMM] >>
    match_mp_tac LESS_LESS_EQ_TRANS >>
    exists_tac “offset * (a + 1)” >> lrw[] >>
    ‘U2 + U1 * dimword(:'a) = a’ by metis_tac[Abbr‘a’,ADD_COMM] >>
    asm_rewrite_tac[] >> rewrite_tac[LEFT_ADD_DISTRIB] >> rw_tac arith_ss[] >>
    metis_tac[LENGTH_REVERSE,mw2n_lt,Abbr ‘offset’,dimwords_dimword]
QED

(* Proof on p.271-272 *)

Theorem mw_div_range2:
  ∀ (u1:'a word) u2 us (v1:'a word) vs.
    (LENGTH us = LENGTH vs) /\
    mw2n (REVERSE (u1::u2::us)) DIV mw2n (REVERSE (v1::vs))
    < dimword(:'a) /\
    dimword(:'a) DIV 2 <= w2n v1 ==>
    MIN ((w2n u1 * dimword(:'a) + w2n u2) DIV w2n v1) (dimword(:'a)-1)
    <= mw2n (REVERSE (u1::u2::us)) DIV mw2n (REVERSE (v1::vs)) + 2
Proof[exclude_simps = DIV_0 MOD_0]

    rpt gen_tac >>
    qpat_abbrev_tac‘V = mw2n (REVERSE (v1::vs))’ >>
    qpat_abbrev_tac‘U = mw2n (REVERSE (u1::u2::us))’>>
    qpat_abbrev_tac‘q = U DIV V’ >>
    qpat_abbrev_tac‘q' = MIN ((w2n u1 * dimword(:'a) + w2n u2) DIV w2n v1) (dimword(:'a) - 1)’ >>
    Cases_on ‘V <= U’
    >-( (match_mp_tac o (fn (x,y) => y)) (EQ_IMP_RULE MONO_NOT_EQ) >>
           strip_tac >>
           qpat_x_assum ‘~x’ (assume_tac o (fn x => (MP ((fn (x,y)=>x) (EQ_IMP_RULE (Q.SPECL [‘q'’,‘q+2’] NOT_LESS_EQUAL)))  x))) >>
           Cases_on ‘LENGTH us = LENGTH vs’
           >-( Cases_on ‘q < dimword(:'a)’
                  >-( srw_tac[][] >> rewrite_tac [NOT_LESS_EQUAL] >>
                         ‘3 <= q' - q’ by metis_tac[SUB_LEFT_LESS,ADD_COMM,LESS_EQ,DECIDE “3 = SUC 2”] >>
                         qpat_abbrev_tac‘b = dimword(:'a)’ >> rewrite_tac[HD] >>
                         Cases_on ‘0 < w2n v1’
                         >-( qpat_abbrev_tac‘a = w2n v1’ >>
                                ‘0 < b ** LENGTH vs’ by metis_tac[Abbr‘b’,ZERO_LT_dimword,ZERO_LT_EXP] >>
                                ‘0 < V’ by (lrw[Abbr‘V’,Abbr‘a’,mw2n_msf,dimwords_dimword] >> metis_tac[ADD_COMM,MULT_COMM,LESS_EQ_ADD,LE_MULT_CANCEL_LBARE,LESS_EQ_TRANS,LESS_LESS_EQ_TRANS]) >>
                                ‘b ** (LENGTH vs ) <= V’ by (lrw[Abbr‘V’,mw2n_msf,LENGTH_REVERSE,dimwords_dimword] >> metis_tac[LE_MULT_CANCEL_LBARE,LESS_EQ_ADD,ADD_COMM,LESS_EQ_TRANS]) >>
                                Cases_on ‘V = b ** (LENGTH vs)’
                                >-( ‘V = mw2n ((REVERSE vs)++[v1])’ by full_simp_tac (srw_ss())[] >>
                                       qpat_x_assum ‘V = mw2n xxx’ (fn x => (assume_tac (RW[mw2n_msf,LENGTH_REVERSE,dimwords_dimword] x))) >>
                                       ‘b ** LENGTH vs * w2n v1 <= V’ by metis_tac[ADD_COMM,LESS_EQ_ADD] >>
                                       ‘0 < b ** LENGTH vs’ by metis_tac[ZERO_LT_EXP,Abbr‘b’,ZERO_LT_dimword] >>
                                       ‘a <= 1’ by metis_tac[Abbr‘a’,LE_MULT_CANCEL_RBARE,NOT_ZERO_LT_ZERO] >>
                                       ‘a = 1’ by decide_tac  >>
                                       ‘U = mw2n (REVERSE us) + V*(w2n u2) + V*b*(w2n u1)’ by full_simp_tac (srw_ss())[MULT_COMM,Abbr‘b’,Abbr‘U’,LENGTH_REVERSE,mw2n_msf,dimwords_dimword,GSYM ADD1,EXP,ENC] >>
                                       qpat_x_assum ‘U = xxx’ (fn x => assume_tac(RW[GSYM MULT_ASSOC,GSYM ADD_ASSOC,GSYM LEFT_ADD_DISTRIB] x)) >>
                                       ‘mw2n (REVERSE us) < V’ by metis_tac[mw2n_lt,dimwords_dimword,Abbr‘b’,LENGTH_REVERSE] >>
                                       ‘q = w2n u1 * b + w2n u2’ by metis_tac[RIGHT_ADD_DISTRIB,DIV_MULT,ADD_COMM,MULT_COMM] >>
                                       ‘q' = MIN (b-1) q’ by full_simp_tac (srw_ss())[MIN_COMM,ENC] >>
                                       ‘~(b - 1 < q)’ by decide_tac >>
                                       ‘q' = q’ by full_simp_tac (srw_ss())[MIN_DEF] >>
                                       rw_tac arith_ss [] ) >>
                                ‘b ** (LENGTH vs) < V’ by decide_tac >>
                                qpat_x_assum ‘xxx <> yyy’ (fn x => all_tac) >>
                                ‘2 * V * (V - b ** (LENGTH vs)) <= U * b ** (LENGTH vs)’ by( qpat_abbrev_tac‘l = b ** LENGTH vs’ >>
                                       ‘l < V’ by metis_tac[LE_MULT_CANCEL_LBARE,LESS_EQ_LESS_TRANS] >>
                                       qpat_abbrev_tac‘X= V - l’ >> ‘0 < X’ by metis_tac[SUB_LESS_0] >>
                                       ‘0 < l’ by metis_tac[ZERO_LT_dimword,ZERO_LT_EXP] >>
                                       ‘0 < q*V’ by metis_tac[DIV_GT0,ZERO_LESS_MULT] >>
                                       ‘U - V < q * V + V - V’ by metis_tac[DIV_thm4,DIV_thm3,LESS_MONO_ADD,SUB_ADD,ADD_COMM,LT_SUB_RCANCEL,ADD_0] >>
                                       qpat_x_assum ‘U - V < xxx’ (fn x => ‘U-V < q*V’ by metis_tac[x,ADD_SUB]) >>
                                       ‘q' <= (w2n u1 * b + w2n u2) DIV a’ by lrw[Abbr‘a’,Abbr‘q'’] >>
                                       ‘q' * (a * l) <= (w2n u1 * b + w2n u2) * l’ by metis_tac[MULT_ASSOC,Abbr‘a’,DIV_thm3,LESS_EQ_TRANS,LESS_MONO_MULT,Abbr‘q'’] >>
                                       ‘U = (w2n u1 * b + w2n u2) * l + mw2n (REVERSE us)’ by lrw[Abbr‘U’,Abbr‘b’,Abbr‘l’,mw2n_msf,dimwords_dimword,EXP,GSYM ADD1] >>
                                       ‘q' * (a * l) <= U’ by metis_tac[Abbr‘a’,LESS_EQ_ADD,LESS_EQ_TRANS,Abbr‘q'’] >>
                                       Cases_on ‘U = 0’ >- gvs[ENC] >>
                                       ‘q' * X < U’ by( Cases_on ‘0 < q'’
                                              >-( ‘V = a * l + mw2n(REVERSE vs)’ by lrw[Abbr‘V’,Abbr‘l’,Abbr‘a’,mw2n_msf,dimwords_dimword] >>
                                                     ‘V < a * l + l’ by (full_simp_tac (srw_ss())[Abbr‘l’,Abbr‘b’,Abbr‘a’] >> metis_tac[mw2n_lt,LENGTH_REVERSE,dimwords_dimword]) >>
                                                     ‘0 < a * l’ by metis_tac[ZERO_LT_EXP,ZERO_LT_dimword, Abbr‘a’,ZERO_LESS_MULT] >>
                                                     ‘X < a * l’ by full_simp_tac (srw_ss())[Abbr‘X’,ADD_SUB,LT_SUB_RCANCEL,LT_ADDL,ADD_COMM] >>
                                                     metis_tac[LT_MULT_RCANCEL,MULT_COMM,LESS_LESS_EQ_TRANS]) >>
                                              decide_tac) >>
                                       qpat_x_assum ‘q' <= xxx’ (fn x => all_tac)>>
                                       rpt (qpat_x_assum ‘q' * (a * l) <= xxx’ (fn x => all_tac)) >>
                                       ‘3 * (X * V) <= q' * (X * V) - q * (X * V) /\
                                       (q' * (X * V) < U * V) /\
                                       ((U - V) * X < q * (V * X))’
                                       by metis_tac[LESS_MONO_MULT,RIGHT_SUB_DISTRIB,LT_MULT_RCANCEL,MULT_ASSOC] >>
                                       ‘3 * (X * V) <= U * V - (U-V)*X’ by decide_tac >>
                                       markerLib.UNABBREV_TAC "X" >>
                                       ‘3 * ((V-l)*V) <= U*V - ((U-V)*V - (U-V)*l)’ by metis_tac[LEFT_SUB_DISTRIB] >>
                                       ‘(U-V)*l <= (U-V)*V’ by metis_tac[LESS_IMP_LESS_OR_EQ,LE_MULT_LCANCEL] >>
                                       ‘3 * ((V-l)*V) <= U*V + (U-V)*l - (U-V)*V’ by metis_tac[SUB_SUB] >>
                                       ‘3 * ((V-l)*V) <= U*V + (U*l - V*l) - (U*V - V*V)’ by metis_tac[RIGHT_SUB_DISTRIB]>>
                                       ‘3 * ((V-l)*V) <= U*V + (U*l - V*l) + V*V - U*V’by metis_tac[LE_MULT_RCANCEL,SUB_SUB] >>
                                       ‘3 * ((V-l)*V) <= U*l - V*l + V*V’ by metis_tac[ADD_ASSOC,PROVE [ADD_COMM,ADD_ASSOC,ADD_SUB] “a+b-a=b”]>>
                                       ‘V*l <= U*l’ by metis_tac[LESS_MONO_MULT] >>
                                       ‘3*((V-l)*V) <= (V*V + U*l) - V*l’ by metis_tac[ADD_COMM,LESS_MONO_MULT,LESS_EQ_ADD_SUB] >>
                                       ‘3*((V-l)*V) <= U*l + V*(V-l)’ by metis_tac[ADD_COMM,LEFT_SUB_DISTRIB,LESS_EQ_ADD_SUB,SUB_LESS_0,LESS_IMP_LESS_OR_EQ,LE_MULT_LCANCEL] >>
                                       qpat_x_assum ‘xxx <= yyy + V*(V-l)’ (fn x =>
                                                   assume_tac (RW[DECIDE “3 = 2 + 1”,RIGHT_ADD_DISTRIB,MULT_LEFT_1] x)) >>
                                       ‘(V-l)*V <= V*V’ by metis_tac[SUB_LESS_EQ,LESS_MONO_MULT] >>
                                       rpt (qpat_x_assum ‘3*xxx <= yyy’ (fn x => all_tac)) >>
                                       metis_tac[MULT_COMM,MULT_ASSOC,LESS_EQ_MONO_ADD_EQ]) >>
                               ‘V = (a-1+1) * b ** LENGTH vs + mw2n(REVERSE vs)’ by lrw[Abbr‘V’,Abbr‘a’,mw2n_msf,dimwords_dimword] >>
                               qpat_x_assum ‘V = xxx’ (fn x => (assume_tac (RW[RIGHT_ADD_DISTRIB,MULT_LEFT_1,Once (DECIDE “a + b + c = a + c + b”)] x))) >>
                               ‘(a - 1) * b ** (LENGTH vs) <= V - b ** (LENGTH vs)’  by metis_tac[ADD_SUB,LESS_EQ_ADD] >>
                               ‘2 * V * ((a-1) * b ** LENGTH vs) <= 2 * V * (V - b ** LENGTH vs)’ by full_simp_tac (srw_ss())[] >>
                               ‘2 * V * ((a-1) * b ** LENGTH vs) <= U * b ** LENGTH vs’ by metis_tac[LESS_EQ_TRANS] >>
                               qpat_x_assum ‘xxx <= U * b ** LENGTH vs’ (fn x => assume_tac (RW[MULT_ASSOC] x)) >>
                               ‘b ** LENGTH vs <> 0’ by metis_tac[ZERO_LT_EXP,Abbr‘b’,ZERO_LT_dimword,NOT_ZERO_LT_ZERO] >>
                               ‘2 * V * (a-1) <= U’ by metis_tac[LE_MULT_RCANCEL] >>
                               qpat_x_assum ‘2 * V * xxx <= U’ (fn x => (assume_tac (RW[Once (DECIDE “a * b * c = a * c * b”)] x))) >>
                               ‘2 * (a-1) <= q’ by metis_tac[Abbr‘q’,DIV_LE_MONOTONE,MULT_DIV] >>
                               ‘q + 3 <= q'’ by metis_tac [LESS_EQ, EVAL “SUC 2”,ADD,ADD_COMM] >>
                               ‘q <= (q' - 3)’ by metis_tac[LE_SUB_RCANCEL,ADD_SUB,ADD_COMM,LESS_EQ_ADD] >>
                               qpat_x_assum ‘ q + 3 <= q'’ (fn x => all_tac) >>
                               ‘∀xx yy.MIN xx yy <= yy’ by srw_tac[][] >>
                               ‘q' <= b - 1’ by metis_tac[] >> qpat_x_assum ‘∀xx yy. zzz’ (fn x => all_tac) >>
                               ‘2 <= b - 2’ by metis_tac[SUB_LESS_EQ,LESS_EQ_TRANS,LE_SUB_RCANCEL,DECIDE “(3-1 = 2)/\(b - 1 - 1 = b - 2)”]  >>
                               ‘2 <= 2 * a’ by metis_tac[LE_MULT_CANCEL_LBARE,Abbr‘a’] >>
                               ‘q' - 3 <= b - 4’ by  metis_tac[LE_SUB_RCANCEL,SUB_LESS_EQ,LESS_EQ_TRANS,DECIDE “x - 1 - 3 = x - 4”] >>
                               ‘2 * a <= b - 2’ by rw_tac arith_ss [] >>
                               qpat_x_assum ‘2*a <= xxx’ (fn x => ‘a <= (b - 2) DIV 2’ by metis_tac [DIV_LE_MONOTONE, DECIDE “0<2”, MULT_COMM,MULT_DIV,x]) >>
                               ‘2 <= b’ by metis_tac[SUB_LESS_EQ, LESS_EQ_TRANS] >>
                               ‘a <= (b DIV 2 - 1)’ by metis_tac[DECIDE “0<2”,MULT_RIGHT_1,DIV_SUB] >>
                               rw_tac arith_ss [Abbr‘b’,ZERO_LT_dimword] ) >>
                       ‘w2n v1 = 0’ by decide_tac >>
                       metis_tac[DIV_GT0,DECIDE “0<2”,ONE_LT_dimword,Abbr‘b’,LESS_EQ,TWO]) >>
               decide_tac)>>
       decide_tac)>>
  strip_tac >>
  qpat_x_assum ‘~x’ (fn x => assume_tac(MP ((fn (x,y) => x)(EQ_IMP_RULE (Q.SPECL [‘V’,‘U’] NOT_LESS_EQUAL))) x)) >>
  ‘LENGTH ((REVERSE us) ++ [u2]) = SUC(LENGTH us)’ by lrw[] >>
  ‘U = mw2n (REVERSE us) + dimword(:'a) ** LENGTH us * w2n u2 + dimword(:'a) ** (LENGTH(REVERSE us ++ [u2])) * w2n u1’ by full_simp_tac (srw_ss())[Abbr‘U’,LENGTH_REVERSE,GSYM ADD1,mw2n_msf,dimwords_dimword] >>
  ‘U = mw2n (REVERSE us) + dimword(:'a) ** LENGTH us * w2n u2 + dimword(:'a) ** (LENGTH us) * dimword(:'a) * w2n u1’ by full_simp_tac (srw_ss())[EXP,MULT_COMM] >>
  qpat_x_assum ‘U = xxx’ (fn x => assume_tac(RW[GSYM MULT_ASSOC,GSYM ADD_ASSOC,GSYM LEFT_ADD_DISTRIB] x)) >>
  ‘V = mw2n (REVERSE vs) + dimword(:'a) ** LENGTH vs * w2n v1’ by full_simp_tac (srw_ss())[mw2n_msf,dimwords_dimword] >>
  ‘V < dimword(:'a) ** LENGTH vs * SUC (w2n v1)’ by metis_tac[mw2n_lt,LENGTH_REVERSE,LESS_MONO_ADD,MULT,ADD_COMM,MULT_COMM,dimwords_dimword] >>
  ‘U < dimword(:'a) ** SUC(LENGTH us)’ by metis_tac[mw2n_lt,LESS_TRANS,LENGTH_REVERSE,LENGTH,dimwords_dimword]>>
  ‘w2n u2 + dimword(:'a) * w2n u1 <= w2n v1’ by metis_tac[ADD_COMM,LESS_EQ_ADD,LESS_EQ_LESS_TRANS,LESS_TRANS,LT_MULT_LCANCEL,DECIDE “a < SUC b ==> (a <= b)”] >>
  ‘MIN a b <= a’ by lrw[] >>
  ‘q' <= (w2n u2 +  dimword(:'a)*w2n u1) DIV w2n v1’ by full_simp_tac (srw_ss())[ADD_COMM,MULT_COMM,Abbr‘q'’]>>
  ‘0 < w2n v1’ by metis_tac[DIV_GT0,DECIDE “0<2”,ONE_LT_dimword,LESS_EQ,TWO,ONE,LESS_EQ_TRANS]  >>
  ‘(w2n u2 +  dimword(:'a)*w2n u1) DIV w2n v1 <= 1’ by (Cases_on ‘w2n u2 + dimword(:'a)*w2n u1 = w2n v1’ >- (rw_tac arith_ss[]) >>
  ‘(w2n u2 + dimword(:'a) * w2n u1) < w2n v1’ by rw_tac arith_ss[] >> metis_tac[LESS_DIV_EQ_ZERO, DECIDE “0<=1”]) >>
  lrw[]
QED

Theorem mw_div_test_lemma1:
  ∀q u1 u2 u3 v1 v2. w2n (mw_div_test q u1 u2 u3 v1 v2) <= w2n q
Proof
    ho_match_mp_tac mw_div_test_ind >> rpt strip_tac >>
    srw_tac[][Once mw_div_test_def] >>
    ‘w2n q2 <= w2n q’ by
    metis_tac[Abbr‘q2’,w2n_n2w,ZERO_LT_dimword,MOD_LESS_EQ,LESS_EQ_TRANS,DECIDE “x - 1 <=x”] >>
    Cases_on ‘mw_cmp [u2; u1] (FST (mw_add [FST s; SND s] [0w; 1w] F)) = SOME T’
           >> full_simp_tac (srw_ss())[] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem mw_div_test_lemma2:
  ∀(us:'a word list) (vs:'a word list).
  ∀q u1 u2 u3 v1 v2.
   (0 < w2n v1) /\ (LENGTH us = LENGTH vs) /\
   (mw2n (REVERSE (u1::u2::u3::us)) DIV mw2n (REVERSE (v1::v2::vs)) < dimword(:'a)) /\
   (mw2n (REVERSE (u1::u2::u3::us)) DIV mw2n (REVERSE (v1::v2::vs)) <= w2n q) ==>
   (mw2n (REVERSE (u1::u2::u3::us)) DIV mw2n (REVERSE (v1::v2::vs))
    <= w2n (mw_div_test q u1 u2 u3 v1 v2))
Proof

    gen_tac >> gen_tac >>
    ho_match_mp_tac mw_div_test_ind >>
    rpt strip_tac >>
    Cases_on ‘(mw_cmp [u3; u2; u1] (mw_mul_by_single q [v2; v1]) = SOME T)’
    >-( qpat_abbrev_tac ‘u = u1::u2::u3::us’ >>
           qpat_abbrev_tac‘ v = v1::v2::vs’ >>
           srw_tac[][Once mw_div_test_def] >>
           qsuff_tac ‘mw2n (REVERSE (u:'a word list)) DIV mw2n (REVERSE (v:'a word list)) <= w2n (n2w (w2n (q:'a word) - 1):'a word)’
           >-( strip_tac >>
                  Cases_on ‘mw_cmp [u2; u1] (FST (mw_add [FST s; SND s] [0w; 1w] F)) = SOME T’ >>
                  metis_tac[Abbr‘q2’]) >>
           qpat_x_assum ‘∀q'. xxx’ (K all_tac) >>
           qsuff_tac ‘w2n u1 * dimword (:'a) * dimword (:'a) + w2n u2 * dimword (:'a) + w2n u3 < w2n q * (w2n v1 * dimword (:'a) + w2n v2)’
           >-( strip_tac >>
                  Cases_on ‘mw2n (REVERSE u) DIV mw2n (REVERSE v) = 0’ >- decide_tac >>
                  ‘0 < w2n q’ by decide_tac >>
                  ‘w2n (n2w (w2n (q:'a word) - 1):'a word) = w2n q - 1’ by metis_tac[w2n_n2w,LESS_MOD,DECIDE “x - 1 <= x”,LESS_EQ_LESS_TRANS,w2n_lt] >>
                  pop_assum SUBST1_TAC >>
                  markerLib.UNABBREV_TAC "v" >>
                  srw_tac[][mw2n_msf,EXP, GSYM ADD1,dimwords_dimword] >>
                  ‘0 < w2n v1 * dimword(:'a) + w2n v2’
                   by metis_tac[ZERO_LT_dimword,LE_MULT_CANCEL_LBARE,LESS_EQ_ADD,LESS_EQ_TRANS,LESS_LESS_EQ_TRANS] >>
                   ‘0 < dimword(:'a) ** (LENGTH vs)’ by  metis_tac[ZERO_LT_dimword,ZERO_LT_EXP]  >>
                   qpat_abbrev_tac ‘U = mw2n (REVERSE u)’ >>
                   qsuff_tac ‘U DIV ((w2n v1 * dimword(:'a) + w2n v2) * dimword(:'a)**(LENGTH vs)) <= w2n q - 1’
                   >-( qpat_abbrev_tac‘X = (w2n v1 * dimword(:'a) + w2n v2) * dimword(:'a) ** (LENGTH vs)’ >>
                          qpat_abbrev_tac‘V = mw2n (REVERSE vs) + dimword (:'a) ** LENGTH vs * w2n v2 + dimword (:'a) * dimword (:'a) ** LENGTH vs * w2n v1’ >>
                          strip_tac >>
                          ‘0 < X’ by metis_tac[Abbr ‘X’,ZERO_LESS_MULT]>>
                          ‘X <= V’ by metis_tac[LESS_EQ_ADD,LESS_EQ_TRANS,DECIDE “vs + l*v2 + b*l*v1 = (v1*b + v2)*l + vs”] >>
                          metis_tac[DIV_thm1,LESS_EQ_TRANS]) >>
                   qpat_abbrev_tac‘X1 = w2n v1 * dimword(:'a) + w2n v2’ >>
                   qpat_abbrev_tac‘X2 = dimword(:'a) ** LENGTH vs’ >>
                   ‘U DIV (X1 * X2) = U DIV X2 DIV X1’ by metis_tac[MULT_COMM,DIV_DIV_DIV_MULT] >>
                   qpat_x_assum ‘U DIV xxx = yyy’ SUBST1_TAC >>
                   srw_tac[][Abbr‘U’,Abbr‘u’,mw2n_msf,dimwords_dimword,EXP, GSYM ADD1] >>
                   rewrite_tac[DECIDE “u + x2 * u3 + b * x2 * u2 + b * (b * x2) * u1 = (u3 + u2*b + u1*b*b)*x2 + u”] >>
                   qpat_abbrev_tac‘A = (w2n u3 + w2n u2 * dimword (:'a) + w2n u1 * dimword (:'a) * dimword (:'a))’ >>
                   qpat_abbrev_tac‘B = mw2n (REVERSE us)’ >>
                   ‘(A * X2 + B) DIV X2 = A’ by metis_tac[DIV_MULT,Abbr‘X2’,Abbr‘B’,mw2n_lt,dimwords_dimword,LENGTH_REVERSE] >>
                   qpat_x_assum ‘xx DIV X2 = A’ SUBST1_TAC >>
                   ‘A < w2n q * X1’ by metis_tac[ADD_COMM,ADD_ASSOC] >>
                   ‘A DIV X1 < w2n q’ by metis_tac[DIV_thm2] >>
                   Cases_on ‘w2n q’ >- full_simp_tac (srw_ss())[] >>
                   metis_tac[SUC_SUB1,LESS_EQ,LESS_EQ_MONO]) >>
            rewrite_tac[DECIDE “a1 * d * d + a2 * d + a3 = a3 + d * (a2 + ( d * a1))”,
                        DECIDE “w * (b1 * d + b2) = w *( b2 + d * b1)”] >>
            ‘(w2n u1 = mw2n [u1]) /\ (w2n v1 = mw2n [v1])’ by lrw[mw2n_def] >>
            pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >>
            rewrite_tac[SPEC_ALL (GSYM (CONJUNCT2 mw2n_def)),GSYM (CONJUNCT1 (SPEC_ALL mw_mul_by_single_lemma))] >>
            ‘LENGTH [u3;u2;u1] = LENGTH (mw_mul_by_single q [v2;v1])’ by lrw[mw_mul_by_single_lemma] >>
            full_simp_tac std_ss [mw_cmp_thm]) >>
    full_simp_tac (srw_ss())[Once mw_div_test_def]
QED

Theorem q_thm:
  ∀(u1:'a word) u2 us (v1:'a word) vs.
  (LENGTH us = LENGTH vs) /\ (0 < w2n v1) /\
  (mw2n (REVERSE (u1::u2::us)) DIV mw2n (REVERSE (v1::vs)) < dimword(:'a)) ==>
  w2n u1 * dimword(:'a) + w2n u2 < dimword(:'a) * (1 + w2n v1)
Proof
  rpt gen_tac >>
  qpat_abbrev_tac‘U = mw2n (REVERSE (u1::u2::us))’ >>
  qpat_abbrev_tac‘V = mw2n (REVERSE (v1::vs))’ >>
  strip_tac >>
  EQT_M_R_S_i ‘dimword(:'a) ** LENGTH (us:'a word list)’ >>
  ‘0 < V’ by (full_simp_tac (srw_ss())[Abbr‘V’,mw2n_msf,dimwords_dimword,Once ADD_COMM,Once MULT_COMM]
              >> metis_tac[ZERO_LT_dimword,ZERO_LT_EXP,LESS_EQ_ADD, LE_MULT_CANCEL_LBARE,
                           LESS_LESS_EQ_TRANS]) >>
  ‘U < dimword(:'a) * V’ by metis_tac[DIV_LT_X] >>
  match_mp_tac LESS_EQ_LESS_TRANS >> exists_tac “(U:num)” >> strip_tac >-(
  lrw[Abbr‘U’,mw2n_msf,dimwords_dimword] >>
  rewrite_tac[ DECIDE  “(w2 + d * w1) * d ** l = w1 * (d * d ** l) + w2 * d ** l”,GSYM EXP, ADD1] >>
  metis_tac[LESS_EQ_TRANS,LESS_EQ_ADD,ADD_COMM]) >>
  match_mp_tac LESS_LESS_EQ_TRANS >> exists_tac “dimword(:'a) * V” >> strip_tac >- decide_tac >>
  asm_rewrite_tac[] >>
  qsuff_tac ‘V <= (1 + w2n v1) * dimword(:'a) ** LENGTH vs’ >- (
  strip_tac >> metis_tac[MULT_COMM,LESS_MONO_MULT,MULT_ASSOC] ) >>
  lrw[Abbr‘V’,mw2n_msf,dimwords_dimword] >> rewrite_tac[RIGHT_ADD_DISTRIB,MULT_LEFT_1] >>
  metis_tac[LENGTH_REVERSE,ADD_COMM,LESS_EQ_MONO_ADD_EQ,mw2n_lt,dimwords_dimword,LESS_IMP_LESS_OR_EQ]
QED

Theorem mw_div_test_thm:
  ∀(u1:'a word) u2 u3 us (v1:'a word) v2 vs.
    (LENGTH us = LENGTH vs) /\ (dimword(:'a) DIV 2 <= w2n v1) /\
    (mw2n (REVERSE (u1::u2::u3::us)) DIV (mw2n (REVERSE (v1::v2::vs))) < dimword(:'a))  ==>
    let q = if w2n u1 < w2n v1 then FST (single_div u1 u2 v1) else (n2w (dimword(:'a) - 1):'a word)
    in
      w2n (mw_div_test q u1 u2 u3 v1 v2) < dimword(:'a) /\ (
      (w2n (mw_div_test q u1 u2 u3 v1 v2) =
       mw2n (REVERSE (u1::u2::u3::us)) DIV mw2n (REVERSE (v1::v2::vs))) \/
      (w2n (mw_div_test q u1 u2 u3 v1 v2) =
       SUC (mw2n (REVERSE (u1::u2::u3::us)) DIV mw2n (REVERSE (v1::v2::vs)))))
Proof
  rpt gen_tac >>
  qpat_abbrev_tac‘U = mw2n (REVERSE (u1::u2::u3::us))’ >>
  qpat_abbrev_tac‘V = mw2n (REVERSE (v1::v2::vs))’ >>
  qpat_abbrev_tac‘Q =  U DIV V’ >>
  strip_tac >>
  qpat_abbrev_tac ‘q = if w2n u1 < w2n v1 then FST (single_div u1 u2 v1) else n2w (dimword (:'a) - 1)’ >>
  srw_tac[][] >- metis_tac[w2n_lt] >>
  ‘LENGTH (u3::us) = LENGTH (v2::vs)’ by lrw[] >>
  ‘0 < w2n v1’ by metis_tac[ONE_LT_dimword,DECIDE “0<2 /\ ((1<x)==>(2 <= x))”,DIV_GT0,LESS_LESS_EQ_TRANS] >>
    ‘0 < V’ by (full_simp_tac (srw_ss())[Abbr‘V’,mw2n_msf,dimwords_dimword,Once ADD_COMM,Once MULT_COMM]
                >> metis_tac[ZERO_LT_dimword,ZERO_LT_EXP,LESS_EQ_ADD, LE_MULT_CANCEL_LBARE,
                             LESS_LESS_EQ_TRANS]) >>
  ‘w2n q = MIN ((w2n u1 * dimword (:'a) + w2n u2) DIV w2n v1) (dimword (:'a) - 1)’ by
    (markerLib.UNABBREV_TAC "q" >>
     srw_tac[][single_div_def, ENC]
     >-( imp_res_tac single_div_lemma1 >>
         pop_assum (qspecl_then [‘u2:'a word’] assume_tac) >>
         full_simp_tac arith_ss[] >>
         ‘∀a b. (a <= b) ==> (a = MIN a b)’ by lrw[MIN_DEF] >>
         metis_tac[SUB_LESS_OR]) >>
     ‘∀a b. (a <= b) ==> (a = MIN b a)’ by lrw[MIN_DEF,MIN_COMM] >>
     pop_assum(fn x => match_mp_tac x) >>
     ‘∀a b. a * w2n v1 <= b ==> (a <= b DIV w2n v1)’ by metis_tac[X_LE_DIV] >>
     pop_assum(fn x => match_mp_tac x) >>
     rewrite_tac[RIGHT_SUB_DISTRIB] >>
     metis_tac[NOT_LESS,MULT_COMM,LESS_MONO_MULT,SUB_LESS_EQ,LESS_EQ_ADD,LESS_EQ_TRANS]) >>
  markerLib.RM_ABBREV_TAC "q" >>
  ‘dimword(:'a) - 1 < dimword(:'a)’ by (Cases_on ‘dimword(:'a)’ >> full_simp_tac (srw_ss())[ZERO_LT_dimword]) >>
  ‘w2n q <= dimword(:'a)-1’ by metis_tac[w2n_lt,SUB_LESS_OR]  >>
  ‘w2n q>=Q’ by metis_tac[Abbr‘Q’,mw_div_range1,Abbr ‘U’, Abbr‘V’] >>
  qpat_x_assum ‘w2n q >= Q’ (fn x => ‘Q <= w2n q’ by metis_tac [x,GREATER_EQ]) >>
  ‘Q <= w2n (mw_div_test q u1 u2 u3 v1 v2)’ by metis_tac[mw_div_test_lemma2] >>
  ‘w2n q <= Q + 2’ by metis_tac[Abbr‘Q’,mw_div_range2,Abbr ‘U’, Abbr‘V’] >>
  reverse (Cases_on ‘w2n q = Q + 2’) >-
   (‘w2n q <= SUC Q’ by decide_tac >>
    qpat_abbrev_tac‘test = w2n (mw_div_test q u1 u2 u3 v1 v2)’ >>
    ‘test <> dimword(:'a)’ by metis_tac[w2n_lt,prim_recTheory.LESS_NOT_EQ] >>
    ‘test <= w2n q’ by metis_tac[mw_div_test_lemma1] >>
    decide_tac) >>
  reverse (sg ‘mw_cmp [u3; u2; u1] (mw_mul_by_single q [v2; v1]) = SOME T’)
  >- (qpat_abbrev_tac‘test = w2n (mw_div_test q u1 u2 u3 v1 v2)’ >>
      ‘test <= w2n q - 1’ by( markerLib.UNABBREV_TAC "test" >>
                              rpt (qpat_x_assum ‘w2n q = xxx’ (K all_tac)) >>
                              srw_tac[][Once mw_div_test_def] >>
                              ‘w2n q2 = w2n q - 1’ by (markerLib.UNABBREV_TAC "q2" >> lrw[]) >>
                              Cases_on ‘mw_cmp [u2; u1] (FST (mw_add [FST s; SND s] [0w; 1w] F)) = SOME T’ >>
                              srw_tac[][] >- metis_tac[LESS_EQ_REFL,LESS_EQ_TRANS,mw_div_test_lemma1] >>
                              decide_tac) >>
      decide_tac) >>
  reverse (sg ‘w2n u1 * dimword(:'a) * dimword(:'a) + w2n u2 * dimword(:'a) + w2n u3 < w2n q * (w2n v1 * dimword(:'a) + w2n v2)’)
  >-
   (qsuff_tac ‘mw2n [u3;u2;u1] < mw2n (mw_mul_by_single q [v2;v1])’
    >-( ‘LENGTH [u3;u2;u1] = LENGTH (mw_mul_by_single q [v2;v1])’ by metis_tac[mw_mul_by_single_lemma,LENGTH,ADD1] >>
        full_simp_tac std_ss [mw_cmp_thm,prim_recTheory.LESS_NOT_EQ]) >>
    rpt (qpat_x_assum ‘w2n q = xxx’ (K all_tac)) >>
    full_simp_tac arith_ss[mw2n_def,mw_mul_by_single_lemma,LEFT_ADD_DISTRIB]) >>
  qpat_abbrev_tac‘ b = dimword(:'a)’ >>
  qpat_abbrev_tac‘V1 = w2n v1’ >>
  qpat_abbrev_tac‘V2 = w2n v2’ >>
  qpat_abbrev_tac‘U1 = w2n u1’ >>
  qpat_abbrev_tac‘U2 = w2n u2’ >>
  qpat_abbrev_tac‘U3 = w2n u3’ >>
  EQT_M_R_S_i ‘b**(LENGTH (vs:'a word list))’ >>
  ‘w2n q * mw2n (REVERSE vs) <= mw2n (REVERSE (us:'a word list)) + mw2n (REVERSE (v1::v2::(vs:'a word list)))’ by
    (match_mp_tac (GEN_ALL (Q.SPECL [‘a1*a2’,‘a4’,‘a5+a4’] LESS_EQ_TRANS)) >>
     reverse strip_tac >- metis_tac[LESS_EQ_ADD,ADD_COMM] >>
     match_mp_tac LESS_EQ_TRANS >>
     exists_tac “(b:num) * b ** LENGTH (vs:'a word list)” >>
     strip_tac >-
      (match_mp_tac LESS_MONO_MULT2 \\ strip_tac
       >- (full_simp_tac std_ss [])
       \\ once_rewrite_tac [GSYM LENGTH_REVERSE]
       \\ qunabbrev_tac ‘b’
       \\ full_simp_tac std_ss [dimword_def,GSYM EXP_EXP_MULT]
       \\ once_rewrite_tac [MULT_COMM]
       \\ full_simp_tac std_ss [GSYM dimwords_def]
       \\ match_mp_tac (DECIDE “n < m ==> n <= m:num”)
       \\ simp_tac std_ss [mw2n_lt]) >>
     markerLib.UNABBREV_TAC "V" >> lrw[mw2n_msf,dimwords_dimword,GSYM ADD1,GSYM EXP]>>
     once_rewrite_tac[DECIDE“a + (b + c) = b + (a + c):num”] >>
     Cases_on ‘V1’ >- full_simp_tac (srw_ss())[] >>
     qpat_abbrev_tac‘A = b ** SUC(LENGTH vs)’>>
     qpat_abbrev_tac‘B = mw2n (REVERSE vs) + V2 * b ** LENGTH vs’>>
     metis_tac[MULT,MULT_COMM,ADD_COMM,ADD_ASSOC,LESS_EQ_ADD])>>
  EQT_A_S_R_2 (‘mw2n (REVERSE (us:'a word list)) + mw2n (REVERSE (v1::v2::(vs:'a word list)))’,‘w2n (q:'a word) * mw2n (REVERSE (vs:'a word list))’) >>
  rewrite_tac [DECIDE “(U1 * b * b + U2 * b + U3) * b**y + (u + V:num) =
                       u + b**y * U3 + b * b**y * U2 + b * b * b**y * U1 + V”] >>
  markerLib.UNABBREV_TAC "b" >>
  markerLib.UNABBREV_TAC "U3" >> markerLib.UNABBREV_TAC "U2" >> markerLib.UNABBREV_TAC "U1" >>
  qpat_x_assum ‘LENGTH us = xxx’ (fn x => (assume_tac x \\ rewrite_tac[GSYM x])) >>
  rewrite_tac[DECIDE “b*b*b**c = (b:num)*(b*b**c)”,GSYM EXP, Once
                                                             (METIS_PROVE [ADD1,LENGTH_APPEND,LENGTH_REVERSE,EVAL “LENGTH [x]”]“SUC(LENGTH us) = LENGTH ((REVERSE us)++[u3])”),
              Once (METIS_PROVE [ADD1,LENGTH_APPEND,LENGTH_REVERSE,EVAL “LENGTH [x]”] “SUC(SUC(LENGTH us)) = LENGTH (((REVERSE us)++[u3])++[u2])”)] >>
  rewrite_tac[Once (GSYM LENGTH_REVERSE),GSYM mw2n_msf,GSYM dimwords_dimword,METIS_PROVE [REVERSE_SNOC_DEF,SNOC_APPEND] “(REVERSE xs) ++ [x] = REVERSE (x::xs)”] >>
  asm_rewrite_tac[] >>
  rewrite_tac[dimwords_dimword]>>
  rewrite_tac[DECIDE“(A:num) * (V1 * b + V2) * b ** c + A * vs = A * (vs + b ** c * V2 + b * b ** c * V1)”,GSYM EXP,
              Once (METIS_PROVE [ADD1,LENGTH_APPEND,LENGTH_REVERSE,EVAL “LENGTH [x]”]“SUC(LENGTH vs) = LENGTH ((REVERSE vs)++[v2])”)] >>
  markerLib.UNABBREV_TAC"V2" >> markerLib.UNABBREV_TAC "V1" >>
  rewrite_tac[Once (GSYM LENGTH_REVERSE),GSYM mw2n_msf,GSYM dimwords_dimword,METIS_PROVE [REVERSE_SNOC_DEF,SNOC_APPEND] “(REVERSE xs) ++ [x] = REVERSE (x::xs)”] >>
  rewrite_tac[RIGHT_ADD_DISTRIB,DECIDE “2 = 1+1:num”,MULT_LEFT_1,ADD_ASSOC] >>
  match_mp_tac LESS_MONO_ADD >>
  metis_tac[Abbr‘Q’,Abbr‘U’,Abbr‘V’,DIV_thm4_bis,ADD_COMM,MULT_COMM]
QED

Theorem mw_div_loop_LENGTH:
  ∀(zs:'a word list) (ys:'a word list).
    dimword(:'a) DIV 2 <= w2n (HD ys) /\
    LENGTH ys < LENGTH zs /\
    1 < LENGTH ys  ==>
    (LENGTH (mw_div_loop zs ys) = LENGTH zs)
Proof
  ho_match_mp_tac mw_div_loop_ind >>
  rpt strip_tac >>
  srw_tac[][Once mw_div_loop_def] >>
  Cases_on ‘mw_cmp (REVERSE us) q2ys = SOME T’ >>
  srw_tac[][]
  >- (qpat_x_assum ‘∀ us q q2. xxx’ (K all_tac) >>
      qpat_x_assum ‘∀ us. xxx’ (qspecl_then [‘us’,‘q’,‘q2’,‘q2ys’,‘q3’,‘q3ys’,‘zs2'’] assume_tac) >>
      ‘LENGTH zs = SUC (LENGTH zs2')’ by
        (‘LENGTH q3ys = LENGTH us’ by metis_tac[Abbr‘us’,Abbr‘q3ys’,mw_mul_by_single_lemma,ADD1,LENGTH_TAKE,LESS_EQ,LENGTH_REVERSE] >>
         markerLib.UNABBREV_TAC "zs2'" >>
         rewrite_tac[LENGTH_APPEND,LENGTH_REVERSE,LENGTH_DROP] >>
         qpat_abbrev_tac ‘X = (FST (mw_sub (REVERSE us) q3ys T))’ >>
         ‘0 < LENGTH us /\ (LENGTH us = SUC(LENGTH ys))’ by metis_tac[LENGTH_TAKE,LESS_EQ,DECIDE “0 < SUC x”] >>
         ‘X <> [] /\ (LENGTH X = SUC(LENGTH ys))’ by metis_tac[mw_sub_lemma,PAIR,LENGTH_REVERSE,NOT_NIL_EQ_LENGTH_NOT_0] >>
         srw_tac[][rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE] >>
         rw_tac arith_ss[]) >>
      Cases_on ‘LENGTH ys < LENGTH zs2'’ >- metis_tac[] >>
      srw_tac[][Once mw_div_loop_def]) >>
  qpat_x_assum ‘∀ us. xxx’ (qspecl_then [‘us’,‘q’,‘q2’,‘q2ys’,‘zs2’] assume_tac) >>
  qpat_x_assum ‘∀ us q q2. xxx’ (K all_tac) >>
  ‘LENGTH zs = SUC (LENGTH zs2)’ by
    (‘LENGTH q2ys = LENGTH us’ by metis_tac[Abbr‘us’,Abbr‘q2ys’,mw_mul_by_single_lemma,ADD1,LENGTH_TAKE,LESS_EQ,LENGTH_REVERSE] >>
     markerLib.UNABBREV_TAC "zs2" >>
     rewrite_tac[LENGTH_APPEND,LENGTH_REVERSE,LENGTH_DROP] >>
     qpat_abbrev_tac ‘X = (FST (mw_sub (REVERSE us) q2ys T))’ >>
     ‘0 < LENGTH us /\ (LENGTH us = SUC(LENGTH ys))’ by metis_tac[LENGTH_TAKE,LESS_EQ,DECIDE “0 < SUC x”] >>
     ‘X <> [] /\ (LENGTH X = SUC(LENGTH ys))’ by metis_tac[mw_sub_lemma,PAIR,LENGTH_REVERSE,NOT_NIL_EQ_LENGTH_NOT_0] >>
     srw_tac[][rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE] >>
     rw_tac arith_ss[]) >>
  Cases_on ‘LENGTH ys < LENGTH zs2’ >- metis_tac[] >>
  srw_tac[][Once mw_div_loop_def]
QED

val tac_div_loop_1 =
      ‘mw2n (REVERSE (TAKE (SUC (LENGTH ys)) zs2)) DIV mw2n (REVERSE ys) < dimword (:'a)’ by( ‘SUC (LENGTH ys) < LENGTH zs’ by decide_tac >>
              markerLib.UNABBREV_TAC "zs2" >>
              ‘LENGTH (FRONT w) = LENGTH ys’ by metis_tac[prim_recTheory.PRE,LENGTH_BUTLAST] >>
              ‘LENGTH (REVERSE (FRONT w)) < SUC (LENGTH ys)’ by metis_tac[LENGTH_REVERSE,DECIDE “x < SUC x”] >>
              srw_tac[][TAKE_APPEND2,REVERSE_APPEND,SUC_SUB] >>
              ‘LENGTH (TAKE 1 (DROP (SUC (LENGTH ys)) zs)) = 1’ by metis_tac[LENGTH_TAKE,LENGTH_DROP,LESS_EQ,SUB_LESS_0,ONE] >>
              srw_tac[][mw2n_APPEND,dimwords_dimword] >>
              ‘∀a b. (a < b * mw2n (REVERSE ys) ==> a DIV mw2n (REVERSE ys) < b)’ by metis_tac[DIV_LT_X] >>
              pop_assum (fn x => match_mp_tac x) >>
              match_mp_tac LESS_LESS_EQ_TRANS >> exists_tac “dimword(:'a) * SUC (mw2n (REVERSE (us:'a word list)) - mw2n (q3ys:'a word list))” >>
              strip_tac
              >-( rewrite_tac[METIS_PROVE [MULT,MULT_COMM,ADD_COMM] “a * SUC b = a + a * b”] >>
                     ‘∀(x:num). x ** 1 = x’ by
                     (gen_tac >> rewrite_tac[ONE,Q.SPECL [‘x’,‘0’] (CONJUNCT2 EXP)] >>
                     rw_tac arith_ss[]) >>
                     match_mp_tac LESS_MONO_ADD >>
                     metis_tac[LESS_MONO_ADD,mw2n_lt,dimwords_dimword,LENGTH_REVERSE]) >>
              markerLib.UNABBREV_TAC "q3ys" >>
              asm_rewrite_tac[mw_mul_by_single_lemma] >>
              metis_tac[LESS_MONO_MULT,MULT_COMM,DIV_thm4,LESS_EQ]) >>
      ‘mw2n (REVERSE (BUTLASTN (LENGTH ys) (mw_div_loop zs2 ys))) *
      mw2n (REVERSE ys) + mw2n (REVERSE (LASTN (LENGTH ys) (mw_div_loop zs2 ys))) =
      mw2n (REVERSE zs2)’ by metis_tac[] >>
      qpat_x_assum ‘ xx /\ (us = us) /\ yyy ==> zz’ (K all_tac) >>
      ‘LENGTH ys <= LENGTH (mw_div_loop zs2 ys) /\ (LENGTH (mw_div_loop zs2 ys) = LENGTH zs2)’ by metis_tac[mw_div_loop_LENGTH,LESS_IMP_LESS_OR_EQ] >>
      srw_tac[][rich_listTheory.LASTN_CONS,rich_listTheory.BUTLASTN_CONS,mw2n_msf,dimwords_dimword,rich_listTheory.LENGTH_BUTLASTN] >>
      rewrite_tac[DECIDE “(a + b)* c + d = a*c + d + b*c”] >>
      qpat_x_assum ‘xxx = mw2n (REVERSE zs2)’ (fn x => rewrite_tac[x]) >>
      markerLib.UNABBREV_TAC "zs2" >> rewrite_tac[REVERSE_APPEND,REVERSE_REVERSE,mw2n_APPEND] >>
      qpat_x_assum ‘mw2n (FRONT xx) = mw2n xx’ (fn x => rewrite_tac[x]) >>
      rewrite_tac[LENGTH_REVERSE,LENGTH_APPEND,LENGTH_DROP] >>
      full_simp_tac (srw_ss())[rich_listTheory.LENGTH_BUTLAST] >>
      markerLib.UNABBREV_TAC "q3ys" >>
      full_simp_tac (srw_ss())[mw_mul_by_single_lemma] >>
      ‘zs = us ++ (DROP (SUC(LENGTH ys)) zs)’ by metis_tac[Abbr‘us’,TAKE_DROP] >>
      pop_assum (fn x => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [x]))) >>
      rewrite_tac[REVERSE_APPEND,mw2n_APPEND,dimwords_dimword,LENGTH_DROP,LENGTH_REVERSE] >>
      rewrite_tac[DECIDE “a + b*c + b*d*e = a + b*(c +d*e)”] >>
      metis_tac[DIV_thm3,SUB_ADD];

val tac_div_loop_2 =
        srw_tac[][Once mw_div_loop_def] >>
        srw_tac[][Once mw_div_loop_def] >> pop_assum (K all_tac) >>
        ‘LENGTH zs2 = LENGTH ys’ by decide_tac   >>
        ‘LENGTH ys <= LENGTH (q3::zs2)’ by metis_tac[LENGTH,DECIDE “n <= SUC n”] >>
        srw_tac[][rich_listTheory.BUTLASTN_CONS,rich_listTheory.LASTN_CONS,mw2n_msf,dimwords_dimword] >>
        ‘(BUTLASTN (LENGTH ys) zs2 = []) /\
         (LASTN (LENGTH ys) zs2 = zs2)’ by metis_tac[rich_listTheory.BUTLASTN_LENGTH_NIL,rich_listTheory.LASTN_LENGTH_ID] >>
        pop_assum (fn x => rewrite_tac[x]) >>    pop_assum (fn x => rewrite_tac[x]) >>
        rw_tac arith_ss[LENGTH,REVERSE_SNOC_DEF,mw2n_def] >>
        markerLib.UNABBREV_TAC "zs2">>
        asm_rewrite_tac[REVERSE_REVERSE,REVERSE_APPEND,mw2n_APPEND,dimwords_dimword]>>
        markerLib.UNABBREV_TAC "q3ys" >> srw_tac[][mw_mul_by_single_lemma] >>
        rw_tac arith_ss[] >>
        once_rewrite_tac[GSYM ADD_ASSOC] >>
        qpat_abbrev_tac ‘x = mw2n (REVERSE ys) * (mw2n (REVERSE us) DIV mw2n (REVERSE ys))’ >>
        ‘mw2n (REVERSE us) - x + x = mw2n (REVERSE us)’ by metis_tac[MULT_COMM,DIV_thm3,SUB_ADD,Abbr‘x’] >>
        pop_assum (fn x => rewrite_tac[x]) >>
        markerLib.UNABBREV_TAC "us" >>
        ‘SUC(LENGTH ys) = LENGTH zs’ by decide_tac >> pop_assum (fn x => rewrite_tac[x]) >>
        srw_tac[][rich_listTheory.BUTFIRSTN_LENGTH_NIL,listTheory.TAKE_LENGTH_ID,mw2n_def];

val tac_div_loop_test =
       Cases_on ‘us’ >- full_simp_tac (srw_ss())[] >> Cases_on ‘t’ >- full_simp_tac (srw_ss())[] >> Cases_on ‘t'’ >- full_simp_tac (srw_ss())[] >>
       Cases_on ‘ys’ >- full_simp_tac (srw_ss())[] >> Cases_on ‘t'’ >- full_simp_tac (srw_ss())[] >>
       full_simp_tac std_ss[HD,TL,LENGTH] >>
       metis_tac[mw_div_test_thm];

Theorem mw_div_loop_thm :
  ∀(zs:'a word list) (ys:'a word list).
    dimword(:'a) DIV 2 <= w2n (HD ys) /\
    LENGTH ys < LENGTH zs /\ 1 < LENGTH ys /\
    ((mw2n (REVERSE (TAKE (SUC (LENGTH ys)) zs)) DIV mw2n (REVERSE ys)) < dimword(:'a) ) ==>
    (let rslt = mw_div_loop zs ys in
       mw2n (REVERSE( BUTLASTN (LENGTH ys) rslt)) * mw2n (REVERSE ys) + mw2n (REVERSE (LASTN (LENGTH ys) rslt)) =
       mw2n (REVERSE zs))
Proof
  ho_match_mp_tac mw_div_loop_ind >> rpt strip_tac >>
  srw_tac[][Once mw_div_loop_def] >>
  markerLib.UNABBREV_TAC "rslt" >>
  Cases_on ‘mw_cmp (REVERSE us) q2ys = SOME T’ >>
  srw_tac[][]
  (* 2 subgoals here *)
  THENL[qpat_x_assum ‘∀us. xxx’ (K all_tac) >>
        qpat_x_assum ‘∀us. xxx’ (qspecl_then [‘us’,‘q’,‘q2’,‘q2ys’,‘q3’,‘q3ys’,‘zs2'’] assume_tac),
        qpat_x_assum ‘∀us. xxx’ (qspecl_then [‘us’,‘q’,‘q2’,‘q2ys’,‘zs2’] assume_tac) >>
        qpat_x_assum ‘∀us. xxx’ (K all_tac)]
  THENL[all_tac,markerLib.UNABBREV_TAC "q3" >> markerLib.UNABBREV_TAC "q2" >>
                qpat_abbrev_tac ‘q3 = mw_div_test q (HD us) (HD (TL us)) (HD (TL (TL us))) (HD ys) (HD (TL ys))’] >>
  markerLib.UNABBREV_TAC "zs2" >>
  markerLib.UNABBREV_TAC "zs2'" >>
  markerLib.UNABBREV_TAC "q2ys" >>
  markerLib.UNABBREV_TAC "q3ys" >>
  qpat_abbrev_tac ‘q3ys = (mw_mul_by_single q3 (REVERSE ys))’ >>
  qpat_abbrev_tac ‘w = FST (mw_sub (REVERSE us) q3ys T)’ >>
  qpat_abbrev_tac ‘zs2 = (REVERSE (FRONT w) ++ DROP (SUC (LENGTH ys)) zs)’ >>
  ‘LENGTH q3ys = LENGTH us’ by metis_tac[Abbr‘us’,Abbr‘q3ys’,mw_mul_by_single_lemma,ADD1,LENGTH_TAKE,LESS_EQ,LENGTH_REVERSE] >>
  ‘0 < LENGTH us /\ (LENGTH us = SUC(LENGTH ys))’ by metis_tac[LENGTH_TAKE,LESS_EQ,DECIDE “0 < SUC x”] >>
  ‘0 < mw2n (REVERSE ys)’ by
    (‘ys <> []’ by metis_tac[NOT_NIL_EQ_LENGTH_NOT_0,DECIDE “0<1”,LESS_TRANS] >>
     ‘∃h t. ys = h::t’ by metis_tac[list_CASES] >>
     full_simp_tac std_ss[HD] >>
     pop_assum (fn x => lrw[x,mw2n_msf,dimwords_dimword]) >>
     ‘0 < dimword(:'a) DIV 2’ by metis_tac[TWO,DIV_GT0,DECIDE“0<2”,TWO,LESS_EQ,ONE_LT_dimword] >>
     metis_tac[LESS_LESS_EQ_TRANS,ZERO_LT_EXP,ZERO_LT_dimword,LESS_EQ_ADD,ZERO_LESS_MULT,ADD_COMM]) >>
  sg ‘w2n q3 = mw2n (REVERSE us) DIV mw2n (REVERSE ys)’
  (* 4 subgoals here *)
  THENL[‘(w2n q2 = mw2n (REVERSE us) DIV mw2n (REVERSE ys)) \/(w2n q2 = SUC (mw2n (REVERSE us) DIV mw2n (REVERSE ys)))’ by tac_div_loop_test
        >-(‘mw2n (REVERSE us) < mw2n (mw_mul_by_single q2 (REVERSE ys))’ by full_simp_tac std_ss[ADD1,LENGTH,LENGTH_REVERSE,mw_mul_by_single_lemma,mw_cmp_thm] >>
           pop_assum (fn x => assume_tac (RW[mw_mul_by_single_lemma] x)) >>
           qpat_x_assum ‘w2n q2 = xxx’ (fn x => full_simp_tac std_ss [x]) >>
           metis_tac[NOT_LESS,DIV_thm3]) >>
        metis_tac[SUC_SUB1,w2n_n2w,w2n_lt,LESS_MOD,DECIDE “x < SUC x”,LESS_TRANS,Abbr‘q3’],
        all_tac,
        ‘(w2n q3 = mw2n (REVERSE us) DIV mw2n (REVERSE ys)) \/(w2n q3 = SUC (mw2n (REVERSE us) DIV mw2n (REVERSE ys)))’ by tac_div_loop_test >>
        ‘LENGTH q3ys = LENGTH (REVERSE us)’ by metis_tac[ADD1,LENGTH,LENGTH_REVERSE,mw_mul_by_single_lemma,Abbr‘q3ys’] >>
        ‘mw2n q3ys <= mw2n (REVERSE us)’ by full_simp_tac std_ss[mw_cmp_thm,NOT_LESS] >>
        markerLib.UNABBREV_TAC "q3ys" >>
        pop_assum (fn x => assume_tac (RW[mw_mul_by_single_lemma] x)) >>
        qpat_x_assum ‘w2n q3 = xxx’ (fn x => full_simp_tac std_ss [x]) >>
        metis_tac[X_LE_DIV,NOT_LESS,DECIDE “z < SUC z”],
        all_tac] >>
  (* 2 subgoals here *)
  ‘w <> [] /\ (LENGTH w = SUC(LENGTH ys))’ by metis_tac[mw_sub_lemma,PAIR,LENGTH_REVERSE,NOT_NIL_EQ_LENGTH_NOT_0] >>
  ‘LENGTH zs = SUC (LENGTH zs2)’ by (
    markerLib.UNABBREV_TAC "zs2" >>
    rewrite_tac[LENGTH_APPEND,LENGTH_REVERSE,LENGTH_DROP] >>
    srw_tac[][rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE] >>
    rw_tac arith_ss[]) >>
  ‘mw2n q3ys <= mw2n (REVERSE us)’ by metis_tac[Abbr‘q3ys’,mw_mul_by_single_lemma,DIV_thm3] >>
  ‘mw2n w = mw2n (REVERSE us) - mw2n q3ys’ by metis_tac[LENGTH_REVERSE,mw_sub_thm] >>
  ‘mw2n (FRONT w) = mw2n w’ by(
    ‘mw2n w < dimword(:'a) ** LENGTH (FRONT w)’ by (
      qpat_x_assum ‘mw2n xx = mw2n yy - mw2n zz’ (K all_tac) >>
      srw_tac[][rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE] >>
      ‘mw2n w = mw2n (REVERSE us) - mw2n q3ys’ by metis_tac[LENGTH_REVERSE,mw_sub_thm] >>
      pop_assum SUBST1_TAC >>
      markerLib.UNABBREV_TAC "q3ys" >>
      asm_rewrite_tac[mw_mul_by_single_lemma] >>
      metis_tac[DIV_thm4,LESS_TRANS,mw2n_lt,dimwords_dimword,LENGTH_REVERSE]) >>
    metis_tac[mw2n_msf_NIL,dimwords_dimword]) >>
  Cases_on ‘LENGTH ys < LENGTH zs2’
  (* 4 subgoals here *)
  THENL[tac_div_loop_1,tac_div_loop_2,tac_div_loop_1,tac_div_loop_2]
QED

val tac_div_loop_bis_1 =
    ‘0 < LENGTH zs2’ by decide_tac >>
    ‘LENGTH ys <= LENGTH (mw_div_loop zs2 ys)’ by metis_tac[NOT_NIL_EQ_LENGTH_NOT_0,mw_div_loop_LENGTH,LESS_IMP_LESS_OR_EQ] >>
    srw_tac[][LASTN_CONS] >>
    ‘mw2n (REVERSE (TAKE (SUC (LENGTH ys)) zs2)) DIV mw2n (REVERSE ys) < dimword (:'a)’ by(    ‘SUC (LENGTH ys) < LENGTH zs’ by decide_tac >>
              markerLib.UNABBREV_TAC "zs2" >>
              ‘LENGTH (FRONT w) = LENGTH ys’ by metis_tac[prim_recTheory.PRE,LENGTH_BUTLAST] >>
              ‘LENGTH (REVERSE (FRONT w)) < SUC (LENGTH ys)’ by metis_tac[LENGTH_REVERSE,DECIDE “x < SUC x”] >>
              srw_tac[][TAKE_APPEND2,REVERSE_APPEND,SUC_SUB] >>
              ‘LENGTH (TAKE 1 (DROP (SUC (LENGTH ys)) zs)) = 1’ by metis_tac[LENGTH_TAKE,LENGTH_DROP,LESS_EQ,SUB_LESS_0,ONE] >>
              srw_tac[][mw2n_APPEND,dimwords_dimword] >>
              ‘∀a b. (a < b * mw2n (REVERSE ys) ==> a DIV mw2n (REVERSE ys) < b)’ by metis_tac[DIV_LT_X] >>
              pop_assum (fn x => match_mp_tac x) >>
              match_mp_tac LESS_LESS_EQ_TRANS >> exists_tac “dimword(:'a) * SUC (mw2n (REVERSE (us:'a word list)) - mw2n (q3ys:'a word list))” >>
              strip_tac
              >-( rewrite_tac[METIS_PROVE [MULT,MULT_COMM,ADD_COMM] “a * SUC b = a + a * b”] >>
                      ‘∀(x:num). x ** 1 = x’ by
                     (gen_tac >> rewrite_tac[ONE,Q.SPECL [‘x’,‘0’] (CONJUNCT2 EXP)] >>
                     rw_tac arith_ss[]) >>
                     match_mp_tac LESS_MONO_ADD >>
                     metis_tac[LESS_MONO_ADD,mw2n_lt,dimwords_dimword,LENGTH_REVERSE]) >>
              markerLib.UNABBREV_TAC "q3ys" >>
              asm_rewrite_tac[mw_mul_by_single_lemma] >>
              metis_tac[LESS_MONO_MULT,MULT_COMM,DIV_thm4,LESS_EQ]) >>
     metis_tac[];

val tac_div_loop_bis_2 =
  srw_tac[][Once mw_div_loop_def] >>
  lrw[rich_listTheory.LASTN_CONS,rich_listTheory.LASTN_LENGTH_ID] >>
  markerLib.UNABBREV_TAC "zs2" >>
  ‘SUC (LENGTH ys) = LENGTH zs’ by decide_tac >>
  pop_assum (fn x => rewrite_tac[x]) >>
  rewrite_tac[REVERSE_APPEND,REVERSE_REVERSE,rich_listTheory.BUTFIRSTN_LENGTH_NIL,REVERSE_SNOC_DEF,APPEND_NIL] >>
  ‘LENGTH (REVERSE (FRONT w)) = LENGTH ys’ by metis_tac[rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE,LENGTH_REVERSE] >>
  pop_assum (fn x => asm_rewrite_tac[GSYM x,LASTN_LENGTH_ID,REVERSE_REVERSE]) >>
  markerLib.UNABBREV_TAC "q3ys" >>
  asm_rewrite_tac[mw_mul_by_single_lemma] >>
  metis_tac[DIV_thm4];

Theorem mw_div_loop_thm_bis:
  ∀(zs:'a word list) (ys:'a word list).
    dimword(:'a) DIV 2 <= w2n (HD ys) /\
    LENGTH ys < LENGTH zs /\ 1 < LENGTH ys /\
    ((mw2n (REVERSE (TAKE (SUC (LENGTH ys)) zs)) DIV mw2n (REVERSE ys)) <
     dimword(:'a) ) ==>
    (let rslt = mw_div_loop zs ys
     in
       (mw2n (REVERSE( BUTLASTN (LENGTH ys) rslt)) =
        mw2n (REVERSE zs) DIV mw2n (REVERSE ys)) /\
       (mw2n (REVERSE (LASTN (LENGTH ys) rslt)) =
        mw2n (REVERSE zs) MOD mw2n (REVERSE ys)))
Proof
  qsuff_tac
  ‘∀(zs:'a word list) (ys:'a word list).
     dimword(:'a) DIV 2 <= w2n (HD ys) /\
     LENGTH ys < LENGTH zs /\ 1 < LENGTH ys /\
     ((mw2n (REVERSE (TAKE (SUC (LENGTH ys)) zs)) DIV mw2n (REVERSE ys)) <
      dimword(:'a) ) ==>
     mw2n (REVERSE (LASTN (LENGTH ys) (mw_div_loop zs ys))) < mw2n (REVERSE ys)’
  >- (rpt strip_tac >>
      srw_tac[][] >>
      imp_res_tac mw_div_loop_thm >>
      ‘mw2n (REVERSE zs) =
         mw2n (REVERSE (BUTLASTN (LENGTH ys) rslt)) * mw2n (REVERSE ys) +
         mw2n (REVERSE (LASTN (LENGTH ys) rslt))’ by metis_tac[] >>
      pop_assum SUBST1_TAC >>
      ‘0 < mw2n (REVERSE ys)’ by
        (‘ys <> []’
           by metis_tac[NOT_NIL_EQ_LENGTH_NOT_0,DECIDE “0<1”,LESS_TRANS] >>
         ‘∃h t. ys = h::t’ by metis_tac[list_CASES] >>
         full_simp_tac std_ss[HD] >>
         pop_assum (fn x => lrw[x,mw2n_msf,dimwords_dimword]) >>
         ‘0 < dimword(:'a) DIV 2’
           by metis_tac[TWO,DIV_GT0,DECIDE“0<2”,TWO,LESS_EQ,ONE_LT_dimword] >>
         metis_tac[LESS_LESS_EQ_TRANS,ZERO_LT_EXP,ZERO_LT_dimword,LESS_EQ_ADD,
                   ZERO_LESS_MULT,ADD_COMM]) >>
      srw_tac[][MOD_TIMES,ADD_DIV_ADD_DIV,Abbr‘rslt’] >>
      match_mp_tac LESS_DIV_EQ_ZERO >> metis_tac[]) >>
  ho_match_mp_tac mw_div_loop_ind >>
  rpt strip_tac >>
  srw_tac[][Once mw_div_loop_def] >>
  Cases_on ‘mw_cmp (REVERSE us) q2ys = SOME T’ >>
  markerLib.UNABBREV_TAC "q3"
  THENL[qpat_abbrev_tac‘(q3:'a word) = n2w (w2n q2 - 1)’,
        markerLib.UNABBREV_TAC "q2" >>
        qpat_abbrev_tac
         ‘q3 = mw_div_test q (HD us) (HD (TL us)) (HD (TL (TL us)))
                           (HD ys) (HD (TL ys))’
       ] >>
  markerLib.UNABBREV_TAC "zs2" >>
  markerLib.UNABBREV_TAC "zs2'" >>
  markerLib.UNABBREV_TAC "q2ys" >>
  markerLib.UNABBREV_TAC "q3ys" >>
  qpat_abbrev_tac ‘q3ys = (mw_mul_by_single q3 (REVERSE ys))’ >>
  qpat_abbrev_tac ‘w = FST (mw_sub (REVERSE us) q3ys T)’ >>
  qpat_abbrev_tac ‘zs2 = (REVERSE (FRONT w) ++ DROP (SUC (LENGTH ys)) zs)’ >>
  srw_tac[][] >>
  ‘0 < LENGTH us /\ (LENGTH us = SUC(LENGTH ys))’
    by metis_tac[LENGTH_TAKE,LESS_EQ,DECIDE “0 < SUC x”] >>
  ‘LENGTH q3ys = LENGTH us’
    by metis_tac[Abbr‘us’,Abbr‘q3ys’,mw_mul_by_single_lemma,ADD1,LENGTH_TAKE,
                 LESS_EQ,LENGTH_REVERSE] >>
  ‘0 < mw2n (REVERSE ys)’ by
    (‘ys <> []’ by metis_tac[NOT_NIL_EQ_LENGTH_NOT_0,DECIDE “0<1”,LESS_TRANS] >>
     ‘∃h t. ys = h::t’ by metis_tac[list_CASES] >>
     full_simp_tac std_ss[HD] >>
     pop_assum (fn x => lrw[x,mw2n_msf,dimwords_dimword]) >>
     ‘0 < dimword(:'a) DIV 2’
       by metis_tac[TWO,DIV_GT0,DECIDE“0<2”,TWO,LESS_EQ,ONE_LT_dimword] >>
     metis_tac[LESS_LESS_EQ_TRANS,ZERO_LT_EXP,ZERO_LT_dimword,LESS_EQ_ADD,
               ZERO_LESS_MULT, ADD_COMM]) >>
  sg ‘w2n q3 = mw2n (REVERSE us) DIV mw2n (REVERSE ys)’
  THENL[‘(w2n q2 = mw2n (REVERSE us) DIV mw2n (REVERSE ys)) \/
         (w2n q2 = SUC (mw2n (REVERSE us) DIV mw2n (REVERSE ys)))’
          by tac_div_loop_test
        >- (‘mw2n (REVERSE us) < mw2n (mw_mul_by_single q2 (REVERSE ys))’
              by full_simp_tac std_ss[ADD1,LENGTH,LENGTH_REVERSE,
                                      mw_mul_by_single_lemma,mw_cmp_thm] >>
            pop_assum (fn x => assume_tac (RW[mw_mul_by_single_lemma] x)) >>
            qpat_x_assum ‘w2n q2 = xxx’ (fn x => full_simp_tac std_ss [x]) >>
            metis_tac[NOT_LESS,DIV_thm3]) >>
        metis_tac[SUC_SUB1,w2n_n2w,w2n_lt,LESS_MOD,DECIDE “x < SUC x”,
                  LESS_TRANS,Abbr‘q3’],
        all_tac,
        ‘(w2n q3 = mw2n (REVERSE us) DIV mw2n (REVERSE ys)) \/
         (w2n q3 = SUC (mw2n (REVERSE us) DIV mw2n (REVERSE ys)))’
          by tac_div_loop_test >>
        ‘LENGTH q3ys = LENGTH (REVERSE us)’
          by metis_tac[ADD1,LENGTH,LENGTH_REVERSE,
                       mw_mul_by_single_lemma,Abbr‘q3ys’] >>
        ‘mw2n q3ys <= mw2n (REVERSE us)’
          by full_simp_tac std_ss[mw_cmp_thm,NOT_LESS] >>
        markerLib.UNABBREV_TAC "q3ys" >>
        pop_assum (fn x => assume_tac (RW[mw_mul_by_single_lemma] x)) >>
        qpat_x_assum ‘w2n q3 = xxx’ (fn x => full_simp_tac std_ss [x]) >>
        metis_tac[X_LE_DIV,NOT_LESS,DECIDE “z < SUC z”],
        all_tac] >>
  ‘mw2n q3ys <= mw2n (REVERSE us)’
    by metis_tac[Abbr‘q3ys’,mw_mul_by_single_lemma,DIV_thm3] >>
  ‘w <> [] /\ (LENGTH w = SUC(LENGTH ys))’
    by metis_tac[mw_sub_lemma,PAIR,LENGTH_REVERSE,NOT_NIL_EQ_LENGTH_NOT_0] >>
  ‘mw2n w = mw2n (REVERSE us) - mw2n q3ys’
    by metis_tac[Abbr‘w’,LENGTH_REVERSE,mw_sub_thm] >>
  ‘mw2n (FRONT w) = mw2n w’
    by (‘mw2n w < dimword(:'a) ** LENGTH (FRONT w)’
          by (qpat_x_assum ‘mw2n xx = mw2n yy - mw2n zz’ (fn x => (
                 srw_tac[][rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE] >>
                 assume_tac x)) >>
              pop_assum SUBST1_TAC >>
              markerLib.UNABBREV_TAC "q3ys" >>
              asm_rewrite_tac[mw_mul_by_single_lemma] >>
              metis_tac[DIV_thm4,LESS_TRANS,mw2n_lt,dimwords_dimword,
                        LENGTH_REVERSE]) >>
        metis_tac[mw2n_msf_NIL,dimwords_dimword]) >>
  ‘LENGTH zs = SUC (LENGTH zs2)’ by (
      markerLib.UNABBREV_TAC "zs2" >>
      rewrite_tac[LENGTH_APPEND,LENGTH_REVERSE,LENGTH_DROP] >>
      srw_tac[][rich_listTheory.LENGTH_BUTLAST,prim_recTheory.PRE] >>
      rw_tac arith_ss[]) >>
  Cases_on ‘LENGTH ys < LENGTH zs2’
  THENL[tac_div_loop_bis_1,tac_div_loop_bis_2,tac_div_loop_bis_1,
        tac_div_loop_bis_2]
QED

Definition mw_div_guess_def:
  mw_div_guess us (ys:'a word list) =
    let q = if w2n (HD us) < w2n (HD ys) then
              FST (single_div (HD us) (HD (TL us)) (HD ys))
            else n2w (dimword (:'a) - 1) in
    let q2 = mw_div_test q (HD us) (HD (TL us)) (HD (TL (TL us)))
                         (HD ys) (HD (TL ys)) in
      q2
End

Definition mw_div_adjust_def:
  mw_div_adjust q zs ys =
    if mw_cmp zs (mw_mul_by_single q ys) = SOME T then n2w (w2n q - 1) else q
End

val mw_div_aux_def = tDefine "mw_div_aux" ‘
  mw_div_aux zs1 zs2 ys =
    if zs1 = [] then ([],zs2) else
      let zs2 = (LAST zs1) :: zs2 in
      let zs1 = BUTLAST zs1 in
      let q = mw_div_guess (REVERSE zs2) (REVERSE ys) in
      let q = mw_div_adjust q zs2 ys in
      let zs2 = FST (mw_sub zs2 (mw_mul_by_single q ys) T) in
      let (qs,rs) = mw_div_aux zs1 (FRONT zs2) ys in
        (q::qs,rs)’
  (WF_REL_TAC ‘measure (\(zs1,zs2,ys). LENGTH zs1)’
   \\ simp_tac std_ss [LENGTH_FRONT,DECIDE “PRE n = n - 1”]
   \\ simp_tac std_ss [GSYM LENGTH_NIL] \\ decide_tac);

val mw_div_aux_ind = fetch "-" "mw_div_aux_ind"

Theorem mw_div_loop_alt_lemma[local]:
  mw_div_loop zs ys =
     if LENGTH ys < LENGTH zs then
       (let us = TAKE (SUC (LENGTH ys)) zs in
        let q2 = mw_div_guess us ys in
        let q2ys = mw_mul_by_single q2 (REVERSE ys)
        in
          if mw_cmp (REVERSE us) q2ys = SOME T then
            (let q3 = n2w (w2n q2 - 1) in
             let q3ys = mw_mul_by_single q3 (REVERSE ys) in
             let zs2 =
                   REVERSE (FRONT (FST (mw_sub (REVERSE us) q3ys T))) ++
                   DROP (SUC (LENGTH ys)) zs
             in
               q3::mw_div_loop zs2 ys)
          else
            (let zs2 =
                   REVERSE (FRONT (FST (mw_sub (REVERSE us) q2ys T))) ++
                   DROP (SUC (LENGTH ys)) zs
             in
               q2::mw_div_loop zs2 ys))
     else zs
Proof
  simp_tac std_ss [Once mw_div_loop_def]
  \\ simp_tac std_ss [mw_div_guess_def,LET_DEF]
QED

Theorem mw_div_loop_alt[local]:
  mw_div_loop zs ys =
     if LENGTH ys < LENGTH zs then
       (let us = TAKE (SUC (LENGTH ys)) zs in
        let q2 = mw_div_guess us ys in
        let q3 = mw_div_adjust q2 (REVERSE us) (REVERSE ys) in
        let q3ys = mw_mul_by_single q3 (REVERSE ys) in
        let zs2 = REVERSE (FRONT (FST (mw_sub (REVERSE us) q3ys T))) ++
                  DROP (SUC (LENGTH ys)) zs in
          q3::mw_div_loop zs2 ys)
     else zs
Proof
  simp_tac std_ss [Once mw_div_loop_alt_lemma,mw_div_adjust_def]
  \\ Cases_on ‘LENGTH ys < LENGTH zs’ \\ full_simp_tac std_ss []
  \\ simp_tac std_ss [LET_DEF]
  \\ Cases_on ‘mw_cmp (REVERSE (TAKE (SUC (LENGTH ys)) zs))
       (mw_mul_by_single (mw_div_guess (TAKE (SUC (LENGTH ys)) zs) ys)
          (REVERSE ys)) = SOME T’ \\ full_simp_tac std_ss []
QED

Theorem LENGTH_mw_sub:
    ∀xs1 ys c qs1 c1. (mw_sub xs1 ys c = (qs1,c1)) ==> (LENGTH xs1 = LENGTH qs1)
Proof
  Induct \\ Cases_on ‘ys’
  \\ full_simp_tac std_ss [mw_sub_def,LET_DEF,single_add_def,single_sub_def]
  \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) \\ rpt strip_tac >-
   (qabbrev_tac ‘t = (dimword (:'a) <= w2n h + w2n (~0w:'a word) + b2n c)’
    \\ ‘∃x1 x2. mw_sub xs1 [] t = (x1,x2)’ by metis_tac [PAIR]
    \\ res_tac \\ Cases_on ‘qs1’ \\ full_simp_tac (srw_ss()) [])
  \\ qabbrev_tac ‘tt = (dimword (:'a) <= w2n h' + w2n (~h) + b2n c)’
  \\ ‘∃x1 x2. mw_sub xs1 t tt = (x1,x2)’ by metis_tac [PAIR]
  \\ res_tac \\ Cases_on ‘qs1’ \\ full_simp_tac (srw_ss()) []
QED

Theorem mw_div_aux_lemma[local]:
  ∀zs1 zs2 ys qs rs.
      (LENGTH zs2 = LENGTH ys) /\ 1 < LENGTH ys /\
      (mw_div_aux zs1 zs2 ys = (qs,rs)) ==>
      (mw_div_loop (REVERSE (zs1 ++ zs2)) (REVERSE ys) =
         qs ++ REVERSE rs) /\ (LENGTH rs = LENGTH ys)
Proof
  strip_tac \\ completeInduct_on ‘LENGTH zs1’ \\ ntac 2 strip_tac
  \\ full_simp_tac std_ss [PULL_FORALL] \\ ntac 5 strip_tac
  \\ ‘(zs1 = []) \/ ∃x l. zs1 = SNOC x l’ by metis_tac [SNOC_CASES] >-
   (full_simp_tac std_ss [APPEND,EVAL “mw_div_aux [] zs2 ys”]
    \\ once_rewrite_tac [mw_div_loop_def]
    \\ qpat_x_assum ‘[] = qs’ (assume_tac o GSYM)
    \\ full_simp_tac (srw_ss()) [APPEND])
  \\ full_simp_tac std_ss []
  \\ qpat_x_assum ‘mw_div_aux (SNOC x l) zs2 ys = (qs,rs)’ mp_tac
  \\ simp_tac std_ss [Once mw_div_aux_def,LAST_SNOC,FRONT_SNOC]
  \\ full_simp_tac std_ss [REVERSE_APPEND,SNOC_APPEND,APPEND_ASSOC]
  \\ once_rewrite_tac [mw_div_loop_alt]
  \\ full_simp_tac (srw_ss()) [DECIDE “n < n + 1 + m:num”]
  \\ simp_tac std_ss [Once LET_DEF]
  \\ simp_tac std_ss [Once LET_DEF] \\ strip_tac
  \\ ‘TAKE (SUC (LENGTH ys)) (REVERSE zs2 ++ [x] ++ REVERSE l) =
      REVERSE zs2 ++ [x]’ by
   (‘SUC (LENGTH ys) = LENGTH (REVERSE zs2 ++ [x])’ by full_simp_tac (srw_ss()) [ADD1]
    \\ full_simp_tac std_ss [rich_listTheory.TAKE_LENGTH_APPEND,APPEND_ASSOC])
  \\ asm_simp_tac std_ss [Once LET_DEF]
  \\ full_simp_tac std_ss [REVERSE_DEF]
  \\ qabbrev_tac ‘q2 = mw_div_guess (REVERSE zs2 ++ [x]) (REVERSE ys)’
  \\ full_simp_tac std_ss [REVERSE_APPEND,REVERSE_REVERSE,REVERSE_DEF,APPEND]
  \\ simp_tac (srw_ss()) [Once LET_DEF]
  \\ qpat_x_assum ‘exp = (xx,yy)’ mp_tac
  \\ simp_tac (srw_ss()) [Once LET_DEF]
  \\ qabbrev_tac ‘qq = mw_div_adjust q2 (x::zs2) ys’
  \\ simp_tac std_ss [LET_DEF]
  \\ qabbrev_tac ‘ts = (FRONT (FST (mw_sub (x::zs2) (mw_mul_by_single qq ys) T)))’
  \\ ‘DROP (SUC (LENGTH ys)) (REVERSE zs2 ++ [x] ++ REVERSE l) =
      REVERSE l’ by
   (‘SUC (LENGTH ys) = LENGTH (REVERSE zs2 ++ [x])’ by full_simp_tac (srw_ss()) [ADD1]
    \\ full_simp_tac std_ss [rich_listTheory.DROP_LENGTH_APPEND,APPEND_ASSOC])
  \\ full_simp_tac std_ss []
  \\ ‘∃qs1 rs1. mw_div_aux l ts ys = (qs1,rs1)’ by metis_tac [PAIR]
  \\ qpat_x_assum ‘∀xxx. bbb’ (qspecl_then [‘l’,‘ts’,‘ys’] mp_tac)
  \\ full_simp_tac std_ss []
  \\ impl_tac >-
   (qunabbrev_tac ‘ts’
    \\ ‘∃w1 w2. mw_sub (x::zs2) (mw_mul_by_single qq ys) T = (w1,w2)’ by metis_tac [PAIR]
    \\ full_simp_tac std_ss [] \\ imp_res_tac LENGTH_mw_sub
    \\ Cases_on ‘w1’ \\ full_simp_tac (srw_ss()) [])
  \\ strip_tac \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ asm_simp_tac (srw_ss()) []
QED

Definition mw_div_def:
  mw_div xs ys =
    let xs = mw_fix xs in
    let ys = mw_fix ys in
      if LENGTH xs < LENGTH ys then
        ([],xs ++ REPLICATE (LENGTH ys - LENGTH xs) 0w,T)
      else if LENGTH ys = 1 then
        let (qs,r,c) = mw_simple_div 0w (REVERSE xs) (HD ys) in
          (REVERSE qs,[r],c)
      else
        let d = calc_d (LAST ys,0x1w) in
        let xs = mw_mul_by_single d xs ++ [0w] in
        let xs1 = BUTLASTN (LENGTH ys) xs in
        let xs2 = LASTN (LENGTH ys) xs in
        let ys = FRONT (mw_mul_by_single d ys) in
        let (qs,rs) = mw_div_aux xs1 xs2 ys in
        let (rs,r,c) = mw_simple_div 0w (REVERSE rs) d in
          (REVERSE qs,REVERSE rs,c)
End

Definition mwi_divmod_def:
  mwi_divmod (s,xs) (t,ys) =
    let (res,mod,c) = mw_div xs ys in
    let res = mw_fix res in
    let mod = mw_fix mod in
    let res = if s = t then res else
              if mod = [] then res else mw_addv res [] T in
    let res_sign = (if res = [] then F else ~(s = t)) in
    let mod = if s = t then mod else
              if mod = [] then mod else mw_subv ys mod in
    let mod_sign = (if mod = [] then F else t) in
      (c,(res_sign,res),(mod_sign,mod))
End

Definition mwi_div_def:
  mwi_div s_xs t_ys = FST (SND (mwi_divmod s_xs t_ys))
End

Definition mwi_mod_def:
  mwi_mod s_xs t_ys = SND (SND (mwi_divmod s_xs t_ys))
End

Theorem MULT_DIV_MULT_EQ_MULT[local]:
  ∀n k m. 0 < n /\ 0 < k ==> ((m * n) DIV (k * n) = m DIV k)
Proof
  once_rewrite_tac [MULT_COMM]
  \\ simp_tac std_ss [GSYM DIV_DIV_DIV_MULT,RW1 [MULT_COMM] MULT_DIV]
QED

Theorem LENGTH_mw_simple_div:
    ∀xs x ys qs r c.
      (mw_simple_div x xs ys = (qs,r,c)) ==> (LENGTH xs = LENGTH qs)
Proof
  Induct \\ simp_tac std_ss [mw_simple_div_def,LET_DEF]
  \\ rpt strip_tac \\ Cases_on ‘single_div x h ys’
  \\ full_simp_tac std_ss []
  \\ ‘∃qs1 r1 c1. mw_simple_div r' xs ys = (qs1,r1,c1)’ by metis_tac [PAIR]
  \\ res_tac \\ full_simp_tac std_ss []
  \\ qpat_x_assum ‘q::qs1 = qs’ (assume_tac o GSYM)
  \\ full_simp_tac std_ss [LENGTH]
QED

Theorem mw_div_thm:
    ∀xs ys mod res c.
      (mw_div xs ys = (res,mod,c)) /\ mw2n ys <> 0 ==>
      (mw2n res = mw2n xs DIV mw2n ys) /\
      (mw2n mod = mw2n xs MOD mw2n ys) /\ c /\ (LENGTH mod = LENGTH (mw_fix ys))
Proof
  ntac 5 strip_tac \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ simp_tac std_ss [LET_DEF,mw_div_def]
  \\ Cases_on ‘LENGTH (mw_fix xs) < LENGTH (mw_fix ys)’
  \\ full_simp_tac std_ss [mw2n_mw_fix] >-
   (imp_res_tac LENGTH_LESS_IMP_mw2n_LESS \\ full_simp_tac std_ss
      [mw_ok_fix,mw2n_mw_fix,mw2n_def,GSYM mw2n_APPEND_REPLICATE]
    \\ ‘0 < mw2n ys’ by decide_tac \\ full_simp_tac std_ss [DIV_EQ_X]
    \\ full_simp_tac std_ss [LENGTH_APPEND,LENGTH_REPLICATE]
    \\ rpt strip_tac \\ decide_tac)
  \\ Cases_on ‘LENGTH (mw_fix ys) = 1’ \\ asm_simp_tac std_ss [] >-
   (Cases_on ‘mw_fix ys’ \\ full_simp_tac std_ss [LENGTH,LENGTH_NIL]
    \\ pop_assum mp_tac \\ full_simp_tac std_ss [HD] \\ strip_tac
    \\ ‘∃qs r b. mw_simple_div 0w (REVERSE (mw_fix xs)) h = (qs,r,b)’ by
         metis_tac [PAIR]
    \\ full_simp_tac std_ss [mw2n_def]
    \\ ‘mw2n ys = mw2n (mw_fix ys)’ by full_simp_tac std_ss [mw2n_mw_fix]
    \\ pop_assum mp_tac \\ full_simp_tac std_ss [mw2n_def] \\ ntac 2 strip_tac
    \\ ‘0w <+ h’ by
      (Cases_on ‘h’ \\ full_simp_tac (srw_ss()) [word_lo_n2w] \\ decide_tac)
    \\ full_simp_tac std_ss []
    \\ imp_res_tac mw_simple_div_thm \\ full_simp_tac (srw_ss()) [mw2n_mw_fix]
    \\ Cases_on ‘r’ \\ full_simp_tac std_ss [w2n_n2w,mw2n_def])
  \\ qabbrev_tac ‘d = (calc_d (LAST (mw_fix ys),0x1w))’
  \\ qabbrev_tac ‘xs1 = (mw_mul_by_single d (mw_fix xs) ++ [0x0w])’
  \\ qabbrev_tac ‘ys1 = (FRONT (mw_mul_by_single d (mw_fix ys)))’
  \\ ‘∃qs1 rs1. mw_div_aux (BUTLASTN (LENGTH (mw_fix ys)) xs1)
       (LASTN (LENGTH (mw_fix ys)) xs1) ys1 = (qs1,rs1)’ by metis_tac [PAIR]
  \\ once_rewrite_tac [EQ_SYM_EQ] \\ full_simp_tac std_ss [] \\ strip_tac
  \\ qspecl_then [
      ‘(BUTLASTN (LENGTH (mw_fix (ys:'a word list))) xs1:'a word list)’,
      ‘(LASTN (LENGTH (mw_fix (ys:'a word list))) xs1:'a word list)’,‘ys1’]
     mp_tac mw_div_aux_lemma
  \\ full_simp_tac std_ss []
  \\ simp_tac std_ss [AND_IMP_INTRO]
  \\ full_simp_tac std_ss [LENGTH_DROP]
  \\ ‘LENGTH xs1 = LENGTH (mw_fix xs) + 2’ by
   (qunabbrev_tac ‘xs1’
    \\ simp_tac std_ss [LENGTH_APPEND,LENGTH,mw_mul_by_single_def,
         LENGTH_mw_mul_pass] \\ decide_tac)
  \\ ‘LENGTH ys1 = LENGTH (mw_fix ys)’ by
   (qunabbrev_tac ‘ys1’
    \\ ‘mw_mul_by_single d (mw_fix ys) <> []’ by
     (full_simp_tac std_ss [GSYM LENGTH_NIL]
      \\ simp_tac std_ss [LENGTH_APPEND,LENGTH,mw_mul_by_single_def,
           LENGTH_mw_mul_pass])
    \\ full_simp_tac std_ss [LENGTH_FRONT]
    \\ simp_tac std_ss [LENGTH_APPEND,LENGTH,mw_mul_by_single_def,
         LENGTH_mw_mul_pass] \\ decide_tac)
  \\ full_simp_tac std_ss []
  \\ ‘LENGTH (mw_fix ys) <> 0’ by
        (full_simp_tac std_ss [LENGTH_NIL,mw_fix_NIL])
  \\ ‘LENGTH (mw_fix ys) <= LENGTH xs1’ by
        (full_simp_tac std_ss [] \\ decide_tac)
  \\ imp_res_tac APPEND_BUTLASTN_LASTN \\ full_simp_tac std_ss []
  \\ pop_assum (K all_tac)
  \\ impl_tac >-
   (rpt strip_tac
    \\ rpt (match_mp_tac LENGTH_LASTN) \\ decide_tac)
  \\ full_simp_tac std_ss [] \\ strip_tac
  \\ ‘mw2n xs1 = mw2n xs * w2n d’ by
    (qunabbrev_tac ‘xs1’ \\ full_simp_tac (srw_ss()) [AC MULT_COMM MULT_ASSOC,
      mw2n_APPEND,mw2n_def,mw_mul_by_single_lemma,mw2n_mw_fix])
  \\ ‘0 < w2n (LAST (mw_fix ys))’ by
   (‘mw_ok (mw_fix ys)’ by full_simp_tac std_ss [mw_ok_fix]
    \\ pop_assum mp_tac \\ full_simp_tac std_ss [mw_ok_def,LENGTH_NIL]
    \\ Cases_on ‘LAST (mw_fix ys)’ \\ srw_tac [] [] \\ decide_tac)
  \\ ‘FRONT (mw_mul_by_single d (mw_fix ys)) <> []’ by
   (sg ‘mw_mul_by_single d (mw_fix ys) <> []’
    \\ simp_tac std_ss [GSYM LENGTH_NIL,LENGTH_FRONT,mw_mul_by_single_def,
         LENGTH_mw_mul_pass] \\ decide_tac)
  \\ ‘(mw2n ys1 = mw2n ys * w2n d) /\
      dimword (:'a) DIV 2 <= w2n (HD (REVERSE ys1))’ by
    (qunabbrev_tac ‘ys1’ \\ full_simp_tac (srw_ss()) [AC MULT_COMM MULT_ASSOC,
      mw2n_APPEND,mw2n_def,mw_mul_by_single_lemma,mw2n_mw_fix]
     \\ imp_res_tac (GSYM d_clauses)
     \\ pop_assum (qspec_then ‘REVERSE (BUTLAST (mw_fix ys))’ mp_tac)
     \\ pop_assum (qspec_then ‘REVERSE (BUTLAST (mw_fix ys))’ mp_tac)
     \\ full_simp_tac (srw_ss()) [LENGTH_NIL,REVERSE_DEF,APPEND_FRONT_LAST]
     \\ full_simp_tac std_ss [mw_mul_by_single_lemma,mw2n_mw_fix,
         AC MULT_COMM MULT_ASSOC,HD_REVERSE])
  \\ qspecl_then [‘REVERSE xs1’,‘REVERSE ys1’] mp_tac mw_div_loop_thm_bis
  \\ impl_tac >-
   (full_simp_tac std_ss [REVERSE_REVERSE,LENGTH_REVERSE]
    \\ strip_tac >- decide_tac
    \\ strip_tac >- decide_tac
    \\ imp_res_tac (GSYM d_clauses) \\ pop_assum (K all_tac)
    \\ ‘0 < (mw2n ys * w2n d)’ by
     (qunabbrev_tac ‘d’
      \\ full_simp_tac (srw_ss()) [DECIDE “0 < n <=> n <> 0:num”])
    \\ asm_simp_tac std_ss [DIV_LT_X]
    \\ qunabbrev_tac ‘xs1’
    \\ full_simp_tac (srw_ss()) [REVERSE_APPEND,APPEND,
         REVERSE_DEF,TAKE,mw2n_APPEND,mw2n_def]
    \\ match_mp_tac LESS_LESS_EQ_TRANS
    \\ qexists_tac ‘dimwords (LENGTH (mw_fix ys)) (:'a)’
    \\ strip_tac >-
     (‘LENGTH (REVERSE
        (TAKE (LENGTH (mw_fix ys))
          (REVERSE (mw_mul_by_single d (mw_fix xs))))) =
       LENGTH (mw_fix ys)’ by
        (full_simp_tac std_ss [LENGTH_REVERSE] \\ match_mp_tac LENGTH_TAKE
         \\ full_simp_tac std_ss [LENGTH_REVERSE,LENGTH_mw_mul_by_single]
         \\ decide_tac)
      \\ metis_tac [mw2n_lt])
    \\ once_rewrite_tac [GSYM mw2n_mw_fix]
    \\ ‘mw_ok (mw_fix ys)’ by full_simp_tac std_ss [mw_ok_fix]
    \\ pop_assum mp_tac \\ full_simp_tac std_ss [mw_ok_def,LENGTH_NIL]
    \\ strip_tac
    \\ ‘∃x l. mw_fix ys = SNOC x l’ by metis_tac [SNOC_CASES]
    \\ full_simp_tac std_ss [LAST_SNOC,LENGTH_SNOC]
    \\ full_simp_tac std_ss [SNOC_APPEND,mw2n_APPEND,mw2n_def,dimwords_SUC]
    \\ simp_tac std_ss [Once MULT_COMM] \\ disj2_tac
    \\ Cases_on ‘x’ \\ Cases_on ‘d’ \\ full_simp_tac (srw_ss()) []
    \\ Cases_on ‘n’ \\ full_simp_tac std_ss []
    \\ Cases_on ‘n'’ \\ full_simp_tac std_ss [MULT_CLAUSES]
    \\ decide_tac)
  \\ full_simp_tac std_ss [LET_DEF,REVERSE_REVERSE,LENGTH_REVERSE]
  \\ ‘(LENGTH (mw_fix ys)) = LENGTH (REVERSE rs1)’ by
       (full_simp_tac (srw_ss()) [LENGTH_REVERSE])
  \\ asm_simp_tac std_ss []
  \\ simp_tac std_ss [rich_listTheory.BUTLASTN_LENGTH_APPEND]
  \\ simp_tac std_ss [rich_listTheory.LASTN_LENGTH_APPEND]
  \\ full_simp_tac std_ss [REVERSE_REVERSE] \\ strip_tac
  \\ qpat_x_assum ‘xxx = (res,mod,c)’ (assume_tac o GSYM)
  \\ ‘∃n. w2n d = 2 ** n’ by metis_tac [d_lemma4 |> SIMP_RULE std_ss []]
  \\ ‘∃q2 r2 c2. mw_simple_div 0x0w (REVERSE rs1) d = (q2,r2,c2)’ by metis_tac [PAIR]
  \\ full_simp_tac std_ss []
  \\ ‘0 < mw2n ys’ by decide_tac
  \\ ‘0x0w <+ d’ by
   (Cases_on ‘d’ \\ full_simp_tac std_ss [w2n_n2w,WORD_LO,ZERO_LT_dimword])
  \\ qspecl_then [‘REVERSE rs1’,‘d’] mp_tac mw_simple_div_thm
  \\ full_simp_tac std_ss [REVERSE_REVERSE] \\ strip_tac \\ strip_tac
  >- (match_mp_tac MULT_DIV_MULT_EQ_MULT \\ full_simp_tac std_ss [])
  \\ full_simp_tac std_ss [w2n_n2w,WORD_LO,
       GSYM (RW1 [MULT_COMM] DIV_MOD_MOD_DIV),MULT_DIV]
  \\ imp_res_tac LENGTH_mw_simple_div
  \\ full_simp_tac std_ss [LENGTH_REVERSE]
QED

Theorem ABS_NEG[local]:
  ABS (-(& n)) = & n
Proof
  intLib.COOPER_TAC
QED

Theorem NEG_DIV_LEMMA[local]:
  m <> 0 ==>
    ((- & n) / & m = - (& (n DIV m + if n MOD m = 0 then 0 else 1)):int)
Proof
  strip_tac \\ ‘& m <> 0i’ by intLib.COOPER_TAC
  \\ asm_simp_tac (srw_ss()) []
  \\ ‘0i < &m /\ (0 <= -&n <=> (n = 0))’ by intLib.COOPER_TAC
  \\ asm_simp_tac std_ss [int_div,EVAL “-0i”,NUM_OF_INT]
  \\ Cases_on ‘n = 0’ \\ full_simp_tac std_ss [] >-
   (‘0 < m’ by decide_tac
    \\ full_simp_tac std_ss [ZERO_DIV] \\ EVAL_TAC)
  \\ full_simp_tac std_ss [INT_MOD_CALCULATE,NUM_OF_INT]
  \\ Cases_on ‘n MOD m = 0’ \\ full_simp_tac std_ss []
  \\ qabbrev_tac ‘k = n DIV m’ \\ intLib.COOPER_TAC
QED

Theorem NEG_DIV[local]:
  m <> 0 ==>
    (& n / & m         = (& (n DIV m)):int) /\
    ((- & n) / & m     = - (& (n DIV m + if n MOD m = 0 then 0 else 1)):int) /\
    (& n     / (- & m) = - (& (n DIV m + if n MOD m = 0 then 0 else 1)):int) /\
    ((- & n) / (- & m) = (& (n DIV m):int))
Proof
  strip_tac \\ ‘& m <> 0i’ by intLib.COOPER_TAC
  \\ asm_simp_tac (srw_ss()) [NEG_DIV_LEMMA]
QED

Theorem NEG_MOD_LEMMA[local]:
  m <> 0 ==>
    (-&n % &m = &(if n MOD m = 0 then 0 else m - n MOD m))
Proof
  strip_tac \\ ‘& m <> 0i’ by intLib.COOPER_TAC
  \\ asm_simp_tac std_ss [int_mod,NEG_DIV_LEMMA]
  \\ Cases_on ‘n MOD m = 0’ \\ full_simp_tac std_ss []
  \\ full_simp_tac (srw_ss()) [integerTheory.INT_MUL_CALCULATE]
  \\ ‘0 < m’ by decide_tac >- (metis_tac [DIVISION,ADD_0])
  \\ imp_res_tac DIVISION
  \\ rpt (qpat_x_assum ‘∀k. bbb’ (qspec_then ‘n’ (mp_tac o GSYM)))
  \\ rpt strip_tac
  \\ simp_tac std_ss [RIGHT_ADD_DISTRIB]
  \\ ‘n DIV m * m = n - n MOD m’ by decide_tac
  \\ full_simp_tac std_ss []
  \\ ‘&(n - n MOD m + m) = &(n - n MOD m) + & m’ by full_simp_tac std_ss [integerTheory.INT_ADD_CALCULATE]
  \\ full_simp_tac std_ss []
  \\ ‘n MOD m <= n’ by (imp_res_tac MOD_LESS_EQ \\ simp[])
  \\ ‘n MOD m <= m’ by decide_tac
  \\ full_simp_tac std_ss [GSYM integerTheory.INT_SUB]
  \\ qabbrev_tac ‘k = n MOD m’ \\ pop_assum (K all_tac)
  \\ intLib.COOPER_TAC
QED

Theorem NEG_MOD[local]:
  m <> 0 ==>
    (& n % & m         = (& (n MOD m)):int) /\
    ((- & n) % & m     = &(if n MOD m = 0 then 0 else m - n MOD m)) /\
    (& n     % (- & m) = - &(if n MOD m = 0 then 0 else m - n MOD m)) /\
    ((- & n) % (- & m) = - (& (n MOD m):int))
Proof
  strip_tac \\ ‘& m <> 0i’ by intLib.COOPER_TAC
  \\ asm_simp_tac (srw_ss()) [NEG_MOD_LEMMA]
QED

Theorem mw_addv_lemma[local]:
  mw_addv (n2mw n) [] T = n2mw (n + 1)
Proof
  ‘mw_ok (mw_addv (n2mw n) [] T)’ by
    (match_mp_tac mw_ok_addv
     \\ full_simp_tac std_ss [mw_ok_n2mw,EVAL “mw_ok []”])
  \\ imp_res_tac mw_ok_mw_mw2n
  \\ pop_assum SUBST1_TAC
  \\ full_simp_tac std_ss [mw2n_n2mw,mw_addv_thm,LENGTH]
  \\ AP_TERM_TAC \\ EVAL_TAC
QED

Theorem Num_ABS_ID[local]:
  Num (ABS (& n)) = n
Proof
  intLib.COOPER_TAC
QED

Theorem mw_subv_lemma[local]:
  j <> 0 ==>
    (mw_subv (n2mw (Num (ABS j))) (n2mw (Num (ABS i) MOD Num (ABS j))) =
     n2mw (Num (ABS j) - Num (ABS i) MOD Num (ABS j)))
Proof
  rpt strip_tac \\ ‘0 < Num (ABS j)’ by intLib.COOPER_TAC
  \\ qabbrev_tac ‘k = Num (ABS j)’
  \\ match_mp_tac IMP_EQ_n2mw_ALT
  \\ full_simp_tac std_ss [mw_ok_n2mw,mw2n_n2mw]
  \\ strip_tac >- simp_tac std_ss [mw_subv_def,mw_ok_fix]
  \\ CONV_TAC (RAND_CONV (BINOP_CONV (ONCE_REWRITE_CONV [GSYM mw2n_n2mw])))
  \\ match_mp_tac mw_subv_thm
  \\ ‘Num (ABS i) MOD k < k’ by full_simp_tac std_ss [LESS_MOD]
  \\ full_simp_tac std_ss [mw2n_n2mw] \\ strip_tac >- decide_tac
  \\ match_mp_tac mw2n_LESS
  \\ full_simp_tac std_ss [mw_ok_n2mw,mw2n_n2mw] \\ decide_tac
QED

Theorem n2mw_EQ_NIL[local]:
  (n2mw n = []) <=> (n = 0)
Proof
  Cases_on ‘n’ >- EVAL_TAC \\ once_rewrite_tac [n2mw_def]
  \\ simp_tac std_ss [ADD1,NOT_CONS_NIL]
QED

Theorem mwi_divmod_thm:
    ∀i j. j <> 0 ==>
      (mwi_divmod (i2mw i) ((i2mw j):bool # 'a word list) =
         (T,i2mw (i / j),i2mw (i % j)))
Proof
  ntac 3 strip_tac \\ simp_tac std_ss [i2mw_def,mwi_divmod_def,n2mw_NIL,Num_ABS_EQ_0]
  \\ ‘(∃r1 r2 r3. mw_div (n2mw (Num (ABS i))) (n2mw (Num (ABS j))) =
                 (r1:'a word list,r2,r3))’
         by metis_tac [PAIR] \\ full_simp_tac std_ss [LET_DEF]
  \\ ‘mw2n (n2mw (Num (ABS j))) <> 0’ by (full_simp_tac std_ss [mw2n_n2mw] \\ intLib.COOPER_TAC)
  \\ qspecl_then [‘n2mw (Num (ABS i))’,‘n2mw (Num (ABS j))’] mp_tac mw_div_thm
  \\ asm_rewrite_tac [] \\ simp_tac std_ss [] \\ strip_tac
  \\ full_simp_tac std_ss [mw2n_n2mw,n2mw_mw2n,mw_addv_lemma,
       n2mw_EQ_NIL,mw_subv_lemma]
  \\ qspec_then ‘i’ strip_assume_tac INT_NUM_CASES
  \\ qspec_then ‘j’ strip_assume_tac INT_NUM_CASES
  \\ full_simp_tac (srw_ss()) [integerTheory.INT_ABS_NUM,ABS_NEG,NEG_DIV,NEG_MOD]
  \\ Cases_on ‘n MOD n' = 0’ \\ full_simp_tac std_ss [mw2n_n2mw]
  \\ ‘0 < n’ by decide_tac \\ full_simp_tac std_ss [mw2n_n2mw,
        n2mw_EQ_NIL,EVAL “n2mw 0”]
QED


(* converting into decimal form *)

Definition int_to_str_def:
  int_to_str i =
    (if i < 0 then "~" else "") ++ num_to_dec_string (Num (ABS i))
End

Theorem num_to_dec_string_unroll[local]:
  ∀n. num_to_dec_string n =
          SNOC (CHR (48 + n MOD 10))
               (if n < 10 then [] else num_to_dec_string (n DIV 10))
Proof
  simp_tac std_ss [num_to_dec_string_def,n2s_def]
  \\ simp_tac std_ss [Once numposrepTheory.n2l_def]
  \\ srw_tac [] [SNOC_APPEND]
  >- (Cases_on ‘(n=0) \/ (n=1) \/ (n=2) \/ (n=3) \/ (n=4) \/
                   (n=5) \/ (n=6) \/ (n=7) \/ (n=8) \/ (n=9)’
         \\ full_simp_tac std_ss [] \\ EVAL_TAC \\ ‘F’ by decide_tac)
  \\ ‘n MOD 10 < 10’ by full_simp_tac std_ss []
  \\ qabbrev_tac ‘k = n MOD 10’
  >- (Cases_on ‘(k=0) \/ (k=1) \/ (k=2) \/ (k=3) \/ (k=4) \/
                   (k=5) \/ (k=6) \/ (k=7) \/ (k=8) \/ (k=9)’
         \\ full_simp_tac std_ss [] \\ EVAL_TAC \\ ‘F’ by decide_tac)
QED

val mw_to_dec_def = tDefine "mw_to_dec" ‘
  mw_to_dec (xs:'a word list) =
    if dimword (:'a) <= 10 then ([],F) else
      let (qs,r,c1) = mw_simple_div 0w (REVERSE xs) 10w in
      let qs = mw_fix (REVERSE qs) in
        if LENGTH qs = 0 then
          ([r + 48w],c1)
        else
          let (result,c2) = mw_to_dec qs in
            (result ++ [r + 48w],c1 /\ c2)’
 (WF_REL_TAC ‘measure (mw2n)’ \\ rpt strip_tac
  \\ qpat_x_assum ‘(xx,yy) = zz’ (assume_tac o GSYM)
  \\ full_simp_tac std_ss [GSYM NOT_LESS]
  \\ ‘0x0w <+ 10w’ by full_simp_tac (srw_ss()) [WORD_LO]
  \\ imp_res_tac mw_simple_div_thm
  \\ full_simp_tac (srw_ss()) [REVERSE_REVERSE,mw2n_mw_fix]
  \\ full_simp_tac std_ss [DIV_LT_X,mw_fix_NIL]
  \\ qpat_x_assum ‘10 < dimword (:'a)’ assume_tac
  \\ full_simp_tac std_ss [DIV_EQ_X,NOT_LESS]
  \\ decide_tac);

Definition mwi_to_dec_def:
  mwi_to_dec (s,xs) =
    let sign = (if s then [126w] else []) in
    let (rest,c) = mw_to_dec xs in
      (sign ++ rest,c)
End

Theorem mw_to_dec_thm:
    ∀(xs:'a word list).
      10 < dimword (:'a) ==>
      (mw_to_dec xs = (MAP (n2w o ORD) (num_to_dec_string (mw2n xs)),T))
Proof
  strip_tac \\ strip_assume_tac (SPEC_ALL k2mw_EXISTS)
  \\ qpat_x_assum ‘xs = bb’ SUBST1_TAC
  \\ pop_assum mp_tac \\ qspec_tac (‘xs’,‘xs’)
  \\ completeInduct_on ‘k’ \\ once_rewrite_tac [mw_to_dec_def]
  \\ full_simp_tac std_ss [GSYM NOT_LESS,LET_DEF] \\ strip_tac
  \\ ‘∃x1 x2 x3. mw_simple_div 0x0w (REVERSE (k2mw (LENGTH (xs:'a word list)) k)) 0xAw = (x1,x2:'a word,x3)’ by metis_tac [PAIR]
  \\ full_simp_tac std_ss [] \\ rpt strip_tac
  \\ ‘0x0w <+ 10w’ by full_simp_tac (srw_ss()) [WORD_LO]
  \\ imp_res_tac mw_simple_div_thm
  \\ full_simp_tac std_ss [REVERSE_REVERSE]
  \\ imp_res_tac mw2n_k2mw \\ full_simp_tac (srw_ss()) [w2n_n2w]
  \\ qpat_x_assum ‘10 < dimword (:'a)’ assume_tac \\ full_simp_tac std_ss []
  \\ full_simp_tac std_ss [PULL_FORALL,AND_IMP_INTRO]
  \\ full_simp_tac std_ss [mw_fix_NIL]
  \\ once_rewrite_tac [num_to_dec_string_unroll]
  \\ ‘(k DIV 10 = 0) <=> k < 10’ by full_simp_tac std_ss [DIV_EQ_X,NOT_LESS]
  \\ full_simp_tac std_ss []
  \\ Cases_on ‘k < 10’ \\ full_simp_tac std_ss [] >-
   (EVAL_TAC \\ ‘48 + k < 256’ by decide_tac
    \\ Cases_on ‘x2’ \\ full_simp_tac (srw_ss()) [SNOC,MAP,word_add_n2w]
    \\ full_simp_tac std_ss [AC ADD_COMM ADD_ASSOC])
  \\ qpat_x_assum ‘∀m. bbb’ (qspecl_then [‘k DIV 10’,‘(mw_fix (REVERSE x1))’] mp_tac)
  \\ match_mp_tac (METIS_PROVE [] “b /\ (c ==> d) ==> ((b ==> c) ==> d)”)
  \\ strip_tac >-
   (full_simp_tac std_ss [DIV_LT_X,NOT_LESS]
    \\ ‘0 < dimwords (LENGTH x1) (:'a)’ by full_simp_tac std_ss [ZERO_LT_dimwords]
    \\ strip_tac >- decide_tac
    \\ qspec_then ‘(mw_fix (REVERSE x1))’ mp_tac mw2n_lt
    \\ full_simp_tac std_ss [mw2n_mw_fix,DIV_LT_X])
  \\ rpt strip_tac \\ full_simp_tac std_ss []
  \\ ‘(k2mw (LENGTH (mw_fix (REVERSE x1))) (k DIV 10)) =
      (mw_fix (REVERSE x1))’ by
   (qspec_then ‘mw_fix (REVERSE x1)’ mp_tac k2mw_mw2n
    \\ full_simp_tac std_ss [mw2n_mw_fix])
  \\ full_simp_tac std_ss []
  \\ Cases_on ‘x2’ \\ full_simp_tac std_ss [mw2n_mw_fix]
  \\ full_simp_tac (srw_ss()) [word_add_n2w, SNOC_APPEND]
  \\ ‘k MOD 10 < 10’ by full_simp_tac (srw_ss()) []
  \\ ‘48 + k MOD 10 < 256’ by decide_tac
  \\ full_simp_tac (srw_ss()) []
  \\ full_simp_tac std_ss [AC ADD_COMM ADD_ASSOC]
QED

Theorem mwi_to_dec_thm:
    10 < dimword (:'a) /\ ((xs = []) ==> ~s) /\ mw_ok xs ==>
    (mwi_to_dec (s,xs:'a word list) =
        (MAP (n2w o ORD) (int_to_str (mw2i (s,xs))),T))
Proof
  simp_tac std_ss [mwi_to_dec_def,int_to_str_def,i2mw_def,LET_DEF] \\ strip_tac
  \\ ‘mw2i (s,xs) < 0 <=> s’ by
   (Cases_on ‘xs = []’ \\ full_simp_tac std_ss [] >- EVAL_TAC
    \\ Cases_on ‘s’ \\ simp_tac std_ss [mw2i_def]
    \\ ‘mw2n xs <> 0’ by
      (asm_simp_tac std_ss [GSYM mw_fix_NIL,mw_ok_mw_fix_ID])
    \\ intLib.COOPER_TAC)
  \\ full_simp_tac std_ss []
  \\ imp_res_tac mw_to_dec_thm
  \\ full_simp_tac std_ss []
  \\ ‘Num (ABS (mw2i (s,xs))) = mw2n xs’ by
   (Cases_on ‘s’ \\ simp_tac std_ss [mw2i_def] \\ intLib.COOPER_TAC)
  \\ Cases_on ‘s’ \\ full_simp_tac std_ss [MAP,MAP_APPEND,APPEND,mw2n_n2mw,CONS_11]
  \\ EVAL_TAC
QED


(* top-level entry point *)

Datatype:
  mw_op = Add | Sub | Mul | Div | Mod | Lt | Eq | Dec
End

Definition int_op_def:
  (int_op Add i j = i + j) /\
  (int_op Sub i j = i - j) /\
  (int_op Mul i j = i * j) /\
  (int_op Div i j = i / j) /\
  (int_op Mod i j = i % j) /\
  (int_op Lt i j = if i < j then 1 else 0) /\
  (int_op Eq i j = if i = j then 1 else 0:int) /\
  (int_op Dec i j = 0)
End (* decimal representation returned separately *)

Definition mwi_op_def:
  (mwi_op Add s_xs t_ys = mwi_add s_xs t_ys) /\
  (mwi_op Sub s_xs t_ys = mwi_sub s_xs t_ys) /\
  (mwi_op Mul s_xs t_ys = mwi_mul s_xs t_ys) /\
  (mwi_op Div s_xs t_ys = mwi_div s_xs t_ys) /\
  (mwi_op Mod s_xs t_ys = mwi_mod s_xs t_ys) /\
  (mwi_op Lt s_xs t_ys = i2mw (if mwi_lt s_xs t_ys then 1 else 0)) /\
  (mwi_op Eq s_xs t_ys = i2mw (if mwi_eq s_xs t_ys then 1 else 0)) /\
  (mwi_op Dec s_xs t_ys = (F,[]))
End

Theorem mwi_op_thm:
    ∀op i j.
      ((op = Div) \/ (op = Mod) ==> j <> 0) ==>
      (mwi_op op (i2mw i) (i2mw j) = i2mw (int_op op i j))
Proof
  Cases \\ full_simp_tac (srw_ss()) [int_op_def,mwi_op_def,
    mwi_add_thm,mwi_sub_thm,mwi_mul_thm,mwi_divmod_thm,mwi_lt_def,
    mwi_eq_def,mwi_compare_thm,mwi_div_def,mwi_mod_def] \\ rpt strip_tac
  \\ simp_tac std_ss [EVAL “i2mw 0”]
  \\ Cases_on ‘i < j’ \\ full_simp_tac std_ss []
  \\ ‘i <> j’ by intLib.COOPER_TAC \\ full_simp_tac std_ss []
QED


(* extra *)

Theorem LESS_EQ_LENGTH:
    ∀xs n. n <= LENGTH xs ==> ∃xs1 xs2. (xs = xs1 ++ xs2) /\ (LENGTH xs1 = n)
Proof
  Induct \\ full_simp_tac (srw_ss()) [LENGTH,LENGTH_NIL]
  \\ Cases_on ‘n’ \\ full_simp_tac (srw_ss()) [LENGTH_NIL]
  \\ rpt strip_tac \\ res_tac \\ full_simp_tac std_ss []
  \\ qexistsl_tac [‘h::xs1’,‘xs2’] \\ full_simp_tac (srw_ss()) []
QED

Theorem LENGTH_mw_add:
    ∀xs1 ys c qs1 c1. (mw_add xs1 ys c = (qs1,c1)) ==> (LENGTH xs1 = LENGTH qs1)
Proof
  Induct \\ full_simp_tac std_ss [mw_add_def,LET_DEF,single_add_def]
  \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) \\ rpt strip_tac
  \\ qabbrev_tac ‘t = (dimword (:'a) <= w2n h + w2n (HD ys) + b2n c)’
  \\ ‘∃x1 x2. mw_add xs1 (TL ys) t = (x1,x2)’ by metis_tac [PAIR]
  \\ res_tac \\ Cases_on ‘qs1’ \\ full_simp_tac (srw_ss()) []
QED

Theorem LENGTH_mw_fix_IMP:
    (LENGTH xs = LENGTH ys) ==>
    LENGTH (mw_fix xs) <= LENGTH ys
Proof
  metis_tac [LENGTH_mw_fix]
QED

Theorem LENGTH_mw_subv:
    ∀ys xs. LENGTH xs <= LENGTH ys ==> (LENGTH (mw_subv ys xs) <= LENGTH ys)
Proof
  rpt strip_tac \\ full_simp_tac std_ss [mw_subv_def,LET_DEF]
  \\ match_mp_tac LENGTH_mw_fix_IMP \\ imp_res_tac LESS_EQ_LENGTH
  \\ Cases_on ‘mw_sub ys xs T’
  \\ imp_res_tac LENGTH_mw_sub \\ full_simp_tac std_ss []
QED

Theorem mw_add_F:
    ∀xs2. (mw_add xs2 (MAP (\x. 0x0w) xs2) F = (xs2,F))
Proof
  Induct \\ full_simp_tac (srw_ss()) [mw_add_def,MAP,single_add_def,
    LET_DEF,b2w_def,b2n_def,GSYM NOT_LESS,w2n_lt]
QED

Theorem LENGTH_mw_addv:
    LENGTH ys <= LENGTH xs ==>
    LENGTH (mw_addv xs ys F) <= LENGTH xs + LENGTH ys
Proof
  rpt strip_tac \\ imp_res_tac LESS_EQ_LENGTH
  \\ full_simp_tac std_ss [mw_addv_EQ_mw_add,LET_DEF]
  \\ ‘∃ts1 t1. mw_add xs1 ys F = (ts1,t1)’ by metis_tac [PAIR]
  \\ ‘∃ts2 t2. mw_add xs2 (MAP (\x. 0x0w) xs2) t1 = (ts2,t2)’ by metis_tac [PAIR]
  \\ full_simp_tac std_ss []
  \\ Cases_on ‘ys’ \\ full_simp_tac std_ss [] >-
   (Cases_on ‘xs1’ \\ full_simp_tac std_ss [LENGTH,ADD1,mw_add_def]
    \\ Cases_on ‘t1’ \\ full_simp_tac std_ss [mw_add_F,LENGTH_APPEND]
    \\ Cases_on ‘ts1’ \\ full_simp_tac (srw_ss()) [LENGTH])
  \\ imp_res_tac LENGTH_mw_add
  \\ Cases_on ‘t2’ \\ full_simp_tac std_ss [LENGTH_APPEND,LENGTH] \\ decide_tac
QED

Theorem LENGTH_mw_mul:
    ∀xs ys zs.
      (LENGTH zs = LENGTH ys) ==>
      (LENGTH (mw_mul xs ys zs) = LENGTH xs + LENGTH ys)
Proof
  Induct \\ full_simp_tac std_ss [mw_mul_def,LENGTH,LET_DEF]
  \\ rpt strip_tac \\ full_simp_tac std_ss []
  \\ ‘LENGTH (mw_mul_pass h ys zs 0w) = LENGTH ys + 1’ by
       full_simp_tac std_ss [LENGTH_mw_mul_pass]
  \\ Cases_on ‘mw_mul_pass h ys zs 0x0w’
  \\ full_simp_tac std_ss [LENGTH,TL,ADD1] \\ decide_tac
QED

Theorem LESS_EQ_LENGTH_ALT:
    ∀xs n. n <= LENGTH xs ==> ∃ys1 ys2. (xs = ys1 ++ ys2) /\ (LENGTH ys2 = n)
Proof
  ho_match_mp_tac SNOC_INDUCT \\ rpt strip_tac
  \\ full_simp_tac std_ss [LENGTH,LENGTH_NIL,APPEND_NIL,LENGTH_SNOC]
  \\ Cases_on ‘n’ \\ full_simp_tac std_ss [LENGTH_NIL,APPEND_NIL]
  \\ res_tac \\ full_simp_tac std_ss [SNOC_APPEND,GSYM APPEND_ASSOC]
  \\ qexistsl_tac [‘ys1’,‘SNOC x ys2’]
  \\ full_simp_tac std_ss [LENGTH_SNOC,SNOC_APPEND]
QED

Theorem LENGTH_mw_div_aux:
  ∀ts1 ts2 ys qs rs.
    (mw_div_aux ts1 ts2 ys = (qs,rs)) /\ (LENGTH ts2 = LENGTH ys) ==>
    (LENGTH rs = LENGTH ys) /\ (LENGTH qs = LENGTH ts1)
Proof
  ho_match_mp_tac SNOC_INDUCT \\ strip_tac
  >- (simp_tac std_ss [Once mw_div_aux_def])
  \\ ntac 7 strip_tac
  \\ simp_tac std_ss [Once mw_div_aux_def,NOT_SNOC_NIL,LAST_SNOC,FRONT_SNOC]
  \\ full_simp_tac std_ss [LET_DEF]
  \\ qabbrev_tac ‘q = (mw_div_adjust
                     (mw_div_guess (REVERSE (x::ts2)) (REVERSE ys))
                     (x::ts2) ys)’
  \\ Cases_on ‘mw_sub (x::ts2) (mw_mul_by_single q ys) T’
  \\ full_simp_tac std_ss []
  \\ imp_res_tac LENGTH_mw_sub
  \\ ‘(q' = []) \/ ∃y ys2. q' = SNOC y ys2’ by metis_tac [SNOC_CASES]
  \\ full_simp_tac std_ss [LENGTH,ADD1,LENGTH_SNOC,FRONT_SNOC]
  \\ Cases_on ‘mw_div_aux ts1 ys2 ys’ \\ full_simp_tac std_ss []
  \\ once_rewrite_tac [EQ_SYM_EQ] \\ full_simp_tac std_ss [LENGTH,ADD1]
  \\ once_rewrite_tac [EQ_SYM_EQ] \\ full_simp_tac std_ss [LENGTH]
  \\ metis_tac []
QED


(* combined mul_by_single *)

Definition mw_mul_by_single2_def:
  (mw_mul_by_single2 x1 x2 [] k1 k2 = [k2]) /\
  (mw_mul_by_single2 x1 x2 (y::ys) k1 k2 =
     let (y1,k1) = single_mul_add x1 y k1 0w in
     let (y2,k2) = single_mul_add x2 y1 k2 0w in
       y2 :: mw_mul_by_single2 x1 x2 ys k1 k2)
End

Theorem k2mw_SUC_0[local]:
  k2mw (SUC n) 0 = 0w :: k2mw n 0
Proof
  srw_tac [] [k2mw_def,ZERO_DIV]
QED

Theorem mw_mul_pass_NOT_NIL[local]:
  ∀xs ys r x. mw_mul_pass x xs ys r <> []
Proof
  Cases \\ simp_tac (srw_ss()) [mw_mul_pass_def,LET_DEF]
  \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV)
  \\ simp_tac (srw_ss()) []
QED

Theorem mw_mul_by_single2_lemma[local]:
  ∀ys x1 x2 k1 k2.
      mw_mul_by_single2 x1 x2 ys k1 k2 =
        let ys = mw_mul_pass x1 ys (k2mw (LENGTH ys) 0) k1 in
        let ys = mw_mul_pass x2 (FRONT ys) (k2mw (LENGTH (FRONT ys)) 0) k2 in
          ys
Proof
  Induct >- (EVAL_TAC \\ simp_tac std_ss [])
  \\ full_simp_tac std_ss [LET_DEF] \\ rpt strip_tac
  \\ simp_tac (srw_ss()) [mw_mul_pass_def,LENGTH,k2mw_SUC_0]
  \\ full_simp_tac std_ss [mw_mul_by_single2_def,LET_DEF]
  \\ Cases_on ‘single_mul_add x1 h k1 0x0w’
  \\ full_simp_tac (srw_ss()) [FRONT_DEF,mw_mul_pass_NOT_NIL]
  \\ simp_tac (srw_ss()) [mw_mul_pass_def,LENGTH,k2mw_SUC_0,LET_DEF]
  \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV)
  \\ simp_tac std_ss []
QED

Theorem mw_mul_by_single2_thm =
  mw_mul_by_single2_lemma |> Q.SPECL [‘ys’,‘x1’,‘x2’,‘0w’,‘0w’]
  |> SIMP_RULE std_ss [GSYM mw_mul_by_single_def,LET_DEF];

(* calc only top three results of mw_mul_pass *)

Definition mw_mul_pass_top_def:
  (mw_mul_pass_top x [] (k,k1,k2) = (k,k1,k2)) /\
  (mw_mul_pass_top x (y::ys) (k,k1,k2) =
     let (y1,k) = single_mul_add x y k 0w in
       mw_mul_pass_top x ys (k,y1,k1))
End

Theorem k2mw_LENGTH_0:
    ∀ys. (k2mw (LENGTH ys) 0) = MAP (K 0w) ys
Proof
  Induct \\ EVAL_TAC \\
  simp_tac std_ss [LEN_LENGTH_LEM,GSYM ADD1,k2mw_def] \\
  full_simp_tac std_ss [MATCH_MP ZERO_DIV ZERO_LT_dimword]
QED

Theorem mw_mul_pass_top_lemma_gen[local]:
  ∀ys k1 k2 k3 x.
      ((let (x1,x2,x3) = mw_mul_pass_top x ys (k1,k2,k3) in [x1;x2;x3]) =
       TAKE 3 (REVERSE (mw_mul_pass x ys (MAP (K 0w) ys) k1) ++ [k2;k3]))
Proof
  Induct >- (EVAL_TAC \\ simp_tac std_ss [])
  \\ once_rewrite_tac [mw_mul_pass_def,mw_mul_pass_top_def]
  \\ full_simp_tac std_ss [HD,MAP,TL] \\ rpt strip_tac
  \\ Cases_on ‘single_mul_add x h k1 0x0w’
  \\ full_simp_tac std_ss [LET_DEF,REVERSE_DEF,GSYM APPEND_ASSOC,APPEND]
  \\ Cases_on ‘REVERSE (mw_mul_pass x ys (MAP (K 0x0w) ys) r)’ >-
   (full_simp_tac std_ss [REVERSE_EQ_NIL]
    \\ full_simp_tac std_ss [GSYM LENGTH_NIL,LENGTH_mw_mul_pass])
  \\ Cases_on ‘t’ \\ EVAL_TAC \\ Cases_on ‘t'’ \\ EVAL_TAC
QED

Theorem mw_mul_pass_top_lemma[local] =
  mw_mul_pass_top_lemma_gen |> Q.SPECL [‘ys’,‘0w’] |> GEN_ALL
  |> SIMP_RULE std_ss [GSYM k2mw_LENGTH_0,GSYM mw_mul_by_single_def];

Theorem mw_mul_pass_top_thm:
  1 < LENGTH ys ==>
  (mw_mul_pass_top x ys (0w,0w,0w) =
   (LAST (mw_mul_by_single x ys),
    LAST (BUTLAST (mw_mul_by_single x ys)),
    LAST (BUTLAST (BUTLAST (mw_mul_by_single x ys)))))
Proof
  strip_tac
  \\ qspecl_then [‘ys’,‘0w’,‘0w’,‘x’] assume_tac mw_mul_pass_top_lemma
  \\ Cases_on ‘mw_mul_pass_top x ys (0x0w,0x0w,0x0w)’
  \\ Cases_on ‘r’ \\ full_simp_tac std_ss [LET_DEF]
  \\ ‘2 < LENGTH (mw_mul_by_single x ys)’ by
       (full_simp_tac std_ss [LENGTH_mw_mul_by_single] \\ decide_tac)
  \\ ‘(mw_mul_by_single x ys = []) \/
      ∃y ys2. mw_mul_by_single x ys = SNOC y ys2’ by metis_tac [SNOC_CASES]
  \\ full_simp_tac std_ss [LENGTH,LENGTH_SNOC,ADD1]
  \\ ‘(ys2 = []) \/ ∃y3 ys3. ys2 = SNOC y3 ys3’ by metis_tac [SNOC_CASES]
  \\ full_simp_tac std_ss [LENGTH,LENGTH_SNOC,ADD1]
  \\ ‘(ys3 = []) \/ ∃y4 ys4. ys3 = SNOC y4 ys4’ by metis_tac [SNOC_CASES]
  \\ full_simp_tac std_ss [LENGTH,LENGTH_SNOC,ADD1]
  \\ full_simp_tac bool_ss [REVERSE_SNOC,TAKE,LAST_SNOC,FRONT_SNOC,
        DECIDE “3 = SUC (SUC (SUC 0))”,APPEND,CONS_11]
QED

(* extra lemmas about mw_addv special case *)

Theorem single_add_lemma[local]:
  ∀h. single_add h 0x0w F = (h,F)
Proof
  Cases \\ full_simp_tac std_ss [single_add_def,word_add_n2w,b2w_def,
     b2n_def,w2n_n2w,ZERO_LT_dimword,GSYM NOT_LESS]
QED

Theorem mw_addv_NIL_F[local]:
  ∀xs. mw_addv xs [] F = xs
Proof
  Induct >- EVAL_TAC
  \\ asm_simp_tac std_ss [mw_addv_def,LET_DEF,single_add_lemma,CONS_11]
QED

Theorem mw_addv_CONS_NIL_T[local]:
  mw_addv (x::xs) [] T =
      if x = ~0w then 0w::mw_addv xs [] T else (x+1w)::xs
Proof
  Cases_on ‘x = ~0x0w’
  \\ asm_simp_tac std_ss [mw_addv_def,LET_DEF,
       EVAL “single_add (~0x0w) (0x0w) T”]
  >- ( assume_tac ZERO_LT_dimword \\ simp[] )
  \\ ‘single_add x 0x0w T = (x+1w,F)’ by
   (Cases_on ‘x’ \\ full_simp_tac std_ss [single_add_def,word_add_n2w,b2w_def,
      b2n_def,w2n_n2w,ZERO_LT_dimword,GSYM NOT_LESS,n2w_11]
    \\ fs[word_2comp_def])
  \\ asm_simp_tac std_ss [mw_addv_NIL_F]
QED

Theorem mw_addv_NIL =
  LIST_CONJ [EVAL “mw_addv [] [] T”,mw_addv_NIL_F,GEN_ALL mw_addv_CONS_NIL_T];


(* verify implementation for single_div (to be used on arch without div) *)

Definition num_div_loop_def:
  num_div_loop (k:num,n:num,m:num,i:num) =
    if k = 0 then (m,i) else
      let n = n DIV 2 in
      let m = m * 2 in
        if i < n then
          num_div_loop (k-1,n,m,i)
        else
          num_div_loop (k-1,n,m+1,i-n)
End

Theorem num_div_loop_lemma[local]:
  ∀k i n m.
    i < n * 2 ** k /\ 0 < n ==>
    (num_div_loop (k,n * 2 ** k,m,i) = (m * 2 ** k + i DIV n,i MOD n))
Proof
  Induct
  \\ simp [Once num_div_loop_def,arithmeticTheory.LESS_DIV_EQ_ZERO]
  \\ rw [] \\ fs [EXP,ONCE_REWRITE_RULE [MULT_COMM] MULT_DIV]
  \\ fs [RIGHT_ADD_DISTRIB,MOD_SUB,DIV_SUB]
  \\ qsuff_tac ‘2 ** k <= i DIV n’ >- decide_tac
  \\ fs [X_LE_DIV]
QED

Theorem num_div_loop_thm =
  num_div_loop_lemma
  |> Q.SPECL [‘k’,‘i’,‘n’,‘0’] |> SIMP_RULE std_ss [];

Definition single_div_loop_def:
  single_div_loop (k:'a word,ns:'a word list,m:'a word,is:'a word list) =
    if k = 0w then (m,is) else
      let ns = mw_shift ns in
      let m = m << 1 in
        if mw_cmp is ns = SOME T then
          single_div_loop (k-1w,ns,m,is)
        else
          let m = m + 1w in
          let (is,_) = mw_sub is ns T in
            single_div_loop (k-1w,ns,m,is)
End

Definition single_div_full_def:
  single_div_full m2 (m1:'a word) n =
    let (m,is) = single_div_loop (n2w (dimindex (:'a)),[0w;n],0w,[m1;m2]) in
      (m, HD is)
End

Theorem single_div_loop_thm[local]:
  ∀k ns m is t qs.
    (single_div_loop (n2w k,ns,m,is) = (t,qs:'a word list)) /\
    k < dimword (:'a) /\
    k <= dimindex (:'a) /\ (w2n m < 2 ** (dimindex (:'a) - k)) /\
    (LENGTH ns = 2) /\ (LENGTH is = 2) ==>
    (num_div_loop (k,mw2n ns,w2n m,mw2n is) = (w2n t, mw2n qs)) /\
    (LENGTH qs = 2)
Proof
  Induct >- (fs [Once num_div_loop_def,Once single_div_loop_def])
  \\ ntac 6 strip_tac
  \\ qpat_x_assum ‘single_div_loop _ = _’ mp_tac
  \\ once_rewrite_tac [single_div_loop_def,num_div_loop_def]
  \\ fs [mw_shift_thm,LENGTH_mw_shift,mw_cmp_thm]
  \\ Cases_on ‘mw2n is < mw2n ns DIV 2’ \\ fs []
  >-
   (fs [ADD1,GSYM word_add_n2w] \\ strip_tac
    \\ first_x_assum drule
    \\ fs [LENGTH_mw_shift,mw_shift_thm]
    \\ impl_tac
    >-
      (Cases_on ‘m’ \\ fs [WORD_MUL_LSL,word_mul_n2w]
       \\ ‘2 * n < dimword (:'a)’ by
        (fs [LESS_EQ_EXISTS, ENC] \\ rfs [dimword_def,EXP_ADD, ENC]
         \\ Cases_on ‘2 ** k’ \\ fs []
         \\ Cases_on ‘n'’ \\ fs [MULT_CLAUSES])
       \\ fs [LESS_EQ_EXISTS, ENC] \\ rfs [ENC]
       \\ fs [EXP,GSYM ADD1,ENC])
    \\ sg ‘w2n (m << 1) = 2 * w2n m’ \\ fs []
    \\ Cases_on ‘m’ \\ fs [WORD_MUL_LSL,word_mul_n2w]
    \\ fs [LESS_EQ_EXISTS,ENC] \\ rfs [dimword_def,ENC]
    \\ fs [EXP,GSYM ADD1,ADD_CLAUSES,EXP_ADD,ENC]
    \\ Cases_on ‘2 ** k’ \\ fs []
    \\ Cases_on ‘n'’ \\ fs [MULT_CLAUSES])
  \\ fs [] \\ Cases_on ‘(mw_sub is (mw_shift ns) T)’ \\ fs []
  \\ fs [ADD1,GSYM word_add_n2w]
  \\ strip_tac
  \\ first_x_assum drule
  \\ fs [LENGTH_mw_shift,mw_shift_thm]
  \\ impl_tac >-
   (imp_res_tac LENGTH_mw_sub \\ fs [LENGTH_mw_shift]
    \\ Cases_on ‘m’ \\ fs [WORD_MUL_LSL,word_mul_n2w,word_add_n2w]
    \\ fs [LESS_EQ_EXISTS,ENC] \\ rfs [dimword_def,EXP_ADD,ENC]
    \\ sg ‘2 * n + 1 < 2 * (2 ** k * 2 ** p) /\
        2 * n + 1 < 2 * 2 ** p’ \\ fs []
    \\ Cases_on ‘2 ** k’ \\ fs []
    \\ Cases_on ‘n'’ \\ fs [MULT_CLAUSES])
  \\ sg ‘w2n (m << 1 + 1w) = 2 * w2n m + 1’ \\ fs []
  >-
   (Cases_on ‘m’ \\ fs [WORD_MUL_LSL,word_mul_n2w,word_add_n2w]
    \\ fs [LESS_EQ_EXISTS,ENC] \\ rfs [dimword_def,EXP_ADD,ENC]
    \\ Cases_on ‘2 ** k’ \\ fs []
    \\ Cases_on ‘n'’ \\ fs [MULT_CLAUSES])
  \\ sg ‘mw2n q = mw2n is - mw2n ns DIV 2’ \\ fs []
  \\ ‘q = FST (mw_sub is (mw_shift ns) T)’ by fs []
  \\ pop_assum (fn th => fs [th])
  \\ fs [GSYM mw_shift_thm]
  \\ match_mp_tac mw_sub_thm
  \\ fs [LENGTH_mw_shift]
QED

Theorem mw2n_0:
    (mw2n [] = 0) /\
    (mw2n (0w::xs:'a word list) = dimword (:'a) * mw2n xs)
Proof
  fs [mw2n_def]
QED

Theorem HD_eq_n2w_mw2n:
    LENGTH xs <> 0 /\ mw2n xs < dimword (:'a) ==>
    (HD xs = n2w (mw2n (xs:'a word list)))
Proof
  Cases_on ‘xs’ \\ fs [mw2n_def]
  \\ Cases_on ‘mw2n t’ \\ fs []
  \\ fs [MULT_CLAUSES]
QED

Theorem LESS_2_EXP[simp]:
    ∀n. n < 2 ** n
Proof
  Induct \\ fs [EXP]
QED

val _ = delsimps ["ZERO_LESS_MULT"]

Theorem single_div_full_thm:
  mw2n [x2;x1] < mw2n [0w;y] ==>
    (single_div_full x1 x2 y = single_div x1 x2 y)
Proof
  fs [single_div_full_def]
  \\ Cases_on ‘single_div_loop (n2w (dimindex (:'a)),[0w; y],0w,[x2; x1])’
  \\ fs [] \\ strip_tac
  \\ drule single_div_loop_thm \\ impl_tac
  >- (fs [] \\ fs [dimword_def,LESS_2_EXP])
  \\ rw [] \\ fs [mw2n_0]
  \\ ‘y <> 0w’ by (Cases_on ‘y’ \\ fs [mw2n_def] \\ CCONTR_TAC \\ fs [])
  \\ ‘0 < mw2n [0w; y]’ by fs [mw2n_0]
  \\ fs [dimword_def]
  \\ imp_res_tac num_div_loop_thm
  \\ pop_assum kall_tac
  \\ ‘0 < mw2n [y]’ by (fs [mw2n_0,mw2n_def] \\ Cases_on ‘y’ \\ fs [])
  \\ fs [] \\ fs [single_div_def]
  \\ Cases_on ‘x2’ \\ Cases_on ‘x1’ \\ Cases_on ‘y’ \\ fs [mw2n_def]
  \\ rw [] \\ match_mp_tac HD_eq_n2w_mw2n \\ fs []
  \\ conj_tac >- (strip_tac \\ fs[])
  \\ rpt (qpat_assum ‘_ = mw2n _’ (fn th => fs [GSYM th]))
  \\ fs [DIV_LT_X] \\ fs [dimword_def]
  \\ match_mp_tac LESS_TRANS
  \\ rename1 ‘k < 2 ** dimindex (:'a)’
  \\ qexists_tac ‘k’ \\ fs []
QED

(* ------------------------------------------------------------------------- *)
(* Shifts definitions                                                        *)
(* ------------------------------------------------------------------------- *)

(* shift left by k bits (k < dimindex), c holds the bits carried in;
   the final carry is only emitted when it is nonzero *)
Definition mw_lsl_bits_def:
  (mw_lsl_bits [] k c = if c = 0w then [] else [c]) ∧
  (mw_lsl_bits ((x:'a word)::xs) k c =
     (x << k || c) :: mw_lsl_bits xs k (x >>> (dimindex (:'a) - k)))
End

(* shift right by k bits (k < dimindex) and add the carry c (0w or 1w);
   the most significant word is only emitted when it is nonzero *)
Definition mw_lsr_bits_def:
  (mw_lsr_bits [] k c = []) ∧
  (mw_lsr_bits [x] k c =
     let z = (x >>> k) + c in
       if z = 0w then (if c = 0w then [] else [0w; 1w]) else [z]) ∧
  (mw_lsr_bits ((x:'a word)::y::xs) k c =
     let z = (x >>> k || y << (dimindex (:'a) - k)) + c in
       z :: mw_lsr_bits (y::xs) k (if z = 0w then c else 0w))
End

(* for inputs that are mw_ok, the result is mw_ok *)
Definition mw_lsl_def:
  mw_lsl (xs:'a word list) n =
    if xs = [] then [] else
      REPLICATE (n DIV dimindex (:'a)) 0w ++
      mw_lsl_bits xs (n MOD dimindex (:'a)) 0w
End

Definition mwi_lsl_def:
  mwi_lsl (s,xs:'a word list) n = (s, mw_lsl xs n)
End

(* arithmetic shift right, i.e. division by 2 ** n rounding down: the
   magnitude of a negative number is rounded up by a carry of 1 when a set
   bit is shifted out *)
Definition mwi_asr_def:
  mwi_asr (s,xs:'a word list) n =
    if LENGTH xs ≤ n DIV dimindex (:'a) then
      (if s ∧ xs ≠ [] then (T,[1w]) else (F,[]))
    else
      (s, mw_lsr_bits (DROP (n DIV dimindex (:'a)) xs) (n MOD dimindex (:'a))
            (if s ∧ mw2n xs MOD 2 ** n ≠ 0 then 1w else 0w))
End

Definition mwi_shift_def:
  mwi_shift x (i:int) =
    if 0 ≤ i then mwi_lsl x (Num i) else mwi_asr x (Num (-i))
End

(* ------------------------------------------------------------------------- *)
(* Shift lemmas                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem w2n_lsr_carry:
  ∀h:'a word k. k < dimindex (:'a) ⇒ w2n (h >>> (dimindex (:'a) - k)) < 2 ** k
Proof
  rpt strip_tac \\ simp [w2n_lsr, DIV_LT_X, GSYM EXP_ADD]
  \\ simp [GSYM dimword_def, w2n_lt]
QED

Theorem w2n_lsl:
  ∀x:'a word k. w2n (x << k) = (w2n x * 2 ** k) MOD dimword (:'a)
Proof
  Cases \\ simp [WORD_MUL_LSL, word_mul_n2w]
QED

Theorem w2n_or_lsl:
  ∀a b:'a word n.
    w2n a < 2 ** n ∧ w2n a + w2n (b << n) < dimword (:'a) ⇒
    w2n (a || b << n) = w2n a + w2n (b << n)
Proof
  rpt strip_tac
  \\ drule_then (qspec_then ‘b’ assume_tac) word_and_lsl_eq_0
  \\ drule WORD_ADD_OR \\ disch_then (simp o single o GSYM)
  \\ simp [word_add_def]
QED

Theorem mw_lsl_bits_thm:
  ∀xs (c:'a word) k.
    k < dimindex (:'a) ∧ w2n c < 2 ** k ⇒
    mw2n (mw_lsl_bits xs k c) = mw2n xs * 2 ** k + w2n c
Proof
  Induct >- rw [mw_lsl_bits_def, mw2n_def]
  \\ simp [mw_lsl_bits_def, mw2n_def]
  \\ rpt strip_tac
  \\ ‘dimword (:'a) = 2 ** (dimindex (:'a) - k) * 2 ** k’
    by simp [dimword_def, GSYM EXP_ADD]
  \\ qabbrev_tac ‘P = (2:num) ** (dimindex (:'a) - k)’
  \\ qabbrev_tac ‘KK = (2:num) ** k’
  \\ ‘0 < P ∧ 0 < KK’ by simp [Abbr ‘P’, Abbr ‘KK’]
  \\ ‘w2n (h << k) = (w2n h MOD P) * KK’
    by simp [w2n_lsl, MOD_COMMON_FACTOR]
  \\ ‘w2n (h >>> (dimindex (:'a) - k)) = w2n h DIV P’
    by simp [w2n_lsr, Abbr ‘P’]
  \\ ‘w2n h DIV P < KK’ by (
    simp [DIV_LT_X] \\ metis_tac [w2n_lt, MULT_COMM])
  \\ first_x_assum (qspecl_then [‘h >>> (dimindex (:'a) - k)’,‘k’] mp_tac)
  \\ simp [] \\ disch_then kall_tac
  \\ ‘(w2n h MOD P + 1) * KK ≤ P * KK’
    by (‘w2n h MOD P < P’ by simp [] \\ simp [LE_MULT_RCANCEL])
  \\ ‘w2n c + w2n h MOD P * KK < P * KK’ by (
    qpat_x_assum ‘_ ≤ P * KK’ mp_tac \\ qpat_x_assum ‘w2n c < KK’ mp_tac
    \\ rewrite_tac [RIGHT_ADD_DISTRIB, MULT_CLAUSES] \\ decide_tac)
  \\ DEP_REWRITE_TAC [w2n_or_lsl] \\ simp []
  \\ ‘w2n h = w2n h DIV P * P + w2n h MOD P’ by metis_tac [DIVISION]
  \\ qabbrev_tac ‘q = w2n h DIV P’
  \\ qabbrev_tac ‘r = w2n h MOD P’
  \\ pop_assum kall_tac \\ pop_assum kall_tac
  \\ asm_rewrite_tac [] \\ simp [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB]
QED

Theorem mw_lsl_bits_ok:
  ∀xs (c:'a word) k.
    k < dimindex (:'a) ∧ w2n c < 2 ** k ∧ mw_ok xs ⇒
    mw_ok (mw_lsl_bits xs k c)
Proof
  Induct >- rw [mw_lsl_bits_def, mw_ok_CLAUSES]
  \\ rpt strip_tac
  \\ ‘mw2n (h::xs) ≠ 0’ by simp [mw_ok_mw2n_0]
  \\ ‘mw2n (mw_lsl_bits (h::xs) k c) ≠ 0’ by simp [mw_lsl_bits_thm]
  \\ pop_assum mp_tac
  \\ fs [mw_lsl_bits_def, mw_ok_CLAUSES, w2n_lsr_carry]
  \\ rpt strip_tac \\ gvs [mw2n_def]
QED

(* one step of shifting right by k bits *)
Theorem DIV_EXP_step[local]:
  ∀x y:'a word r k.
    k < dimindex (:'a) ⇒
    (w2n x + dimword (:'a) * (w2n y + dimword (:'a) * r)) DIV 2 ** k =
    w2n (x >>> k || y << (dimindex (:'a) - k)) +
    dimword (:'a) * ((w2n y + dimword (:'a) * r) DIV 2 ** k)
Proof
  rpt strip_tac
  \\ ‘dimword (:'a) = 2 ** (dimindex (:'a) - k) * 2 ** k’
    by simp [dimword_def, GSYM EXP_ADD]
  \\ qabbrev_tac ‘P = (2:num) ** (dimindex (:'a) - k)’
  \\ qabbrev_tac ‘KK = (2:num) ** k’
  \\ ‘0 < P ∧ 0 < KK’ by simp [Abbr ‘P’, Abbr ‘KK’]
  \\ ‘w2n (y << (dimindex (:'a) - k)) = (w2n y MOD KK) * P’
    by simp [w2n_lsl, MOD_COMMON_FACTOR]
  \\ ‘w2n x DIV KK < P’ by (
    simp [DIV_LT_X] \\ metis_tac [w2n_lt, MULT_COMM])
  \\ ‘(w2n y MOD KK + 1) * P ≤ KK * P’
    by (‘w2n y MOD KK < KK’ by simp [] \\ simp [LE_MULT_RCANCEL])
  \\ ‘w2n x DIV KK + w2n y MOD KK * P < KK * P’ by (
    qpat_x_assum ‘_ ≤ KK * P’ mp_tac \\ qpat_x_assum ‘_ < P’ mp_tac
    \\ rewrite_tac [RIGHT_ADD_DISTRIB, MULT_CLAUSES] \\ decide_tac)
  \\ DEP_REWRITE_TAC [w2n_or_lsl] \\ simp [w2n_lsr]
  \\ ‘w2n x + KK * P * (w2n y + KK * P * r) =
      (P * (w2n y + KK * P * r)) * KK + w2n x’ by simp []
  \\ pop_assum SUBST1_TAC
  \\ ‘w2n y + KK * P * r = (P * r) * KK + w2n y’ by simp []
  \\ pop_assum SUBST1_TAC
  \\ qpat_assum ‘0 < KK’ (fn th => rewrite_tac [MATCH_MP ADD_DIV_ADD_DIV th])
  \\ ‘w2n y = w2n y DIV KK * KK + w2n y MOD KK’ by metis_tac [DIVISION]
  \\ qabbrev_tac ‘b1 = w2n y DIV KK’
  \\ qabbrev_tac ‘b0 = w2n y MOD KK’
  \\ asm_rewrite_tac [] \\ simp [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB]
QED

Theorem mw_lsr_bits_thm:
  ∀xs k (c:'a word).
    k < dimindex (:'a) ∧ (c = 0w ∨ c = 1w) ∧ xs ≠ [] ⇒
    mw2n (mw_lsr_bits xs k c) = mw2n xs DIV 2 ** k + w2n c
Proof
  recInduct mw_lsr_bits_ind \\ rpt conj_tac
  >- simp []
  >-
   (rpt gen_tac \\ strip_tac
    \\ qspecl_then [‘x >>> k’,‘c’] mp_tac w2n_add_carry
    \\ (impl_tac >- simp [])
    \\ rw [mw_lsr_bits_def, mw2n_def, w2n_lsr] \\ gvs []
    \\ ‘w2n (x >>> k) = w2n (0w:'a word)’ by asm_rewrite_tac []
    \\ pop_assum mp_tac \\ simp_tac std_ss [w2n_lsr, word_0_n2w])
  \\ rpt gen_tac \\ strip_tac \\ strip_tac
  \\ qspecl_then [‘x >>> k || y << (dimindex (:'a) - k)’,‘c’] mp_tac
       w2n_add_carry
  \\ (impl_tac >- simp []) \\ strip_tac
  \\ first_x_assum (qspec_then ‘(x >>> k || y << (dimindex (:'a) - k)) + c’ mp_tac)
  \\ (impl_tac >- rw []) \\ (impl_tac >- rw []) \\ strip_tac
  \\ drule DIV_EXP_step \\ strip_tac
  \\ once_rewrite_tac [mw_lsr_bits_def] \\ simp_tac std_ss [LET_THM, mw2n_def]
  \\ qpat_x_assum ‘mw2n (mw_lsr_bits _ _ _) = _’ SUBST1_TAC
  \\ qpat_x_assum ‘∀x y r. _’ (fn th => rewrite_tac [th, mw2n_def])
  \\ qpat_x_assum ‘w2n (_ + c) + _ = _’ mp_tac
  \\ rewrite_tac [LEFT_ADD_DISTRIB] \\ decide_tac
QED

Theorem mw_lsr_bits_ok:
  ∀xs k (c:'a word).
    k < dimindex (:'a) ∧ (c = 0w ∨ c = 1w) ∧ mw_ok xs ⇒
    mw_ok (mw_lsr_bits xs k c)
Proof
  recInduct mw_lsr_bits_ind \\ rpt conj_tac
  >~ [‘mw_lsr_bits (_::_::_)’] >-
   (rpt gen_tac \\ strip_tac \\ strip_tac
    \\ ‘mw_ok (y::xs)’ by fs [mw_ok_CLAUSES]
    \\ first_x_assum
         (qspec_then ‘(x >>> k || y << (dimindex (:'a) - k)) + c’ mp_tac)
    \\ (impl_tac >- rw []) \\ (impl_tac >- rw []) \\ strip_tac
    \\ ‘mw2n (y::xs) ≠ 0’ by simp [mw_ok_mw2n_0]
    \\ ‘2 ** k < dimword (:'a)’ by simp [dimword_def]
    \\ ‘2 ** k ≤ mw2n (x::y::xs)’ by
     (once_rewrite_tac [mw2n_def]
      \\ ‘dimword (:'a) ≤ dimword (:'a) * mw2n (y::xs)’ by simp []
      \\ decide_tac)
    \\ ‘0 < mw2n (x::y::xs) DIV 2 ** k’
      by (‘0 < 2 ** k’ by simp [] \\ asm_simp_tac std_ss [X_LT_DIV])
    \\ ‘mw2n (mw_lsr_bits (x::y::xs) k c) ≠ 0’ by simp [mw_lsr_bits_thm]
    \\ pop_assum mp_tac
    \\ once_rewrite_tac [mw_lsr_bits_def] \\ simp_tac std_ss [LET_THM]
    \\ rw [mw_ok_CLAUSES] \\ gvs [mw2n_def]
    \\ CCONTR_TAC \\ gvs [mw2n_def])
  \\ rw [mw_lsr_bits_def, mw_ok_CLAUSES]
QED

Theorem mw_lsr_bits_DROP:
  ∀xs:'a word list n c.
    mw_ok xs ∧ n DIV dimindex (:'a) < LENGTH xs ∧ (c = 0w ∨ c = 1w) ⇒
    mw_lsr_bits (DROP (n DIV dimindex (:'a)) xs) (n MOD dimindex (:'a)) c =
    n2mw (mw2n xs DIV 2 ** n + w2n c)
Proof
  rpt gen_tac \\ strip_tac
  \\ ‘n DIV dimindex (:'a) * dimindex (:'a) + n MOD dimindex (:'a) = n’
    by metis_tac [DIVISION, DIMINDEX_GT_0]
  \\ qmatch_goalsub_abbrev_tac ‘mw_lsr_bits ys k c’
  \\ ‘ys ≠ [] ∧ mw_ok ys’ by simp [Abbr ‘ys’, mw_ok_DROP]
  \\ ‘k < dimindex (:'a)’ by simp [Abbr ‘k’]
  \\ ‘mw_ok (mw_lsr_bits ys k c)’ by simp [mw_lsr_bits_ok]
  \\ drule mw_ok_n2mw_mw2n \\ disch_then SUBST1_TAC
  \\ simp [mw_lsr_bits_thm, Abbr ‘ys’, mw2n_DROP, DIV_DIV_DIV_MULT]
  \\ ‘k + dimindex (:'a) * (n DIV dimindex (:'a)) = n’ by simp []
  \\ rewrite_tac [GSYM EXP_ADD] \\ asm_rewrite_tac []
QED

(* the bits shifted out by a right shift of n bits, n = q * dimindex + k,
   are those of the first q words and the low k bits of the next word *)
Theorem mw_sticky_thm:
  ∀xs:'a word list q k.
    q < LENGTH xs ∧ k < dimindex (:'a) ⇒
    ((FOLDL word_or 0w (TAKE q xs) ‖ EL q xs << (dimindex (:'a) - k)) = 0w ⇔
     mw2n xs MOD 2 ** (q * dimindex (:'a) + k) = 0)
Proof
  rpt strip_tac
  \\ ‘xs = TAKE q xs ++ EL q xs :: DROP (q + 1) xs’ by
    metis_tac [DROP_EL_CONS, TAKE_DROP]
  \\ qabbrev_tac ‘ys = TAKE q xs’ \\ qabbrev_tac ‘x = EL q xs’
  \\ qabbrev_tac ‘zs = DROP (q + 1) xs’
  \\ ‘LENGTH ys = q’ by simp [Abbr ‘ys’]
  \\ ‘mw2n ys < 2 ** (q * dimindex (:'a))’ by
    (irule mw2n_LT_EXP \\ simp [MULT_DIV])
  \\ pop_assum mp_tac \\ qpat_x_assum ‘xs = _’ SUBST1_TAC
  \\ simp [mw2n_APPEND, mw2n_def, dimwords_def, EXP_ADD, FOLDL_word_or_eq_0]
  \\ strip_tac
  \\ ‘dimword (:'a) = 2 ** k * 2 ** (dimindex (:'a) - k)’
    by simp [dimword_def, GSYM EXP_ADD]
  \\ qabbrev_tac ‘KK = (2:num) ** k’
  \\ qabbrev_tac ‘P = (2:num) ** (dimindex (:'a) - k)’
  \\ ‘0 < KK ∧ 0 < P’ by simp [Abbr ‘KK’, Abbr ‘P’]
  \\ ‘w2n (x << (dimindex (:'a) - k)) = (w2n x MOD KK) * P’
    by simp [w2n_lsl, MOD_COMMON_FACTOR, Abbr ‘P’, Abbr ‘KK’]
  \\ ‘x << (dimindex (:'a) - k) = 0w ⇔ w2n x MOD KK = 0’ by
    (once_rewrite_tac [GSYM w2n_11] \\ asm_rewrite_tac [word_0_n2w] \\ simp [])
  \\ ‘∀A B P M. A < P ∧ 0 < M ⇒
               (A + B * P) MOD (M * P) = A + P * (B MOD M)’ by
    metis_tac [MOD_EXP_SPLIT, MULT_COMM]
  \\ ‘(w2n x + dimword (:'a) * mw2n zs) MOD KK = w2n x MOD KK’ by
    (‘dimword (:'a) * mw2n zs = (P * mw2n zs) * KK’ by simp []
     \\ simp [MOD_TIMES])
  \\ simp [word_or_eq_0, FOLDL_word_or_eq_0] \\ metis_tac []
QED

(* ------------------------------------------------------------------------- *)
(* Shift correctness                                                         *)
(* ------------------------------------------------------------------------- *)

Theorem mw_lsl_thm:
  ∀xs:'a word list n. mw_ok xs ⇒ mw_lsl xs n = n2mw (mw2n xs * 2 ** n)
Proof
  rpt strip_tac
  \\ Cases_on ‘xs = []’ >- simp [mw_lsl_def, mw2n_def, Once n2mw_def]
  \\ ‘mw_ok (mw_lsl xs n) ∧ mw2n (mw_lsl xs n) = mw2n xs * 2 ** n’
    suffices_by metis_tac [mw_ok_n2mw_mw2n]
  \\ ‘dimindex (:'a) * (n DIV dimindex (:'a)) + n MOD dimindex (:'a) = n’
    by metis_tac [DIVISION, DIMINDEX_GT_0, MULT_COMM]
  \\ ‘mw2n xs ≠ 0’ by simp [mw_ok_mw2n_0]
  \\ ‘mw2n (mw_lsl_bits xs (n MOD dimindex (:'a)) 0w) =
      mw2n xs * 2 ** (n MOD dimindex (:'a))’ by simp [mw_lsl_bits_thm]
  \\ ‘mw_lsl_bits xs (n MOD dimindex (:'a)) 0w ≠ []’
    by (strip_tac \\ gvs [mw2n_def])
  \\ rw [mw_lsl_def, mw2n_APPEND, mw2n_REPLICATE, dimwords_def,
         mw_ok_REPLICATE_APPEND, mw_lsl_bits_ok]
  \\ rewrite_tac [GSYM MULT_ASSOC, GSYM EXP_ADD] \\ asm_rewrite_tac []
QED

Theorem mwi_lsl_thm:
  ∀i n. mwi_lsl (i2mw i : bool # 'a word list) n = i2mw (i * 2 ** n)
Proof
  rw [i2mw_def, mwi_lsl_def, mw_lsl_thm, mw2n_n2mw, mw_ok_n2mw]
  >- simp [INT_MUL_SIGN_CASES]
  \\ ‘∃a. ABS i = &a’ by (qexists ‘Num (ABS i)’ \\ simp [INT_OF_NUM])
  \\ asm_rewrite_tac [GSYM INT_ABS_MUL, INT_ABS_NUM, INT_MUL, NUM_OF_INT]
QED

Theorem mwi_asr_thm:
  ∀i n. mwi_asr (i2mw i : bool # 'a word list) n = i2mw (i / 2 ** n)
Proof
  rpt gen_tac
  \\ Cases_on ‘0 ≤ i’
  >-
   (‘∃m. i = &m’ by (qexists ‘Num i’ \\ simp [INT_OF_NUM])
    \\ gvs [i2mw_def, mwi_asr_def, INT_EXP, INT_DIV, mw_ok_n2mw, mw2n_n2mw,
            mw_lsr_bits_DROP]
    \\ rw [] \\ drule mw2n_LT_EXP
    \\ simp [mw2n_n2mw, LESS_DIV_EQ_ZERO, Once n2mw_def])
  \\ ‘∃m. i = -&m ∧ 0 < m’ by (qexists ‘Num (-i)’ \\ intLib.COOPER_TAC)
  \\ gvs [i2mw_def, mwi_asr_def, INT_EXP, int_div_neg, mw_ok_n2mw, mw2n_n2mw,
          mw_lsr_bits_DROP]
  \\ ‘n2mw m ≠ []’ by simp [n2mw_NIL]
  \\ ‘LENGTH (n2mw m : 'a word list) ≤ n DIV dimindex (:'a) ⇒
      m DIV 2 ** n = 0 ∧ m MOD 2 ** n = m’ by
   (strip_tac \\ drule mw2n_LT_EXP
    \\ simp [mw2n_n2mw, LESS_DIV_EQ_ZERO, LESS_MOD])
  \\ ‘m MOD 2 ** n = 0 ⇒ m DIV 2 ** n ≠ 0’ by
   (rpt strip_tac \\ ‘0 < 2 ** n’ by simp []
    \\ drule DIVISION \\ disch_then (qspec_then ‘m’ mp_tac) \\ simp [])
  \\ rw [mw_lsr_bits_DROP, mw_ok_n2mw, mw2n_n2mw] \\ gvs [n2mw_1]
QED

Theorem mwi_shift_thm:
  ∀i n. mwi_shift (i2mw i : bool # 'a word list) n = i2mw (int_shift i n)
Proof
  rw [mwi_shift_def, int_shift_def, mwi_lsl_thm, mwi_asr_thm, Num_neg]
QED
