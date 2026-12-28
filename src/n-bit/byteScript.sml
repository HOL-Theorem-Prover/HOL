(*
  A theory about byte-level manipulation of machine words.
*)
Theory byte
Ancestors
  arithmetic list[qualified] words rich_list
Libs
  wordsLib dep_rewrite


val _ = temp_tight_equality();

(* Get and set bytes in a word *)

Definition byte_index_def:
  byte_index (a:'a word) is_bigendian =
    let d = dimindex (:'a) DIV 8 in
      if is_bigendian then 8 * ((d - 1) - w2n a MOD d) else 8 * (w2n a MOD d)
End

Definition get_byte_def:
  get_byte (a:'a word) (w:'a word) is_bigendian =
    (w2w (w >>> byte_index a is_bigendian)):word8
End

Definition word_slice_alt_def:
  (word_slice_alt h l (w:'a word) :'a word) = FCP i. l <= i /\ i < h /\ w ' i
End

Definition set_byte_def[nocompute]:
  set_byte (a:'a word) (b:word8) (w:'a word) is_bigendian =
    let i = byte_index a is_bigendian in
      (word_slice_alt (dimindex (:'a)) (i + 8) w
       || w2w b << i
       || word_slice_alt i 0 w)
End

Theorem set_byte_32[compute]:
  set_byte a b (w:word32) be =
    let i = byte_index a be in
      if i = 0  then w2w b       || (w && 0xFFFFFF00w) else
      if i = 8  then w2w b << 8  || (w && 0xFFFF00FFw) else
      if i = 16 then w2w b << 16 || (w && 0xFF00FFFFw) else
                     w2w b << 24 || (w && 0x00FFFFFFw)
Proof
  fs [set_byte_def]
  \\ qsuff_tac ‘byte_index a be = 0 \/
                byte_index a be = 8 \/
                byte_index a be = 16 \/
                byte_index a be = 24’
  THEN1 (rw [] \\ fs [word_slice_alt_def] \\ blastLib.BBLAST_TAC)
  \\ fs [byte_index_def]
  \\ ‘w2n a MOD 4 < 4’ by fs [MOD_LESS] \\ rw []
QED

Theorem set_byte_64[compute]:
  set_byte a b (w:word64) be =
    let i = byte_index a be in
      if i = 0  then w2w b       || (w && 0xFFFFFFFFFFFFFF00w) else
      if i = 8  then w2w b << 8  || (w && 0xFFFFFFFFFFFF00FFw) else
      if i = 16 then w2w b << 16 || (w && 0xFFFFFFFFFF00FFFFw) else
      if i = 24 then w2w b << 24 || (w && 0xFFFFFFFF00FFFFFFw) else
      if i = 32 then w2w b << 32 || (w && 0xFFFFFF00FFFFFFFFw) else
      if i = 40 then w2w b << 40 || (w && 0xFFFF00FFFFFFFFFFw) else
      if i = 48 then w2w b << 48 || (w && 0xFF00FFFFFFFFFFFFw) else
                     w2w b << 56 || (w && 0x00FFFFFFFFFFFFFFw)
Proof
  fs [set_byte_def]
  \\ qsuff_tac ‘byte_index a be = 0 \/
                byte_index a be = 8 \/
                byte_index a be = 16 \/
                byte_index a be = 24 \/
                byte_index a be = 32 \/
                byte_index a be = 40 \/
                byte_index a be = 48 \/
                byte_index a be = 56’
  THEN1 (rw [] \\ fs [word_slice_alt_def] \\ blastLib.BBLAST_TAC)
  \\ fs [byte_index_def]
  \\ ‘w2n a MOD 8 < 8’ by fs [MOD_LESS] \\ rw []
QED

Theorem set_byte_bit_field_insert:
  set_byte a b w be = bit_field_insert (byte_index a be + 7) (byte_index a be) b w
Proof
  asm_simp_tac (boss_ss () ++ fcpLib.FCP_ss) [set_byte_def, bit_field_insert_def, word_modify_def, w2w, word_lsl_def, word_slice_alt_def, word_or_def]
  >> rpt strip_tac
  >> IF_CASES_TAC
  >> fs []
QED

Theorem set_byte_change_a:
  w2n (a:'a word) MOD (dimindex(:'a) DIV 8) = w2n a' MOD (dimindex(:'a) DIV 8)
  ==>
    set_byte a b w be = set_byte a' b w be
Proof
  rw[set_byte_def,byte_index_def]
QED

Theorem set_byte_eq_or:
  (!j. j < 8n ==> ~ w ' (byte_index ix bige + j)) ==>
  set_byte ix b w bige = (w || (w2w b << byte_index ix bige))
Proof
  simp [set_byte_bit_field_insert, wordsTheory.bit_field_insert_def,
        wordsTheory.word_modify_def, wordsTheory.word_or_def, wordsTheory.word_lsl_def]
  \\ simp_tac (std_ss ++ fcpLib.FCP_ss) [wordsTheory.w2w]
  \\ rw []
  \\ iff_tac \\ CCONTR_TAC \\ gs [wordsTheory.w2w]
  \\ first_x_assum (qspec_then `i - byte_index ix bige` assume_tac)
  \\ gs []
QED

Theorem lt_or_gt[local]:
  (a: num) <> b ==> a < b \/ b < a
Proof
  simp []
QED

Theorem num_bytes_nonzero[local]:
  8 <= dimindex (:'a) <=> 0 < dimindex (:'a) DIV 8
Proof
  iff_tac
  >- (rpt strip_tac
      >> `8 DIV 8 <= dimindex (:'a) DIV 8` by simp [DIV_LE_MONOTONE]
      >> fs [])
  >- (rpt strip_tac
      >> irule LE_TRANS
      >> qexists `dimindex (:'a) DIV 8 * 8`
      >> simp [dividesTheory.DIV_MULT_LE])
QED

Theorem byte_index_lt_or_gt:
  w2n (n: 'a word) MOD (dimindex (:'a) DIV 8) <> w2n (m: 'a word) MOD (dimindex (:'a) DIV 8)
  /\ 8 <= dimindex (:'a)
  ==> byte_index n be + 8 <= byte_index m be \/ byte_index m be + 8 <= byte_index n be
Proof
  rpt strip_tac
  >> drule_then strip_assume_tac lt_or_gt
  >> Cases_on `be`
  >> fs [byte_index_def, num_bytes_nonzero]
  >> qabbrev_tac `bytes = dimindex (:'a) DIV 8`
  >> `w2n m MOD bytes < bytes` by simp []
  >> `w2n n MOD bytes < bytes` by simp []
  >> simp []
QED

Theorem set_byte_transpose:
  w2n n MOD (dimindex (:'a) DIV 8) <> w2n m MOD (dimindex (:'a) DIV 8)
  /\ 8 <= dimindex (:'a)
  ==> set_byte n x (set_byte m y (w: 'a word) be) be = set_byte m y (set_byte n x w be) be
Proof
  rpt strip_tac
  >> simp [set_byte_bit_field_insert]
  >> irule bit_field_insert_transpose
  >> drule_all_then (qspec_then `be` assume_tac) byte_index_lt_or_gt
  >> simp []
QED

Theorem get_byte_set_byte:
  8 <= dimindex(:'a) ==>
  (get_byte a (set_byte (a:'a word) b w be) be = b)
Proof
  fs [get_byte_def,set_byte_def]
  \\ fs [fcpTheory.CART_EQ,w2w] \\ rpt strip_tac
  \\ `i < dimindex (:'a)` by fs[dimindex_8]
  \\ fs [word_or_def,fcpTheory.FCP_BETA,word_lsr_def,word_lsl_def]
  \\ `i + byte_index a be < dimindex (:'a)` by (
    fs [byte_index_def,LET_DEF]
    \\ qmatch_goalsub_abbrev_tac`_ MOD dd`
    \\ match_mp_tac LESS_EQ_LESS_TRANS
    \\ qexists_tac`i + 8 * (dd-1)`
    \\ `0 < dd` by fs[Abbr`dd`, X_LT_DIV, NOT_LESS, dimindex_8]
    \\ conj_tac
    >- (
      rw[]
      \\ `w2n a MOD dd < dd` by (match_mp_tac MOD_LESS \\ decide_tac)
      \\ simp[] )
    \\ match_mp_tac LESS_LESS_EQ_TRANS
    \\ qexists_tac`8 * dd`
    \\ simp[LEFT_SUB_DISTRIB]
    \\ fs[dimindex_8]
    \\ qspec_then`8`mp_tac DIVISION
    \\ impl_tac >- simp[]
    \\ disch_then(qspec_then`dimindex(:'a)`(SUBST1_TAC o CONJUNCT1))
    \\ simp[] )
  \\ fs [word_or_def,fcpTheory.FCP_BETA,word_lsr_def,word_lsl_def,
         word_slice_alt_def,w2w] \\ rfs []
  \\ `~(i + byte_index a be < byte_index a be)` by decide_tac
  \\ fs[dimindex_8]
QED

(* Convert between lists of bytes and words *)

Definition bytes_in_word_def:
  bytes_in_word = n2w (dimindex (:'a) DIV 8):'a word
End

Definition word_of_bytes_def:
  (word_of_bytes be a [] = 0w) /\
  (word_of_bytes be a (b::bs) =
     set_byte a b (word_of_bytes be (a+1w) bs) be)
End

Theorem word_of_bytes_SNOC:
  LENGTH bs < dimindex (:'a) DIV 8 /\ w2n (n: 'a word) + LENGTH bs < dimword (:'a) ==>
  word_of_bytes be n (SNOC b bs) = set_byte (n + n2w (LENGTH bs)) b (word_of_bytes be n bs) be
Proof
  qid_spec_tac `n`
  >> Induct_on `bs`
  >- simp [word_of_bytes_def]
  >- (rpt strip_tac
      >> last_x_assum (qspec_then `n + 1w` assume_tac)
      >> rfs [w2n_add_2, word_of_bytes_def, ADD1, GSYM word_add_n2w]
      >> irule set_byte_transpose
      >> qspecl_then [`dimindex (:'a) DIV 8`, `LENGTH bs + 1`, `0`, `w2n n`] assume_tac ADD_MOD
      >> rfs [w2n_add_2, num_bytes_nonzero])
QED

Theorem word_of_bytes_eq_or_helper[local]:
  !bs n w. (!j. j < LENGTH bs ==> ~ (f (EL j bs) (j + n) ' ix)) /\
  ~ ((w : 'a word) ' ix) /\ ix < dimindex (: 'a) ==>
  ~ FOLDRi (\x b w. w || (f b (n + x))) w bs ' ix
Proof
  Induct
  \\ simp []
  \\ rw []
  \\ ONCE_REWRITE_TAC [wordsTheory.word_or_def]
  \\ simp [fcpTheory.FCP_BETA]
  \\ conj_tac
  >- (
    first_x_assum (qspec_then `0n` mp_tac)
    \\ simp []
  )
  \\ simp [combinTheory.o_DEF]
  \\ last_x_assum (qspec_then `SUC n` mp_tac)
  \\ simp [arithmeticTheory.ADD1]
  \\ disch_then irule
  \\ rw []
  \\ first_x_assum (qspec_then `SUC j` mp_tac)
  \\ simp [arithmeticTheory.ADD1]
QED

Theorem word_of_bytes_eq_or_helper2[local] =
    word_of_bytes_eq_or_helper |> Q.SPECL [`bs`, `0n`]
    |> SIMP_RULE std_ss []

Theorem w2n_increment[local]:
  w2n (x + 1w) = (if x = UINT_MAXw then 0n else w2n x + 1)
Proof
  qspec_then `x` mp_tac wordsTheory.w2n_plus1
  \\ rw []
QED

Theorem word_of_bytes_eq_or:
  !bs ix.
  (w2n ix + LENGTH bs) * 8 <= dimindex (: 'a) /\
  EVERYi (\i _. ix + n2w i <> -1w) bs ==>
  word_of_bytes F ix bs =
    FOLDRi (\i b w. (w2w b << ((w2n ix + i) * 8)) || w) (0w : 'a word) bs
Proof
  Induct
  \\ simp [word_of_bytes_def]
  \\ rw []
  \\ first_x_assum (qspec_then `ix + 1w` mp_tac)
  \\ fs [listTheory.EVERYi_def, w2n_increment]
  \\ fs [combinTheory.o_DEF, wordsTheory.n2w_SUC]
  \\ rw []
  \\ dep_rewrite.DEP_ONCE_REWRITE_TAC [set_byte_eq_or]
  \\ simp [byte_index_def]
  \\ simp [arithmeticTheory.LESS_MOD, arithmeticTheory.X_LT_DIV]
  \\ rw [arithmeticTheory.ADD1]
  \\ ho_match_mp_tac word_of_bytes_eq_or_helper2
  \\ rw [wordsTheory.word_0]
  \\ simp [wordsTheory.word_lsl_def, wordsTheory.w2w, fcpTheory.FCP_BETA]
QED

Definition words_of_bytes_def:
  (words_of_bytes be [] = ([]:'a word list)) /\
  (words_of_bytes be bytes =
     let xs = TAKE (MAX 1 (w2n (bytes_in_word:'a word))) bytes in
     let ys = DROP (MAX 1 (w2n (bytes_in_word:'a word))) bytes in
       word_of_bytes be 0w xs :: words_of_bytes be ys)
Termination
  WF_REL_TAC `measure (LENGTH o SND)` \\ fs []
End

Theorem LENGTH_words_of_bytes:
   8 <= dimindex(:'a) ==>
   !be ls.
   (LENGTH (words_of_bytes be ls : 'a word list) =
    LENGTH ls DIV (w2n (bytes_in_word : 'a word)) +
    MIN 1 (LENGTH ls MOD (w2n (bytes_in_word : 'a word))))
Proof
  strip_tac
  \\ recInduct words_of_bytes_ind
  \\ `1 <= w2n bytes_in_word`
  by (
    simp[bytes_in_word_def,dimword_def]
    \\ DEP_REWRITE_TAC[LESS_MOD]
    \\ rw[DIV_LT_X, X_LT_DIV, X_LE_DIV]
    \\ match_mp_tac LESS_TRANS
    \\ qexists_tac`2 ** dimindex(:'a)`
    \\ simp[X_LT_EXP_X] )
  \\ simp[words_of_bytes_def]
  \\ rw[ADD1]
  \\ `MAX 1 (w2n (bytes_in_word:'a word)) = w2n (bytes_in_word:'a word)`
      by rw[MAX_DEF]
  \\ fs[]
  \\ qmatch_goalsub_abbrev_tac`(m - n) DIV _`
  \\ Cases_on`m < n` \\ fs[]
  >- (
    `m - n = 0` by fs[]
    \\ simp[]
    \\ simp[LESS_DIV_EQ_ZERO]
    \\ rw[MIN_DEF]
    \\ fs[Abbr`m`] )
  \\ simp[SUB_MOD]
  \\ qspec_then`1`(mp_tac o GEN_ALL)(Q.GEN`q`DIV_SUB) \\ fs[]
  \\ disch_then kall_tac
  \\ Cases_on`m MOD n = 0` \\ fs[]
  >- (
    DEP_REWRITE_TAC[SUB_ADD]
    \\ fs[X_LE_DIV] )
  \\ `MIN 1 (m MOD n) = 1` by simp[MIN_DEF]
  \\ fs[]
  \\ `m DIV n - 1 + 1 = m DIV n` suffices_by fs[]
  \\ DEP_REWRITE_TAC[SUB_ADD]
  \\ fs[X_LE_DIV]
QED

Theorem words_of_bytes_append:
   0 < w2n(bytes_in_word:'a word) ==>
   !l1 l2.
   (LENGTH l1 MOD w2n (bytes_in_word:'a word) = 0) ==>
   (words_of_bytes be (l1 ++ l2) : 'a word list =
    words_of_bytes be l1 ++ words_of_bytes be l2)
Proof
  strip_tac
  \\ gen_tac
  \\ completeInduct_on`LENGTH l1`
  \\ rw[]
  \\ Cases_on`l1` \\ fs[]
  >- EVAL_TAC
  \\ rw[words_of_bytes_def]
  \\ fs[PULL_FORALL]
  >- (
    simp[TAKE_APPEND]
    \\ qmatch_goalsub_abbrev_tac`_ ++ xx`
    \\ `xx = []` suffices_by rw[]
    \\ simp[Abbr`xx`]
    \\ fs[ADD1]
    \\ rfs[MOD_EQ_0_DIVISOR]
    \\ Cases_on`d` \\ fs[] )
  \\ simp[DROP_APPEND]
  \\ qmatch_goalsub_abbrev_tac`_ ++ DROP n l2`
  \\ `n = 0`
  by (
    simp[Abbr`n`]
    \\ rfs[MOD_EQ_0_DIVISOR]
    \\ Cases_on`d` \\ fs[ADD1] )
  \\ simp[]
  \\ first_x_assum irule
  \\ simp[]
  \\ rfs[MOD_EQ_0_DIVISOR, ADD1]
  \\ Cases_on`d` \\ fs[MULT]
  \\ simp[MAX_DEF]
  \\ IF_CASES_TAC \\ fs[NOT_LESS]
  >- metis_tac[]
  \\ Cases_on`w2n (bytes_in_word:'a word)` \\ fs[] \\ rw[]
  \\ Cases_on`n''` \\ fs[] \\ metis_tac []
QED

Theorem words_of_bytes_append_word:
  0 < LENGTH l1 /\ (LENGTH l1 = w2n (bytes_in_word:'a word)) ==>
  (words_of_bytes be (l1 ++ l2) = word_of_bytes be (0w:'a word) l1 :: words_of_bytes be l2)
Proof
  rw[]
  \\ Cases_on`l1` \\ rw[words_of_bytes_def] \\ fs[]
  \\ fs[MAX_DEF]
  \\ qabbrev_tac ‘k = w2n (bytes_in_word:'a word)’
  \\ fs[ADD1]
  \\ rw[TAKE_APPEND,DROP_APPEND,DROP_LENGTH_NIL] \\ fs[]
QED

Definition bytes_to_word_def:
  bytes_to_word k a bs w be =
    if k = 0:num then w else
      case bs of
      | [] => w
      | (b::bs) => set_byte a b (bytes_to_word (k-1) (a+1w) bs w be) be
End

Theorem bytes_to_word_eq:
  bytes_to_word 0 a bs w be = w /\
  bytes_to_word k a [] w be = w /\
  bytes_to_word (SUC k) a (b::bs) w be =
    set_byte a b (bytes_to_word k (a+1w) bs w be) be
Proof
  rw [] \\ simp [Once bytes_to_word_def]
QED

Theorem word_of_bytes_bytes_to_word:
  !be a bs k.
    LENGTH bs <= k ==>
    (word_of_bytes be a bs = bytes_to_word k a bs 0w be)
Proof
  Induct_on`bs`
  >- (
    EVAL_TAC
    \\ Cases_on`k`
    \\ EVAL_TAC
    \\ rw[] )
  \\ rw[word_of_bytes_def]
  \\ Cases_on`k` \\ fs[]
  \\ rw[Once bytes_to_word_def]
  \\ AP_THM_TAC
  \\ AP_TERM_TAC
  \\ first_x_assum match_mp_tac
  \\ fs[]
QED

Theorem bytes_to_word_same:
  !bw k b1 w be b2.
    (!n. n < bw ==> n < LENGTH b1 /\ n < LENGTH b2 /\ EL n b1 = EL n b2)
    ==>
    (bytes_to_word bw k b1 w be = bytes_to_word bw k b2 w be)
Proof
  ho_match_mp_tac bytes_to_word_ind \\ rw []
  \\ once_rewrite_tac [bytes_to_word_def] \\ rw []
  \\ Cases_on`b1` \\ fs[]
  >- (first_x_assum(qspec_then`0`mp_tac) \\ simp[])
  \\ Cases_on`b2` \\ fs[]
  >- (first_x_assum(qspec_then`0`mp_tac) \\ simp[])
  \\ first_assum(qspec_then`0`mp_tac)
  \\ impl_tac >- simp[]
  \\ simp_tac(srw_ss())[] \\ rw[]
  \\ AP_THM_TAC \\ AP_TERM_TAC
  \\ first_x_assum match_mp_tac
  \\ gen_tac \\ strip_tac
  \\ first_x_assum(qspec_then`SUC n`mp_tac)
  \\ simp[]
QED

Definition word_to_bytes_aux_def: (* length, 'a word, endianness *)
  word_to_bytes_aux 0 (w:'a word) be = [] /\
  word_to_bytes_aux (SUC n) w be =
    (word_to_bytes_aux n w be) ++ [get_byte (n2w n) w be]
End
(* cyclic repeat as get_byte does when length > bytes_in_word for 'a*)

Definition word_to_bytes_def:
  word_to_bytes (w:'a word) be =
  word_to_bytes_aux (dimindex (:'a) DIV 8) w be
End

Theorem LENGTH_word_to_bytes_aux[simp]:
  LENGTH (word_to_bytes_aux n w b) = n
Proof
  Induct_on`n` \\ rw[word_to_bytes_aux_def]
QED

Theorem LENGTH_word_to_bytes[simp]:
  LENGTH (word_to_bytes (w:'a word) be) = dimindex(:'a) DIV 8
Proof
  rw[word_to_bytes_def]
QED

Theorem EL_word_to_bytes_aux:
  i < n ==> EL i (word_to_bytes_aux n w be) = get_byte (n2w i) w be
Proof
  map_every qid_spec_tac [`i`,`n`]
  \\ Induct \\ rw[word_to_bytes_aux_def]
  \\ Cases_on `i < n`
  >- simp[EL_APPEND1]
  \\ `i = n` by gvs[]
  \\ simp[EL_APPEND2]
QED

Theorem word_to_bytes_aux_0w:
  word_to_bytes_aux n (0w:'a word) be = REPLICATE n (0w:word8)
Proof
  Induct_on `n` >>
  simp[word_to_bytes_aux_def, get_byte_def, ZERO_SHIFT, w2w_0,
       GSYM listTheory.SNOC_APPEND, SNOC_REPLICATE]
QED

Theorem word_to_bytes_0w:
  word_to_bytes (0w:'a word) be = REPLICATE (dimindex(:'a) DIV 8) (0w:word8)
Proof
  simp[word_to_bytes_def, word_to_bytes_aux_0w]
QED

Theorem byte_index_cycle:
  8 <= dimindex (:'a) ==>
  byte_index (n2w ((w2n (a:'a word)) MOD (dimindex (:'a) DIV 8)):'a word) be = byte_index a be
Proof
  strip_tac>>
  simp[byte_index_def]>>
  ‘0 < dimindex(:'a) DIV 8’
    by (CCONTR_TAC>>fs[NOT_LESS]>>
        fs[DIV_EQ_0])>>
  ‘w2n a MOD (dimindex (:'a) DIV 8) < dimword (:'a)’
    by (irule LESS_EQ_LESS_TRANS>>
        irule_at Any w2n_lt>>
        irule_at Any MOD_LESS_EQ>>fs[])>>
  simp[MOD_MOD]
QED

Theorem get_byte_cycle:
  8 <= dimindex (:'a) ==>
  get_byte (n2w ((w2n (a:'a word)) MOD (dimindex (:'a) DIV 8)):'a word) w be
  = get_byte a w be
Proof
  rw[get_byte_def,byte_index_cycle]
QED

Theorem set_byte_cycle:
  8 <= dimindex (:'a) ==>
  set_byte (n2w ((w2n (a:'a word)) MOD (dimindex (:'a) DIV 8)):'a word) b w be
  = set_byte a b w be
Proof
  rw[set_byte_def,byte_index_cycle]
QED

Theorem word_slice_alt_word_slice:
  h <= dimindex (:'a) ==>
  word_slice_alt (SUC h) l w = word_slice h l (w:'a word)
Proof
  rw[word_slice_alt_def,word_slice_def]>>
  simp[GSYM WORD_EQ]>>rpt strip_tac>>
  srw_tac[wordsLib.WORD_BIT_EQ_ss][]>>
  simp[EQ_IMP_THM]>>rw[]
QED

Theorem word_slice_shift:
  h < dimindex (:'a) ==>
  word_slice h l (w:'a word) = w >>> l << l << (dimindex (:'a) - (SUC h)) >>> (dimindex (:'a) - (SUC h))
Proof
  strip_tac>>
  Cases_on ‘l <= h’>>fs[NOT_LESS_EQUAL,WORD_SLICE_ZERO]>>
  simp[WORD_SLICE_THM]>>
  simp[word_lsr_n2w,ADD1]>>
  simp[WORD_BITS_LSL]>>
  simp[WORD_BITS_COMP_THM]>>
  simp[MIN_DEF]>>
  rewrite_tac[SUB_RIGHT_ADD]>>
  IF_CASES_TAC>>fs[]
QED

Theorem word_slice_alt_shift:
  h <= dimindex (:'a) ==>
  word_slice_alt h l (w:'a word) = w >>> l << l << (dimindex (:'a) - h) >>> (dimindex (:'a) - h)
Proof
  strip_tac>>
  Cases_on ‘h’>>fs[]>-
   srw_tac[wordsLib.WORD_BIT_EQ_ss][word_slice_alt_def]>>
  rw[word_slice_alt_word_slice,word_slice_shift]
QED

Theorem byte_index_offset:
  8 <= dimindex (:'a) ==>
  byte_index (a:'a word) be + 8 <= dimindex (:'a)
Proof
  strip_tac>>
  ‘0 < dimindex (:'a) DIV 8’ by
    (simp[GSYM NOT_ZERO_LT_ZERO]>>
     strip_tac>>
     ‘dimindex (:'a) < 8’ by
       (irule DIV_0_IMP_LT>>simp[])>>simp[])>>
  assume_tac (Q.SPECL [‘dimindex(:'a)’,‘8’] DA)>>
  fs[]>>
  rw[byte_index_def]>-
   (simp[LEFT_SUB_DISTRIB]>>
    simp[LEFT_ADD_DISTRIB]>>
    rewrite_tac[SUB_PLUS]>>
    irule LESS_EQ_TRANS>>
    qexists_tac ‘8 * (dimindex (:'a) DIV 8)’>>
    simp[]>>
    qpat_x_assum ‘_ = dimindex (:'a)’ $ assume_tac o GSYM>>
    first_assum (fn h => rewrite_tac[h])>>
    fs[GSYM DIV_EQ_0])>>
  irule LESS_EQ_TRANS>>
  qexists_tac ‘8 * ((w2n a MOD (dimindex (:'a) DIV 8)) + 1)’>>
  conj_tac >- simp[LEFT_ADD_DISTRIB]>>
  irule LESS_EQ_TRANS>>
  irule_at Any (iffRL LE_MULT_LCANCEL)>>
  simp[GSYM ADD1]>>simp[GSYM LESS_EQ]>>
  irule_at Any MOD_LESS>>
  simp[]>>
  qpat_x_assum ‘_ = dimindex (:'a)’ $ assume_tac o GSYM>>
  first_assum (fn h => rewrite_tac[h])>>
  simp[]>>
  fs[GSYM DIV_EQ_0]
QED

Theorem DIV_not_0:
  1 < d ==> (d <= n <=> 0 < n DIV d)
Proof
  strip_tac>>
  drule DIV_EQ_0>>strip_tac>>
  first_x_assum $ qspec_then ‘n’ assume_tac>>fs[]
QED

Theorem get_byte_set_byte_irrelevant:
  16 <= dimindex (:'a) /\
  w2n (a:'a word) MOD (dimindex(:'a) DIV 8) <> w2n a' MOD (dimindex(:'a) DIV 8)
  ==>
  get_byte a' (set_byte a b w be) be = get_byte a' w be
Proof
  strip_tac>>
  rewrite_tac[set_byte_def,get_byte_def]>>
  simp[GSYM WORD_w2w_OVER_BITWISE]>>
  ‘0 < dimindex (:'a) DIV 8’
    by (simp[GSYM NOT_ZERO_LT_ZERO]>>
        strip_tac>>
        ‘dimindex (:'a) < 8’
          by (irule DIV_0_IMP_LT>>simp[])>>simp[])>>
  ‘w2n a' MOD (dimindex (:'a) DIV 8) < dimindex (:'a) DIV 8’ by
    simp[MOD_LESS]>>
  ‘w2n a MOD (dimindex (:'a) DIV 8) < dimindex (:'a) DIV 8’ by
    simp[MOD_LESS]>>
  ‘byte_index a be + 8 <= dimindex (:'a)’ by fs[byte_index_offset]>>
  ‘byte_index a' be + 8 <= dimindex (:'a)’ by fs[byte_index_offset]>>
  simp[word_slice_alt_shift]>>
  simp[w2w_def,w2n_lsr]>>
  simp[WORD_MUL_LSL]>>
  simp[word_mul_n2w]>>
  simp[word_mul_def]>>
  ‘(w2n (w >>> (byte_index a be + 8)) * 2 ** (byte_index a be + 8)) < dimword (:'a)’ by
    (simp[w2n_lsr]>>
     ‘0:num < 2 ** (byte_index a be + 8)’ by simp[]>>
     drule DA>>disch_then $ qspec_then ‘w2n w’ mp_tac>>strip_tac>>
     simp[]>>rewrite_tac[Once ADD_COMM]>>simp[DIV_MULT]>>
     irule LESS_EQ_LESS_TRANS>>
     irule_at Any w2n_lt>>
     qexists_tac ‘w’>>simp[])>>
  ‘(w2n b * 2 ** byte_index a be) < dimword (:'a)’ by
    (irule LESS_LESS_EQ_TRANS>>
     irule_at Any (iffRL LT_MULT_RCANCEL)>>
     irule_at Any w2n_lt>>
     simp[dimword_def]>>
     irule LESS_EQ_TRANS>>
     irule_at Any (iffRL EXP_BASE_LE_MONO)>>
     qexists_tac ‘byte_index a be + 8’>>simp[EXP_ADD])>>
  simp[MOD_LESS]>>
  qmatch_goalsub_abbrev_tac ‘w1 || w2 || w3’>>
  qpat_x_assum ‘_ <> _’ mp_tac>>
  simp[NOT_NUM_EQ,GSYM LESS_EQ]>>strip_tac>-
   (‘if be then byte_index a' be < byte_index a be
     else byte_index a be < byte_index a' be’ by rw[byte_index_def]>>
    Cases_on ‘be’>>simp[]>-
     (‘w1 = 0w /\ w3 = n2w (w2n w DIV 2 ** byte_index a' T) /\ w2 = 0w’ by
        (conj_tac >-
          (simp[Abbr ‘w1’]>>
           simp[w2n_lsr]>>
           ‘0:num < 2 ** (byte_index a T + 8)’ by simp[ZERO_LT_EXP]>>
           drule DA>>disch_then $ qspec_then ‘w2n w’ mp_tac>>strip_tac>>
           simp[]>>
           rewrite_tac[Once ADD_COMM]>>
           simp[DIV_MULT]>>
           simp[EXP_ADD]>>
           qpat_x_assum ‘if _ then _ else _’ mp_tac>>
           simp[LESS_EQ,ADD1]>>strip_tac>>
           drule LESS_EQUAL_ADD>>strip_tac>>
           simp[EXP_ADD]>>
           ntac 2 (rewrite_tac[Once MULT_ASSOC])>>
           simp[MULT_DIV])>>
         ‘byte_index a' T + 8 <= byte_index a T’ by
           (simp[byte_index_def]>>
            irule LESS_EQ_TRANS>>
            qexists_tac ‘8 * (dimindex (:'a) DIV 8 - (w2n a' MOD (dimindex (:'a) DIV 8) + 1) + 1)’>>
            simp[]>>
            rewrite_tac[Once $ GSYM ADD1]>>
            simp[GSYM LESS_EQ]>>
            ‘w2n a' MOD (dimindex (:'a) DIV 8) < dimindex (:'a) DIV 8’ by
              simp[MOD_LESS]>>
            simp[])>>
         conj_tac >-
          (simp[Abbr ‘w3’]>>
           ‘dimword (:'a) =
            2 ** (dimindex (:'a) + byte_index a' T - byte_index a T)
            * 2 ** (byte_index a T - byte_index a' T)’ by
             fs[dimword_def,GSYM EXP_ADD]>>
           pop_assum (fn h => rewrite_tac[h])>>
           ‘0 < 2 ** (byte_index a T - byte_index a' T) /\
            0 < 2 ** (dimindex (:'a) + byte_index a' T - byte_index a T)’ by
             fs[ZERO_LT_EXP]>>
           drule (GSYM DIV_MOD_MOD_DIV)>>
           pop_assum kall_tac>>
           disch_then $ drule>>strip_tac>>
           pop_assum (fn h => rewrite_tac[h])>>
           qmatch_goalsub_abbrev_tac ‘(_ * X) DIV Y’>>
           ‘Y = X * 2 ** byte_index a' T’ by simp[Abbr ‘X’,Abbr ‘Y’,GSYM EXP_ADD]>>
           pop_assum (fn h => rewrite_tac[h])>>
           ‘0 < X /\ 0 < 2 ** byte_index a' T’ by simp[ZERO_LT_EXP,Abbr ‘X’]>>
           simp[GSYM DIV_DIV_DIV_MULT]>>
           simp[Abbr ‘X’]>>
           drule LESS_EQUAL_ADD>>strip_tac>>
           simp[EXP_ADD]>>
           simp[MOD_MULT_MOD,MULT_DIV])>>
         simp[Abbr ‘w2’]>>
         drule LESS_EQUAL_ADD>>strip_tac>>
         simp[EXP_ADD,MULT_DIV]>>
         rewrite_tac[Once MULT_ASSOC]>>
         simp[MULT_DIV])>>simp[])>>
    ‘byte_index a F + 8 <= byte_index a' F’ by simp[byte_index_def]>>
    ‘w3 = 0w /\ w1 = n2w (w2n w DIV 2 ** byte_index a' F) /\ w2 = 0w’ by
      (conj_tac >-
        (simp[Abbr ‘w3’]>>
         qmatch_goalsub_abbrev_tac ‘(_ * X) MOD _ DIV Y’>>
         ‘Y = X * 2 ** byte_index a' F’ by simp[Abbr ‘Y’,Abbr ‘X’,GSYM EXP_ADD]>>
         pop_assum (fn h => rewrite_tac[h])>>
         simp[GSYM DIV_DIV_DIV_MULT,ZERO_LT_EXP,Abbr ‘X’]>>
         ‘dimword (:'a) =
          2 ** (dimindex (:'a) - byte_index a F) * 2 ** (byte_index a F)’ by
           fs[dimword_def,GSYM EXP_ADD]>>
         pop_assum (fn h => rewrite_tac[h])>>
         simp[GSYM DIV_MOD_MOD_DIV,ZERO_LT_EXP,MULT_DIV]>>
         qmatch_goalsub_abbrev_tac ‘X MOD _’>>
         ‘w2n w MOD 2 ** byte_index a F < 2 ** byte_index a' F’ by
           (irule LESS_TRANS>>
            irule_at (Pos hd) MOD_LESS>>
            simp[])>>
         pop_assum mp_tac>>
         DEP_ONCE_REWRITE_TAC[GSYM DIV_EQ_0]>>
         simp[EXP])>>
       conj_tac >-
        (simp[Abbr ‘w1’]>>
         simp[w2n_lsr]>>
         ‘0 < 2 ** (byte_index a F + 8)’ by simp[]>>
         drule DA>>disch_then $ qspec_then ‘w2n w’ mp_tac>>
         strip_tac>>
         simp[]>>
         rewrite_tac[Once ADD_COMM]>>
         simp[DIV_MULT]>>
         drule LESS_EQUAL_ADD>>strip_tac>>
         simp[]>>
         qabbrev_tac ‘X = byte_index a F + 8’>>
         simp[EXP_ADD]>>
         simp[GSYM DIV_DIV_DIV_MULT]>>
         rewrite_tac[Once ADD_COMM]>>
         simp[DIV_MULT,MULT_DIV])>>
       simp[Abbr ‘w2’]>>
       drule LESS_EQUAL_ADD>>strip_tac>>
       simp[]>>
       simp[EXP_ADD]>>
       rewrite_tac[MULT_ASSOC]>>
       once_rewrite_tac[MULT_COMM]>>
       simp[GSYM DIV_DIV_DIV_MULT,MULT_DIV]>>
       ‘w2n b DIV 256 = 0’ by
         (simp[DIV_EQ_0]>>
          irule LESS_LESS_EQ_TRANS>>
          irule_at Any w2n_lt>>
          simp[])>>
       simp[])>>simp[])>>
  ‘if be then byte_index a be < byte_index a' be
   else byte_index a' be < byte_index a be’ by rw[byte_index_def]>>
  Cases_on ‘be’>>simp[]>-
   (‘byte_index a T + 8 <= byte_index a' T’ by simp[byte_index_def]>>
   ‘w3 = 0w /\ w1 = n2w (w2n w DIV 2 ** byte_index a' T) /\ w2 = 0w’ by
      (conj_tac >-
        (simp[Abbr ‘w3’]>>
         qmatch_goalsub_abbrev_tac ‘(_ * X) MOD _ DIV Y’>>
         ‘Y = X * 2 ** byte_index a' T’ by simp[Abbr ‘Y’,Abbr ‘X’,GSYM EXP_ADD]>>
         pop_assum (fn h => rewrite_tac[h])>>
         simp[GSYM DIV_DIV_DIV_MULT,ZERO_LT_EXP,Abbr ‘X’]>>
         ‘dimword (:'a) =
          2 ** (dimindex (:'a) - byte_index a T) * 2 ** (byte_index a T)’ by
           fs[dimword_def,GSYM EXP_ADD]>>
           pop_assum (fn h => rewrite_tac[h])>>
         simp[GSYM DIV_MOD_MOD_DIV,ZERO_LT_EXP,MULT_DIV]>>
         qmatch_goalsub_abbrev_tac ‘X MOD _’>>
         ‘w2n w MOD 2 ** byte_index a T < 2 ** byte_index a' T’ by
           (irule LESS_TRANS>>
            irule_at (Pos hd) MOD_LESS>>
            simp[])>>
         pop_assum mp_tac>>
         DEP_ONCE_REWRITE_TAC[GSYM DIV_EQ_0]>>
         simp[EXP])>>
       conj_tac >-
        (simp[Abbr ‘w1’]>>
         simp[w2n_lsr]>>
         ‘0 < 2 ** (byte_index a T + 8)’ by simp[]>>
         drule DA>>disch_then $ qspec_then ‘w2n w’ mp_tac>>
         strip_tac>>
         simp[]>>
         rewrite_tac[Once ADD_COMM]>>
         simp[DIV_MULT]>>
         drule LESS_EQUAL_ADD>>strip_tac>>
         simp[]>>
         qabbrev_tac ‘X = byte_index a T + 8’>>
         simp[EXP_ADD]>>
         simp[GSYM DIV_DIV_DIV_MULT,MULT_DIV]>>
         rewrite_tac[Once ADD_COMM]>>
         simp[DIV_MULT])>>
       simp[Abbr ‘w2’]>>
       drule LESS_EQUAL_ADD>>strip_tac>>
       simp[]>>
       simp[EXP_ADD]>>
       rewrite_tac[MULT_ASSOC]>>
       once_rewrite_tac[MULT_COMM]>>
       simp[GSYM DIV_DIV_DIV_MULT,MULT_DIV]>>
       ‘w2n b DIV 256 = 0’ by
         (simp[DIV_EQ_0]>>
          irule LESS_LESS_EQ_TRANS>>
          irule_at Any w2n_lt>>
          simp[])>>
       simp[])>>simp[])>>
  ‘w1 = 0w /\ w3 = n2w (w2n w DIV 2 ** byte_index a' F) /\ w2 = 0w’ by
        (conj_tac >-
          (simp[Abbr ‘w1’]>>
           simp[w2n_lsr]>>
           ‘0 < 2 ** (byte_index a F + 8)’ by simp[ZERO_LT_EXP]>>
           drule DA>>disch_then $ qspec_then ‘w2n w’ mp_tac>>strip_tac>>
           simp[]>>
           rewrite_tac[Once ADD_COMM]>>
           simp[DIV_MULT]>>
           simp[EXP_ADD]>>
           qpat_x_assum ‘if _ then _ else _’ mp_tac>>
           simp[LESS_EQ,ADD1]>>strip_tac>>
           drule LESS_EQUAL_ADD>>strip_tac>>
           simp[EXP_ADD]>>
           ntac 2 (rewrite_tac[Once MULT_ASSOC])>>
           simp[MULT_DIV])>>
         ‘byte_index a' F + 8 <= byte_index a F’ by
           (simp[byte_index_def]>>
            irule LESS_EQ_TRANS>>
            qexists_tac ‘8 * (dimindex (:'a) DIV 8 - (w2n a' MOD (dimindex (:'a) DIV 8) + 1) + 1)’>>
            simp[]>>
            rewrite_tac[Once $ GSYM ADD1]>>
            simp[GSYM LESS_EQ]>>
            ‘w2n a' MOD (dimindex (:'a) DIV 8) < dimindex (:'a) DIV 8’ by
              simp[MOD_LESS]>>
            simp[])>>
         conj_tac >-
          (simp[Abbr ‘w3’]>>
           ‘dimword (:'a) =
            2 ** (dimindex (:'a) + byte_index a' F - byte_index a F)
            * 2 ** (byte_index a F - byte_index a' F)’ by
             fs[dimword_def,GSYM EXP_ADD]>>
           pop_assum (fn h => rewrite_tac[h])>>
           ‘0 < 2 ** (byte_index a F - byte_index a' F) /\
            0 < 2 ** (dimindex (:'a) + byte_index a' F - byte_index a F)’ by
             fs[ZERO_LT_EXP]>>
           simp[GSYM DIV_MOD_MOD_DIV]>>
           qmatch_goalsub_abbrev_tac ‘(_ * X) DIV Y’>>
           ‘Y = X * 2 ** byte_index a' F’ by simp[Abbr ‘X’,Abbr ‘Y’,GSYM EXP_ADD]>>
           pop_assum (fn h => rewrite_tac[h])>>
           ‘0 < X /\ 0 < 2 ** byte_index a' F’ by simp[ZERO_LT_EXP,Abbr ‘X’]>>
           simp[GSYM DIV_DIV_DIV_MULT]>>
           drule LESS_EQUAL_ADD>>strip_tac>>
           simp[EXP_ADD]>>
           rewrite_tac[Once MULT_COMM]>>
           simp[MOD_MULT_MOD,MULT_DIV])>>
         simp[Abbr ‘w2’]>>
         drule LESS_EQUAL_ADD>>strip_tac>>
         simp[EXP_ADD]>>
         rewrite_tac[Once MULT_ASSOC]>>
         simp[MULT_DIV])>>simp[]
QED

Theorem set_byte_get_byte:
  8 <= dimindex (:'a) ==>
  set_byte a (get_byte (a:'a word) (w:'a word) be) w be = w
Proof
  strip_tac>>
  simp[get_byte_def,set_byte_def]>>
  imp_res_tac byte_index_offset>>
  first_x_assum $ qspecl_then [‘be’, ‘a’]  assume_tac>>
  qmatch_goalsub_abbrev_tac ‘w0 || _ || _’>>
  ‘w0 = word_slice_alt (byte_index a be + 8) (byte_index a be) w’ by
    (simp[Abbr ‘w0’]>>
     ‘byte_index a be + 8 = SUC (byte_index a be + 7)’ by simp[]>>
     simp[word_slice_alt_word_slice]>>
     simp[WORD_SLICE_THM]>>
     qmatch_abbrev_tac ‘A << _ = B << _’>>
     ‘A = B’ by
       (simp[Abbr ‘A’,Abbr ‘B’]>>
        simp[w2w_w2w,word_lsr_n2w]>>
        simp[WORD_BITS_COMP_THM]>>
        simp[MIN_DEF])>>
     simp[])>>simp[]>>
  srw_tac[wordsLib.WORD_BIT_EQ_ss][word_slice_alt_def]>>
  Cases_on ‘i < byte_index a be’>>fs[NOT_LESS]>>
  Cases_on ‘i < byte_index a be + 8’>>fs[]
QED

Theorem set_byte_get_byte_copy:
  8 <= dimindex (:'a) ==>
  set_byte a (get_byte (a:'a word) (w:'a word) be) w' be =
  word_slice (byte_index a be + 7) (byte_index a be) w ||
  (if byte_index a be + 8 = dimindex (:'a) then 0w
   else word_slice (dimindex (:'a) - 1) (byte_index a be + 8) w') ||
  if byte_index a be = 0 then 0w else word_slice (byte_index a be - 1) 0 w'
Proof
  strip_tac>>
  simp[get_byte_def,set_byte_def]>>
  imp_res_tac byte_index_offset>>
  first_x_assum $ qspecl_then [‘be’, ‘a’]  assume_tac>>
  qmatch_goalsub_abbrev_tac ‘w0 || _ || _’>>
  ‘w0 = word_slice (byte_index a be + 7) (byte_index a be) w’ by
    (simp[Abbr ‘w0’]>>
     simp[WORD_SLICE_THM]>>
     qmatch_goalsub_abbrev_tac ‘A << _ = B << _’>>
     ‘A = B’ by
       (simp[Abbr ‘A’,Abbr ‘B’]>>
        simp[w2w_w2w,word_lsr_n2w]>>
        simp[WORD_BITS_COMP_THM]>>
        simp[MIN_DEF])>>
     simp[])>>simp[]>>
  Cases_on ‘byte_index a be’>>fs[]>>
  Cases_on ‘byte_index a be + 8 = dimindex (:'a)’>>fs[]>>
  srw_tac[wordsLib.WORD_BIT_EQ_ss][word_slice_alt_def]>>
  Cases_on ‘i <= n’>>fs[NOT_LESS]
QED

Theorem set_byte_get_byte':
  8 <= dimindex (:'a) ==>
  set_byte a (get_byte (a:'a word) (w:'a word) be) w be = w
Proof
  rw[set_byte_get_byte_copy]>-
   srw_tac[wordsLib.WORD_BIT_EQ_ss][word_slice_alt_def]>-
   (simp[WORD_SLICE_COMP_THM]>>
    srw_tac[wordsLib.WORD_BIT_EQ_ss][word_slice_alt_def])>-
   (rewrite_tac[Once WORD_OR_COMM]>>
    simp[WORD_SLICE_COMP_THM]>>
    srw_tac[wordsLib.WORD_BIT_EQ_ss][word_slice_alt_def])>>
  qmatch_goalsub_abbrev_tac ‘w2 || w3 || w1’>>
  ‘w3 || w2 || w1 = w’ by
    (simp[Abbr ‘w2’]>>
     simp[Abbr ‘w1’]>>
     simp[WORD_SLICE_COMP_THM]>>
     simp[Abbr ‘w3’]>>
     rewrite_tac[Once WORD_OR_COMM]>>
     drule byte_index_offset>>
     disch_then $ qspecl_then [‘be’, ‘a’] assume_tac>>
     simp[WORD_SLICE_COMP_THM]>>
     srw_tac[wordsLib.WORD_BIT_EQ_ss][word_slice_alt_def])>>
  fs[]
QED

Theorem word_slice_alt_zero:
  word_slice_alt h l 0w = 0w
Proof
  srw_tac[wordsLib.WORD_BIT_EQ_ss][word_slice_alt_def]
QED

Theorem word_of_bytes_REPLICATE_0w:
  word_of_bytes be a (REPLICATE n (0w:word8)) = (0w:'a word)
Proof
  qid_spec_tac `a` >> Induct_on `n` >>
  simp[word_of_bytes_def, REPLICATE, set_byte_def, word_slice_alt_zero,
       w2w_0, WORD_OR_CLAUSES, ZERO_SHIFT]
QED

Theorem word_of_bytes_APPEND_REPLICATE_0w:
  word_of_bytes be a (bs ++ REPLICATE n (0w:word8)) =
  (word_of_bytes be a bs:'a word)
Proof
  qid_spec_tac `a` >> Induct_on `bs` >>
  simp[word_of_bytes_def, word_of_bytes_REPLICATE_0w]
QED

Theorem word_slice_alt_empty:
  h <= l ==> word_slice_alt h l w = 0w
Proof
  asm_simp_tac (boss_ss () ++ fcpLib.FCP_ss) [word_slice_alt_def, word_0]
  >> rpt strip_tac
  >> spose_not_then assume_tac
  >> simp []
QED

Theorem word_slice_alt_full:
  dimindex (:'a) <= h ==> word_slice_alt h 0 (w: 'a word) = w
Proof
  asm_simp_tac (boss_ss () ++ fcpLib.FCP_ss) [word_slice_alt_def]
QED

Theorem bit_field_insert_self_word_slice_alt:
  l1 <= h2 /\ l2 <= SUC h1 ==>
  bit_field_insert h1 l1 (w >>> l1) (word_slice_alt h2 l2 w) = word_slice_alt (MAX (SUC h1) h2) (MIN l1 l2) w
Proof
  asm_simp_tac (boss_ss () ++ fcpLib.FCP_ss) [bit_field_insert_def, word_slice_alt_def, word_modify_def, word_lsr_def, LT_SUC_LE]
  >> rpt strip_tac
  >> IF_CASES_TAC
  >- simp []
  >- fs [NOT_LE]
QED

Theorem word_of_bytes_word_to_bytes_aux_le:
  n <= dimindex (:'a) DIV 8 /\ 8 <= dimindex (:'a)
  ==> word_of_bytes F 0w (word_to_bytes_aux n (w: 'a word) F) = word_slice_alt (8 * n) 0 w
Proof
  Induct_on `n`
  >- simp [word_to_bytes_aux_def, word_of_bytes_def, word_slice_alt_empty]
  >- (strip_tac
      >> `dimindex (:'a) DIV 8 <= dimindex (:'a)` by simp [DIV_LESS_EQ]
      >> `n < dimword (:'a)` by simp [dimindex_lt_dimword, LESS_TRANS, LESS_LESS_EQ_TRANS]
      >> simp [word_to_bytes_aux_def, GSYM SNOC_APPEND, word_of_bytes_SNOC, set_byte_bit_field_insert, get_byte_def, bit_field_insert_w2w, byte_index_def, bit_field_insert_self_word_slice_alt, MAX_DEF, ADD1, LEFT_ADD_DISTRIB])
QED

Theorem word_of_bytes_word_to_bytes_aux_be:
  n <= dimindex (:'a) DIV 8 /\ 8 <= dimindex (:'a)
  ==> word_of_bytes T 0w (word_to_bytes_aux n (w: 'a word) T) = word_slice_alt (8 * (dimindex (:'a) DIV 8)) (8 * (dimindex (:'a) DIV 8 - n)) w
Proof
  Induct_on `n`
  >- simp [word_to_bytes_aux_def, word_of_bytes_def, word_slice_alt_empty]
  >- (rpt strip_tac
      >> `dimindex (:'a) DIV 8 <= dimindex (:'a)` by simp [DIV_LESS_EQ]
      >> `n < dimword (:'a)` by simp [dimindex_lt_dimword, LESS_TRANS, LESS_LESS_EQ_TRANS]
      >> simp [word_to_bytes_aux_def, GSYM SNOC_APPEND, word_of_bytes_SNOC, set_byte_bit_field_insert, get_byte_def, bit_field_insert_w2w, byte_index_def, bit_field_insert_self_word_slice_alt, MAX_EQ_GE, MIN_EQ_LE, ADD1])
QED

Theorem word_of_bytes_word_to_bytes:
  8 <= dimindex (:'a) /\ divides 8 (dimindex (:'a))
  ==> word_of_bytes be 0w (word_to_bytes (w: 'a word) be) = w
Proof
  simp [word_to_bytes_def]
  >> Cases_on `be`
  >- simp [word_of_bytes_word_to_bytes_aux_be, dividesTheory.DIVIDES_DIV, word_slice_alt_full]
  >- simp [word_of_bytes_word_to_bytes_aux_le, dividesTheory.DIVIDES_DIV, word_slice_alt_full]
QED

Theorem word_to_bytes_word_of_bytes_32 = word_of_bytes_word_to_bytes |> INST_TYPE [``:'a`` |-> ``:32``] |> SRULE [dividesTheory.compute_divides]
Theorem word_to_bytes_word_of_bytes_64 = word_of_bytes_word_to_bytes |> INST_TYPE [``:'a`` |-> ``:64``] |> SRULE [dividesTheory.compute_divides]

(* ------------------------------------------------------------------- *)
(*  Helper functions for cv translation of word_of_bytes/word_to_bytes *)
(* ------------------------------------------------------------------- *)

(* Convert a list of bytes to a natural number (little-endian) *)
Definition num_of_bytes_def:
  num_of_bytes [] = 0 /\
  num_of_bytes ((b:word8)::bs) = w2n b + 256 * num_of_bytes bs
End

(* Convert a natural number to a list of bytes (little-endian) *)
Definition bytes_of_num_def:
  bytes_of_num 0 n = [] /\
  bytes_of_num (SUC k) n = (n2w n : word8) :: bytes_of_num k (n DIV 256)
End

(* Pad and reverse a byte list for big-endian conversion.
   be_bytes k res bs pads bs with zeros to length k and reverses,
   accumulating the result in res. *)
Definition be_bytes_def:
  be_bytes 0 res bs = res /\
  be_bytes (SUC l) res [] = be_bytes l ((0w:word8)::res) [] /\
  be_bytes (SUC l) res (x::xs) = be_bytes l (x::res) xs
End

(* Basic properties of helper functions *)

Theorem LENGTH_bytes_of_num[simp]:
  ∀k n. LENGTH (bytes_of_num k n) = k
Proof
  Induct \\ rw[bytes_of_num_def]
QED

Theorem EL_bytes_of_num:
  i < k ==> EL i (bytes_of_num k n) = n2w (n DIV 256 ** i)
Proof
  map_every qid_spec_tac [`n`,`i`,`k`]
  \\ Induct \\ rw[bytes_of_num_def]
  \\ Cases_on `i` \\ gvs[]
  \\ simp[DIV_DIV_DIV_MULT, EXP]
QED

Theorem bytes_of_num_ext:
  (!n. bytes_of_num n x = bytes_of_num n y) ==> x = y
Proof
  `!n x. x < 256 ** n ==> num_of_bytes (bytes_of_num n x) = x` by
    (Induct >- simp[bytes_of_num_def, num_of_bytes_def] >>
     rw[EXP] >>
     `x DIV 256 < 256 ** n` by simp[DIV_LT_X] >>
     simp[bytes_of_num_def, num_of_bytes_def, w2n_n2w, dimword_8] >>
     qspec_then `256` mp_tac DIVISION >> simp[] >>
     disch_then (qspec_then `x` mp_tac) >>
     simp[ADD_COMM, MULT_COMM]) >>
  strip_tac >>
  qspec_then `256` mp_tac EXP_ALWAYS_BIG_ENOUGH >> simp[] >>
  disch_then (qspec_then `SUC (x + y)` (qx_choose_then `n` assume_tac)) >>
  `x < 256 ** n /\ y < 256 ** n` by decide_tac >>
  qpat_x_assum `!n. bytes_of_num n x = _` (qspec_then `n` mp_tac) >>
  disch_then (mp_tac o AP_TERM ``num_of_bytes``) >>
  simp[]
QED

Theorem LENGTH_be_bytes:
  !l res bs. LENGTH (be_bytes l res bs) = l + LENGTH res
Proof
  Induct \\ rw[be_bytes_def] \\ Cases_on ‘bs’ \\ rw[be_bytes_def]
QED

Theorem be_bytes_thm:
  !l res bs. be_bytes l res bs =
    REVERSE (TAKE l (bs ++ REPLICATE l 0w)) ++ res
Proof
  Induct
  \\ rw[be_bytes_def]
  \\ Cases_on ‘bs’ \\ rw[be_bytes_def]
  \\ rw[TAKE_APPEND]
  \\ rw[listTheory.LIST_EQ_REWRITE, listTheory.LENGTH_TAKE_EQ]
  \\ rw[listTheory.EL_TAKE, EL_REPLICATE]
  \\ qmatch_goalsub_rename_tac`EL x _`
  \\ Cases_on ‘x’ \\ rw[listTheory.EL_TAKE, EL_REPLICATE]
QED

Theorem num_of_bytes_REPLICATE_0w[simp]:
  ∀n. num_of_bytes (REPLICATE n 0w) = 0
Proof
  Induct \\ rw[num_of_bytes_def]
QED

Theorem num_of_bytes_APPEND:
  ∀xs ys. num_of_bytes (xs ++ ys) =
          num_of_bytes xs + 256 ** LENGTH xs * num_of_bytes ys
Proof
  Induct \\ rw[num_of_bytes_def, EXP]
QED

Theorem num_of_bytes_DIV_EXP_MOD:
  ∀bs j.
  (num_of_bytes bs DIV (256 ** j)) MOD 256 =
  if j < LENGTH bs then w2n (EL j bs) else 0
Proof
  Induct \\ simp[num_of_bytes_def]
  \\ qx_gen_tac `b` \\ Cases \\ gvs[]
  \\ `w2n b < 256`
  by (qspec_then`b`mp_tac w2n_lt \\ rw[dimword_def])
  \\ simp[EXP]
  \\ qmatch_goalsub_abbrev_tac`(c * a + bb)`
  \\ qspecl_then[`c`,`c ** n`]mp_tac(GSYM DIV_DIV_DIV_MULT)
  \\ impl_tac >- rw[Abbr`c`]
  \\ simp[] \\ disch_then kall_tac
  \\ `(bb + a * c) DIV c = a` by (
    qspecl_then[`c`,`bb`]mp_tac DIV_MULT
    \\ simp[] \\ disch_then(qspec_then`a`mp_tac) \\ rw[])
  \\ rw[]
QED

(* first_byte_at k j a bs finds the first byte in bs that lands at position j
   when bytes are written starting at address a, with k byte positions (wrapping). *)
Definition first_byte_at_def:
  first_byte_at k j a [] = (0w:word8) /\
  first_byte_at k j a (b::bs) =
    if w2n a MOD k = j then b else first_byte_at k j (a + 1w) bs
End

(* Connecting get_byte and word_of_bytes for little-endian *)
Theorem get_byte_word_of_bytes_le:
  ∀bs j a.
  8 <= dimindex(:'a) /\ j < dimindex(:'a) DIV 8 ==>
  get_byte (n2w j) (word_of_bytes F a bs : 'a word) F =
    first_byte_at (dimindex(:'a) DIV 8) j a bs
Proof
  Induct \\ rw[]
  >- rw[word_of_bytes_def, first_byte_at_def, get_byte_def]
  \\ rw[word_of_bytes_def]
  \\ Cases_on`j = w2n a MOD (dimindex (:'a) DIV 8)`
  >- (
    simp[first_byte_at_def] \\ gvs[]
    \\ qmatch_goalsub_abbrev_tac`get_byte a'`
    \\ qmatch_goalsub_abbrev_tac`set_byte a h w`
    \\ `set_byte a h w F = set_byte a' h w F`
    by ( irule set_byte_change_a \\ gvs[Abbr`a'`]
         \\ qmatch_goalsub_abbrev_tac`x = _`
         \\ qmatch_goalsub_abbrev_tac`x MOD k`
         \\ `x < k` by gvs[Abbr`k`,dimindex_lt_dimword,X_LT_DIV]
         \\ simp[LESS_MOD] )
    \\ rw[get_byte_set_byte] )
  \\ rw[first_byte_at_def]
  \\ reverse $ Cases_on`16 ≤ dimindex (:'a)`
  >- (
    gvs[X_LT_DIV] \\ Cases_on`j` \\ gvs[]
    \\ `1 ≤ dimindex (:'a) DIV 8` by gvs[X_LE_DIV]
    \\ `dimindex (:'a) DIV 8 ≤ 1` by gvs[DIV_LE_X]
    \\ `dimindex (:'a) DIV 8 = 1` by gvs[]
    \\ gvs[X_LT_DIV] )
  \\ DEP_REWRITE_TAC[get_byte_set_byte_irrelevant]
  \\ simp[]
  \\ gvs[LESS_MOD, X_LT_DIV, dimindex_lt_dimword]
QED

(* Helper lemma: first_byte_at with offset starting address.
   This generalizes first_byte_at_0w to handle starting at n2w m instead of 0w. *)
Theorem first_byte_at_offset:
  ∀bs m k j.
  0 < k /\ j < k /\ m < k /\ m <= j /\ k <= dimword(:'a) ==>
  first_byte_at k j (n2w m : 'a word) bs =
  if j - m < LENGTH bs then EL (j - m) bs else 0w
Proof
  Induct
  >- rw[first_byte_at_def]
  \\ simp[first_byte_at_def]
  \\ rpt gen_tac \\ strip_tac
  \\ IF_CASES_TAC
  >- rw[]
  \\ Cases_on`m < j` \\ gvs[]
  \\ first_x_assum(qspec_then`m + 1`mp_tac)
  \\ simp[word_add_n2w]
  \\ rw[EL_CONS, PRE_SUB1]
  \\ gvs[ADD1]
QED

(* Evaluating first_byte_at at starting index 0w.
   Immediate corollary of first_byte_at_offset with m = 0. *)
Theorem first_byte_at_0w:
  0 < k /\ j < k /\ k <= dimword(:'a) ==>
  first_byte_at k j (0w:'a word) bs = if j < LENGTH bs then EL j bs else 0w
Proof
  rw[]
  \\ qspecl_then [`bs`, `0`] mp_tac first_byte_at_offset
  \\ simp[]
QED

(* Connecting get_byte and word_of_bytes for big-endian.
   Note: both get_byte and set_byte with big-endian flag T access byte_index 8*(k-1-j)
   for address n2w j, so they operate on the same byte position. Therefore the
   first_byte_at lookup uses j directly, same as the little-endian case. *)
Theorem get_byte_word_of_bytes_be:
  ∀bs j a.
  8 <= dimindex(:'a) /\ j < dimindex(:'a) DIV 8 ==>
  get_byte (n2w j) (word_of_bytes T a bs : 'a word) T =
    first_byte_at (dimindex(:'a) DIV 8) j a bs
Proof
  Induct \\ rw[]
  >- rw[word_of_bytes_def, first_byte_at_def, get_byte_def]
  \\ rw[word_of_bytes_def]
  \\ Cases_on `j = w2n a MOD (dimindex (:'a) DIV 8)`
  >- (
    simp[first_byte_at_def] \\ gvs[]
    \\ qmatch_goalsub_abbrev_tac `get_byte a'`
    \\ qmatch_goalsub_abbrev_tac `set_byte a h w`
    \\ `set_byte a h w T = set_byte a' h w T`
    by ( irule set_byte_change_a \\ gvs[Abbr`a'`]
         \\ qmatch_goalsub_abbrev_tac `x = _`
         \\ qmatch_goalsub_abbrev_tac `x MOD k`
         \\ `x < k` by gvs[Abbr`k`, dimindex_lt_dimword, X_LT_DIV]
         \\ simp[LESS_MOD] )
    \\ rw[get_byte_set_byte] )
  \\ rw[first_byte_at_def]
  \\ reverse $ Cases_on `16 ≤ dimindex (:'a)`
  >- (
    gvs[X_LT_DIV] \\ Cases_on `j` \\ gvs[]
    \\ `1 ≤ dimindex (:'a) DIV 8` by gvs[X_LE_DIV]
    \\ `dimindex (:'a) DIV 8 ≤ 1` by gvs[DIV_LE_X]
    \\ `dimindex (:'a) DIV 8 = 1` by gvs[]
    \\ gvs[X_LT_DIV] )
  \\ DEP_REWRITE_TAC[get_byte_set_byte_irrelevant]
  \\ simp[]
  \\ gvs[LESS_MOD, X_LT_DIV, dimindex_lt_dimword]
QED

Theorem word_to_bytes_aux_word_of_bytes:
  LENGTH bs <= dimindex(:'a) DIV 8 ==>
  word_to_bytes_aux (LENGTH bs) (word_of_bytes be (0w:'a word) bs) be = bs
Proof
  rw[listTheory.LIST_EQ_REWRITE] >>
  `x < dimindex(:'a) DIV 8` by decide_tac >>
  `8 <= dimindex(:'a)` by gvs[X_LT_DIV] >>
  `dimindex(:'a) DIV 8 <= dimword(:'a)`
    by simp[DIV_LE_X, dimindex_lt_dimword, LESS_IMP_LESS_OR_EQ] >>
  Cases_on `be` >>
  simp[EL_word_to_bytes_aux, get_byte_word_of_bytes_le,
       get_byte_word_of_bytes_be, first_byte_at_0w, X_LT_DIV]
QED

Theorem word_to_bytes_word_of_bytes:
  LENGTH bs = dimindex(:'a) DIV 8 ==>
  word_to_bytes (word_of_bytes be (0w:'a word) bs) be = bs
Proof
  strip_tac >>
  `LENGTH bs <= dimindex(:'a) DIV 8` by simp[] >>
  drule word_to_bytes_aux_word_of_bytes >>
  simp[word_to_bytes_def]
QED

Theorem word_of_bytes_11:
  LENGTH bs = LENGTH cs /\ LENGTH bs <= dimindex(:'a) DIV 8 ==>
  (word_of_bytes be (0w:'a word) bs = word_of_bytes be 0w cs <=> bs = cs)
Proof
  strip_tac >> eq_tac >- metis_tac[word_to_bytes_aux_word_of_bytes] >>
  simp[]
QED

(* get_byte extracts the right byte from a word (little-endian) *)
Theorem get_byte_n2w_le:
  8 <= dimindex(:'a) /\ i < dimindex(:'a) DIV 8 ==>
  get_byte (n2w i : 'a word) w F = n2w ((w2n w) DIV (256 ** i))
Proof
  rw[get_byte_def, byte_index_def]
  \\ gvs[LESS_MOD, dimindex_lt_dimword, X_LT_DIV]
  \\ rw[w2w_def, w2n_lsr, EXP_EXP_MULT]
QED

(* get_byte extracts the right byte from a word (big-endian) *)
Theorem get_byte_n2w_be:
  8 <= dimindex(:'a) /\ i < dimindex(:'a) DIV 8 ==>
  get_byte (n2w i : 'a word) w T =
    n2w ((w2n w) DIV (256 ** (dimindex(:'a) DIV 8 - 1 - i)))
Proof
  rw[get_byte_def, byte_index_def]
  \\ gvs[LESS_MOD, dimindex_lt_dimword, X_LT_DIV]
  \\ rw[w2w_def, w2n_lsr, EXP_EXP_MULT]
QED

(* Two words are equal if all their bytes are equal.
   Requires dimindex divisible by 8 so that bytes cover all bits. *)
Theorem word_eq_of_get_byte:
  8 <= dimindex(:'a) /\ divides 8 (dimindex(:'a)) ==>
  ((!j. j < dimindex(:'a) DIV 8 ==> get_byte (n2w j) w1 be = get_byte (n2w j) w2 be) ==>
   (w1:'a word) = w2)
Proof
  simp[GSYM WORD_EQ, word_bit_def]
  \\ ntac 2 strip_tac
  \\ qx_gen_tac`i` \\ strip_tac
  \\ qspec_then`8`mp_tac DIVISION
  \\ impl_tac >- rw[]
  \\ disch_then(qspec_then`i`strip_assume_tac)
  \\ `i DIV 8 < dimindex(:'a) DIV 8` by (
    gvs[X_LT_DIV,DIV_LT_X,MULT_DIV]
    \\ gvs[dividesTheory.DIV_MULT_EQ] )
  \\ `dimindex(:'a) DIV 8 - 1 - i DIV 8 < dimindex(:'a) DIV 8`
  by ( gvs[X_LT_DIV] \\ Cases_on`i DIV 8 = 0` \\ gvs[] \\ rw[X_LT_DIV] )
  \\ first_assum drule
  \\ pop_assum kall_tac
  \\ first_x_assum drule
  \\ disch_then drule \\ strip_tac
  \\ disch_then drule \\ strip_tac
  \\ qmatch_asmsub_abbrev_tac`j * 8 + r`
  \\ `r < 8` by rw[Abbr`r`]
  \\ Cases_on`be=F`
  >- (
    qpat_x_assum`get_byte (n2w j) _ _ ' _ = _`mp_tac
    \\ simp[get_byte_def, byte_index_def]
    \\ gvs[LESS_MOD, dimindex_lt_dimword]
    \\ simp[w2w, word_lsr_def]
    \\ srw_tac[wordsLib.WORD_BIT_EQ_ss][] )
  \\ gvs[]
  \\ qpat_x_assum`_ <=> _`mp_tac
  \\ qmatch_goalsub_abbrev_tac`k - _`
  \\ `k - 1 - j < k` by gvs[]
  \\ `k - 1 - j < dimword(:'a)` by gvs[Abbr`k`,DIV_LT_X,dimindex_lt_dimword]
  \\ `w2n(n2w(k - 1 - j)) = k - 1 - j` by simp[]
  \\ simp[get_byte_def, byte_index_def, word_lsr_def, w2w]
  \\ srw_tac[wordsLib.WORD_BIT_EQ_ss][]
QED

Definition word_of_bytes_le_def:
  word_of_bytes_le = word_of_bytes F 0w
End

Definition word_of_bytes_be_def:
  word_of_bytes_be = word_of_bytes T 0w
End

Definition word_to_bytes_le_def:
  word_to_bytes_le w = word_to_bytes w F
End

Definition word_to_bytes_be_def:
  word_to_bytes_be w = word_to_bytes w T
End
