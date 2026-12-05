(* HolRefute by example, 13: machine words. *)

Theory refuteExample13
Ancestors
  words
Libs
  Refute wordsLib

(* A word of concrete width is a native carrier for the model finder:
   k atoms stand for the k values nearest 0 and the goal's literals, k
   growing up to the exact 2^w where that fits.  Every operation wraps
   as on the full width.  Counterexamples are reported in the surface
   literal form. *)

Theorem incrementing_a_word_never_reaches_zero:
  (w : word3) + 1w <> 0w
Proof
  MODEL_REFUTE_TAC >> cheat
QED

Theorem multiplication_by_two_never_wraps:
  (w : word3) * 2w <> 0w
Proof
  MODEL_REFUTE_TAC >> cheat
QED

(* The signed and unsigned orders differ once the sign bit is set. *)

Theorem every_word_is_at_least_zero:
  (0w : word3) <= w
Proof
  MODEL_REFUTE_TAC >> cheat
QED

(* A shift counts in [num], not in the word, so a shift goal also asks
   the search to size the [num] carrier. *)

Theorem shifting_left_never_gives_zero:
  (w : word3) << 1 <> 0w
Proof
  MODEL_REFUTE_TAC >> cheat
QED

(* A width left as a type variable is instantiated to small numeral
   widths, so a width-polymorphic conjecture is refuted at a concrete
   one.  This needs no model finder: the instantiated goal is
   executable. *)

Theorem incrementing_a_word_of_any_width_never_reaches_zero:
  (w : 'a word) + 1w <> 0w
Proof
  REFUTE_TAC >> cheat
QED

(* Not every conjecture is false.  Only the exact carrier of 8 values
   covers every word of this width, so only a search over it can say
   that no counterexample exists, leaving the goal for an actual proof. *)

Theorem addition_commutes:
  !w v : word3. w + v = v + w
Proof
  MODEL_REFUTE_TAC >>
  blastLib.BBLAST_TAC
QED

(* Operations that change a word's width, pick
   bits out of it or move them are encoded too, each from a table over
   the carrier's values.  An operation with no table is an unknown
   value, and the search names it, so an inconclusive report is never
   evidence that the conjecture holds. *)

Theorem widening_a_word_always_gives_zero:
  w2w (w : word3) = (0w : word4)
Proof
  MODEL_REFUTE_TAC >> cheat
QED
