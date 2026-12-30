open HolKernel boolLib testutils bossLib binary_ieeeLib

val _ = new_theory "scratch"

local open fp64Syntax in end
open fp16Syntax

val _ = tprint "mk_fp_isZero(16) has correct rator"
val _ = require_msg (check_result (same_const “machine_ieee$fp16_isZero”))
                    term_to_string
                    (rator o fp16Syntax.mk_fp_isZero) (mk_var("x", “:word16”))

val f14 =
  “<| Sign := 0w; Exponent := 130w; Significand := 0x600000w |> : (23,8)float”
val f3 =
  “<| Sign := 0w; Exponent := 128w; Significand := 0x400000w |> : (23,8)float”
val f6 =
  “<| Sign := 0w; Exponent := 129w; Significand := 0x400000w |> : (23,8)float”

(* The checks below use the rules of a script that lists only these *)
val _ = DeclaredTables.set_from_declarations
          ["machine_ieee"] ["binary_ieeeLib"]

val _ = tprint "float_add 14 + 3"
val _ = require_msg (check_result (aconv “17r”))
                    term_to_string
                    (rhs o concl o EVAL)
                    “float_to_real $ SND $ float_add roundTiesToEven ^f14 ^f3”

val _ = tprint "float_add 14 + -3"
val _ = require_msg (check_result (aconv “11r”))
                    term_to_string
                    (rhs o concl o EVAL)
                    “float_to_real $ SND $
                       float_add roundTiesToEven ^f14 (float_negate ^f3)”

val _ = tprint "fma 14 * 3 + 6"
val _ = require_msg (check_result (aconv “48r”))
                    term_to_string
                    (rhs o concl o EVAL)
                    “float_to_real $ SND $
                       float_mul_add roundTiesToEven ^f14 ^f3 ^f6”

val _ = tprint "float_value_CONV evaluates a ground float_value"
val _ = require_msg (check_result (aconv “Float 14r : float_value”))
                    term_to_string
                    (rhs o concl o float_value_CONV)
                    “float_value ^f14”

(* IBM's FPgen has: b32*+ =0 i +1.000000P-126 -1.2801D9P-113 -Zero -> -Zero xu
    -- via Michael Roe on https://github.com/HOL-Theorem-Prover/HOL/issues/1011
*)
val fma1 = “<| Sign := 0w; Exponent := 1w; Significand := 0w |> : (23,8)float”
val fma2 =
  “<| Sign := 1w; Exponent := 14w; Significand := 0x2801d9w |> : (23,8)float”
val fma3 =
  “<| Sign := 1w; Exponent := 0w; Significand := 0x0w |> : (23,8)float”;
val neg0 = fma3

val _ = tprint "fma signedness of zeroes (1)"
val _ = require_msg (check_result (aconv neg0)) term_to_string
                    (rhs o concl o EVAL)
                    “SND $ float_mul_add roundTiesToEven ^fma1 ^fma2 ^fma3”;

(* Conversions keep the sign of a zero; an integer zero converts to +0 *)
val pos0 =
  “<| Sign := 0w; Exponent := 0w; Significand := 0w |> : (23,8)float”
val neg0_64 =
  “<| Sign := 1w; Exponent := 0w; Significand := 0w |> : (52,11)float”
val _ = List.app convtest [
  ("fp32_to_fp64 of -0", EVAL,
   “fp64_to_float (fp32_to_fp64 0x80000000w)”, neg0_64),
  ("fp64_to_fp32 roundTiesToEven of -0", EVAL,
   “fp32_to_float (fp64_to_fp32 roundTiesToEven 0x8000000000000000w)”, neg0),
  ("fp64_to_fp32 roundTowardNegative of +0", EVAL,
   “fp32_to_float (fp64_to_fp32 roundTowardNegative 0w)”, pos0),
  ("fp64_to_fp32_with_flags of -0 raises no flags", EVAL,
   “FST (fp64_to_fp32_with_flags roundTiesToEven 0x8000000000000000w) =
    clear_flags”, “T”),
  ("int_to_fp32 roundTowardNegative of 0", EVAL,
   “fp32_to_float (int_to_fp32 roundTowardNegative 0)”, pos0)];

(* A fused multiply-subtract result that rounds to zero has the sign of the
   exact result *)
val pos0_16 =
  “<| Sign := 0w; Exponent := 0w; Significand := 0w |> : (10,5)float”
val neg0_16 =
  “<| Sign := 1w; Exponent := 0w; Significand := 0w |> : (10,5)float”
val _ = List.app convtest [
  ("fp16_mul_sub roundTiesToEven of a tiny negative result", EVAL,
   “fp16_to_float (fp16_mul_sub roundTiesToEven 0x8001w 0x3400w 0w)”,
   neg0_16),
  ("fp16_mul_sub roundTowardZero of a tiny negative result", EVAL,
   “fp16_to_float (fp16_mul_sub roundTowardZero 0x8001w 0x3400w 0w)”,
   neg0_16),
  ("fp16_mul_sub roundTowardZero of a tiny positive result", EVAL,
   “fp16_to_float (fp16_mul_sub roundTowardZero 0x0001w 0x3400w 0w)”,
   pos0_16),
  ("fp16_mul_sub roundTiesToEven of 1 * 1 - 1", EVAL,
   “fp16_to_float (fp16_mul_sub roundTiesToEven 0x3C00w 0x3C00w 0x3C00w)”,
   pos0_16),
  ("float_mul_sub of infinity * 0 - 0 tags its NaN FP_MulSub", EVAL,
   “SND (float_mul_sub roundTiesToEven (float_plus_infinity (:10 # 5))
           POS0 POS0) =
    float_some_qnan
      (FP_MulSub roundTiesToEven (float_plus_infinity (:10 # 5)) POS0 POS0)”,
   “T”)];

(* The square root of a quiet NaN signals no exception, whatever its sign *)
val _ = List.app convtest [
  ("fp32_sqrt_with_flags of -qNaN raises no flags", EVAL,
   “FST (fp32_sqrt_with_flags roundTiesToEven 0xFFC00000w) = clear_flags”,
   “T”),
  ("fp32_sqrt_with_flags of -qNaN, roundTowardNegative", EVAL,
   “FST (fp32_sqrt_with_flags roundTowardNegative 0xFFFFFFFFw) =
    clear_flags”, “T”),
  ("fp64_sqrt_with_flags of -sNaN is invalid", EVAL,
   “FST (fp64_sqrt_with_flags roundTiesToEven 0xFFF0000000000001w) =
    invalidop_flags”, “T”),
  ("fp32_sqrt_with_flags of -1 is invalid", EVAL,
   “FST (fp32_sqrt_with_flags roundTiesToEven 0xBF800000w) =
    invalidop_flags”, “T”)];

(* roundToIntegral returns a quiet NaN for a signalling NaN, and its variant
   with flags signals the invalid exception *)
val rti_CONV =
  EVAL THENC PURE_REWRITE_CONV [binary_ieeeTheory.float_round_to_integral_def]
  THENC EVAL
val _ = List.app convtest [
  ("fp32_roundToIntegral of an sNaN is a quiet NaN", rti_CONV,
   “let r = fp32_roundToIntegral roundTiesToEven 0x7F800001w in
      fp32_isNan r /\ ~fp32_isSignallingNan r”, “T”),
  ("fp64_roundToIntegral of an sNaN is a quiet NaN", rti_CONV,
   “let r = fp64_roundToIntegral roundTowardPositive 0xFFF0000000000001w in
      fp64_isNan r /\ ~fp64_isSignallingNan r”, “T”),
  ("fp32_roundToIntegral of a quiet NaN returns it", rti_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTowardZero 0xFFC00001w)”,
   “<| Sign := 1w; Exponent := 255w; Significand := 0x400001w |>
      : (23,8)float”)];
val _ = List.app convtest [
  ("fp32_roundToIntegral_with_flags of an sNaN is invalid", EVAL,
   “FST (fp32_roundToIntegral_with_flags roundTiesToEven 0x7F800001w) =
    invalidop_flags”, “T”),
  ("fp32_roundToIntegral_with_flags of a qNaN raises no flags", EVAL,
   “FST (fp32_roundToIntegral_with_flags roundTiesToEven 0x7FC00000w) =
    clear_flags”, “T”),
  ("fp32_roundToIntegral_with_flags of 1.5 raises no flags", EVAL,
   “FST (fp32_roundToIntegral_with_flags roundTiesToEven 0x3FC00000w) =
    clear_flags”, “T”),
  ("fp32_roundToIntegral is SND of its variant with flags", EVAL,
   “SND (fp32_roundToIntegral_with_flags roundTiesToEven 0x3FC00000w) =
    fp32_roundToIntegral roundTiesToEven 0x3FC00000w”, “T”)];

(* Conversions of a NaN give a quiet NaN *)
val qnan_choice = prove (
  “float_is_nan (@fp: ('t, 'w) float.
                   float_is_nan fp /\ ~float_is_signalling fp) /\
   ~float_is_signalling (@fp: ('t, 'w) float.
                           float_is_nan fp /\ ~float_is_signalling fp)”,
  SELECT_ELIM_TAC >> metis_tac [binary_ieeeTheory.some_nan_properties])
val cvt_nan_CONV = EVAL THENC REWRITE_CONV [CONV_RULE EVAL qnan_choice]
val _ = List.app convtest [
  ("fp64_to_fp32 of an sNaN is a quiet NaN", cvt_nan_CONV,
   “let r = fp64_to_fp32 roundTiesToEven 0x7FF0000000000001w in
      fp32_isNan r /\ ~fp32_isSignallingNan r”, “T”),
  ("fp32_to_fp16 of an sNaN is a quiet NaN", cvt_nan_CONV,
   “let r = fp32_to_fp16 roundTowardNegative 0xFF800001w in
      fp16_isNan r /\ ~fp16_isSignallingNan r”, “T”),
  ("fp32_to_fp64 of a qNaN is a quiet NaN", cvt_nan_CONV,
   “let r = fp32_to_fp64 0xFFC00000w in
      fp64_isNan r /\ ~fp64_isSignallingNan r”, “T”),
  ("fp64_to_fp32_with_flags of an sNaN is invalid", EVAL,
   “FST (fp64_to_fp32_with_flags roundTiesToEven 0x7FF0000000000001w) =
    invalidop_flags”, “T”)];

(* A conversion that rounds a nonzero operand to zero keeps its sign *)
val _ = List.app convtest [
  ("fp64_to_fp32 roundTiesToEven of a tiny negative", EVAL,
   “fp32_to_float (fp64_to_fp32 roundTiesToEven 0x8000000000000001w)”, neg0),
  ("fp64_to_fp32 roundTowardZero of a tiny negative", EVAL,
   “fp32_to_float (fp64_to_fp32 roundTowardZero 0x8000000000000001w)”, neg0),
  ("fp64_to_fp32 roundTiesToEven of -2 pow -150", EVAL,
   “fp32_to_float (fp64_to_fp32 roundTiesToEven 0xB690000000000000w)”, neg0),
  ("fp32_to_fp16 roundTiesToEven of a tiny negative", EVAL,
   “fp16_to_float (fp32_to_fp16 roundTiesToEven 0x80000001w)”, neg0_16),
  ("fp64_to_fp32 roundTowardZero of a tiny positive", EVAL,
   “fp32_to_float (fp64_to_fp32 roundTowardZero 1w)”, pos0),
  ("fp64_to_fp32_with_flags of a tiny negative underflows", EVAL,
   “FST (fp64_to_fp32_with_flags roundTiesToEven 0x8000000000000001w) =
    clear_flags with <| Precision := T; Underflow_BeforeRounding := T;
                        Underflow_AfterRounding := T |>”, “T”)];

(* A zero result of roundToIntegral has the sign of the operand *)
local
  fun disch th = MP th (EQT_ELIM (EVAL (fst (dest_imp (concl th)))))
  val ir0 = CONJUNCTS binary_ieeeTheory.integral_round_zero
  fun ir0_CONV tm =
    EQT_INTRO (tryfind (fn th => disch (PART_MATCH (snd o dest_imp) th tm))
                 ir0)
in
  val rti0_CONV = rti_CONV THENC DEPTH_CONV ir0_CONV THENC EVAL
end
val _ = List.app convtest [
  ("fp32_roundToIntegral roundTiesToEven of -0", rti0_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTiesToEven 0x80000000w)”, neg0),
  ("fp32_roundToIntegral roundTowardZero of -0", rti0_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTowardZero 0x80000000w)”, neg0),
  ("fp32_roundToIntegral roundTowardPositive of -0", rti0_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTowardPositive 0x80000000w)”,
   neg0),
  ("fp32_roundToIntegral roundTowardNegative of -0", rti0_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTowardNegative 0x80000000w)”,
   neg0),
  ("fp32_roundToIntegral roundTowardNegative of +0", rti0_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTowardNegative 0w)”, pos0),
  ("fp32_roundToIntegral roundTiesToEven of -0.5", rti0_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTiesToEven 0xBF000000w)”, neg0),
  ("fp32_roundToIntegral roundTowardZero of -0.3", rti0_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTowardZero 0xBE99999Aw)”, neg0),
  ("fp32_roundToIntegral roundTowardPositive of -0.3", rti0_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTowardPositive 0xBE99999Aw)”,
   neg0),
  ("fp32_roundToIntegral roundTowardNegative of 0.3", rti0_CONV,
   “fp32_to_float (fp32_roundToIntegral roundTowardNegative 0x3E99999Aw)”,
   pos0),
  ("fp64_roundToIntegral roundTiesToEven of a tiny negative", rti0_CONV,
   “fp64_to_float (fp64_roundToIntegral roundTiesToEven 0x8000000000000001w)”,
   neg0_64)];
