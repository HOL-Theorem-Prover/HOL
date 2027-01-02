open HolKernel Parse boolLib bossLib testutils arm8Theory

(* Independent A64 encodings and counts for zero, one and all ones. *)
val cases =
  [("clz w0, w1", "5AC01020", ``Data (CountLeading@32 (0w,T,1w,0w))``,
    [32,31,0]),
   ("cls w0, w1", "5AC01420", ``Data (CountLeading@32 (0w,F,1w,0w))``,
    [31,30,31]),
   ("clz x0, x1", "DAC01020", ``Data (CountLeading@64 (1w,T,1w,0w))``,
    [64,63,0]),
   ("cls x0, x1", "DAC01420", ``Data (CountLeading@64 (1w,F,1w,0w))``,
    [63,62,63])]

val eval = SIMP_CONV
  (srw_ss() ++ wordsLib.WORD_ss ++ boolSimps.LET_ss ++
   bitstringLib.v2w_n2w_ss)
  [Decode_def, boolify32_n2w, Encode_def, e_data_def, Run_def,
   dfn'CountLeading_def, X_def, write'X_def, CountLeadingZeroBits_def,
   CountLeadingSignBits_def, HighestSetBit_def] THENC EVAL

val inputs = [``0w:word64``, ``1w:word64``, ``-1w:word64``]

val failures = ref 0
val () = diemode := Remember failures

fun check (name, code, instr, counts) =
  let
    val opcode = Term [QUOTE ("0x" ^ code ^ "w:word32")]
    fun run (input, count) =
      convtest (name ^ " on " ^ term_to_string input, eval,
                ``(Run (Decode ^opcode)
                    ((ARB:arm8_state) with REG := (1w =+ ^input) (K 0w)))
                    .REG 0w``,
                wordsSyntax.mk_wordii (count,64))
  in
    convtest (name ^ " decode", eval, ``Decode ^opcode``, instr);
    convtest (name ^ " encode", eval, ``Encode ^instr``, ``ARM8 ^opcode``);
    ListPair.appEq run (inputs, counts);
    tprint (name ^ " assembly");
    if arm8AssemblerLib.arm8_code [QUOTE name] = [code]
    then OK () else die "Wrong opcode";
    tprint (name ^ " disassembly");
    if arm8.diss code = name then OK () else die "Wrong mnemonic"
  end

val () = List.app check cases
val () = exit_count0 failures
