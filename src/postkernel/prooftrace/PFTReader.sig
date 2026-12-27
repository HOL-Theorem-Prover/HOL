signature PFTReader = sig

  (* Format-level handler: commands common to all rulesets *)
  type format_handler = {
    (* Type commands *)
    tyvar     : int * string -> unit,
    tyop      : int * string * int list -> unit,
    (* Term commands *)
    var       : int * string * int -> unit,
    const     : int * string * int -> unit,
    comb      : int * int * int -> unit,
    abs       : int * int * int -> unit,
    (* Kernel commands *)
    new_const : string * int -> unit,
    new_type  : string * int -> unit,
    axiom     : int * int * string option -> unit,
    (* Control commands *)
    save      : string * int -> unit,
    load      : int * string -> unit,
    del       : string * int -> unit,
    del_range : string * int * int -> unit
  }

  (* Ruleset-specific command dispatcher: called with (opcode, reader).
     The reader functions allow the dispatcher to consume arguments
     from the stream. *)
  type stream_reader = {
    readVarint : unit -> int,
    readString : unit -> string,
    readVarintList : unit -> int list,
    readVarintPairs : unit -> (int * int) list,
    readStringVarintPairs : unit -> (string * int) list,
    readStringList : unit -> string list
  }

  type ruleset_handler = int -> stream_reader -> unit

  (* Decode the arguments of a ruleset command whose opcode has already been
     consumed. If desc.results is non-empty, the result-id varint must also
     already have been consumed; if desc.results is empty, there is no result
     varint. Returns one arg_val per entry of desc.args in the same order. *)
  val read_raw_args : PFTOpcodes.opcode_desc -> stream_reader
                      -> PFTOpcodes.arg_val list

  (* Read a PFT file, calling handler functions for each command.
     Format-level commands are dispatched via format_handler.
     Ruleset-specific opcodes (0x10-0x4F) are dispatched via
     ruleset_handler.
     Returns the header info and footer (namespace array bounds).
     All reader entry points require binary = true. *)
  val read : {file: string, binary: bool,
              format_handler: format_handler,
              ruleset_handler: ruleset_handler}
             -> {version: string, ruleset: string,
                 n_ty: int, n_tm: int, n_th: int}

  (* Inspect an immutable input once, then reuse its header/footer across
     passes. No stream stays open. The file must remain unchanged while this
     handle is used. read_input still decodes all command bytes. *)
  type input
  val inspect : {file: string, binary: bool} -> input
  val command_size : input -> int
  (* Read (offset, length) relative to the command area during the callback. *)
  val with_commands : input -> ((int * int -> Word8Vector.vector) -> 'a) -> 'a
  val input_info : input -> {version: string, ruleset: string,
                              n_ty: int, n_tm: int, n_th: int}
  val read_input : {input: input, format_handler: format_handler,
                    ruleset_handler: ruleset_handler}
                   -> {version: string, ruleset: string,
                       n_ty: int, n_tm: int, n_th: int}

  (* Read just the limits (namespace array bounds) from a PFT file
     without processing commands. Useful for pre-allocating arrays
     before a full read. Seeks to the footer. *)
  val read_limits : {file: string, binary: bool}
                    -> {n_ty: int, n_tm: int, n_th: int}

  (* Read just the header (version and ruleset) from a PFT file
     without processing commands. *)
  val read_header : {file: string, binary: bool}
                    -> {version: string, ruleset: string}

  (* Construct a ruleset_handler for the HOL4 ruleset *)
  structure HOL4 : sig
    type handler = {
      refl          : int * int -> unit,
      alpha         : int * int * int -> unit,
      beta_conv     : int * int -> unit,
      sym           : int * int -> unit,
      trans         : int * int * int -> unit,
      eq_mp         : int * int * int -> unit,
      mk_comb       : int * int * int -> unit,
      abs_thm       : int * int * int -> unit,
      ap_term       : int * int * int -> unit,
      ap_thm        : int * int * int -> unit,
      beta_thm      : int * int -> unit,
      mk_comb_thm   : int * int * int * int -> unit,
      mk_abs_thm    : int * int * int -> unit,
      assume        : int * int -> unit,
      mp            : int * int * int -> unit,
      disch         : int * int * int -> unit,
      not_intro     : int * int -> unit,
      not_elim      : int * int -> unit,
      ccontr        : int * int * int -> unit,
      deductAntisym : int * int * int -> unit,
      conj          : int * int * int -> unit,
      conjunct1     : int * int -> unit,
      conjunct2     : int * int -> unit,
      disj1         : int * int * int -> unit,
      disj2         : int * int * int -> unit,
      disj_cases    : int * int * int * int -> unit,
      gen           : int * int * int -> unit,
      spec          : int * int * int -> unit,
      specialize    : int * int * int -> unit,
      genl          : int * int * int list -> unit,
      exists        : int * int * int * int -> unit,
      choose        : int * int * int * int -> unit,
      absl          : int * int * int list -> unit,
      gen_abs       : int * int * int * int list -> unit,
      inst          : int * int * (int * int) list -> unit,
      inst_type     : int * int * (int * int) list -> unit,
      subst         : int * int * int * (int * int) list -> unit,
      eq_imp_rule1  : int * int -> unit,
      eq_imp_rule2  : int * int -> unit,
      def_tyop      : int * int * string -> unit,
      def_spec      : int * int * string list -> unit,
      def_spec_gen  : int * int * string list -> unit,
      compute_init  : int * int
                      * (string * int) list * (string * int) list -> unit,
      compute       : int * int * int list -> unit
    }

    val make_handler : handler -> ruleset_handler
  end

end
