(*  Title:      HolRefute/Refute_ModelFinder_Nut.sml
    Author:     Jasmin Blanchette, TU Muenchen
    Copyright   2008, 2009, 2010

Underlying terms ("nuts") for the HOL4 Refute model finder.

This is a port of Isabelle Nitpick's nitpick_nut.ML.  HOL4 sets are
functions, and HOL4 binders use named variables rather than de Bruijn terms.
The [nut] datatype and the op1/op2/op3 enumerations are unchanged; [cst]
gains the word and char operations, and the representation pass gains their
cases and the carrier-budget checks, alongside the divergences marked in the
code.
*)

structure Refute_ModelFinder_Nut :> Refute_ModelFinder_Nut = struct
  type hol_type = Type.hol_type
  type term = Term.term
  type context = Refute_ModelFinder_HOL.mf_context
  type scope = Refute_ModelFinder_Scope.scope
  type name_pool = Refute_ModelFinder_Peephole.name_pool
  type rep = Refute_ModelFinder_Rep.rep

  structure MFN = Refute_ModelFinder_Names
  structure MFH = Refute_ModelFinder_HOL
  structure MFA = Refute_ModelFinder_Assign
  structure MFS = Refute_ModelFinder_Scope
  structure MFR = Refute_ModelFinder_Rep
  structure MFP = Refute_ModelFinder_Peephole
  structure Util = Refute_ModelFinder_Util

  datatype cst =
    False | True | Num of int | Unknown | Unrep | Suc | Add |
    (* A [num] or [int] literal beyond ML's [int],
       which no carrier holds. *)
    Oversized |
    (* A word literal beyond ML's [int], looked up
       in its word carrier's values. *)
    WordValue of IntInf.int |
    Subtract | Multiply | Divide | Gcd | Lcm | Fracs | NormFrac |
    NatToInt | IntToNat |
    (* Word operations with no arithmetic reading.  [Add], [Subtract] and
       [Multiply] serve the modular ring at a word type, and the rest of the
       direct tier reduces to those. *)
    NatToWord | WordToNat | WordAnd | WordOr | WordXor |
    WordShl | WordShr | WordAsr |
    (* Negation and complement of a word, which
       an exact carrier reads as [0w - x] and [~1w - x]; and the table of a
       registry row: the operation of a row with no encoding of its own
       ([WordRow], by name), and its table, the row's name and the values
       each position's atoms stand for. *)
    WordNeg | WordNot | WordRow of string |
    WordTable of string * Refute_ModelFinder_Words.column list |
    (* The two morphisms of the [:char] carrier: the numbering that makes
       atom [j] denote [CHR j], and its inverse. *)
    NatToChar | CharToNat

  datatype op1 =
    Not | Finite | Converse | Closure | IsUnknown |
    SafeThe | First | Second | Cast | Definite | SoundDefinite

  (* [SignedLess] is the signed order at a value-list carrier *)
  datatype op2 =
    All | Exist | Or | And | Less | SignedLess | DefEq | DefCompat |
    DefWithin | Eq | ExactEq | Triad | Composition | Apply | Lambda

  datatype op3 = Let | If

  datatype nut =
    Cst of cst * hol_type * rep
  | Op1 of op1 * hol_type * rep * nut
  | Op2 of op2 * hol_type * rep * nut * nut
  | Op3 of op3 * hol_type * rep * nut * nut * nut
  | Tuple of hol_type * rep * nut list
  | Construct of nut list * hol_type * rep * nut list
  | BoundName of int * hol_type * rep * string
  | FreeName of string * hol_type * rep
  | ConstName of string * hol_type * rep
  | BoundRel of Refute_Forl.n_ary_index * hol_type * rep * string
  | FreeRel of Refute_Forl.n_ary_index * hol_type * rep * string
  | RelReg of int * hol_type * rep
  | FormulaReg of int * hol_type * rep

  exception NUT of string * nut list

  fun string_for_cst False = "False"
    | string_for_cst True = "True"
    | string_for_cst (Num value) = "Num " ^ Int.toString value
    | string_for_cst Unknown = "Unknown"
    | string_for_cst Unrep = "Unrep"
    | string_for_cst Oversized = "Oversized"
    | string_for_cst (WordValue value) = "WordValue " ^ IntInf.toString value
    | string_for_cst Suc = "Suc"
    | string_for_cst Add = "Add"
    | string_for_cst Subtract = "Subtract"
    | string_for_cst Multiply = "Multiply"
    | string_for_cst Divide = "Divide"
    | string_for_cst Gcd = "Gcd"
    | string_for_cst Lcm = "Lcm"
    | string_for_cst Fracs = "Fracs"
    | string_for_cst NormFrac = "NormFrac"
    | string_for_cst NatToInt = "NatToInt"
    | string_for_cst IntToNat = "IntToNat"
    | string_for_cst NatToWord = "NatToWord"
    | string_for_cst WordToNat = "WordToNat"
    | string_for_cst WordAnd = "WordAnd"
    | string_for_cst WordOr = "WordOr"
    | string_for_cst WordXor = "WordXor"
    | string_for_cst WordShl = "WordShl"
    | string_for_cst WordShr = "WordShr"
    | string_for_cst WordAsr = "WordAsr"
    | string_for_cst WordNeg = "WordNeg"
    | string_for_cst WordNot = "WordNot"
    | string_for_cst (WordRow name) = "WordRow " ^ name
    | string_for_cst (WordTable (name, columns)) =
        "WordTable " ^ name ^ " " ^
        String.concatWith " "
          (map (fn ({width, values} : Refute_ModelFinder_Words.column) =>
                  Int.toString width ^ "[" ^
                  String.concatWith "," (map IntInf.toString values) ^ "]")
             columns)
    | string_for_cst NatToChar = "NatToChar"
    | string_for_cst CharToNat = "CharToNat"

  fun string_for_op1 Not = "Not"
    | string_for_op1 Finite = "Finite"
    | string_for_op1 Converse = "Converse"
    | string_for_op1 Closure = "Closure"
    | string_for_op1 IsUnknown = "IsUnknown"
    | string_for_op1 SafeThe = "SafeThe"
    | string_for_op1 First = "First"
    | string_for_op1 Second = "Second"
    | string_for_op1 Cast = "Cast"
    | string_for_op1 Definite = "Definite"
    | string_for_op1 SoundDefinite = "SoundDefinite"

  fun string_for_op2 All = "All"
    | string_for_op2 Exist = "Exist"
    | string_for_op2 Or = "Or"
    | string_for_op2 And = "And"
    | string_for_op2 Less = "Less"
    | string_for_op2 SignedLess = "SignedLess"
    | string_for_op2 DefEq = "DefEq"
    | string_for_op2 DefCompat = "DefCompat"
    | string_for_op2 DefWithin = "DefWithin"
    | string_for_op2 Eq = "Eq"
    | string_for_op2 ExactEq = "ExactEq"
    | string_for_op2 Triad = "Triad"
    | string_for_op2 Composition = "Composition"
    | string_for_op2 Apply = "Apply"
    | string_for_op2 Lambda = "Lambda"

  fun string_for_op3 Let = "Let"
    | string_for_op3 If = "If"

  fun indent count = String.implode (List.tabulate (count, fn _ => #" "))

  fun basic_string_for_nut depth nut =
    let
      val prefix = if depth = 0 then "" else "\n" ^ indent (2 * depth)
      val sub = basic_string_for_nut (depth + 1)
      fun ty_string ty = Hol_pp.type_to_string ty
      fun rep_string representation = MFR.string_for_rep representation
      fun subs nuts = String.concat (map sub nuts)
    in
      prefix ^ "(" ^
      (case nut of
           Cst (constant, ty, representation) =>
             "Cst " ^ string_for_cst constant ^ " " ^ ty_string ty ^
             " " ^ rep_string representation
         | Op1 (operator, ty, representation, first) =>
             "Op1 " ^ string_for_op1 operator ^ " " ^ ty_string ty ^
             " " ^ rep_string representation ^ " " ^ sub first
         | Op2 (operator, ty, representation, first, second) =>
             "Op2 " ^ string_for_op2 operator ^ " " ^ ty_string ty ^
             " " ^ rep_string representation ^ " " ^ sub first ^
             " " ^ sub second
         | Op3 (operator, ty, representation, first, second, third) =>
             "Op3 " ^ string_for_op3 operator ^ " " ^ ty_string ty ^
             " " ^ rep_string representation ^ " " ^ sub first ^
             " " ^ sub second ^ " " ^ sub third
         | Tuple (ty, representation, nuts) =>
             "Tuple " ^ ty_string ty ^ " " ^ rep_string representation ^
             subs nuts
         | Construct (selectors, ty, representation, arguments) =>
             "Construct " ^ subs selectors ^ " " ^ ty_string ty ^ " " ^
             rep_string representation ^ " " ^ subs arguments
         | BoundName (index, ty, representation, nickname) =>
             "BoundName " ^ Int.toString index ^ " " ^ ty_string ty ^
             " " ^ rep_string representation ^ " " ^ nickname
         | FreeName (name, ty, representation) =>
             "FreeName " ^ name ^ " " ^ ty_string ty ^ " " ^
             rep_string representation
         | ConstName (name, ty, representation) =>
             "ConstName " ^ name ^ " " ^ ty_string ty ^ " " ^
             rep_string representation
         | BoundRel ((arity, index), ty, representation, nickname) =>
             "BoundRel " ^ Int.toString arity ^ "." ^
             Int.toString index ^ " " ^ ty_string ty ^ " " ^
             rep_string representation ^ " " ^ nickname
         | FreeRel ((arity, index), ty, representation, nickname) =>
             "FreeRel " ^ Int.toString arity ^ "." ^ Int.toString index ^
             " " ^ ty_string ty ^ " " ^ rep_string representation ^
             " " ^ nickname
         | RelReg (index, ty, representation) =>
             "RelReg " ^ Int.toString index ^ " " ^ ty_string ty ^ " " ^
             rep_string representation
         | FormulaReg (index, ty, representation) =>
             "FormulaReg " ^ Int.toString index ^ " " ^ ty_string ty ^
             " " ^ rep_string representation) ^ ")"
    end

  val string_for_nut = basic_string_for_nut 0

  fun inline_nut (Op1 _) = false
    | inline_nut (Op2 _) = false
    | inline_nut (Op3 _) = false
    | inline_nut (Tuple (_, _, nuts)) = List.all inline_nut nuts
    | inline_nut _ = true

  fun type_of (Cst (_, ty, _)) = ty
    | type_of (Op1 (_, ty, _, _)) = ty
    | type_of (Op2 (_, ty, _, _, _)) = ty
    | type_of (Op3 (_, ty, _, _, _, _)) = ty
    | type_of (Tuple (ty, _, _)) = ty
    | type_of (Construct (_, ty, _, _)) = ty
    | type_of (BoundName (_, ty, _, _)) = ty
    | type_of (FreeName (_, ty, _)) = ty
    | type_of (ConstName (_, ty, _)) = ty
    | type_of (BoundRel (_, ty, _, _)) = ty
    | type_of (FreeRel (_, ty, _, _)) = ty
    | type_of (RelReg (_, ty, _)) = ty
    | type_of (FormulaReg (_, ty, _)) = ty

  fun rep_of (Cst (_, _, representation)) = representation
    | rep_of (Op1 (_, _, representation, _)) = representation
    | rep_of (Op2 (_, _, representation, _, _)) = representation
    | rep_of (Op3 (_, _, representation, _, _, _)) = representation
    | rep_of (Tuple (_, representation, _)) = representation
    | rep_of (Construct (_, _, representation, _)) = representation
    | rep_of (BoundName (_, _, representation, _)) = representation
    | rep_of (FreeName (_, _, representation)) = representation
    | rep_of (ConstName (_, _, representation)) = representation
    | rep_of (BoundRel (_, _, representation, _)) = representation
    | rep_of (FreeRel (_, _, representation, _)) = representation
    | rep_of (RelReg (_, _, representation)) = representation
    | rep_of (FormulaReg (_, _, representation)) = representation

  fun nickname_of (BoundName (_, _, _, nickname)) = nickname
    | nickname_of (FreeName (name, _, _)) = name
    | nickname_of (ConstName (name, _, _)) = name
    | nickname_of (BoundRel (_, _, _, nickname)) = nickname
    | nickname_of (FreeRel (_, _, _, nickname)) = nickname
    | nickname_of nut = raise NUT
        ("Refute_ModelFinder_Nut.nickname_of", [nut])

  fun is_skolem_name nut = MFN.is_skolem_name (nickname_of nut)
    handle NUT _ => false

  fun is_Cst constant (Cst (other, _, _)) = constant = other
    | is_Cst _ _ = false

  fun fold_nut f nut accumulator =
    case nut of
        Op1 (_, _, _, first) => fold_nut f first accumulator
      | Op2 (_, _, _, first, second) =>
          fold_nut f second (fold_nut f first accumulator)
      | Op3 (_, _, _, first, second, third) =>
          fold_nut f third
            (fold_nut f second (fold_nut f first accumulator))
      | Tuple (_, _, nuts) =>
          List.foldl (fn (item, result) => fold_nut f item result)
            accumulator nuts
      | Construct (selectors, _, _, arguments) =>
          List.foldl (fn (item, result) => fold_nut f item result)
            (List.foldl (fn (item, result) => fold_nut f item result)
               accumulator arguments) selectors
      | _ => f nut accumulator

  (* Like [fold_nut] with a test, in the same
     order, but it stops at the first leaf that passes. *)
  fun exists_leaf p nut =
    case nut of
        Op1 (_, _, _, first) => exists_leaf p first
      | Op2 (_, _, _, first, second) =>
          exists_leaf p first orelse exists_leaf p second
      | Op3 (_, _, _, first, second, third) =>
          exists_leaf p first orelse exists_leaf p second orelse
          exists_leaf p third
      | Tuple (_, _, nuts) => List.exists (exists_leaf p) nuts
      | Construct (selectors, _, _, arguments) =>
          List.exists (exists_leaf p) arguments orelse
          List.exists (exists_leaf p) selectors
      | _ => p nut

  fun map_nut f nut =
    case nut of
        Op1 (operator, ty, representation, first) =>
          Op1 (operator, ty, representation, map_nut f first)
      | Op2 (operator, ty, representation, first, second) =>
          Op2 (operator, ty, representation,
            map_nut f first, map_nut f second)
      | Op3 (operator, ty, representation, first, second, third) =>
          Op3 (operator, ty, representation, map_nut f first,
            map_nut f second, map_nut f third)
      | Tuple (ty, representation, nuts) =>
          Tuple (ty, representation, map (map_nut f) nuts)
      | Construct (selectors, ty, representation, arguments) =>
          Construct (map (map_nut f) selectors, ty, representation,
            map (map_nut f) arguments)
      | _ => f nut

  fun name_ord (BoundName (left, _, _, _),
                BoundName (right, _, _, _)) = Int.compare (left, right)
    | name_ord (BoundName _, _) = LESS
    | name_ord (_, BoundName _) = GREATER
    | name_ord (FreeName (left, left_ty, _),
                FreeName (right, right_ty, _)) =
        (case String.compare (left, right) of
             EQUAL => Type.compare (left_ty, right_ty)
           | order => order)
    | name_ord (FreeName _, _) = LESS
    | name_ord (_, FreeName _) = GREATER
    | name_ord (ConstName (left, left_ty, _),
                ConstName (right, right_ty, _)) =
        (case String.compare (left, right) of
             EQUAL => Type.compare (left_ty, right_ty)
           | order => order)
    | name_ord (left, right) = raise NUT
        ("Refute_ModelFinder_Nut.name_ord", [left, right])

  structure NameTable = Table(
    type key = nut
    val ord = name_ord
    val pp = HOLPP.add_string o string_for_nut)

  fun num_occurrences_in_nut needle stack =
    fold_nut (fn nut => fn count =>
      if nut = needle then count + 1 else count) stack 0

  fun is_subnut_of needle stack = num_occurrences_in_nut needle stack <> 0

  fun substitute_in_nut needle replacement =
    map_nut (fn nut => if nut = needle then replacement else nut)

  fun add_free_and_const_names nut (frees, constants) =
    fold_nut (fn item => fn (fs, cs) =>
      case item of
          FreeName _ => (Lib.insert item fs, cs)
        | ConstName _ => (fs, Lib.insert item cs)
        | _ => (fs, cs)) nut (frees, constants)

  fun modify_name_rep (BoundName (index, ty, _, nickname)) representation =
        BoundName (index, ty, representation, nickname)
    | modify_name_rep (FreeName (name, ty, _)) representation =
        FreeName (name, ty, representation)
    | modify_name_rep (ConstName (name, ty, _)) representation =
        ConstName (name, ty, representation)
    | modify_name_rep nut _ = raise NUT
        ("Refute_ModelFinder_Nut.modify_name_rep", [nut])

  fun the_name table name =
    case NameTable.lookup table name of
        SOME value => value
      | NONE => raise NUT ("Refute_ModelFinder_Nut.the_name", [name])

  fun the_rel table name =
    case the_name table name of
        FreeRel (index, _, _, _) => index
      | nut => raise NUT ("Refute_ModelFinder_Nut.the_rel", [nut])

  fun const_name constant =
    let val {Thy, Name, ...} = Term.dest_thy_const constant
    in Thy ^ "$" ^ Name end

  fun domain_type ty = #1 (Type.dom_rng ty)
  fun range_type ty = #2 (Type.dom_rng ty)
  fun body_type ty = #2 (boolSyntax.strip_fun ty)

  fun is_named key term =
    MFH.is_named_const key term orelse
    (case Lib.total Term.dest_var term of
         SOME (name, _) => MFN.is_reserved_name name andalso
           MFN.original_name name = #Thy key ^ "$" ^ #Name key
       | NONE => false)

  fun reserved_numeral term =
    case Lib.total Term.dest_var term of
        SOME (name, _) =>
          if String.isPrefix MFN.numeral_prefix name then
            Int.fromString (String.extract
              (name, size MFN.numeral_prefix, NONE))
          else NONE
      | NONE => NONE

  fun is_oversized_numeral term =
    case Lib.total Term.dest_var term of
        SOME (name, _) => String.isPrefix MFN.oversized_prefix name
      | NONE => false

  fun factorize (ty, term) =
    if MFH.is_pair_type ty then
      let
        val (left_ty, right_ty) = pairSyntax.dest_prod ty
        val (left, right) =
          if pairSyntax.is_pair term then pairSyntax.dest_pair term
          else (pairSyntax.mk_fst term, pairSyntax.mk_snd term)
      in
        factorize (left_ty, left) @ factorize (right_ty, right)
      end
    else
      [(ty, term)]

  fun selector_names_for constructor =
    let
      val data_ty = MFH.constructor_result_type constructor
      val constructor_id = MFH.constructor_name constructor
      val discriminator = MFN.mk_discriminator constructor_id
        (Type.-->(data_ty, Type.bool))
      val selector_tys = List.concat
        (map MFH.factor_types (MFH.constructor_arg_types constructor))
      fun selector (index, ty) = MFN.mk_selector index constructor_id
        (Type.-->(data_ty, ty))
    in
      discriminator :: map selector (Lib.enumerate 0 selector_tys)
    end

  fun const_name_for selector =
    ConstName (MFN.variable_name selector, Term.type_of selector, MFR.Any)

  fun selector_const_names constructor =
    map const_name_for (selector_names_for constructor)

  fun fresh_extensional_variables left right ty =
    let
      fun domains candidate result =
        case Lib.total Type.dom_rng candidate of
            SOME (domain, range) => domains range (domain :: result)
          | NONE => rev result
      fun add (arg_ty, (index, avoids, variables)) =
        let
          (* a generated binder, named as one *)
          val candidate = MFN.mk_generated_binder
            ("x" ^ Int.toString index) arg_ty
          val variable = Term.variant avoids candidate
        in
          (index + 1, variable :: avoids, variable :: variables)
        end
      val (_, _, reversed) = List.foldl add
        (0, Term.all_vars left @ Term.all_vars right, []) (domains ty [])
    in
      rev reversed
    end

  (* The word and char carrier tables and their lookups: pure constants,
     kept at module level rather than inside [nut_from_term]'s per-node
     [aux], which would rebuild all 25 table entries and the four lookup
     closures at every subterm of every encoded term. *)

  (* A word literal's value reduced modulo the width: a [Num] at the word
     type, or a [WordValue] beyond ML's [int]. *)
  fun word_literal_cst term =
    case Lib.total wordsSyntax.dest_mod_word_literal term of
        SOME (value, _) =>
          (case Lib.total Arbnum.toInt value of
               SOME small => SOME (Num small)
             | NONE =>
                 SOME (WordValue (Option.valOf
                   (IntInf.fromString (Arbnum.toString value)))))
      | NONE => NONE

  fun key_lookup table head =
    AList.lookup (fn (head, key) => is_named key head) table head

  (* Shared by both carriers' tables: [applies] gates on the operation's
     type first, since a table miss is the common case and every entry's
     [is_named] re-destructs the head. *)
  fun guarded_key_lookup applies table head =
    if applies (Term.type_of head) then key_lookup table head else NONE

  fun word_key_lookup table head =
    guarded_key_lookup (Option.isSome o MFH.word_op_dimension) table head

  fun char_key_lookup table head =
    guarded_key_lookup MFH.is_char_op_type table head

  (* [Add], [Subtract] and [Multiply] are the modular ring at a word
     type; the other direct operations have no arithmetic reading. *)
  val word_csts =
    [({Thy = "words", Name = "n2w"}, NatToWord),
     ({Thy = "words", Name = "w2n"}, WordToNat),
     ({Thy = "words", Name = "word_add"}, Add),
     ({Thy = "words", Name = "word_sub"}, Subtract),
     ({Thy = "words", Name = "word_mul"}, Multiply),
     ({Thy = "words", Name = "word_and"}, WordAnd),
     ({Thy = "words", Name = "word_or"}, WordOr),
     ({Thy = "words", Name = "word_xor"}, WordXor),
     ({Thy = "words", Name = "word_lsl"}, WordShl),
     ({Thy = "words", Name = "word_lsr"}, WordShr),
     ({Thy = "words", Name = "word_asr"}, WordAsr)]
  val word_cst_of = word_key_lookup word_csts

  (* Each order is the unsigned strict one, optionally swapped and
     negated; a signed order additionally adds the sign bit to both
     operands, which turns the signed order into the unsigned one. *)
  val word_orders =
    [({Thy = "words", Name = "word_lo"}, (false, false, false)),
     ({Thy = "words", Name = "word_hi"}, (false, true, false)),
     ({Thy = "words", Name = "word_ls"}, (false, true, true)),
     ({Thy = "words", Name = "word_hs"}, (false, false, true)),
     ({Thy = "words", Name = "word_lt"}, (true, false, false)),
     ({Thy = "words", Name = "word_gt"}, (true, true, false)),
     ({Thy = "words", Name = "word_le"}, (true, true, true)),
     ({Thy = "words", Name = "word_ge"}, (true, false, true))]
  val word_order_of = word_key_lookup word_orders

  (* Atom [j] of the char carrier denotes [CHR j], so a literal is a
     [Num] at [:char]. *)
  fun char_literal_value term =
    if MFH.is_char_literal term then
      Lib.total numSyntax.int_of_term (#2 (Term.dest_comb term))
    else NONE
  val char_csts =
    [({Thy = "string", Name = "CHR"}, NatToChar),
     ({Thy = "string", Name = "ORD"}, CharToNat)]
  val char_cst_of = char_key_lookup char_csts

  (* Character order is the order of the codes, which is the atom
     order, so the unsigned word orders read it unchanged. *)
  val char_orders =
    [({Thy = "string", Name = "char_lt"}, (false, false, false)),
     ({Thy = "string", Name = "char_gt"}, (false, true, false)),
     ({Thy = "string", Name = "char_le"}, (false, true, true)),
     ({Thy = "string", Name = "char_ge"}, (false, false, true))]
  val char_order_of = char_key_lookup char_orders

  (* Both carriers reach the same encoding, so one lookup serves the
     dispatch below and the two orders never drift apart. *)
  fun order_of head =
    case word_order_of head of
        NONE => char_order_of head
      | found => found

  fun cst_of head =
    case word_cst_of head of
        NONE => char_cst_of head
      | found => found

  (* Negation and complementation are both [value - x] for a
     width-dependent [value], so they are two more table rows.  The
     table's own guard is the word-type test the dispatch would
     otherwise spell out again. *)
  val word_subtract_bases =
    [({Thy = "words", Name = "word_2comp"}, fn _ => 0),
     ({Thy = "words", Name = "word_1comp"},
      fn width => Util.reasonable_power 2 width - 1)]
  val word_subtract_base_of = word_key_lookup word_subtract_bases

  (* The registry's other rows reach the encoder
     as [WordRow] constants, to be read from their tables once the carriers
     are known. *)
  val word_row_csts =
    List.mapPartial (fn (row : Refute_ModelFinder_Words.row) =>
      let val key = {Thy = #Thy row, Name = #Name row}
      in
        if #Thy row <> "words" orelse
           List.exists (fn (other, _) => other = key)
             (map (fn (key, _) => (key, ())) word_csts @
              map (fn (key, _) => (key, ())) word_subtract_bases @
              map (fn (key, _) => (key, ())) word_orders)
        then NONE else SOME (key, #Name row)
      end) Refute_ModelFinder_Words.rows
  val word_row_of = word_key_lookup word_row_csts

  (* [value - x] at a word type: complementation is [~1w - x] and
     negation is [0w - x], neither needing a primitive of its own. *)
  fun word_subtract_from word_ty value =
    Op2 (Apply, Type.-->(word_ty, word_ty), MFR.Any,
      Cst (Subtract,
        Type.-->(word_ty, Type.-->(word_ty, word_ty)), MFR.Any),
      Cst (Num value, word_ty, MFR.Any))

  fun word_add_sign_bit operand =
    let
      val word_ty = type_of operand
      val width = MFH.word_width word_ty
    in
      Op2 (Apply, word_ty, MFR.Any,
        Op2 (Apply, Type.-->(word_ty, word_ty), MFR.Any,
          Cst (Add,
            Type.-->(word_ty, Type.-->(word_ty, word_ty)), MFR.Any),
          Cst (Num (Util.reasonable_power 2 (width - 1)), word_ty,
            MFR.Any)),
        operand)
    end

  (* A signed order is its own operator, read
     as the unsigned order of operands shifted by the sign bit at an exact
     carrier and from its table at a fragment one, where it is chosen. *)
  fun word_comparison (signed, swap, negate) left right =
    let
      val (first, second) =
        if swap then (right, left) else (left, right)
      val less = Op2 (if signed then SignedLess else Less, Type.bool,
                      MFR.Any, first, second)
    in
      if negate then Op1 (Not, Type.bool, MFR.Any, less) else less
    end

  val arithmetic_csts =
    [({Thy = "num", Name = "SUC"}, Suc),
     ({Thy = "arithmetic", Name = "+"}, Add),
     ({Thy = "integer", Name = "int_add"}, Add),
     ({Thy = "arithmetic", Name = "-"}, Subtract),
     ({Thy = "integer", Name = "int_sub"}, Subtract),
     ({Thy = "arithmetic", Name = "*"}, Multiply),
     ({Thy = "integer", Name = "int_mul"}, Multiply),
     ({Thy = "arithmetic", Name = "DIV"}, Divide),
     ({Thy = "integer", Name = "int_div"}, Divide)]

  (* [SOME strict] for a built-in order. *)
  val order_strictness =
    key_lookup (map (fn (key, _, strict) => (key, strict)) MFH.order_consts)

  (* The encoder's direct tier at word and char types must be exactly the
     constants [Refute_ModelFinder_HOL] declares built in, at the same
     arities: a constant missing here would reach the encoder untranslated,
     one missing there would be unfolded instead of encoded. *)
  val () =
    let
      fun rows arity table = map (fn (key, _) => (key, arity)) table
      fun same_rows expected actual =
        length expected = length actual andalso
        List.all (fn row => Lib.mem row actual) expected
    in
      (* the registry's rows are built in too *)
      if same_rows MFH.word_built_in_consts
           (rows 0 word_csts @ rows 0 word_subtract_bases @
            rows 0 word_row_csts @ rows 2 word_orders) andalso
         same_rows MFH.char_built_in_consts
           (rows 0 char_csts @ rows 2 char_orders)
      then ()
      else raise Fail "Refute_ModelFinder_Nut: direct-tier tables \
                      \disagree with Refute_ModelFinder_HOL"
    end

  fun nut_from_term context term =
    let
      (* HOL4 binders expose named variables.  The environment records their
         de Bruijn levels, preserving Nitpick's BoundName convention. *)
      fun aux environment candidate =
        let
          val sub = aux environment
          fun bind variable body =
            let
              val (name, ty) = Term.dest_var variable
              val level = length environment
            in
              (BoundName (level, ty, MFR.Any, name),
               aux ((variable, level, name) :: environment) body)
            end
          fun bound_name variable =
            case List.find (fn (other, _, _) =>
                   Term.aconv other variable) environment of
                SOME (_, level, name) =>
                  SOME (BoundName (level, Term.type_of variable,
                    MFR.Any, name))
              | NONE => NONE
          fun do_quantifier operator variable body =
            let val (bound, body_nut) = bind variable body
            in Op2 (operator, Type.bool, MFR.Any, bound, body_nut) end
          fun do_equals left right =
            case MFA.dest_assign right of
                SOME (mode, body) =>
                  Op2 (case mode of
                           MFA.Exact => DefEq
                         | MFA.Compat => DefCompat
                         | MFA.Within => DefWithin,
                       Type.bool, MFR.Any, sub left, sub body)
              | NONE =>
                  if MFH.is_fun_type (Term.type_of left) then
                    let
                      val variables = fresh_extensional_variables
                        left right (Term.type_of left)
                      val equation = boolSyntax.mk_eq
                        (Term.list_mk_comb (left, variables),
                         Term.list_mk_comb (right, variables))
                    in
                      aux environment
                        (boolSyntax.list_mk_forall (variables, equation))
                    end
                  else Op2 (Eq, Type.bool, MFR.Any, sub left, sub right)
          fun do_apply head arguments =
            let
              val reversed = rev arguments
              val last = hd reversed
              val initial = rev (tl reversed)
              val function = Term.list_mk_comb (head, initial)
            in
              Op2 (Apply, Term.type_of candidate, MFR.Any,
                sub function, sub last)
            end
          fun do_construct constructor arguments =
            let
              val expected = length (MFH.constructor_arg_types constructor)
              val missing = expected - length arguments
            in
              if missing = 0 then
                let
                  val selectors = selector_const_names constructor
                  val typed_arguments = ListPair.zip
                    (MFH.constructor_arg_types constructor, arguments)
                  val flattened = List.concat (map factorize typed_arguments)
                in
                  Construct (selectors,
                    MFH.constructor_result_type constructor, MFR.Any,
                    map (sub o #2) flattened)
                end
              else if missing > 0 then
                sub (MFH.eta_expand candidate missing)
              else
                do_apply constructor arguments
            end
          fun cst constant head =
            Cst (constant, Term.type_of head, MFR.Any)
          fun arithmetic_cst head =
            if MFH.iterator_marker_of_term context head =
                 SOME MFH.IteratorSuc then SOME Suc
            else key_lookup arithmetic_csts head
          fun is_numeral_skeleton head =
            is_named {Thy = "arithmetic", Name = "NUMERAL"} head orelse
            is_named {Thy = "arithmetic", Name = "BIT1"} head orelse
            is_named {Thy = "arithmetic", Name = "BIT2"} head
          fun expand_numeral_skeleton head arguments =
            case arguments of
                [] => MFH.eta_expand head 1
              | argument :: rest =>
                  let
                    val expanded =
                      if is_named {Thy = "arithmetic", Name = "NUMERAL"}
                           head then
                        argument
                      else
                        (* BIT1 n = 2n + 1 and BIT2 n = 2n + 2. *)
                        numSyntax.mk_plus
                          (numSyntax.mk_plus (argument, argument),
                           numSyntax.term_of_int
                             (if is_named {Thy = "arithmetic", Name = "BIT1"}
                                head then 1 else 2))
                  in
                    Term.list_mk_comb (expanded, rest)
                  end
          val (head, arguments) = HolKernel.strip_comb candidate
        in
          case MFH.iterator_marker_of_term context candidate of
              SOME MFH.IteratorZero =>
                Cst (Num 0, Term.type_of candidate, MFR.Any)
            | SOME MFH.IteratorSuc =>
                Cst (Suc, Term.type_of candidate, MFR.Any)
            | NONE =>
          (case reserved_numeral candidate of
              SOME integer =>
                Cst (Num integer, Term.type_of candidate, MFR.Any)
            | NONE =>
              (* A numeral beyond ML's [int] has no
                 carrier atom. *)
              if is_oversized_numeral candidate then
                Cst (Oversized, Term.type_of candidate, MFR.Any)
              else
              (case MFH.numeral_value candidate of
                   SOME integer =>
                     (case MFH.int_of_numeral integer of
                          SOME small =>
                            Cst (Num small, Term.type_of candidate, MFR.Any)
                        | NONE =>
                            Cst (Oversized, Term.type_of candidate,
                              MFR.Any))
                 | NONE =>
              case word_literal_cst candidate of
                  SOME constant =>
                    Cst (constant, Term.type_of candidate, MFR.Any)
                | NONE =>
              case char_literal_value candidate of
                  SOME value =>
                    Cst (Num value, Term.type_of candidate, MFR.Any)
                | NONE =>
              if boolSyntax.is_forall candidate then
                let val (variable, body) = boolSyntax.dest_forall candidate
                in do_quantifier All variable body end
              else if boolSyntax.is_exists candidate then
                let val (variable, body) = boolSyntax.dest_exists candidate
                in do_quantifier Exist variable body end
              else if boolSyntax.is_neg candidate then
                (case sub (boolSyntax.dest_neg candidate) of
                     Op1 (Not, _, _, inner) => inner
                   | inner => Op1 (Not, Type.bool, MFR.Any, inner))
              else if Term.aconv candidate boolSyntax.F then
                Cst (False, Type.bool, MFR.Any)
              else if Term.aconv candidate boolSyntax.T then
                Cst (True, Type.bool, MFR.Any)
              else if boolSyntax.is_eq candidate then
                let val (left, right) = boolSyntax.dest_eq candidate
                in do_equals left right end
              else if Term.is_const head andalso
                      is_named {Thy = "min", Name = "="} head andalso
                      length arguments = 1 then
                sub (MFH.eta_expand candidate 1)
              else if Term.is_const head andalso
                      (is_named {Thy = "bool", Name = "!"} head orelse
                       is_named {Thy = "bool", Name = "?"} head) andalso
                      length arguments = 1 then
                sub (Term.mk_comb
                  (head, MFH.eta_expand (hd arguments) 1))
              else if boolSyntax.is_imp_only candidate then
                let val (left, right) = boolSyntax.dest_imp candidate
                in
                  Op2 (Or, Type.bool, MFR.Any,
                    Op1 (Not, Type.bool, MFR.Any, sub left), sub right)
                end
              else if boolSyntax.is_conj candidate then
                let val (left, right) = boolSyntax.dest_conj candidate
                in Op2 (And, Type.bool, MFR.Any, sub left, sub right) end
              else if boolSyntax.is_disj candidate then
                let val (left, right) = boolSyntax.dest_disj candidate
                in Op2 (Or, Type.bool, MFR.Any, sub left, sub right) end
              else if boolSyntax.is_cond candidate then
                let val (condition, left, right) =
                  boolSyntax.dest_cond candidate
                in
                  Op3 (If, Term.type_of candidate, MFR.Any,
                    sub condition, sub left, sub right)
                end
              else if boolSyntax.is_let candidate then
                let val (function, value) = boolSyntax.dest_let candidate
                in
                  case Lib.total Term.dest_abs function of
                      SOME (variable, body) =>
                        let
                          val value' = sub value
                          val (bound, body_nut) = bind variable body
                        in
                          Op3 (Let, Term.type_of candidate, MFR.Any,
                            bound, value', body_nut)
                        end
                    | NONE => sub
                        (Term.mk_comb (MFH.eta_expand function 1, value))
                end
              else if pairSyntax.is_pair candidate then
                let val (left, right) = pairSyntax.dest_pair candidate
                in Tuple (Term.type_of candidate, MFR.Any,
                     [sub left, sub right]) end
              else if pairSyntax.is_fst candidate then
                Op1 (First, Term.type_of candidate, MFR.Any,
                  sub (pairSyntax.dest_fst candidate))
              else if pairSyntax.is_snd candidate then
                Op1 (Second, Term.type_of candidate, MFR.Any,
                  sub (pairSyntax.dest_snd candidate))
              else if Term.is_const head andalso
                      is_named {Thy = "bool", Name = "IN"} head andalso
                      length arguments = 2 then
                do_apply (List.nth (arguments, 1)) [hd arguments]
              else if Term.is_const head andalso
                      is_named {Thy = "pred_set", Name = "FINITE"} head
                      andalso length arguments = 1 then
                let
                  val set = hd arguments
                  (* Sized as the HOL type, not its binary encoding. *)
                  val element_ty = MFH.unarize_unbox_etc_type
                    (domain_type (Term.type_of set))
                in
                  if MFH.is_finite_type context element_ty then
                    Cst (True, Type.bool, MFR.Any)
                  else if Term.is_const set andalso
                          is_named {Thy = "pred_set", Name = "UNIV"} set
                          andalso
                          MFH.is_certainly_infinite_type context element_ty
                  then
                    Cst (False, Type.bool, MFR.Any)
                  else
                    Op1 (Finite, Type.bool, MFR.Any, sub set)
                end
              else if Term.is_const head andalso
                      is_named {Thy = "relation", Name = "TC"} head andalso
                      length arguments = 1 then
                Op1 (Closure, Term.type_of candidate, MFR.Any,
                  sub (hd arguments))
              else if Term.is_const head andalso
                      is_named {Thy = "relation", Name = "inv"} head andalso
                      length arguments = 1 then
                Op1 (Converse, Term.type_of candidate, MFR.Any,
                  sub (hd arguments))
              else if Term.is_const head andalso
                      is_named {Thy = "relation", Name = "O"} head andalso
                      length arguments = 2 then
                (* HOL4's R1 O R2 applies R2 first.  Composition's internal
                   operands are ordered source-to-target, so reverse the
                   surface arguments (essential for heterogeneous relations). *)
                Op2 (Composition, Term.type_of candidate, MFR.Any,
                  sub (List.nth (arguments, 1)), sub (hd arguments))
              else if Term.is_const head andalso
                      is_named {Thy = "refute", Name = "is_unknown"} head
                      andalso length arguments = 1 then
                Op1 (IsUnknown, Type.bool, MFR.Any, sub (hd arguments))
              else if Term.is_const head andalso
                      is_named {Thy = "refute", Name = "definite"} head
                      andalso length arguments = 1 then
                Op1 (Definite, Type.bool, MFR.Any, sub (hd arguments))
              else if Term.is_const head andalso
                      is_named {Thy = "refute", Name = "sound_definite"}
                        head andalso length arguments = 1 then
                Op1 (SoundDefinite, Type.bool, MFR.Any, sub (hd arguments))
              else if Term.is_const head andalso
                      is_named {Thy = "refute", Name = "safe_The"} head
                      andalso length arguments = 1 then
                Op1 (SafeThe, Term.type_of candidate, MFR.Any,
                  sub (hd arguments))
              else if Option.isSome (order_strictness head)
                      andalso length arguments < 2 then
                sub (MFH.eta_expand candidate (2 - length arguments))
              else if order_strictness head = SOME true
                      andalso length arguments = 2 then
                Op2 (Less, Type.bool, MFR.Any,
                  sub (hd arguments), sub (List.nth (arguments, 1)))
              else if order_strictness head = SOME false
                      andalso length arguments = 2 then
                (* As in Nitpick, whose own comment here is "FIXME: find
                   out if this case is necessary".  Both tools admit <=
                   only at linearly ordered carriers, where ~(y < x) is
                   x <= y. *)
                Op1 (Not, Type.bool, MFR.Any,
                  Op2 (Less, Type.bool, MFR.Any,
                    sub (List.nth (arguments, 1)), sub (hd arguments)))
              else if (is_named {Thy = "gcd", Name = "gcd"} head orelse
                       is_named {Thy = "refute", Name = "nat_gcd"} head)
                      andalso null arguments then
                Cst (Gcd, Term.type_of head, MFR.Any)
              else if (is_named {Thy = "gcd", Name = "lcm"} head orelse
                       is_named {Thy = "refute", Name = "nat_lcm"} head)
                      andalso null arguments then
                Cst (Lcm, Term.type_of head, MFR.Any)
              else if is_named {Thy = "refute", Name = "Frac"} head andalso
                      null arguments then
                Cst (Fracs, Term.type_of head, MFR.Any)
              else if is_named {Thy = "refute", Name = "norm_frac"} head
                      andalso null arguments then
                Cst (NormFrac, Term.type_of head, MFR.Any)
              else if is_named {Thy = "integer", Name = "int_neg"} head andalso
                      null arguments then
                let val number_ty = domain_type (Term.type_of head)
                in
                  Op2 (Apply, Type.-->(number_ty, number_ty), MFR.Any,
                    Cst (Subtract,
                      Type.-->(number_ty, Type.-->(number_ty, number_ty)),
                      MFR.Any),
                    Cst (Num 0, number_ty, MFR.Any))
                end
              else if is_named {Thy = "integer", Name = "int_of_num"} head
                      andalso null arguments then
                Cst (NatToInt, Term.type_of head, MFR.Any)
              else if is_named {Thy = "integer", Name = "Num"} head andalso
                      null arguments then
                Cst (IntToNat, Term.type_of head, MFR.Any)
              else if Option.isSome (order_of head) then
                let val order = valOf (order_of head) in
                  if length arguments < 2 then
                    sub (MFH.eta_expand candidate (2 - length arguments))
                  (* Both order tables hold only binary relations, so a
                     well-typed term cannot present a third argument and
                     the dropped [= 2] test could not have failed. *)
                  else
                    word_comparison order (sub (hd arguments))
                      (sub (List.nth (arguments, 1)))
                end
              else if null arguments andalso
                      Option.isSome (word_subtract_base_of head) then
                (* The base is applied where the
                   carrier is known: [word_subtract_from] at an exact
                   carrier, a table at a fragment one. *)
                Cst (if is_named {Thy = "words", Name = "word_2comp"} head
                     then WordNeg else WordNot,
                     Term.type_of head, MFR.Any)
              else if null arguments andalso Option.isSome (word_row_of head)
              then
                (* a registry row's operation *)
                cst (WordRow (valOf (word_row_of head))) head
              else if null arguments andalso Option.isSome (cst_of head) then
                cst (valOf (cst_of head)) head
              else if Term.is_const head andalso
                      is_named {Thy = "refute", Name = "unknown"} head andalso
                      null arguments then
                Cst (Unknown, Term.type_of head, MFR.Any)
              else if (Term.is_const head orelse
                       (Term.is_var head andalso MFN.is_reserved_name
                         (MFN.variable_name head))) andalso
                      null arguments andalso
                      Option.isSome (arithmetic_cst head) then
                cst (valOf (arithmetic_cst head)) head
              else if Term.is_const head andalso
                      is_numeral_skeleton head then
                (* A fully formed numeral was already recognized above, so
                   what reaches here is a skeleton constructor applied to a
                   non-literal, or standing alone as a function value.  The
                   binary skeleton stays built in so that preprocessing
                   cannot expand a literal into unary SUC chains; the
                   arithmetic it denotes is supplied here instead. *)
                sub (expand_numeral_skeleton head arguments)
              else if MFH.is_constr head then
                do_construct head arguments
              else if Term.is_const head then
                (case MFH.arity_of_built_in_const head of
                     SOME arity =>
                       let val missing = arity - length arguments
                       in
                         if missing = 0 then
                           raise Feedback.mk_HOL_ERR
                             "Refute_ModelFinder_Nut" "nut_from_term"
                             "unhandled fully applied built-in constant"
                         else if missing > 0 then
                           sub (MFH.eta_expand candidate missing)
                         else
                           do_apply head arguments
                       end
                   | NONE =>
                       if null arguments then
                         ConstName (const_name head, Term.type_of head,
                           MFR.Any)
                       else
                         do_apply head arguments)
              else if Term.is_var head andalso null arguments then
                (case bound_name head of
                     SOME name => name
                   | NONE =>
                       let val name = MFN.variable_name head
                       in
                         if String.isPrefix MFN.reserved_prefix name then
                           ConstName (name, Term.type_of head, MFR.Any)
                         else
                           FreeName (name, Term.type_of head, MFR.Any)
                       end)
              else if Term.is_abs candidate then
                let
                  val (variable, body) = Term.dest_abs candidate
                  val (bound, body_nut) = bind variable body
                in
                  Op2 (Lambda, Term.type_of candidate, MFR.Any,
                    bound, body_nut)
                end

              else if not (null arguments) then
                do_apply head arguments
              else
                raise Feedback.mk_HOL_ERR "Refute_ModelFinder_Nut"
                  "nut_from_term" "unsupported HOL term"))
        end
    in
      aux [] term
    end

  fun is_selector_like name =
    MFN.is_sel name andalso MFN.sel_no_from_name name >= 0

  (* A free variable or nullary skolem, whose value at the tuples outside
     the atoms is the counterexample's to choose: false there. *)
  fun is_free_choice nut =
    not (MFR.is_opt_rep (rep_of nut)) andalso
    (case nut of
         FreeName _ => true
       | ConstName (name, _, _) =>
           String.isPrefix MFN.skolem_prefix name andalso
           MFN.skolem_arity name = SOME 0
       | _ => false)

  (* [set l] of a list with an atom has no member outside the atoms, even
     where its members among them are unknown; a selector's set, a
     function box's included, holds only its atoms' members: not one *)
  fun is_fully_representable_set
        (Op2 (Apply, _, _, ConstName (name, _, _), list)) =
        MFN.original_name name = "list$LIST_TO_SET" andalso
        not (MFR.is_opt_rep (rep_of list))
    | is_fully_representable_set nut =
        not (MFR.is_opt_rep (rep_of nut)) andalso
        case nut of
            FreeName _ => true
          | Op1 (Converse, _, _, inner) => is_fully_representable_set inner
          | Op2 (Lambda, _, _, _, Cst (False, _, _)) => true
          | _ => false

  fun choose_rep_for_free_var scope variable (variables, table) =
    let
      val representation = MFR.best_non_opt_set_rep_for_type scope
        (type_of variable)
      val variable = modify_name_rep variable representation
    in
      (variable :: variables,
       NameTable.update (variable, representation) table)
    end

  fun is_set_rule_constant name =
    List.exists (fn special => MFN.original_name name = special)
      (["list$LIST_TO_SET", "list$ALL_DISTINCT"] @ MFH.order_const_names)

  (* The constants that [assignments] assign. *)
  fun assigned_names assignments =
    let
      fun head (Op2 (Apply, _, _, function, _)) = head function
        | head (ConstName (name, _, _)) = [name]
        | head _ = []
      fun constants (ConstName (name, _, _)) names = name :: names
        | constants _ names = names
      (* A congruence's coercions can hide either copy below selectors. *)
      fun congruence left right =
        fold_nut constants left (fold_nut constants right [])
      fun visit (Op2 (DefEq, _, _, left, _)) = head left
        | visit (Op2 (DefCompat, _, _, left, right)) = congruence left right
        | visit (Op2 (DefWithin, _, _, left, right)) = congruence left right
        | visit (Op2 (All, _, _, _, body)) = visit body
        | visit (Op2 (Or, _, _, _, right)) = visit right
        | visit _ = []
    in
      List.concat (map visit assignments)
    end

  (* An assigned constant's result is optional:
     its assignment makes it unknown where its value is. *)
  fun choose_rep_for_const scope total_consts assigned constant
        (constants, table) =
    let
      val name = nickname_of constant
      val ty = type_of constant
      val original = MFN.original_name name
      val representation =
        if List.exists (fn other => other = name) assigned then
          MFR.best_opt_set_rep_for_type scope ty
        else if total_consts orelse is_skolem_name constant orelse
           original = "refute$bisim" orelse
           original = "refute$bisim_iterator_max" then
          MFR.best_non_opt_set_rep_for_type scope ty
        else if is_set_rule_constant name then
          MFR.best_set_rep_for_type scope ty
        else
          MFR.best_opt_set_rep_for_type scope ty
      val constant = modify_name_rep constant representation
    in
      (constant :: constants,
       NameTable.update (constant, representation) table)
    end

  (* Upstream's pseudo_frees parameter is absent: nitpick.ML hardwires it
     to [], so both of its consumers, choose_rep_for_free_var and the
     model printer, always see the empty list. *)
  fun choose_reps_for_free_vars scope variables table =
    List.foldl (fn (variable, result) =>
      choose_rep_for_free_var scope variable result)
      ([], table) variables

  fun choose_reps_for_consts scope total_consts assigned constants table =
    List.foldl (fn (constant, result) =>
      choose_rep_for_const scope total_consts assigned constant result)
      ([], table) constants

  (* The names of a constructor's selectors do not
     depend on the scope: they are made once per context. *)
  val generated_names_of_constructor = Util.by_context
    (fn ((left_binarize, left), (right_binarize, right)) =>
      if left_binarize = right_binarize then Term.compare (left, right)
      else if left_binarize then GREATER else LESS)
    (fn context => fn (binarize, constructor) =>
      let
        val _ = Util.count_stage "selector names"
        val raw_arguments = MFH.constructor_arg_types constructor
        val flattened = List.concat (map MFH.factor_types raw_arguments)
        val selectors =
          if length raw_arguments = length flattened then
            MFH.binarized_and_boxed_nth_sel_for_constr
              context binarize constructor ~1 ::
            List.tabulate (length raw_arguments, fn index =>
              MFH.binarized_and_boxed_nth_sel_for_constr
                context binarize constructor index)
          else selector_names_for constructor
      in
        map const_name_for selectors
      end)

  fun generated_names_for_constructor (scope : scope) constructor =
    generated_names_of_constructor (#hol_ctxt scope)
      (#binarize scope, constructor)

  fun choose_rep_for_selector scope index selector (selectors, table) =
    let
      val ty = type_of selector
      val special = index = ~1 orelse
        MFH.is_bitword_type (domain_type ty) orelse
        (MFH.is_fun_type (range_type ty) andalso
         MFH.is_boolean_type (body_type (range_type ty)))
      val representation =
        if special then MFR.best_non_opt_set_rep_for_type scope ty
        else MFR.unopt_rep (MFR.best_opt_set_rep_for_type scope ty)
      val selector = modify_name_rep selector representation
    in
      (selector :: selectors,
       NameTable.update (selector, representation) table)
    end

  fun choose_reps_for_constructor scope constructor result =
    let val selectors = generated_names_for_constructor scope constructor
    in
      List.foldr (fn ((index, selector), current) =>
        choose_rep_for_selector scope (index - 1) selector current)
        result (Lib.enumerate 0 selectors)
    end

  fun choose_reps_for_data_type scope
        (spec : MFS.data_type_spec) result =
    if not (#deep spec) then result
    else List.foldr (fn (constructor_spec, current) =>
      choose_reps_for_constructor scope (#const constructor_spec) current)
      result (#constrs spec)

  fun choose_reps_for_all_sels
        (scope as {data_types, ...} : scope) table =
    List.foldl (fn (spec, result) =>
      choose_reps_for_data_type scope spec result)
      ([], table) data_types

  val min_univ_card = 2

  fun choose_rep_for_bound_var scope variable table =
    let
      val representation = MFR.best_one_rep_for_type scope (type_of variable)
      val arity = MFR.arity_of_rep representation
    in
      if arity > Refute_Forl.max_arity min_univ_card then
        raise Util.TOO_LARGE
          ("Refute_ModelFinder_Nut.choose_rep_for_bound_var",
           (* The reason names the bound variable, whether it comes from the
              goal or a definition or was made by preprocessing, and the
              limit that was exceeded. *)
           "arity " ^ Int.toString arity ^ " of " ^
           (if MFN.is_generated_binder_name
                 (nickname_of variable handle NUT _ => "")
            then "generated" else "source") ^
           " bound variable \"" ^
           (MFN.original_name (nickname_of variable) handle NUT _ => "?") ^
           "\" too large (limit: arity " ^
           Int.toString (Refute_Forl.max_arity min_univ_card) ^ ")")
      else
        NameTable.update (variable, representation) table
    end

  fun is_constructive nut =
    is_Cst Unrep nut orelse
    (not (MFH.is_fun_type (type_of nut)) andalso
     not (MFR.is_opt_rep (rep_of nut))) orelse
    case nut of
        Cst (Num _, _, _) => true
      | Cst (constant, ty, _) =>
          body_type ty = MFH.num_type andalso
          (constant = Suc orelse constant = Add)
      | Op2 (Apply, _, _, first, second) =>
          List.all is_constructive [first, second]
      | Op3 (If, _, _, condition, left, right) =>
          not (MFR.is_opt_rep (rep_of condition)) andalso
          List.all is_constructive [left, right]
      | Tuple (_, _, nuts) => List.all is_constructive nuts
      | Construct (_, ty, _, nuts) =>
          MFH.has_free_constructors ty andalso List.all is_constructive nuts
      | _ => false

  (* Kodkod reads a word atom's value from its universe index, which is that
     atom's Kodkod integer only while the integer bounds stay sequential, and
     computes in a fixed integer width.  Binary integers replace the bounds
     with powers of two, and a width the integers cannot hold would wrap in
     Kodkod's arithmetic rather than the word's, so both refuse by name
     instead of encoding something else. *)
  (* [product] covers the operations whose unwrapped result is twice as wide
     as an operand: multiplication and the left shift.  The integer width is
     sized for the widest word of the scope, so the second refusal is a check
     on that sizing rather than a limit users meet. *)
  fun check_word_budget scope product ty =
    case MFH.word_op_dimension ty of
        NONE => ()
      | SOME width =>
          if #binarize scope then
            raise Util.NOT_SUPPORTED
              "word operations are not encoded with binary integers"
          else
            let
              val needed = (if product then 2 * width else width + 1) + 1
            in
              if needed >
                 MFP.bit_width_for (#bits scope) (MFS.max_word_width scope)
              then
                raise Util.NOT_SUPPORTED
                  ("word width " ^ Int.toString width ^ " needs " ^
                   Int.toString needed ^ " integer bits")
              else ()
            end

  (* The char carrier is read the same way as a word one, so it needs the same
     sequential [int_bounds].  Its 256 atoms always fit the integer width. *)
  fun check_char_budget scope ty =
    if MFH.is_char_op_type ty andalso #binarize scope then
      raise Util.NOT_SUPPORTED
        "char operations are not encoded with binary integers"
    else ()

  (* Both halves in one place: each is a no-op at the carrier it does not
     name, so an operation added to the dispatch below cannot check one
     carrier and silently skip the other. *)
  fun check_carrier_budget scope product ty =
    (check_word_budget scope product ty; check_char_budget scope ty)

  fun unknown_boolean ty representation =
    Cst (case representation of
             MFR.Formula Util.Pos => False
           | MFR.Formula Util.Neg => True
           | _ => Unknown,
         ty, representation)

  fun s_op1 operator ty representation first =
    ((if operator = Not then
        if is_Cst True first then Cst (False, ty, representation)
        else if is_Cst False first then Cst (True, ty, representation)
        else raise Util.SAME ()
      else raise Util.SAME ())
     handle Util.SAME () => Op1 (operator, ty, representation, first))

  fun s_op2 operator ty representation first second =
    ((case operator of
          All => if is_subnut_of first second then
                   Op2 (All, ty, representation, first, second)
                 else second
        | Exist => if is_subnut_of first second then
                     Op2 (Exist, ty, representation, first, second)
                   else second
        | Or =>
            if List.exists (is_Cst True) [first, second] then
              Cst (True, ty, MFR.unopt_rep representation)
            else if is_Cst False first then second
            else if is_Cst False second then first
            else raise Util.SAME ()
        | And =>
            if List.exists (is_Cst False) [first, second] then
              Cst (False, ty, MFR.unopt_rep representation)
            else if is_Cst True first then second
            else if is_Cst True second then first
            else raise Util.SAME ()
        | Eq =>
            (case (is_Cst Unrep first, is_Cst Unrep second) of
                 (true, true) => unknown_boolean ty representation
               | (false, false) => raise Util.SAME ()
               | _ =>
                   if List.all (MFR.is_opt_rep o rep_of) [first, second] then
                     raise Util.SAME ()
                   else Cst (False, ty, MFR.Formula Util.Neut))
        | Triad =>
            if is_Cst True first then first
            else if is_Cst False second then second
            else raise Util.SAME ()
        | Apply =>
            if is_Cst Unrep first then Cst (Unrep, ty, representation)
            else if is_Cst Unrep second then
              if MFH.is_boolean_type ty then
                if is_fully_representable_set first then
                  Cst (False, ty, MFR.Formula Util.Neut)
                else unknown_boolean ty representation
              else if is_constructive first then
                Cst (Unrep, ty, representation)
              else
                (case first of
                     Op2 (Apply, _, _,
                       ConstName (name, _, _), _) =>
                         if MFN.original_name name = "list$APPEND" then
                           Cst (Unrep, ty, representation)
                         else raise Util.SAME ()
                   | _ => raise Util.SAME ())
            else raise Util.SAME ()
        | _ => raise Util.SAME ())
     handle Util.SAME () =>
       Op2 (operator, ty, representation, first, second))

  fun s_op3 operator ty representation first second third =
    ((case operator of
          Let =>
            if inline_nut second orelse
               num_occurrences_in_nut first third < 2 then
              substitute_in_nut first second third
            else raise Util.SAME ()
        | _ => raise Util.SAME ())
     handle Util.SAME () =>
       Op3 (operator, ty, representation, first, second, third))

  fun s_tuple ty representation nuts =
    if List.exists (is_Cst Unrep) nuts then
      Cst (Unrep, ty, representation)
    else
      Tuple (ty, representation, nuts)

  fun untuple f (Tuple (_, _, nuts)) = List.concat (map (untuple f) nuts)
    | untuple f nut = [f nut]

  fun bound_name_is predicate (BoundName (_, _, _, name)) = predicate name
    | bound_name_is _ _ = false
  val is_atom_var = bound_name_is MFN.is_atom_var_name
  val ranges_over_atoms = bound_name_is MFN.ranges_over_atoms

  (* The constructor is looked up in the scope's
     map of constructors, not by a search through every data type. *)
  fun constructor_for_construct data_types selectors ty =
    let
      val original = MFN.original_name (nickname_of (hd selectors))
    in
      case MFS.find_constr_spec data_types original ty of
          SOME spec => #const spec
        | NONE => raise NUT
            ("Refute_ModelFinder_Nut.constructor_for_construct", selectors)
    end

  (* Where a word type is below its exact card
     its atoms stand for a list of values, and an operation is read from
     its registry row's table over that list.  A row's operation arrives as
     a [WordTable] constant; the word operations the registry has no row for
     are unknown values, remembered by name for the reasons when they are
     met (in [Refute_ModelFinder_HOL]). *)
  val table_rows =
    [(Add, "word_add"), (Subtract, "word_sub"), (Multiply, "word_mul"),
     (WordAnd, "word_and"), (WordOr, "word_or"), (WordXor, "word_xor"),
     (WordNeg, "word_2comp"), (WordNot, "word_1comp"),
     (WordShl, "word_lsl"), (WordShr, "word_lsr"), (WordAsr, "word_asr"),
     (NatToWord, "n2w"), (WordToNat, "w2n"),
     (NatToChar, "CHR"), (CharToNat, "ORD")]

  fun fragment_word_type card_assigns ty =
    let val (domains, range) = boolSyntax.strip_fun ty
    in List.find (MFH.is_word_fragment card_assigns) (domains @ [range]) end

  (* The table of a row at [ty], the operation's type: for each position the
     values its atoms stand for.  A word position holds its carrier's values
     (every word of its width where the carrier is exact), a natural number
     its atoms' indices, a Boolean false and true. *)
  fun table_constant (scope : scope) name ty =
    let
      val who = "Refute_ModelFinder_Nut.table_constant"
      val row = case Refute_ModelFinder_Words.find_named name of
                    SOME row => row
                  | NONE => raise NUT (who, [])
      val (domains, range) = boolSyntax.strip_fun ty
      fun column (Refute_ModelFinder_Words.Word, position_ty) =
            (case MFH.word_dimension position_ty of
                 SOME width =>
                   {width = width,
                    values =
                      case MFS.word_values scope position_ty of
                          SOME values => values
                        | NONE => List.tabulate
                            (#1 (MFS.spec_of_type scope position_ty),
                             IntInf.fromInt)}
               | NONE => raise NUT (who, []))
        | column (Refute_ModelFinder_Words.Char, position_ty) =
            {width = 8,
             values =
               case MFS.word_values scope position_ty of
                   SOME values => values
                 | NONE => List.tabulate
                     (#1 (MFS.spec_of_type scope position_ty),
                      IntInf.fromInt)}
        | column (Refute_ModelFinder_Words.Num, position_ty) =
            if #binarize scope then
              raise Util.NOT_SUPPORTED
                "word operations are not encoded with binary integers"
            else
              {width = 0,
               values = List.tabulate
                 (#1 (MFS.spec_of_type scope position_ty), IntInf.fromInt)}
        | column (Refute_ModelFinder_Words.Bool, _) =
            {width = 0, values = [0, 1]}
      val columns = map column
        (ListPair.zipEq (#args row @ [#res row], domains @ [range]))
        handle ListPair.UnequalLengths => raise NUT (who, [])
    in
      Cst (WordTable (name, columns), ty, MFR.Any)
    end

  fun table_apply scope name first second =
    let
      val word_ty = type_of first
      val fun_ty = Type.-->(word_ty, Type.-->(word_ty, Type.bool))
    in
      Op2 (Apply, Type.bool, MFR.Any,
        Op2 (Apply, Type.-->(word_ty, Type.bool), MFR.Any,
          table_constant scope name fun_ty, first),
        second)
    end

  (* The constant that stands for [constant] at
     [ty] when a word type in [ty] is a fragment; NONE when no word type of
     [ty] is. *)
  fun fragment_replacement (scope as {card_assigns, ...} : scope)
        constant ty =
    case fragment_word_type card_assigns ty of
        NONE => NONE
      | SOME _ =>
          (case AList.lookup (op =) table_rows constant of
               SOME name => SOME (table_constant scope name ty)
             | NONE => NONE)

  (* The quantifier guard of [choose_reps_in_nut]
     works on its body twice (once with the bound variable, once with an
     unrepresentable value for it), and [triad_fn] runs a node at both
     polarities, so the work and the output double with each nesting level
     and most of both is repeated.  A cache keeps one canonical node for
     each distinct nut (an interning table ordered by [nut_compare]) and
     remembers, per node, the result of [choose_reps_in_nut] under each
     choice of the representations of the node's free bound variables and
     of the polarity.  Equal results are one node:
     the output is a DAG that [share_nut] turns into a tree with let
     bindings, which Kodkodi's registers carry to the emitted problem.  A
     cache serves one scope, one variant and one table of free names. *)
  local
    fun polarity_rank Util.Pos = 0
      | polarity_rank Util.Neg = 1
      | polarity_rank Util.Neut = 2

    fun then_order EQUAL next = next ()
      | then_order order _ = order

    fun lex_order compare (xs, ys) =
      case (xs, ys) of
          ([], []) => EQUAL
        | ([], _) => LESS
        | (_, []) => GREATER
        | (x :: xs', y :: ys') =>
            then_order (compare (x, y)) (fn () => lex_order compare (xs', ys'))

    fun rep_rank rep =
      case rep of
          MFR.Any => 0 | MFR.Formula _ => 1 | MFR.Atom _ => 2
        | MFR.Struct _ => 3 | MFR.Vect _ => 4 | MFR.Func _ => 5
        | MFR.Opt _ => 6

    fun rep_compare (left, right) =
      if Portable.pointer_eq (left, right) then EQUAL
      else
        case (left, right) of
            (MFR.Formula p, MFR.Formula q) =>
              Int.compare (polarity_rank p, polarity_rank q)
          | (MFR.Atom (card, offset), MFR.Atom (card', offset')) =>
              then_order (Int.compare (card, card'))
                (fn () => Int.compare (offset, offset'))
          | (MFR.Struct xs, MFR.Struct ys) => lex_order rep_compare (xs, ys)
          | (MFR.Vect (n, r), MFR.Vect (m, s)) =>
              then_order (Int.compare (n, m)) (fn () => rep_compare (r, s))
          | (MFR.Func (d, r), MFR.Func (e, s)) =>
              then_order (rep_compare (d, e)) (fn () => rep_compare (r, s))
          | (MFR.Opt r, MFR.Opt s) => rep_compare (r, s)
          | _ => Int.compare (rep_rank left, rep_rank right)

    fun cst_rank constant =
      case constant of
          False => 0 | True => 1 | Num _ => 3 | Unknown => 4
        | Unrep => 5 | Suc => 6 | Add => 7 | Oversized => 8 | Subtract => 9
        | WordValue _ => 32
        | Multiply => 10 | Divide => 11 | Gcd => 12 | Lcm => 13
        | Fracs => 14 | NormFrac => 15 | NatToInt => 16 | IntToNat => 17
        | NatToWord => 18 | WordToNat => 19 | WordAnd => 20 | WordOr => 21
        | WordXor => 22 | WordShl => 23 | WordShr => 24 | WordAsr => 25
        | WordNeg => 26 | WordNot => 27 | WordRow _ => 28
        | WordTable _ => 29 | NatToChar => 30 | CharToNat => 31

    fun column_compare
          ({width, values} : Refute_ModelFinder_Words.column,
           {width = width', values = values'}) =
      then_order (Int.compare (width, width'))
        (fn () => lex_order IntInf.compare (values, values'))

    fun cst_compare (left, right) =
      case (left, right) of
          (Num m, Num n) => Int.compare (m, n)
        | (WordValue m, WordValue n) => IntInf.compare (m, n)
        | (WordRow m, WordRow n) => String.compare (m, n)
        | (WordTable (m, xs), WordTable (n, ys)) =>
            then_order (String.compare (m, n))
              (fn () => lex_order column_compare (xs, ys))
        | _ => Int.compare (cst_rank left, cst_rank right)

    fun op1_rank operator =
      case operator of
          Not => 0 | Finite => 1 | Converse => 2 | Closure => 3
        | IsUnknown => 5 | SafeThe => 6 | First => 7
        | Second => 8 | Cast => 9 | Definite => 10
        | SoundDefinite => 11

    fun op2_rank operator =
      case operator of
          All => 0 | Exist => 1 | Or => 2 | And => 3 | Less => 4
        | SignedLess => 5 | DefEq => 6 | Eq => 7 | Triad => 8
        | Composition => 9 | Apply => 10 | Lambda => 11 | ExactEq => 12
        | DefCompat => 13 | DefWithin => 14

    fun op3_rank Let = 0
      | op3_rank If = 1

    fun nut_rank nut =
      case nut of
          Cst _ => 0 | Op1 _ => 1 | Op2 _ => 2 | Op3 _ => 3 | Tuple _ => 4
        | Construct _ => 5 | BoundName _ => 6 | FreeName _ => 7
        | ConstName _ => 8 | BoundRel _ => 9 | FreeRel _ => 10
        | RelReg _ => 11 | FormulaReg _ => 12

    fun type_rep_order (ty, representation) (ty', representation') () =
      then_order (Type.compare (ty, ty'))
        (fn () => rep_compare (representation, representation'))

    fun index_compare ((a, b), (c, d)) =
      then_order (Int.compare (a, c)) (fn () => Int.compare (b, d))
  in
    (* Pointer-equal nuts are equal at once, so on canonical nuts (whose
       children are canonical) a comparison follows one differing path. *)
    fun nut_compare (left, right) =
      if Portable.pointer_eq (left, right) then EQUAL
      else
        case (left, right) of
            (Cst (c, ty, r), Cst (c', ty', r')) =>
              then_order (cst_compare (c, c'))
                (type_rep_order (ty, r) (ty', r'))
          | (Op1 (operator, ty, r, x), Op1 (operator', ty', r', x')) =>
              then_order (Int.compare (op1_rank operator, op1_rank operator'))
                (fn () => then_order (type_rep_order (ty, r) (ty', r') ())
                   (fn () => nut_compare (x, x')))
          | (Op2 (operator, ty, r, x, y), Op2 (operator', ty', r', x', y')) =>
              then_order (Int.compare (op2_rank operator, op2_rank operator'))
                (fn () => then_order (type_rep_order (ty, r) (ty', r') ())
                   (fn () => then_order (nut_compare (x, x'))
                      (fn () => nut_compare (y, y'))))
          | (Op3 (operator, ty, r, x, y, z), Op3 (operator', ty', r', x', y',
            z')) =>
              then_order (Int.compare (op3_rank operator, op3_rank operator'))
                (fn () => then_order (type_rep_order (ty, r) (ty', r') ())
                   (fn () => then_order (nut_compare (x, x'))
                      (fn () => then_order (nut_compare (y, y'))
                         (fn () => nut_compare (z, z')))))
          | (Tuple (ty, r, xs), Tuple (ty', r', xs')) =>
              then_order (type_rep_order (ty, r) (ty', r') ())
                (fn () => lex_order nut_compare (xs, xs'))
          | (Construct (ss, ty, r, xs), Construct (ss', ty', r', xs')) =>
              then_order (type_rep_order (ty, r) (ty', r') ())
                (fn () => then_order (lex_order nut_compare (ss, ss'))
                   (fn () => lex_order nut_compare (xs, xs')))
          | (BoundName (i, ty, r, s), BoundName (i', ty', r', s')) =>
              then_order (Int.compare (i, i'))
                (fn () => then_order (type_rep_order (ty, r) (ty', r') ())
                   (fn () => String.compare (s, s')))
          | (FreeName (s, ty, r), FreeName (s', ty', r')) =>
              then_order (String.compare (s, s'))
                (type_rep_order (ty, r) (ty', r'))
          | (ConstName (s, ty, r), ConstName (s', ty', r')) =>
              then_order (String.compare (s, s'))
                (type_rep_order (ty, r) (ty', r'))
          | (BoundRel (i, ty, r, s), BoundRel (i', ty', r', s')) =>
              then_order (index_compare (i, i'))
                (fn () => then_order (type_rep_order (ty, r) (ty', r') ())
                   (fn () => String.compare (s, s')))
          | (FreeRel (i, ty, r, s), FreeRel (i', ty', r', s')) =>
              then_order (index_compare (i, i'))
                (fn () => then_order (type_rep_order (ty, r) (ty', r') ())
                   (fn () => String.compare (s, s')))
          | (RelReg (i, ty, r), RelReg (i', ty', r')) =>
              then_order (Int.compare (i, i'))
                (type_rep_order (ty, r) (ty', r'))
          | (FormulaReg (i, ty, r), FormulaReg (i', ty', r')) =>
              then_order (Int.compare (i, i'))
                (type_rep_order (ty, r) (ty', r'))
          | _ => Int.compare (nut_rank left, nut_rank right)

    fun rep_option_compare (NONE, NONE) = EQUAL
      | rep_option_compare (NONE, SOME _) = LESS
      | rep_option_compare (SOME _, NONE) = GREATER
      | rep_option_compare (SOME left, SOME right) = rep_compare (left, right)

    (* What a node's result depends on besides the node: the representation
       of each of its free bound variables and the polarity. *)
    fun key_compare ((reps, polarity), (reps', polarity')) =
      then_order (lex_order rep_option_compare (reps, reps'))
        (fn () => Int.compare (polarity_rank polarity,
                               polarity_rank polarity'))
  end

  type memo_key = rep option list * Util.polarity

  (* [fv] is the free bound variables of [node] by level, as the variable
     nuts.  A bound variable's index is its level, and nested binders have
     distinct levels, so the level identifies the variable. *)
  type entry =
    {id : int, node : nut, fv : nut list,
     memo : (memo_key, nut) Redblackmap.dict ref}

  datatype cache = Cache of
    {nodes : (nut, entry) Redblackmap.dict ref, next : int ref,
     calls : int ref, hits : int ref}

  fun new_cache () =
    Cache {nodes = ref (Redblackmap.mkDict nut_compare), next = ref 0,
           calls = ref 0, hits = ref 0}

  fun cache_stats (Cache {nodes, calls, hits, ...}) =
    {nodes = Redblackmap.numItems (!nodes), calls = !calls, hits = !hits}

  fun level_of (BoundName (level, _, _, _)) = level
    | level_of nut = raise NUT ("Refute_ModelFinder_Nut.level_of", [nut])

  fun binder_variables (Tuple (_, _, nuts)) =
        List.concat (map binder_variables nuts)
    | binder_variables nut = [nut]

  fun kids nut =
    case nut of
        Op1 (_, _, _, first) => [first]
      | Op2 (_, _, _, first, second) => [first, second]
      | Op3 (_, _, _, first, second, third) => [first, second, third]
      | Tuple (_, _, nuts) => nuts
      | Construct (selectors, _, _, arguments) => selectors @ arguments
      | _ => []

  fun with_kids nut new =
    case (nut, new) of
        (Op1 (operator, ty, representation, _), [first]) =>
          Op1 (operator, ty, representation, first)
      | (Op2 (operator, ty, representation, _, _), [first, second]) =>
          Op2 (operator, ty, representation, first, second)
      | (Op3 (operator, ty, representation, _, _, _),
         [first, second, third]) =>
          Op3 (operator, ty, representation, first, second, third)
      | (Tuple (ty, representation, _), _) => Tuple (ty, representation, new)
      | (Construct (selectors, ty, representation, _), _) =>
          let val (selectors', arguments') =
            (List.take (new, length selectors),
             List.drop (new, length selectors))
          in Construct (selectors', ty, representation, arguments') end
      | _ => nut

  fun fv_union ([], ys) = ys
    | fv_union (xs, []) = xs
    | fv_union (xs as x :: xs', ys as y :: ys') =
        (case Int.compare (level_of x, level_of y) of
             EQUAL => x :: fv_union (xs', ys')
           | LESS => x :: fv_union (xs', ys)
           | GREATER => y :: fv_union (xs, ys'))

  fun fv_remove variables free =
    let val levels = map level_of variables
    in
      List.filter (fn variable => not (Lib.mem (level_of variable) levels))
        free
    end

  (* The free bound variables of a node from those of its children. *)
  fun fv_of nut kid_fvs =
    case (nut, kid_fvs) of
        (BoundName _, _) => [nut]
      | (Op2 (operator, _, _, binder, _), [_, body_fv]) =>
          if operator = All orelse operator = Exist orelse
             operator = Lambda
          then fv_remove (binder_variables binder) body_fv
          else List.foldl fv_union [] kid_fvs
      | (Op3 (Let, _, _, binder, _, _), [_, value_fv, body_fv]) =>
          fv_union (value_fv, fv_remove (binder_variables binder) body_fv)
      | _ => List.foldl fv_union [] kid_fvs

  (* The canonical entry of a nut: the nut itself when it is already in the
     table, otherwise made from the canonical entries of its children. *)
  fun canon_entry (cache as Cache {nodes, next, ...}) nut : entry =
    case Redblackmap.peek (!nodes, nut) of
        SOME entry => entry
      | NONE =>
          let
            val children = kids nut
            val entries = map (canon_entry cache) children
            val nut' =
              if null children orelse
                 ListPair.all Portable.pointer_eq
                   (children, map #node entries)
              then nut
              else with_kids nut (map #node entries)
          in
            case Redblackmap.peek (!nodes, nut') of
                SOME entry => entry
              | NONE =>
                  let
                    val entry =
                      {id = !next, node = nut',
                       fv = fv_of nut' (map #fv entries),
                       memo = ref (Redblackmap.mkDict key_compare)}
                  in
                    next := !next + 1;
                    nodes := Redblackmap.insert (!nodes, nut', entry);
                    entry
                  end
          end

  fun canon cache nut = #node (canon_entry cache nut)

  (* [substitute_in_nut needle replacement body] over canonical nuts: the
     same replacement at the same leaves, each distinct node visited once,
     and nodes with no free occurrence of a bound-variable needle left
     alone. *)
  fun substitute_in_dag cache needle replacement body =
    let
      val needle_level = case needle of
          BoundName (level, _, _, _) => SOME level
        | _ => NONE
      val done = ref (Redblackmap.mkDict Int.compare)
      fun visit (entry : entry) =
        case Redblackmap.peek (!done, #id entry) of
            SOME result => result
          | NONE =>
              let
                val nut = #node entry
                val untouched = case needle_level of
                    SOME level =>
                      not (List.exists (fn variable =>
                             level_of variable = level) (#fv entry))
                  | NONE => false
                val result =
                  if untouched then nut
                  else
                    case kids nut of
                        [] => if nut = needle then replacement else nut
                      | children =>
                          canon cache
                            (with_kids nut
                               (map (visit o canon_entry cache) children))
              in
                done := Redblackmap.insert (!done, #id entry, result);
                result
              end
    in
      visit (canon_entry cache body)
    end

  (* With a cache the work is the cache's: every
     call of [aux] is looked up by its node, the representations of the
     node's free bound variables and the polarity, and
     the guard's body is substituted over the DAG.  Without one the pass is
     upstream's tree recursion, which [check_sharing] in the assembly and the
     selftests compare the DAG's expansion against. *)
  fun choose_reps_with cache
        (scope as {card_assigns, data_types, ofs, ...} : scope)
        unsound table nut =
    let
      val bool_atom = MFR.Atom (2, MFS.offset_of_type ofs Type.bool)
      fun bool_rep polarity optional =
        if polarity = Util.Neut andalso optional then MFR.Opt bool_atom
        else MFR.Formula polarity
      (* The closure and the composition range over every value of their
         carrier: over one the scope represents in part, a path outside the
         atoms may exist.  The liberal problem reads the atoms alone. *)
      fun open_carrier ty =
        not unsound andalso not (MFS.is_complete_type scope true ty)
      (* A free choice of a concrete type: a read exact in its one
         extension is definite. *)
      fun chosen_outside ty nut =
        MFS.is_concrete_type scope true ty andalso is_free_choice nut
      fun unknown_boolean constant ty polarity =
        let val effective_polarity =
          if unsound then Util.flip_polarity polarity else polarity
        in
          case effective_polarity of
              Util.Pos => Cst (False, ty, MFR.Formula Util.Pos)
            | Util.Neg => Cst (True, ty, MFR.Formula Util.Neg)
            | Util.Neut => Cst (constant, ty, MFR.Opt bool_atom)
        end
      fun triad first second =
        s_op2 Triad (type_of first) (MFR.Opt bool_atom) first second
      fun triad_fn f = triad (f Util.Pos) (f Util.Neg)
      fun unrepify table polarity needle body =
        let val ty = type_of needle
          val replacement = Cst (if MFH.is_fun_type ty then Unknown else Unrep,
                                 ty, MFR.Any)
        in
          aux table polarity
            (case cache of
                 NONE => substitute_in_nut needle replacement body
               | SOME c => substitute_in_dag c needle replacement body)
        end
      and aux table polarity candidate =
        case cache of
            NONE => compute table polarity candidate
          | SOME (c as Cache {calls, hits, ...}) =>
              let
                val entry = canon_entry c candidate
                val key =
                  (map (NameTable.lookup table) (#fv entry), polarity)
                val _ = calls := !calls + 1
              in
                case Redblackmap.peek (!(#memo entry), key) of
                    SOME result => (hits := !hits + 1; result)
                  | NONE =>
                      let
                        val result = canon c
                          (compute table polarity (#node entry))
                      in
                        #memo entry :=
                          Redblackmap.insert (!(#memo entry), key, result);
                        result
                      end
              end
      and compute table polarity candidate =
        let
          fun gsub polarity item = aux table polarity item
          fun sub item = gsub Util.Neut item
          fun definition operator ty first second =
            s_op2 operator ty (MFR.Formula Util.Neut) (sub first) (sub second)
        in
          case candidate of
              Cst (False, ty, _) =>
                Cst (False, ty, MFR.Formula Util.Neut)
            | Cst (True, ty, _) =>
                Cst (True, ty, MFR.Formula Util.Neut)
            | Cst (Num value, ty, _) =>
                if MFH.is_bitword_type ty then
                  let
                    val representation =
                      MFR.best_opt_set_rep_for_type scope ty
                  in
                    Cst (if MFP.is_twos_complement_representable
                               (#bits scope) value
                         then Num value else Unrep,
                      ty, representation)
                  end
                else if MFH.is_word_fragment card_assigns ty then
                  (* A literal is a lookup in the
                     carrier's list of values, and unrepresentable when
                     absent. *)
                  let
                    val (cardinality, offset) = MFS.spec_of_type scope ty
                    val atom = MFR.Atom (cardinality, offset)
                  in
                    case MFS.word_value_index scope ty (Int.toLarge value) of
                        SOME index => Cst (Num index, ty, atom)
                      | NONE => Cst (Unrep, ty, MFR.Opt atom)
                  end
                else
                  let
                    val (cardinality, offset) = MFS.spec_of_type scope ty
                    val representable =
                      if ty = MFH.int_type then
                        MFP.atom_for_int (cardinality, offset) value <> ~1
                      else value >= 0 andalso value < cardinality
                    val atom = MFR.Atom (cardinality, offset)
                  in
                    if representable then Cst (Num value, ty, atom)
                    else Cst (Unrep, ty, MFR.Opt atom)
                  end
            | Cst (WordValue value, ty, _) =>
                (* as a [Num] on a word carrier *)
                let
                  val (cardinality, offset) = MFS.spec_of_type scope ty
                  val atom = MFR.Atom (cardinality, offset)
                in
                  case (if MFH.is_word_fragment card_assigns ty
                        then MFS.word_value_index scope ty value else NONE) of
                      SOME index => Cst (Num index, ty, atom)
                    | NONE => Cst (Unrep, ty, MFR.Opt atom)
                end
            | Cst (Oversized, ty, _) =>
                (* No carrier holds a literal
                   beyond ML's [int]. *)
                Cst (Unrep, ty,
                  if MFH.is_bitword_type ty then
                    MFR.best_opt_set_rep_for_type scope ty
                  else MFR.Opt (MFR.Atom (MFS.spec_of_type scope ty)))
            | Cst (Suc, ty, _) =>
                let val atom = MFR.Atom
                  (MFS.spec_of_type scope (domain_type ty))
                in Cst (Suc, ty, MFR.Func (atom, MFR.Opt atom)) end
            | Cst (Fracs, ty, _) =>
                Cst (Fracs, ty, MFR.best_non_opt_set_rep_for_type scope ty)
            | Cst (NormFrac, ty, _) =>
                let val atom = MFR.Atom
                  (MFS.spec_of_type scope (domain_type ty))
                in
                  Cst (NormFrac, ty,
                    MFR.Func (atom,
                      MFR.Func (atom, MFR.Opt (MFR.Struct [atom, atom]))))
                end
            | Cst (WordRow name, ty, _) =>
                (* a registry row's operation,
                   read from its table *)
                aux table polarity (table_constant scope name ty)
            | Cst (WordTable (name, columns), ty, _) =>
                (* The table of a registry row:
                   argument atoms of the positions' carriers, and the result
                   an optional atom of the result's. *)
                let
                  val row = Option.valOf
                    (Refute_ModelFinder_Words.find_named name)
                  val (domains, range) = boolSyntax.strip_fun ty
                  fun atom_of (shape, position_ty) =
                    case shape of
                        Refute_ModelFinder_Words.Bool => bool_atom
                      | _ => MFR.Atom (MFS.spec_of_type scope position_ty)
                  val result = MFR.Opt (atom_of (#res row, range))
                in
                  Cst (WordTable (name, columns), ty,
                    List.foldr MFR.Func result
                      (map atom_of (ListPair.zipEq (#args row, domains))))
                end
            | Cst (constant, ty, _) =>
                (case fragment_replacement scope constant ty of
                     SOME replacement => aux table polarity
                       replacement
                   | NONE =>
                if constant = Unknown orelse constant = Unrep then
                  if MFH.is_boolean_type ty then
                    unknown_boolean constant ty polarity
                  else
                    Cst (constant, ty,
                      MFR.best_opt_set_rep_for_type scope ty)
                else if constant = WordNeg orelse constant = WordNot then
                  (* An exact carrier reads negation and complement as a
                     subtraction from a base. *)
                  let
                    val word_ty = domain_type ty
                    val width = MFH.word_width word_ty
                    val base = if constant = WordNeg then 0
                      else Util.reasonable_power 2 width - 1
                  in
                    aux table polarity
                      (word_subtract_from word_ty base)
                  end
                else if Lib.mem constant
                    [Add, Subtract, Multiply, Divide, Gcd, Lcm] then
                  let
                    val _ = check_carrier_budget scope
                      (constant = Multiply) ty
                    val number_ty = domain_type ty
                    val atom = MFR.Atom (MFS.spec_of_type scope number_ty)
                    (* The modular ring is total at a word type: every
                       operation wraps into the carrier. *)
                    val total = MFH.is_word_type number_ty orelse
                      (number_ty = MFH.num_type andalso
                       (constant = Subtract orelse constant = Divide orelse
                        constant = Gcd))
                    val range = if total then atom else MFR.Opt atom
                  in Cst (constant, ty,
                       MFR.Func (atom, MFR.Func (atom, range))) end
                else if Lib.mem constant
                    [NatToWord, WordToNat, NatToChar, CharToNat] then
                  let
                    val _ = check_carrier_budget scope false ty
                    val (domain_card, domain_offset) =
                      MFS.spec_of_type scope (domain_type ty)
                    val (range_card, range_offset) =
                      MFS.spec_of_type scope (range_type ty)
                    (* [n2w] wraps, so it is total whatever the carriers are.
                       [w2n] needs a numeric carrier holding every word value;
                       [CHR] is unspecified at or above 256 and [ORD] needs a
                       [num] carrier holding every code, so those three are
                       total exactly when the domain fits the range. *)
                    val total = constant = NatToWord orelse
                      domain_card <= range_card
                    val range = MFR.Atom (range_card, range_offset)
                  in
                    Cst (constant, ty,
                      MFR.Func (MFR.Atom (domain_card, domain_offset),
                        if total then range else MFR.Opt range))
                  end
                else if Lib.mem constant [WordAnd, WordOr, WordXor] then
                  let
                    val _ = check_carrier_budget scope false ty
                    val atom = MFR.Atom
                      (MFS.spec_of_type scope (domain_type ty))
                  in
                    Cst (constant, ty,
                      MFR.Func (atom, MFR.Func (atom, atom)))
                  end
                else if Lib.mem constant [WordShl, WordShr, WordAsr] then
                  let
                    val _ = check_carrier_budget scope (constant = WordShl) ty
                    val word_atom = MFR.Atom
                      (MFS.spec_of_type scope (domain_type ty))
                    val count_atom = MFR.Atom
                      (MFS.spec_of_type scope
                        (domain_type (range_type ty)))
                  in
                    Cst (constant, ty,
                      MFR.Func (word_atom, MFR.Func (count_atom, word_atom)))
                  end
                else if constant = NatToInt orelse constant = IntToNat then
                  let
                    val (domain_card, domain_offset) =
                      MFS.spec_of_type scope (domain_type ty)
                    val (range_card, range_offset) =
                      MFS.spec_of_type scope (range_type ty)
                    (* The largest nat atom is [domain_card - 1]; Nitpick
                       asks for [domain_card + 1] and so refuses two
                       total instances per scope. *)
                    val total =
                      not (MFH.is_bitword_type (domain_type ty)) andalso
                      (if constant = NatToInt then
                         MFP.max_int_for_card range_card >= domain_card - 1
                       else
                         MFP.max_int_for_card domain_card < range_card)
                    val range = MFR.Atom (range_card, range_offset)
                  in
                    Cst (constant, ty,
                      MFR.Func (MFR.Atom (domain_card, domain_offset),
                        if total then range else MFR.Opt range))
                  end
                else
                  (* closes the case over [fragment_replacement] *)
                  Cst (constant, ty, MFR.best_set_rep_for_type scope ty))
            | Op1 (Not, ty, _, first) =>
                (case gsub (Util.flip_polarity polarity) first of
                     Op2 (Triad, _, _, positive, negative) =>
                       triad
                         (s_op1 Not ty (MFR.Formula Util.Pos) negative)
                         (s_op1 Not ty (MFR.Formula Util.Neg) positive)
                   | first' => s_op1 Not ty
                       (MFR.flip_rep_polarity (rep_of first')) first')
            | Op1 (IsUnknown, ty, _, first) =>
                let val first' = sub first
                in
                  if MFR.is_opt_rep (rep_of first') then
                    Op1 (IsUnknown, ty, MFR.Formula Util.Neut, first')
                  else Cst (False, ty, MFR.Formula Util.Neut)
                end
            (* The argument is read at positive polarity, whatever the
               enclosing formula is, and the node is an exact Boolean. *)
            | Op1 (Definite, ty, _, first) =>
                Op1 (Definite, ty, MFR.Formula Util.Neut,
                  aux table Util.Pos first)
            (* The sound reading, also in the liberal problem; the tree
               pass keeps the two caches' variants apart. *)
            | Op1 (SoundDefinite, ty, _, first) =>
                Op1 (SoundDefinite, ty, MFR.Formula Util.Neut,
                  choose_reps_with NONE scope false table first)
            (* FINITE over a type with finitely many values was folded
               to true before; what is left is true only of a free
               variable false outside its atoms. *)
            | Op1 (Finite, ty, _, first) =>
                if not unsound andalso
                   chosen_outside (domain_type (type_of first)) (sub first)
                then
                  aux table polarity (Cst (True, ty, MFR.Any))
                else if not unsound then unknown_boolean Unknown ty polarity
                else
                  let
                    val first' = sub first
                    val optional = MFR.is_opt_rep (rep_of first')
                  in
                    (* [deviation from upstream] optional FINITE is the
                       same unknown Boolean as Cst Unknown, including the
                       polarity flip.  The liberal problem's sets are
                       finite: a positive FINITE there is the exact
                       Boolean, which Kodkod encodes as True. *)
                    if optional andalso polarity <> Util.Neut then
                      unknown_boolean Unknown ty polarity
                    else
                      s_op1 Finite ty
                        (bool_rep (if polarity = Util.Pos then Util.Neut
                                   else polarity) optional)
                        first'
                  end
            | Op1 (operator, ty, _, first) =>
                let
                  val first' = sub first
                  fun open_closure carrier =
                    open_carrier carrier andalso
                    not (chosen_outside carrier first')
                  val optional = MFR.is_opt_rep (rep_of first') orelse
                    (operator = Closure andalso
                     open_closure (#1 (MFR.binary_rel_types (type_of first))))
                  val representation =
                    if optional then MFR.best_opt_set_rep_for_type scope ty
                    else MFR.best_non_opt_set_rep_for_type scope ty
                in
                  (* An optional Boolean read as a formula of a polarity,
                     such as [FST] of a pair whose parts may be unknown, is
                     cast to that polarity as a name is: [to_f] takes no
                     optional Boolean. *)
                  if polarity <> Util.Neut andalso MFH.is_boolean_type ty
                     andalso MFR.is_opt_rep representation
                  then s_op1 Cast ty (MFR.Formula polarity)
                    (s_op1 operator ty representation first')
                  else s_op1 operator ty representation first'
                end
            | Op2 (Less, ty, _, first, second) =>
                (* at a value-list carrier the order is a table *)
                if MFH.is_word_fragment card_assigns (type_of first) then
                  aux table polarity
                    (table_apply scope
                       (if MFH.is_char_type (type_of first) then "char_lt"
                        else "word_lo") first second)
                else
                let
                  val _ = check_carrier_budget scope false (type_of first)
                  val first' = sub first
                  val second' = sub second
                  val optional = List.exists
                    (MFR.is_opt_rep o rep_of) [first', second']
                  (* A [num] literal above the
                     fragment is above every value the carrier holds, so
                     the order against a represented value is decided. *)
                  fun above_fragment nut =
                    (type_of nut = MFH.num_type orelse
                     type_of nut = MFH.unsigned_bitword_type) andalso
                    (case nut of
                         Cst (Oversized, _, _) => true
                       | Cst (Num value, ty, _) =>
                           not (if MFH.is_bitword_type ty then
                                  MFP.is_twos_complement_representable
                                    (#bits scope) value
                                else value < #1 (MFS.spec_of_type scope ty))
                       | _ => false)
                in
                  if above_fragment second andalso
                     not (above_fragment first) andalso
                     not (MFR.is_opt_rep (rep_of first')) then
                    Cst (True, ty, MFR.Formula Util.Neut)
                  else if above_fragment first andalso
                          not (above_fragment second) andalso
                          not (MFR.is_opt_rep (rep_of second')) then
                    Cst (False, ty, MFR.Formula Util.Neut)
                  else
                  s_op2 Less ty (bool_rep polarity optional) first' second'
                end
            | Op2 (SignedLess, ty, _, first, second) =>
                (* A signed order is read from its
                   table at a fragment carrier, and as the unsigned order of
                   operands shifted by the sign bit at an exact one. *)
                if MFH.is_word_fragment card_assigns (type_of first) then
                  aux table polarity
                    (table_apply scope "word_lt" first second)
                else
                  aux table polarity
                    (Op2 (Less, ty, MFR.Any, word_add_sign_bit first,
                          word_add_sign_bit second))
            | Op2 (DefEq, ty, _, first, second) =>
                definition DefEq ty first second
            | Op2 (DefCompat, ty, _, first, second) =>
                definition DefCompat ty first second
            | Op2 (DefWithin, ty, _, first, second) =>
                definition DefWithin ty first second
            | Op2 (Eq, ty, _, first, second) =>
                let
                  val first' = sub first
                  val second' = sub second
                  fun non_opt_case () =
                    s_op2 Eq ty (MFR.Formula polarity) first' second'
                  fun opt_opt_case () =
                    if polarity = Util.Neut then
                      triad_fn (fn p =>
                        s_op2 Eq ty (MFR.Formula p) first' second')
                    else non_opt_case ()
                  fun hybrid_case optional_side =
                    if is_constructive optional_side then
                      s_op2 Eq ty (MFR.Formula Util.Neut) first' second'
                    else opt_opt_case ()
                in
                  (* concreteness is of the scope *)
                  (* Two atom variables denote their atoms' values, so
                     they are equal exactly when the atoms are (README,
                     "Encodings").  An assignment's parameters stand for
                     every value of their atoms and compare as any term. *)
                  if unsound orelse polarity = Util.Neg orelse
                     MFS.is_concrete_type scope true (type_of first) orelse
                     (is_atom_var first andalso is_atom_var second) then
                    case (MFR.is_opt_rep (rep_of first'),
                          MFR.is_opt_rep (rep_of second')) of
                        (true, true) => opt_opt_case ()
                      | (true, false) => hybrid_case first'
                      | (false, true) => hybrid_case second'
                      | (false, false) => non_opt_case ()
                  else
                    (* On a codatatype, one atom none of whose unfolding
                       is inexact ([exact_common_for] in the Kodkod
                       translation). *)
                    let val positive =
                      case MFS.data_type_spec (#data_types scope)
                             (type_of first) of
                          SOME {co = true, ...} =>
                            Op2 (ExactEq, ty, MFR.Formula Util.Pos,
                                 first', second')
                        | _ => Cst (False, ty, MFR.Formula Util.Pos)
                    in
                      if polarity = Util.Neut then
                        triad positive (gsub Util.Neg candidate)
                      else positive
                    end
                end
            | Op2 (Apply, ty, _, first, second) =>
                let
                  val first' = sub first
                  val second' = sub second
                  val function_ty = type_of first'
                  val function_rep = rep_of first'
                  val optional =
                    MFR.is_opt_rep function_rep orelse
                    MFR.is_opt_rep (rep_of second')
                  val range_rep =
                    if MFH.is_boolean_type ty then
                      bool_rep polarity optional
                    else
                      let val base = MFR.lazy_range_rep ofs function_ty
                        (fn () => MFH.card_of_type card_assigns ty)
                        (MFR.unopt_rep function_rep)
                      in
                        if optional then MFR.opt_rep ofs ty base else base
                      end
                in s_op2 Apply ty range_rep first' second' end
            | Op2 (Lambda, ty, _, binder, body) =>
                (case MFR.best_set_rep_for_type scope ty of
                     representation as MFR.Func (domain_rep, _) =>
                       let
                         val table' = NameTable.update
                           (binder, domain_rep) table
                         val binder' = aux table' Util.Neut binder
                         val body' = aux table' Util.Neut body
                         val representation' =
                           if MFR.is_opt_rep (rep_of body') then
                             MFR.opt_rep ofs ty representation
                           else MFR.unopt_rep representation
                       in
                         s_op2 Lambda ty representation' binder' body'
                       end
                   | _ => raise NUT
                       ("Refute_ModelFinder_Nut.choose_reps_in_nut",
                        [candidate]))
            | Op2 (operator, ty, _, binder, body) =>
                if operator = All orelse operator = Exist then
                  let
                    val table' = List.foldl
                      (fn (variable, current) =>
                        choose_rep_for_bound_var scope variable current)
                      table (untuple (fn item => item) binder)
                    val binder' = aux table' polarity binder
                    val body' = aux table' polarity body
                  in
                    if polarity = Util.Neut andalso
                       MFR.is_opt_rep (rep_of body') then
                      triad_fn (fn p => gsub p candidate)
                    else
                      let
                        val quantified = s_op2 operator ty
                          (MFR.Formula polarity) binder' body'
                        (* completeness is of the scope, and a
                           quantifier over atom variables or an
                           assignment's parameters ranges over the atoms
                           (README, "Encodings") *)
                        val omit_guard =
                          (unsound andalso
                           ((polarity = Util.Pos) = (operator = All))) orelse
                          MFS.is_complete_type scope true
                            (type_of binder) orelse
                          List.all ranges_over_atoms
                            (untuple (fn item => item) binder)
                      in
                        if omit_guard then quantified
                        else
                          let
                            val connective =
                              if operator = All then And else Or
                            val unrepified = unrepify table
                              polarity binder body
                          in
                            s_op2 connective ty
                              (MFR.min_rep (rep_of quantified)
                                (rep_of unrepified))
                              quantified unrepified
                          end
                      end
                  end
                else if operator = Or orelse operator = And then
                  let
                    val first' = gsub polarity binder
                    val second' = gsub polarity body
                  in
                    ((if polarity = Util.Neut then
                        case (MFR.is_opt_rep (rep_of first'),
                              MFR.is_opt_rep (rep_of second')) of
                            (true, true) => triad_fn
                              (fn p => gsub p candidate)
                          | (true, false) =>
                              s_op2 operator ty (MFR.Opt bool_atom)
                                (triad_fn (fn p =>
                                   gsub p binder)) second'
                          | (false, true) =>
                              s_op2 operator ty (MFR.Opt bool_atom) first'
                                (triad_fn (fn p =>
                                   gsub p body))
                          | (false, false) => raise Util.SAME ()
                      else raise Util.SAME ())
                     handle Util.SAME () =>
                       s_op2 operator ty (MFR.Formula polarity)
                         first' second')
                  end
                else
                  let
                    val first' = sub binder
                    val second' = sub body
                    val base = MFR.best_non_opt_set_rep_for_type scope ty
                    fun open_composition middle =
                      open_carrier middle andalso
                      not (List.all (chosen_outside middle) [first', second'])
                    val optional = List.exists
                      (MFR.is_opt_rep o rep_of) [first', second'] orelse
                      (operator = Composition andalso
                       open_composition
                         (#2 (MFR.binary_rel_types (type_of binder))))
                    val representation =
                      if optional then MFR.opt_rep ofs ty base else base
                  in s_op2 operator ty representation first' second' end
            | Op3 (Let, ty, _, binder, value, body) =>
                let
                  val value' = sub value
                  val value_rep = rep_of value'
                  val table' = NameTable.update (binder, value_rep) table
                  val binder' = modify_name_rep binder value_rep
                  val body' = aux table' polarity body
                in s_op3 Let ty (rep_of body') binder' value' body' end
            | Op3 (If, ty, _, condition, left, right) =>
                let
                  val condition' = sub condition
                  val left' = gsub polarity left
                  val right' = gsub polarity right
                  val optional_condition = MFR.is_opt_rep (rep_of condition')
                in
                  (* A Boolean [if] comes at any polarity: its branches may
                     be formulas of opposite polarities (an [unknown] the
                     liberal problem flips), and [to_f] takes no optional
                     Boolean, so one is cast as a name is. *)
                  if MFH.is_boolean_type ty then
                    if optional_condition then
                      let
                        val node = s_op3 If ty (MFR.Opt bool_atom)
                          condition' left' right'
                      in
                        if polarity = Util.Neut then node
                        else s_op1 Cast ty (MFR.Formula polarity) node
                      end
                    else
                      s_op3 If ty
                        (bool_rep polarity
                           (MFR.is_opt_rep (rep_of left') orelse
                            MFR.is_opt_rep (rep_of right')))
                        condition' left' right'
                  else
                    let
                      val minimum =
                        MFR.min_rep (rep_of left') (rep_of right')
                    in
                      s_op3 If ty
                        (if optional_condition then
                           MFR.opt_rep ofs ty minimum
                         else minimum)
                        condition' left' right'
                    end
                end
            | Tuple (ty, _, nuts) =>
                let
                  val reps = map
                    (MFR.best_one_rep_for_type scope o type_of) nuts
                  val nuts' = map sub nuts
                  val base = MFR.Struct reps
                  val representation =
                    if List.exists (MFR.is_opt_rep o rep_of) nuts' then
                      MFR.opt_rep ofs ty base
                    else base
                in s_tuple ty representation nuts' end
            | Construct (selectors, ty, _, arguments) =>
                let
                  val arguments' = map sub arguments
                  val representation = MFR.best_one_rep_for_type scope ty
                  val constructor = constructor_for_construct
                    data_types selectors ty
                  val spec = MFS.constr_spec data_types constructor
                  val optional = not (#total spec) orelse
                    List.exists (MFR.is_opt_rep o rep_of) arguments'
                in
                  Construct (map sub selectors, ty,
                    if optional then MFR.Opt representation
                    else representation, arguments')
                end
            | _ =>
                let
                  val representation = the_name table candidate
                  val named = modify_name_rep candidate representation
                in
                  if polarity = Util.Neut orelse
                     not (MFH.is_boolean_type (type_of named)) orelse
                     not (MFR.is_opt_rep representation) then
                    named
                  else
                    s_op1 Cast (type_of named) (MFR.Formula polarity) named
                end
        end
    in
      aux table Util.Pos nut
    end

  val choose_reps_in_nut = choose_reps_with NONE
  fun choose_reps_in_nut_shared cache = choose_reps_with (SOME cache)

  (* The distinct nodes below a canonical nut and
     the size of the tree they stand for. *)
  fun dag_size cache nut =
    let
      val sizes = ref (Redblackmap.mkDict Int.compare)
      fun size (entry : entry) =
        case Redblackmap.peek (!sizes, #id entry) of
            SOME total => total
          | NONE =>
              let
                val total = List.foldl (fn (kid, sum) =>
                  sum + size (canon_entry cache kid))
                  (1 : IntInf.int) (kids (#node entry))
              in
                sizes := Redblackmap.insert (!sizes, #id entry, total);
                total
              end
      val tree = size (canon_entry cache nut)
    in
      (Redblackmap.numItems (!sizes), tree)
    end

  (* The levels of the let-bound names that stand
     for shared nodes lie above those of any bound variable. *)
  val register_level = 1000000

  (* The positions of a node whose child may be a shared register: the
     operands of the connectives and the body of a quantifier, which read
     their formula operands without looking at the operand's polarity or
     structure.  A node that reads its parts as relations is left out. *)
  fun register_positions nut =
    case nut of
        Op1 (Not, _, MFR.Formula _, _) => [0]
      | Op2 (operator, _, representation, _, _) =>
          if operator = And orelse operator = Or orelse operator = Triad then
            [0, 1]
          else if (operator = All orelse operator = Exist) andalso
                  (case representation of MFR.Formula _ => true
                                        | _ => false) then
            [1]
          else []
      | Op3 (If, _, MFR.Formula _, _, _, _) => [1, 2]
      | _ => []

  fun is_sound_definite (Op1 (SoundDefinite, _, _, _)) = true
    | is_sound_definite _ = false

  fun can_register nut =
    (case nut of Op1 _ => true | Op2 _ => true | Op3 _ => true | _ => false)
    andalso (case rep_of nut of MFR.Formula _ => true | _ => false)

  fun indexed items = ListPair.zip (List.tabulate (length items, fn i => i),
    items)

  (* [share_nut cache nut] is [nut], a canonical DAG, as a tree: a Formula
     node that two or more registered positions of the DAG hold becomes a
     let-bound name, bound as deep as its free bound variables allow (just
     inside the binder of the innermost one), the bindings of one place in
     the order their uses need.  [expand_shared] undoes it.  A
     [SoundDefinite] guard is left as a tree, sharing nothing with its
     context: Kodkod reads its operand as the sound problem, and a binding
     placed outside it would be read as the enclosing one. *)
  fun share_nut cache root =
    let
      val counts = ref (Redblackmap.mkDict Int.compare)
      val seen = ref (Redblackmap.mkDict Int.compare)
      fun count_visit (entry : entry) =
        if Option.isSome (Redblackmap.peek (!seen, #id entry)) orelse
           is_sound_definite (#node entry) then ()
        else
          let val nut = #node entry
              val positions = register_positions nut
          in
            seen := Redblackmap.insert (!seen, #id entry, ());
            List.app (fn (index, kid) =>
              let val kid_entry = canon_entry cache kid
              in
                (if Lib.mem index positions andalso can_register kid then
                   counts := Redblackmap.insert (!counts, #id kid_entry,
                     1 + Option.getOpt
                       (Redblackmap.peek (!counts, #id kid_entry), 0))
                 else ());
                count_visit kid_entry
              end) (indexed (kids nut))
          end
      val _ = count_visit (canon_entry cache root)
      fun shared (entry : entry) =
        case Redblackmap.peek (!counts, #id entry) of
            SOME count => count >= 2
          | NONE => false
      fun home (entry : entry) =
        case List.rev (#fv entry) of
            [] => NONE
          | variable :: _ => SOME (level_of variable)
      fun leaf (entry : entry) =
        BoundName (register_level + #id entry, type_of (#node entry),
                   MFR.Formula Util.Neut, "share" ^ Int.toString (#id entry))
      (* shared id -> (entry, value, ids it uses, order of completion) *)
      val defined = ref (Redblackmap.mkDict Int.compare)
      val bodies = ref (Redblackmap.mkDict Int.compare)
      val completed = ref 0
      fun merge_ids ([], ys) = ys
        | merge_ids (xs, []) = xs
        | merge_ids (xs as x :: xs', ys as y :: ys') =
            (case Int.compare (x, y) of
                 EQUAL => x :: merge_ids (xs', ys')
               | LESS => x :: merge_ids (xs', ys)
               | GREATER => y :: merge_ids (xs, ys'))
      fun definition_of (entry : entry) =
        case Redblackmap.peek (!defined, #id entry) of
            SOME definition => definition
          | NONE =>
              let
                val (value, uses) = expand_body entry
                val definition = (entry, value, uses, !completed)
              in
                completed := !completed + 1;
                defined := Redblackmap.insert (!defined, #id entry, definition);
                definition
              end
      and expand_kid nut index (entry : entry) =
        if shared entry andalso Lib.mem index (register_positions nut) then
          (ignore (definition_of entry); (leaf entry, [#id entry]))
        else expand_body entry
      and expand_body (entry : entry) =
        case Redblackmap.peek (!bodies, #id entry) of
            SOME result => result
          | NONE =>
            if is_sound_definite (#node entry) then (#node entry, []) else
              let
                val nut = #node entry
                val results = map (fn (index, kid) =>
                  expand_kid nut index (canon_entry cache kid))
                  (indexed (kids nut))
                val uses = List.foldl merge_ids [] (map #2 results)
                val trees = map #1 results
                val result =
                  case nut of
                      Op2 (operator, _, _, binder, _) =>
                        if operator = All orelse operator = Exist orelse
                           operator = Lambda
                        then bind_in nut (binder_variables binder) 1 trees uses
                        else (with_kids nut trees, uses)
                    | Op3 (Let, _, _, binder, _, _) =>
                        bind_in nut (binder_variables binder) 2 trees uses
                    | _ => (with_kids nut trees, uses)
              in
                bodies := Redblackmap.insert (!bodies, #id entry, result);
                result
              end
      (* Wrap the body of a binder in the bindings whose names depend on the
         binder's variables. *)
      and bind_in nut variables body_index trees uses =
        let
          val levels = map level_of variables
          val (here, outside) =
            place (fn SOME level => Lib.mem level levels | NONE => false) uses
          val body = wrap here (List.nth (trees, body_index))
        in
          (with_kids nut
             (List.take (trees, body_index) @ body ::
              List.drop (trees, body_index + 1)),
           outside)
        end
      (* Split [uses] and what they use into those bound at a place, in
         the order of their completion, and the rest. *)
      and place is_here uses =
        let
          val placed = ref (Redblackmap.mkDict Int.compare)
          val visited = ref (Redblackmap.mkDict Int.compare)
          fun loop [] outside = outside
            | loop (id :: work) outside =
                if Option.isSome (Redblackmap.peek (!visited, id)) then
                  loop work outside
                else
                  let
                    val (entry, _, deeper, order) =
                      Redblackmap.find (!defined, id)
                  in
                    visited := Redblackmap.insert (!visited, id, ());
                    if is_here (home entry) then
                      (placed := Redblackmap.insert (!placed, order, id);
                       loop (deeper @ work) outside)
                    else loop work (id :: outside)
                  end
          val outside = loop uses []
        in
          (map #2 (Redblackmap.listItems (!placed)),
           List.foldl (fn (id, result) => merge_ids ([id], result))
             [] outside)
        end
      and wrap here body =
        List.foldl (fn (id, inner) =>
          let val (entry, value, _, _) = Redblackmap.find (!defined, id)
          in
            Op3 (Let, type_of inner, rep_of inner, leaf entry, value, inner)
          end) body (List.rev here)
      val (tree, uses) = expand_body (canon_entry cache root)
      val (here, outside) = place (fn NONE => true | SOME _ => false) uses
    in
      if null outside then wrap here tree
      else raise NUT ("Refute_ModelFinder_Nut.share_nut", [root])
    end

  fun expand_shared nut =
    let
      val values = ref (Redblackmap.mkDict Int.compare)
      fun go nut =
        case nut of
            Op3 (Let, _, _, BoundName (level, _, _, _), value, body) =>
              if level >= register_level then
                (values := Redblackmap.insert (!values, level, go value);
                 go body)
              else with_kids nut (map go (kids nut))
          | BoundName (level, _, _, _) =>
              if level >= register_level then
                (case Redblackmap.peek (!values, level) of
                     SOME value => value
                   | NONE => raise NUT
                       ("Refute_ModelFinder_Nut.expand_shared", [nut]))
              else nut
          | _ => (case kids nut of [] => nut | ks => with_kids nut (map go ks))
    in
      go nut
    end

  fun fresh_n_ary_index arity [] previous =
        (0, (arity, 1) :: previous)
    | fresh_n_ary_index arity ((other, index) :: rest) previous =
        if other = arity then
          (index, previous @ ((other, index + 1) :: rest))
        else
          fresh_n_ary_index arity rest ((other, index) :: previous)

  fun fresh_rel arity
        ({rels, vars, formula_reg, rel_reg} : name_pool) =
    let val (index, rels') = fresh_n_ary_index arity rels []
    in
      (index, {rels = rels', vars = vars, formula_reg = formula_reg,
               rel_reg = rel_reg})
    end

  fun fresh_var arity
        ({rels, vars, formula_reg, rel_reg} : name_pool) =
    let val (index, vars') = fresh_n_ary_index arity vars []
    in
      (index, {rels = rels, vars = vars', formula_reg = formula_reg,
               rel_reg = rel_reg})
    end

  fun fresh_formula_reg
        ({rels, vars, formula_reg, rel_reg} : name_pool) =
    (formula_reg,
     {rels = rels, vars = vars, formula_reg = formula_reg + 1,
      rel_reg = rel_reg})

  fun fresh_rel_reg
        ({rels, vars, formula_reg, rel_reg} : name_pool) =
    (rel_reg,
     {rels = rels, vars = vars, formula_reg = formula_reg,
      rel_reg = rel_reg + 1})

  fun rename_plain_var variable (variables, pool, table) =
    let
      val is_formula = rep_of variable = MFR.Formula Util.Neut
      val (index, pool') =
        if is_formula then fresh_formula_reg pool else fresh_rel_reg pool
      val renamed =
        if is_formula then
          FormulaReg (index, type_of variable, rep_of variable)
        else
          RelReg (index, type_of variable, rep_of variable)
    in
      (renamed :: variables, pool',
       NameTable.update (variable, renamed) table)
    end

  fun shape_tuple ty (representation as MFR.Struct [left_rep, right_rep])
        nuts =
        if MFH.is_pair_type ty then
          let
            val (left_ty, right_ty) = pairSyntax.dest_prod ty
            val left_arity = MFR.arity_of_rep left_rep
            val left = List.take (nuts, left_arity)
            val right = List.drop (nuts, left_arity)
          in
            Tuple (ty, representation,
              [shape_tuple left_ty left_rep left,
               shape_tuple right_ty right_rep right])
          end
        else raise NUT ("Refute_ModelFinder_Nut.shape_tuple", nuts)
    | shape_tuple ty (representation as MFR.Vect (count, element_rep))
        nuts =
        let
          val range_ty = range_type ty
          val chunk_size = length nuts div count
        in
          Tuple (ty, representation,
            map (shape_tuple range_ty element_rep)
              (Util.chunk_list chunk_size nuts))
        end
    | shape_tuple ty _ [nut] =
        if type_of nut = ty then nut
        else raise NUT ("Refute_ModelFinder_Nut.shape_tuple", [nut])
    | shape_tuple _ _ nuts =
        raise NUT ("Refute_ModelFinder_Nut.shape_tuple", nuts)

  fun rename_n_ary_var rename_free variable (variables, pool, table) =
    let
      val ty = type_of variable
      val representation = rep_of variable
      val arity = MFR.arity_of_rep representation
      val nickname = nickname_of variable
      fun construct index item_ty item_rep item_nickname =
        if rename_free then
          FreeRel (index, item_ty, item_rep, item_nickname)
        else
          BoundRel (index, item_ty, item_rep, item_nickname)
      fun fresh arity pool =
        if rename_free then fresh_rel arity pool else fresh_var arity pool
    in
      if not rename_free andalso arity > 1 then
        let
          val atom_schema = MFR.atom_schema_of_rep representation
          val type_schema = MFR.type_schema_of_rep ty representation
          fun allocate (indices, current_pool) =
            let val (index, next_pool) = fresh 1 current_pool
            in (index :: indices, next_pool) end
          val (reversed_indices, pool') =
            Lib.funpow arity allocate ([], pool)

          val indices = rev reversed_indices
          val renamed = ListPair.mapEq
            (fn (index, (atom, item_ty)) =>
              construct (1, index) item_ty (MFR.Atom atom)
                (nickname ^ " [" ^ Int.toString index ^ "]"))
            (indices, ListPair.zip (atom_schema, type_schema))
          val shaped = shape_tuple ty representation renamed
        in
          (renamed @ variables, pool',
           NameTable.update (variable, shaped) table)
        end
      else
        let
          val fixed =
            case variable of
                ConstName _ =>
                  if is_selector_like nickname andalso
                     MFH.is_bitword_type (domain_type ty) then
                    SOME (if domain_type ty = MFH.unsigned_bitword_type then
                            #2 MFP.unsigned_bit_word_sel_rel
                          else #2 MFP.signed_bit_word_sel_rel)
                  else NONE
              | _ => NONE
          val (index, pool') =
            case fixed of SOME index => (index, pool) | NONE => fresh arity pool
          val renamed = construct (arity, index) ty representation nickname
        in
          (renamed :: variables, pool',
           NameTable.update (variable, renamed) table)
        end
    end

  fun rename_free_vars variables pool table =
    let
      val (reversed, pool', table') = List.foldl
        (fn (variable, result) => rename_n_ary_var true variable result)
        ([], pool, table) variables
    in
      (rev reversed, pool', table')
    end

  fun rename_vars_in_nut pool table nut =
    case nut of
        Cst _ => nut
      | Op1 (operator, ty, representation, first) =>
          Op1 (operator, ty, representation,
            rename_vars_in_nut pool table first)
      | Op2 (operator, ty, representation, first, second) =>
          if operator = All orelse operator = Exist orelse
             operator = Lambda then
            let
              val (_, pool', table') = List.foldl
                (fn (variable, result) =>
                  rename_n_ary_var false variable result)
                ([], pool, table) (untuple (fn item => item) first)
            in
              Op2 (operator, ty, representation,
                rename_vars_in_nut pool' table' first,
                rename_vars_in_nut pool' table' second)
            end
          else
            Op2 (operator, ty, representation,
              rename_vars_in_nut pool table first,
              rename_vars_in_nut pool table second)
      | Op3 (Let, ty, representation, binder, value, body) =>
          if inline_nut value then
            let
              val value' = rename_vars_in_nut pool table value
              val table' = NameTable.update (binder, value') table
            in
              rename_vars_in_nut pool table' body
            end
          else
            let
              val (_, pool', table') = List.foldl
                (fn (variable, result) => rename_plain_var variable result)
                ([], pool, table) (untuple (fn item => item) binder)
            in
              Op3 (Let, ty, representation,
                rename_vars_in_nut pool' table' binder,
                rename_vars_in_nut pool table value,
                rename_vars_in_nut pool' table' body)
            end
      | Op3 (operator, ty, representation, first, second, third) =>
          Op3 (operator, ty, representation,
            rename_vars_in_nut pool table first,
            rename_vars_in_nut pool table second,
            rename_vars_in_nut pool table third)
      | Tuple (ty, representation, nuts) =>
          Tuple (ty, representation,
            map (rename_vars_in_nut pool table) nuts)
      | Construct (selectors, ty, representation, arguments) =>
          Construct (map (rename_vars_in_nut pool table) selectors,
            ty, representation,
            map (rename_vars_in_nut pool table) arguments)
      | _ => the_name table nut
end
