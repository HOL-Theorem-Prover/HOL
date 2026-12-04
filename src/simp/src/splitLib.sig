signature splitLib =
sig
  include Abbrev

  (* One split of a term, with the first rule that applies.  The rules
     are analysed when the conversion is built. *)
  val SPLIT_CONV : thm list -> conv

  (* Splits the first assumption that one of the assumption rules applies
     to; one that merely mentions a rule's constant is passed over. *)
  val SPLIT_ASM_TAC : thm list -> tactic

  (* One split, of the conclusion if possible, else of an assumption *)
  val SPLIT_TAC : thm list -> tactic

  (* The assumption-splitting form of a conclusion split rule *)
  val mk_asm_split : thm -> thm

  (* A rule analysed as the splitter uses it.  analyse_rule th is th
     alone; split_forms th gives the forms of th that are applied: an
     assumption rule as it is, and a conclusion rule together with its
     mk_asm_split form.  SPLIT_RULE_TAC is SPLIT_TAC over analysed
     rules. *)
  type split_rule
  val analyse_rule : thm -> split_rule
  val is_asm_rule : split_rule -> bool
  val split_forms : thm -> split_rule list
  val SPLIT_RULE_TAC : split_rule list -> tactic

  (* Datatype case split rules: for the conclusion, for assumptions, and
     both *)
  val type_split_of : hol_type -> thm
  val type_asm_split_of : hol_type -> thm
  val type_split_rules : hol_type -> thm list

  (* The datatype split rules, grouped by type, for the case constants
     applied to all their arguments in the terms, by the TypeBase of the
     given context *)
  val goal_split_rule_groups_of :
      Context.t -> term list -> (hol_type * split_rule list) list

  (* Enables the persistent [split] theorem attribute *)
  val enable_split_attribute : unit -> unit

  (* Retracts a [split] rule persistently *)
  val exclude_split : string -> unit

  (* The [split] rules; none if the attribute is not enabled *)
  val split_thms : unit -> thm list
  val named_split_thms : unit -> (string * thm) list

  (* The [split] rules of the given context, as theorems and analysed;
     none if the attribute is not enabled there *)
  val named_split_thms_of : Context.t -> (string * thm) list
  val named_split_rules_of : Context.t -> (string * split_rule) list

  (* Whether a split rule splits assumptions, and the name a split rule
     is known by (in del_split and ExclX "split:...") *)
  val is_asm_split : thm -> bool
  val split_thm_name : thm -> string
end
