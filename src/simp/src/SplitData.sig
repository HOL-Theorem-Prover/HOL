(* The storage of splitLib's [split] rules.  Loading this module does not
   enable the attribute: splitLib.enable_split_attribute does. *)
signature SplitData =
sig
  val initialize : {validate : Thm.thm -> unit} -> unit
  val exclude : string -> unit
  val named_rules : unit -> (string * Thm.thm) list
  val named_rules_of : Context.t -> (string * Thm.thm) list
  (* The rules of the given context by name; the table is the same value
     for as long as the rules are unchanged *)
  val rules_of : Context.t -> Thm.thm Symtab.table
end
