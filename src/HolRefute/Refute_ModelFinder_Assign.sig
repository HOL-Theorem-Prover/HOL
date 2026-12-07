(* Definitions as assignments: a defined constant's clauses become one
   formula [!x. c x = assign body] over atom parameters, and the recursion
   through what is sent decides whether that formula fixes the constant. *)
signature Refute_ModelFinder_Assign =
sig
  include Abbrev
  type clause
  val clause_arity : term -> int
  (* A clause, whose free variables satisfying the predicate are
     universal, matched against its head's atom parameters after
     eta-expansion to [arity] arguments; NONE when a pattern is no variable,
     constructor or term free of the clause's variables, or a variable of
     the clause is left free. *)
  val clause_of :
    Refute_ModelFinder_HOL.mf_context -> (term -> bool) -> int -> term ->
    clause option
  val assignment :
    Refute_ModelFinder_HOL.mf_context -> term -> int -> clause list -> term
  (* An inductive predicate or a helper of its unrolling, which keeps the
     fixpoint's own rules. *)
  val is_fixpoint_head : Refute_ModelFinder_HOL.mf_context -> term -> bool
  val mk_assign : term -> term
  val dest_assign : term -> term option
  (* Over the graph of what is sent (the assignments with their clauses,
     the choice specifications with their properties, the specialized
     copies with their fixed terms, original and the map of a term calling
     the copy to one calling the original): the assigned heads whose
     recursion has evidence that it is well-founded, and those whose has
     none. *)
  val recursion_evidence :
    Refute_ModelFinder_HOL.mf_context ->
    {assigned : (term * clause list) list,
     specifications : (term * term list) list,
     copies : {copy : term, fixed : term list, original : term,
               unspecialize : term -> term} list} ->
    {evidenced : term list, unproven : term list}
end
