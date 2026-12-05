Theory splitParent[bare]
Ancestors bool
Libs HolKernel Parse boolLib splitLib splitPersistLib

val _ = Theory.add_ML_dependency "splitPersistLib"

Theorem bool_split[split] = splitLib.type_split_of bool

(* A [split] rule whose name is bound again, here to another split rule,
   is not passed on to descendants *)
Theorem rebound_split[split] = splitLib.type_split_of bool
Theorem rebound_split[allow_rebind] = splitLib.type_asm_split_of bool
