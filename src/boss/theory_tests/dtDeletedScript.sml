Theory dtDeleted
Ancestors
  dtDel
Libs
  dtAltLib dtCheck

(* dtDel's deletion comes before the rules of a library that the script lists *)
val _ = dtCheck.eval_gives “dt_g 3” “6n”

(* and after those of the library that dtDel loads *)
val () = DeclaredTables.set_from_declarations ["dtDel"] []
val _ = dtCheck.eval_stuck “dt_g 3”
