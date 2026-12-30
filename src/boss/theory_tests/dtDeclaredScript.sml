Theory dtDeclared
Ancestors
  localthB
Libs
  testutils[qualified] dtReexpLib[qualified]

val simp = SIMP_CONV (srw_ss()) []
val gives = testutils.convtest

(* an ancestor's ancestor, and a library that dtReexpLib re-exports *)
val _ = gives ("simp, ancestor", simp, “foo”, “3n”)
val _ = gives ("EVAL, ancestor", EVAL, “foo”, “3n”)
val _ = gives ("simp, library", simp, “SUC n”, “n + 1”)
val _ = gives ("EVAL, library", EVAL,
               “inv R (x:'a) (y:'a)”, “(R:'a -> 'a -> bool) y x”)

(* loaded by dtReexpLib, but not declared *)
fun keeps c tm =
    if Portable.tracks_loads andalso can (CHANGED_CONV c) tm then
      raise Fail ("an undeclared rule rewrote " ^ term_to_string tm)
    else ()
val _ = keeps simp “bar”
val _ = keeps simp “delsimps1$foo n”
val _ = keeps EVAL “delsimps1$foo n”

(* the script's own definitions, before the compset is built and after *)
Definition own1_def:
  own1 n = n + 5n
End
val _ = gives ("EVAL, first definition", EVAL, “own1 4”, “9n”)
Definition own2_def:
  own2 n = own1 n + 1
End
val _ = gives ("EVAL, second definition", EVAL, “own2 4”, “10n”)
