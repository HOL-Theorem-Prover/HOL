structure dtCheck =
struct
open HolKernel boolLib

fun fail_with msg tm = raise Fail (msg ^ ": " ^ term_to_string tm)

fun result c tm = SOME (rhs (concl (c tm))) handle Conv.UNCHANGED => NONE

(* Without load tracking a script's tables hold everything that is loaded,
   so there is nothing to check *)
fun check f = if Portable.tracks_loads then f () else ()

fun holds msg b = check (fn () => if b then () else raise Fail msg)

fun gives name c tm expected = check (fn () =>
    case result c tm of
        SOME r => if aconv r expected then ()
                  else fail_with (name ^ " gave " ^ term_to_string r) tm
      | NONE => fail_with (name ^ " left unchanged") tm)

fun stuck name c tm = check (fn () =>
    case result c tm of
        SOME r => if aconv r tm then ()
                  else fail_with (name ^ " rewrote to " ^ term_to_string r) tm
      | NONE => ())

fun simp_gives tm = gives "simp" (simpLib.SIMP_CONV (BasicProvers.srw_ss()) [])
                          tm
fun simp_stuck tm = stuck "simp" (simpLib.SIMP_CONV (BasicProvers.srw_ss()) [])
                          tm
val eval_gives = gives "EVAL" computeLib.EVAL_CONV
val eval_stuck = stuck "EVAL" computeLib.EVAL_CONV
end
