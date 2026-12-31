structure Trace :> Trace =
struct
open Feedback Abbrev;

val print_term = Lib.say o Parse.term_to_string
val print_thm = Parse.print_thm
val concl = Thm.concl
val say = Lib.say

   (* ---------------------------------------------------------------------
    * Tracing utilities
    * ---------------------------------------------------------------------*)

    datatype action =
             LZ_TEXT of unit -> string
           | TEXT of string
           | REDUCE of (string * Term.term)
           | REWRITING of (string * Term.term * Thm.thm)
           | SIDECOND_ATTEMPT of Term.term
           | SIDECOND_SOLVED of Thm.thm
           | SIDECOND_NOT_SOLVED of Term.term
           | OPENING of (Term.term * Thm.thm)
           | PRODUCE of (Term.term * string * Thm.thm)
           | IGNORE of (string * Thm.thm)
           | MORE_CONTEXT of Thm.thm;

   val trace_hook : (int * action) Listener.t = Listener.new_listener()
   fun trace x =
       case Listener.listeners trace_hook of
           [] => ()
         | [(_, f)] =>
             (* An interrupt can be raised immediately with one listener. *)
             (f x
              handle Portable.Interrupt => raise Portable.Interrupt | _ => ())
         | _ => ignore (Listener.call_listener trace_hook x)

val {flag = trace_flag, ...} = HOLFlags.create_trace(
      {group = "simplifier", name = "trace"},
      {max = 7, initial = 0}
    );

(* The default listener reads the level at every event, and a context does
   not change, so the level of the last context seen is kept with it.  That
   context stays reachable until an event under another one replaces it. *)
local
  val last = ref (NONE : (Context.t * int) option)
  fun read c =
      let val n = HOLFlags.get_flagC c trace_flag
      in last := SOME (c, n); n end
in
  fun trace_level () =
      let val c = Context.snapshot ()
      in
        case !last of
            SOME (c', n) => if Portable.pointer_eq (c, c') then n else read c
          | NONE => read c
      end
end

fun tty_trace (LZ_TEXT fs) = (say "  "; say (fs ()); say "\n")
  | tty_trace (TEXT s) = (say "  "; say s; say "\n")
  | tty_trace (REDUCE (s,tm)) = (say "  "; say s; say " "; print_term tm; say "\n")
  | tty_trace (REWRITING (nm,tm,thm)) =
    (say "  rewriting "; print_term tm; say (" with [" ^ nm ^ "]");
     print_thm thm; say "\n")
  | tty_trace (SIDECOND_ATTEMPT tm) =
    (say "  trying to solve: "; print_term tm; say "\n")
  | tty_trace (SIDECOND_SOLVED thm) =
    (say "  solved! "; print_thm thm; say "\n")
  | tty_trace (SIDECOND_NOT_SOLVED tm) =
    (say "  couldn't solve: "; print_term tm; say "\n")
  | tty_trace (OPENING (tm,thm)) =
    (say "  "; print_term tm; say " matches congruence rule "; print_thm thm; say "\n")
  | tty_trace (PRODUCE (tm,s,thm)) =
    (say "  "; print_term tm; say " via "; say s; say " simplifies to: ";
     print_term (boolSyntax.rhs (concl thm))
       handle HOL_ERR _ => print_thm thm; say "\n")
  | tty_trace (IGNORE (s,thm)) =
    (say "  Ignoring "; say s; say " rewrite\n     "; print_thm thm; say "\n")
  | tty_trace (MORE_CONTEXT thm) =
    (say "  more context: "; print_thm thm; say "\n");

(* hol_clock is sometimes a small amount of time in the future under Poly/ML,
   presumably a consequence of being stored in a heap.
*)
fun fudge t = Time.+(t, Time.fromSeconds 10)

val _ = Listener.add_listener trace_hook
        ("default",
         (fn (n,a) => if n <= trace_level () then
                        (say "[";
                         say ((Arbnum.toString o #usec o Portable.dest_time o
                               fudge)
                                (#usr (Timer.checkCPUTimer Globals.hol_clock)));
                         say "]: ";
                         tty_trace a)
                      else ()))

end (* struct *)
