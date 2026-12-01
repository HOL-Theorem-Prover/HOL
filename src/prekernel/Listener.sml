structure Listener :> Listener =
struct

open Unsynchronized Feedback

type 'a t = (string * ('a -> unit)) list ref

fun new_listener () : 'a t = ref []

fun add_listener (r:'a t) (sf as (s,f)) =
    let
      val t = !r
    in
      case List.find (fn (s', _) => s' = s) t of
        NONE => r := sf :: t
      | SOME _ =>
        if !Globals.interactive then
          r := sf :: List.filter (fn (s', _) => s' <> s) t
        else
          raise mk_HOL_ERR "Listener" "add_listener"
            ("duplicate listener registration: "^s)
    end

fun remove_listener (r:'a t) s =
    let
      val t = !r
      val (fopt, rest) =
          Portable.trypluck' (fn (s',f) => if s' = s then SOME f else NONE) t
    in
      r := rest;
      fopt
    end

fun listeners (t:'a t) = (!t)

(* An Interrupt is not a listener's failure: it is raised again once
   every listener has seen the event. *)
fun call_listener (t:'a t) v =
    let
      fun foldthis ((k,f), (interrupted, A)) =
          case Exn.capture f v of
              Exn.Res () => (interrupted, A)
            | Exn.Exn Portable.Interrupt => (true, A)
            | Exn.Exn e => (interrupted, (k,f,e) :: A)
      val (interrupted, errors) = List.foldr foldthis (false, []) (!t)
    in
      if interrupted then raise Portable.Interrupt else errors
    end

fun without_one (r:'a t) s f x =
    let
      val t = !r
      val (_, t') =
          Portable.trypluck' (fn (s',f) => if s' = s then SOME () else NONE) t
    in
      setmp r t' f x
    end

fun without_all r f x = setmp r [] f x

end (* struct *)
