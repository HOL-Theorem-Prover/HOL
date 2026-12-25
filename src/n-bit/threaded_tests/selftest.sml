(* blastLib on several threads at once.  Poly/ML only.

   ADD_INDEX_CONV caches index theorems per word type in a shared compset.
   For each word size that no earlier test used, several threads prove a goal
   about it at once, so they race to add its index theorems. *)
open HolKernel Parse boolLib bossLib;
open testutils

val _ = new_theory "scratch"

val widths = List.tabulate (30, fn i => 200 + i)
val nthreads = 8

val _ = tprint "BBLAST_PROVE on threads sharing a fresh word size"

val failed = ref 0
val arrived = ref 0
val lock = Mutex.mutex ()
fun locked f = (Mutex.lock lock; f (); Mutex.unlock lock)
fun note_failure () = locked (fn () => failed := !failed + 1)
fun arrive () = locked (fn () => arrived := !arrived + 1)

fun goal w =
  Parse.Term [QUOTE ("!x : word8. !y. (w2w x : bool[" ^ Int.toString w ^
                     "]) = w2w y ==> x = y")]

fun attempt w =
  let
    val g = goal w
    val go = ref false
    val _ = arrived := 0
    fun prove () =
      (arrive ();
       while not (!go) do ();
       ignore (blastLib.BBLAST_PROVE g))
      handle _ => note_failure ()
    val threads =
      List.tabulate
        (nthreads,
         fn _ => Standard_Thread.fork
                   {name = "BBLAST_PROVE", stack_limit = NONE,
                    interrupts = false} prove)
    val _ = while !arrived < nthreads do ()
    val _ = go := true
  in
    List.app Standard_Thread.join threads
  end

val _ = List.app attempt widths

val _ =
  if !failed = 0 then OK ()
  else die (Int.toString (!failed) ^ " proofs failed")

(* BIT_LIT_CONV remembers the bits of numerals and BBLAST_CONV forgets them
   at each call.  BBLAST_CONV on several threads at once gives what it gives
   on one: no thread forgets or changes another's numerals. *)
val _ = tprint "BBLAST_CONV on several threads at once"

val goals = [“(0xA5w:word16) && x = x && 0xA5w”,
             “(0xF0w:word8) || x <> 0w”,
             “((x:word32) && 0xFFFF0000w) >>> 16 <=+ 0xFFFFw”,
             “(0x1234w:word16) + 0xEDCCw = 0w”]
val expected = map (concl o blastLib.BBLAST_CONV) goals
val started = Synchronized.var "started" 0
val finished : bool Exn.result list Synchronized.var =
  Synchronized.var "finished" []

fun same g e = aconv (concl (blastLib.BBLAST_CONV g)) e
fun run () =
  let
    val () = Synchronized.change started (fn m => m + 1)
    val () = Synchronized.guarded_access started
               (fn m => if m = nthreads then SOME ((), m) else NONE)
    val result =
      Exn.capture (fn () =>
        List.all I (List.tabulate (100, fn _ =>
          ListPair.all (uncurry same) (goals, expected)))) ()
  in
    Synchronized.change finished (cons result)
  end

val _ = List.tabulate (nthreads, fn _ =>
          Standard_Thread.fork
            {name = "BBLAST_CONV", stack_limit = NONE, interrupts = false}
            run)
val results =
  Synchronized.timed_access finished
    (K (SOME (Time.+ (Time.now (), Time.fromSeconds 120))))
    (fn rs => if length rs = nthreads then SOME (rs, rs) else NONE)

val _ =
  case results of
      NONE => die "threads did not finish in 120 s"
    | SOME rs =>
      (case List.mapPartial Exn.get_exn rs of
           e :: _ => die ("raised " ^ General.exnMessage e)
         | [] => if List.all Exn.release rs then OK ()
                 else die "results differ from one thread's")

val _ = OS.Process.exit OS.Process.success
