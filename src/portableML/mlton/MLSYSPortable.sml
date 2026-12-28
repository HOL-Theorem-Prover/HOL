structure MLSYSPortable =
struct

exception Interrupt = SML90.Interrupt

fun pointer_eq (x: 'a, y: 'a) = MLton.eq (x, y)
fun ref_to_int (x: 'a ref) = 0

fun listDir s =
  let
    val ds = OS.FileSys.openDir s
    fun recurse acc =
      case OS.FileSys.readDir ds of
        NONE => acc
      | SOME f => recurse (f :: acc)
  in
    recurse [] before OS.FileSys.closeDir ds
  end

fun catch_SIGINT () = ()

fun md5sum _ = raise Fail "md5sum not implemented"

fun time f x =
  let
    val t = Timer.startRealTimer ()
    val y = f x
    val elapsed = Timer.checkRealTimer t
  in
    print ("Real: " ^ Time.fmt 3 elapsed ^ "\n"); y
  end

structure HOLSusp = Susp

fun reraise e = raise e

fun display_exn f e = raise e

(* [release] runs however [body] exits; there are no thread interrupts
   to mask here. *)
fun bracket acquire release body =
  let
    val a = acquire ()
    val r = body a handle e => (release a; raise e)
  in
    release a; r
  end

fun make_counter {inc, init} =
  let val counter = ref init
  in fn () => let val n = !counter in counter := n + inc; n end
  end

fun syncref init =
  let val v = ref init
  in
    {get = fn () => !v,
     upd = fn f => let val (r, v') = f (!v) in v := v'; r end}
  end

fun unique_tmp_suffix () =
  SysWord.toString (Posix.Process.pidToWord (Posix.ProcEnv.getpid ()))

fun save_heap (_:string) = ()

val tracks_loads = false
fun running_module () : string option = NONE
fun at_module_run (_:string -> unit) = ()
fun module_deps (_:string) : string list = []

end
