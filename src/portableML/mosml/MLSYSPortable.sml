structure MLSYSPortable =
struct

exception Interrupt = General.Interrupt

val listDir = Mosml.listDir

(* Moscow ML has no saved modules; see the Poly/ML version. *)
type 'a persistent_tag = unit
fun new_persistent_tag () = ()

(*---------------------------------------------------------------------------
    Efficiency hack.
 ---------------------------------------------------------------------------*)

local val cast : 'a -> int = Obj.magic
in
fun pointer_eq (x:'a, y:'a) = (cast x = cast y)
fun ref_to_int (r : 'a ref) = cast r
end;

local
  (* magic to ensure that interruptions (SIGINTs) are actually seen by the
    linked executable as Interrupt exceptions *)
prim_val catch_interrupt : bool -> unit = 1 "sys_catch_break";
in

fun catch_SIGINT () = ignore (catch_interrupt true)

val md5sum = Mosml.md5sum
val time = Mosml.time

end

structure HOLSusp = Susp

fun reraise e = raise e

fun display_exn f e = (f e; raise e)

(* [release] runs however [body] exits; there are no thread interrupts
   to mask here. *)
fun bracket acquire release body =
  let
    val a = acquire ()
    val r = body a handle e => (release a; raise e)
  in
    release a; r
  end

fun make_counter {inc,init} =
  let
    val n = ref init
  in
    fn () => !n before n := !n + inc
  end

fun syncref init =
  let
    val r = ref init
  in
    { get = fn() => !r,
      upd = fn f => let val (res,nv) = f (!r) in r := nv; res end
    }
  end

(* Mosml builds are never run in parallel, so a "real" pid is unnecessary;
   tmpName gives us a fresh unique string per call. *)
fun unique_tmp_suffix () = OS.Path.file (OS.FileSys.tmpName ())

fun save_heap (_:string) = ()

val tracks_loads = false
fun running_module () : string option = NONE
fun at_module_run (_:string -> unit) = ()
fun module_deps (_:string) : string list = []

end (* struct *)
