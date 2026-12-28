structure MLSYSPortable =
struct

exception Interrupt = SML90.Interrupt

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

fun pointer_eq (x: 'a, y: 'a) = PolyML.pointerEq (x, y)

(* Tags for values saved in Poly/ML modules: a tag made while building a
   saved state is the same object in every process loading that state. *)
type 'a persistent_tag = 'a Universal.tag
val new_persistent_tag : unit -> 'a persistent_tag = Universal.tag
fun ref_to_int (x: 'a ref) = 0 (* needs fixing *)

fun catch_SIGINT () = ()

fun md5sum s =
   let
      val mstate = MD5.update (MD5.init, Byte.stringToBytes s)
      val hash = MD5.final mstate
   in
      MD5.toBase64String hash
   end

fun time f x =
   let
      fun p t =
        let
           val s = Time.fmt 3 t
        in
           case size (List.last (String.fields (fn x => x = #".") s)) of
              3 => s
            | 2 => s ^ "0"
            | 1 => s ^ "00"
            | _ => raise Fail "mlibPortable.time"
        end
      val c = Timer.startCPUTimer ()
      val r = Timer.startRealTimer ()
      fun pt () =
         let
            val {usr, sys} = Timer.checkCPUTimer c
            val gc = Timer.checkGCTime c
            val real = Timer.checkRealTimer r
         in
            print ("User: " ^ p usr ^ "  System: " ^ p sys ^
                   "  GC: " ^ p gc ^ "  Real: " ^ p real ^ "\n")
         end
      val y = f x handle e => (pt (); raise e)
      val () = pt ()
   in
      y
   end

structure HOLSusp = Susp

fun reraise e = PolyML.Exception.reraise e

fun display_exn f e = reraise e

(* [release] runs however [body] exits, with interrupts deferred, as does
   [acquire]; [body] runs with the caller's attributes.  The body re-masks
   inside its own capture, so an interrupt arriving as it returns cannot
   skip [release]; exit restores the attributes the body left, so a
   one-shot interrupt the body took stays consumed.  An interrupt that
   arrives during [acquire] or [release] is delivered on exit. *)
fun bracket acquire release body =
  let
    open Thread_Attributes
    val atts = get_attributes ()
    val post = ref NONE
    fun mask () =
      let val a = get_attributes ()
      in set_attributes (defer_interrupts a); post := SOME a end
    val () = set_attributes (defer_interrupts atts)
    val a = acquire () handle e => (set_attributes atts; reraise e)
    val r = Exn.capture (fn () =>
              ((set_attributes atts; body a) before mask ())
              handle e => (mask (); reraise e)) ()
    val exit_atts = case !post of SOME b => b | NONE => get_attributes ()
    val () = set_attributes (defer_interrupts exit_atts)
    val rel = Exn.capture release a
    val () = set_attributes exit_atts
  in
    Exn.release rel; Exn.release r
  end

fun make_counter {inc,init} =
  let
    val counter = Synchronized.var "counter" init
    fun next () = Synchronized.change_result counter (fn i => (i, i + inc))
  in
    next
  end

fun syncref init =
  let
    val v = Synchronized.var "Portable.syncref" init
  in
    {get = fn () => Synchronized.value v,
     upd = fn f => Synchronized.change_result v f}
  end

fun unique_tmp_suffix () =
  SysWord.toString (Posix.Process.pidToWord (Posix.ProcEnv.getpid ()))

(* The depth must be the current hierarchy's length, so that the new state
   becomes a child of the heap we are running on.  Asking for a shallower
   one is not an error: Poly/ML demotes every level at or beyond it, which
   silently breaks identity for anything living there. *)
fun save_heap file =
    PolyML.SaveState.saveChild
      (file, length (PolyML.SaveState.showHierarchy ()))

val tracks_loads = true
fun running_module () =
    case HOLLoadTrack.running () of [] => NONE | m :: _ => SOME m
fun at_module_run f = HOLLoadTrack.at_run := f :: !HOLLoadTrack.at_run
fun module_deps m = getOpt (Binarymap.peek (!HOLLoadTrack.deps, m), [])

end
