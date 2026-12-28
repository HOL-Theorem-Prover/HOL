app load ["LoadLog", "testutils"];

(* A LoadLog holds what each module declares in its last load. *)
val log : string LoadLog.t = LoadLog.new "loadlog test"

local
  val dir = OS.FileSys.tmpName ()
  fun write ext s =
      let val out = HOLFileSys.openOut (OS.Path.concat (dir, "logged" ^ ext))
      in HOLFileSys.output (out, s); HOLFileSys.closeOut out end
  val () = (OS.FileSys.remove dir; OS.FileSys.mkDir dir;
            write ".ui" "";
            write ".uo" (OS.Path.concat (dir, "logged.sml") ^ "\n");
            Meta.loadPath := dir :: !Meta.loadPath)
  fun check msg expected =
      (testutils.tprint msg;
       if LoadLog.entries log ["logged"] = expected then testutils.OK ()
       else testutils.die "FAILED")
in
fun load_with decs =
    (write ".sml" ("structure logged = struct " ^ decs ^ " end\n");
     Meta.load "logged" handle Fail _ => ())
val test = check
fun clean () = ignore (OS.Process.system ("rm -r " ^ dir))
end

val () = load_with
  "val () = LoadLog.loading log \"old\" val () = raise Fail \"\"";
val () = test "Load log: a failed load leaves nothing" [];
val () = load_with
  "val () = LoadLog.loading log \"a\"\n\
  \val done = ref false\n\
  \val _ = Thread.fork (fn () =>\n\
  \  (LoadLog.loading log \"other\"; done := true), [])\n\
  \val () = while not (!done) do OS.Process.sleep (Time.fromMilliseconds 1)\n\
  \val () = LoadLog.loading log \"b\"";
val () = test "Load log: the loading thread's entries, in order" ["a", "b"];
val () = clean ();
