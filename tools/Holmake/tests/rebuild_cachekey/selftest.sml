(* Test: --rebuild=cachekey skips script invocations when
   a theory target's inputs haven't changed (as measured by the
   recursive content hash recorded in a sibling .cachekey stamp file).
   --rebuild=mtime restores the traditional timestamp-based decision.

   The scripts under test are generated into a scratch directory at run
   time rather than kept under version control.  The test rewrites them
   as it goes (that is the whole point -- see the three baseScript
   versions below), so tracked copies get left modified in the working
   tree by every run, and an interrupted run leaves whichever version
   it had reached. *)

open testutils

val op++ = OS.Path.concat
val testRoot = OS.FileSys.getDir ()
val scratch = testRoot ++ "scratch"
val cacheDir = testRoot ++ ".cache-iso"
val Holmake = Globals.HOLDIR ++ "bin" ++ "Holmake"
val holstate_args =
    if Systeml.ML_SYSNAME = "poly" then
      ["--holstate", Globals.HOLDIR ++ "bin" ++ "hol.state0"]
    else []

(* These scenarios exercise the cachekey-based rebuild decision, which
   is opt-in: pass --use-cache so the strategy actually fires.  A
   later --rebuild=mtime (scenario 5) still overrides as expected.

   --cache-dir keeps that store inside the test directory: the scenarios
   below assert on whether a .dat was rebuilt, so a hit in the shared
   user-level cache could satisfy a target we expected to see rebuilt. *)
val cache_args = ["--use-cache", "--cache-dir=" ^ cacheDir]

fun run_holmake_out args =
    let val tmp = OS.FileSys.tmpName ()
        val res = Systeml.systeml_out {outfile = tmp}
                                      ([Holmake] @ holstate_args @
                                       cache_args @ args)
    in
      OS.FileSys.remove tmp handle OS.SysErr _ => ();
      res
    end

fun write_file path contents =
    let val strm = TextIO.openOut path
    in TextIO.output(strm, contents); TextIO.closeOut strm end

val baseScript_v1 =
    "Theory base[bare]\n\
    \Ancestors bool\n\
    \Theorem base_thm = TRUTH\n"

(* A byte-different version of baseScript.sml used only to simulate an
   edit that is never actually built. *)
val baseScript_stash =
    "Theory base[bare]\n\
    \Ancestors bool\n\
    \(* transient edit *)\n\
    \Theorem base_thm = TRUTH\n"

(* A real content change: adds a new theorem. *)
val baseScript_v2 =
    "Theory base[bare]\n\
    \Ancestors bool\n\
    \Theorem base_thm = TRUTH\n\
    \Theorem base_thm2 = TRUTH\n"

val childScript =
    "Theory child[bare]\n\
    \Ancestors base\n\
    \Theorem child_thm = base_thm\n"

(* --- helpers -------------------------------------------------------- *)

fun rm_rf path =
    let
      fun rm p =
          if OS.FileSys.isDir p handle OS.SysErr _ => false then
            (let val strm = OS.FileSys.openDir p
                 fun loop () =
                     case OS.FileSys.readDir strm of
                         NONE => OS.FileSys.closeDir strm
                       | SOME f => (rm (p ++ f); loop ())
             in loop () end;
             OS.FileSys.rmDir p handle OS.SysErr _ => ())
          else
            (OS.FileSys.remove p handle OS.SysErr _ => ())
    in rm path end

fun dat_path thy = thy ^ "Theory.dat"

fun mtime_of f =
    if HOLFileSys.access(f, [HOLFileSys.A_READ]) then
      SOME (HOLFileSys.modTime f)
    else NONE

(* On coarse filesystems, distinct events may share the same mtime.

   Sleep long enough that a subsequent file-write has a strictly
   greater mtime. *)
fun sleep_for_mtime () = OS.Process.sleep (Time.fromMilliseconds 1100)

(* The real FS path of a .hol/objs/-resident file. *)
fun fs_path_of holpath =
    case HFS_NameMunge.HOLtoFS holpath of
        SOME {fullfile, ...} => fullfile
      | NONE => holpath

fun stamp_path thy =
    let val datFS = fs_path_of (dat_path thy)
        val {base, ...} = OS.Path.splitBaseExt datFS
    in base ^ ".cachekey" end

fun read_file path =
    let val stream = TextIO.openIn path
    in TextIO.inputAll stream before TextIO.closeIn stream end

val read_stamp = read_file o stamp_path

fun timeToString (SOME t) = Time.toString t
  | timeToString NONE = "<missing>"

fun expect_same_mtime label f before_ =
    let val after_ = mtime_of f
    in
      case (before_, after_) of
          (SOME b, SOME a) =>
          if Time.compare (a, b) = EQUAL then OK()
          else die (label ^ ": " ^ f ^ " mtime changed " ^
                    Time.toString b ^ " -> " ^ Time.toString a)
        | _ => die (label ^ ": " ^ f ^ " missing (before=" ^
                    timeToString before_ ^ ", after=" ^ timeToString after_ ^
                    ")")
    end

fun expect_greater_mtime label f before_ =
    let val after_ = mtime_of f
    in
      case (before_, after_) of
          (SOME b, SOME a) =>
          if Time.compare (a, b) = GREATER then OK()
          else die (label ^ ": " ^ f ^ " mtime did not advance " ^
                    Time.toString b ^ " -> " ^ Time.toString a)
        | _ => die (label ^ ": " ^ f ^ " missing")
    end

(* --- setup: scratch directory, then a clean baseline build ---------- *)

(* Remove any leftovers first: a previous run that died part way through
   will have left both the scratch tree and the isolated cache behind.
   Keeping these under the test directory rather than in a system temp
   directory means Holmake's cleanAll reaches them (EXTRA_CLEANS) and
   that they share a filesystem with the products they are compared
   against, which matters to the mtime assertions below. *)
val _ = rm_rf scratch
val _ = rm_rf cacheDir
val _ = OS.FileSys.mkDir scratch
val _ = HOLFileSys.chDir scratch
val _ = write_file "baseScript.sml" baseScript_v1
val _ = write_file "childScript.sml" childScript

val _ = tprint "Setup: initial build of baseTheory+childTheory"
val _ =
    if OS.Process.isSuccess (run_holmake_out ["childTheory"]) andalso
       HOLFileSys.access (dat_path "base", [HOLFileSys.A_READ]) andalso
       HOLFileSys.access (dat_path "child", [HOLFileSys.A_READ]) then OK()
    else die "initial build failed"

val base_t0  = mtime_of (dat_path "base")
val child_t0 = mtime_of (dat_path "child")

val _ = tprint "Setup: cachekey stamps exist for base and child"
val _ =
    if OS.FileSys.access(stamp_path "base", [OS.FileSys.A_READ]) andalso
       OS.FileSys.access(stamp_path "child", [OS.FileSys.A_READ]) then OK()
    else die ("Expected stamps: " ^ stamp_path "base" ^ ", " ^
              stamp_path "child")

(* --- Scenario 1: Holmake twice, no changes -------------------------- *)
(* This is a basic sanity check that Holmake is idempotent when nothing
   has changed.  It doesn't discriminate cachekey from mtime logic --
   both would say "up-to-date" here, because the script's mtime hasn't
   advanced.  Scenarios 2 and 3 are the real tests of the cachekey
   short-circuit. *)

val _ = tprint "Second Holmake with no changes: baseTheory.dat mtime preserved"
val _ = sleep_for_mtime ()
val _ = ignore (run_holmake_out ["childTheory"])
val _ = expect_same_mtime "Holmake-twice" (dat_path "base") base_t0

val _ = tprint "Second Holmake with no changes: childTheory.dat mtime preserved"
val _ = expect_same_mtime "Holmake-twice" (dat_path "child") child_t0

(* --- Scenario 2: touch-only (no byte change) ------------------------ *)

val _ = tprint "Touch baseScript.sml (no byte change): baseTheory.dat \
                \mtime preserved"
val _ = sleep_for_mtime ()
val _ = OS.FileSys.setTime ("baseScript.sml", NONE)
val _ = ignore (run_holmake_out ["childTheory"])
val _ = expect_same_mtime "touch" (dat_path "base") base_t0

val _ = tprint "Touch baseScript.sml: childTheory.dat mtime preserved \
                \(no cascade)"
val _ = expect_same_mtime "touch" (dat_path "child") child_t0

(* --- Scenario 3: edit-without-building then revert ------------------ *)

val _ = tprint "Edit-and-revert without intermediate build: baseTheory.dat \
                \mtime preserved"
val _ = sleep_for_mtime ()
val _ = write_file "baseScript.sml" baseScript_stash
val _ = sleep_for_mtime ()
val _ = write_file "baseScript.sml" baseScript_v1
val _ = ignore (run_holmake_out ["childTheory"])
val _ = expect_same_mtime "edit-revert" (dat_path "base") base_t0

val _ = tprint "Edit-and-revert: childTheory.dat mtime preserved"
val _ = expect_same_mtime "edit-revert" (dat_path "child") child_t0

(* --- Scenario 4: real content change (negative control) ------------- *)

val _ = tprint "Adding a theorem to baseScript.sml: baseTheory.dat rebuilt"
val _ = sleep_for_mtime ()
val _ = write_file "baseScript.sml" baseScript_v2
val _ = OS.FileSys.setTime ("baseScript.sml", NONE)
val _ = ignore (run_holmake_out ["childTheory"])
val _ = expect_greater_mtime "real-change" (dat_path "base") base_t0

val _ = tprint "Adding a theorem: childTheory.dat cascade-rebuilt"
val _ = expect_greater_mtime "real-change" (dat_path "child") child_t0

(* Record the post-change mtime as a new baseline for scenario 5. *)
val base_t2 = mtime_of (dat_path "base")

(* --- Scenario 5: --rebuild=mtime escape hatch ----------------------- *)
(* A touch under the cachekey strategy does not advance .dat mtime
   (tested above).  Under --rebuild=mtime it should. *)

val _ = tprint "--rebuild=mtime: touch baseScript.sml does advance \
                \baseTheory.dat mtime"
val _ = sleep_for_mtime ()
val _ = OS.FileSys.setTime ("baseScript.sml", NONE)
val _ = ignore (run_holmake_out ["--rebuild=mtime", "childTheory"])
val _ = expect_greater_mtime "rebuild=mtime" (dat_path "base") base_t2

(* --- Scenario 6: missing target forces rebuild (safety check) ------- *)
(* Even with the stamp present and inputs unchanged, deleting the .dat
   should force a rebuild; we mustn't skip based on stamp alone. *)

val _ = tprint "Deleting baseTheory.dat forces a rebuild despite valid stamp"
val _ = HOLFileSys.remove (dat_path "base")
val _ = ignore (run_holmake_out ["childTheory"])
val _ =
    if HOLFileSys.access (dat_path "base", [HOLFileSys.A_READ]) then OK()
    else die "baseTheory.dat was not rebuilt"

val _ =
    if Systeml.ML_SYSNAME <> "poly" then ()
    else let
      val hol = Globals.HOLDIR ++ "bin" ++ "hol"
      val bare = Globals.HOLDIR ++ "bin" ++ "hol.state0"
      fun make_heap name =
          OS.Process.isSuccess (Systeml.systeml
            [hol, "--gcthreads=1", "buildheap", "-b", bare,
             "--extra=" ^ name, "-o", name])
      fun build options =
          OS.Process.isSuccess (run_holmake_out (options @ ["baseTheory"]))
      val _ = tprint "Changing only the runner's heap invalidates its stamp"
      val _ = if make_heap "first" andalso make_heap "second" then ()
              else die "Could not build the two startup heaps"
      val _ = if build ["POLY_CLINE_OPTIONS=-bfirst"] then ()
              else die "Could not build with the first startup heap"
      val first_stamp = read_stamp "base"
      val _ = if build ["POLY_CLINE_OPTIONS=--hols second"] then ()
              else die "Could not build with the second startup heap"
    in
      if read_stamp "base" <> first_stamp then OK()
      else die "The theory retained the stamp for the first startup heap"
    end

val _ = let
  val poly = Systeml.ML_SYSNAME = "poly"
  val _ = tprint "Theory stamps distinguish proof modes"
  val _ = write_file "modeScript.sml"
    "Theory mode[bare]\n\
    \Ancestors bool\n\
    \val result = Tactical.store_thm\n\
    \  (\"result\", boolSyntax.T, Tactic.ACCEPT_TAC boolTheory.TRUTH)\n\
    \val _ = let val s = TextIO.openAppend \"mode-runs\"\n\
    \        in TextIO.output (s, \"run\\n\"); TextIO.closeOut s end\n"
  val mode_hmf = "readMode.exe: readMode.uo\n\t$(HOLMOSMLC) -o $@ $<\n" ^
    (if poly then "" else "modeTheory.sml: modeInput.sml\n")
  val _ = if poly then () else write_file "modeInput.sml" "val marker = 1\n"
  val _ = write_file "Holmakefile" mode_hmf
  val _ = write_file "readMode.sml"
    "val tags = #1 (Tag.dest_tag (Thm.tag modeTheory.result))\n\
    \val _ = print (Bool.toString\n\
    \  (List.exists (fn t => t = \"fast_proof\") tags) ^ \"\\n\")\n"
  fun build args fast =
    let
      val _ = if OS.Process.isSuccess
                    (run_holmake_out (args @ ["modeTheory.uo"])) then ()
              else die "Could not build modeTheory"
      val _ = if OS.Process.isSuccess (run_holmake_out
                    ["--no-cache", "--rebuild=mtime", "readMode.exe"]) then ()
              else die "Could not build mode reader"
      val status = Systeml.systeml_out {outfile = "mode-tags"}
                     ["./readMode.exe"]
      val _ = if OS.Process.isSuccess status andalso
                    read_file "mode-tags" = Bool.toString fast ^ "\n" then ()
              else die "wrong proof mode"
    in
      read_stamp "mode"
    end
  val local_args = if poly then [] else ["--no-cache", "--rebuild=cachekey"]
  fun cached args = build (local_args @ args)
  val normal = cached [] false
  val fast = cached ["--fast"] true
  val noqof = cached ["--noqof"] false
  val expected_runs = Position.fromInt (if poly then 12 else 20)
  val _ =
    if normal <> fast andalso normal <> noqof andalso fast <> noqof andalso
       cached ["--noqof", "--fast"] true = fast andalso cached [] false = normal
       andalso cached [] false = normal andalso
       OS.FileSys.fileSize "mode-runs" = expected_runs
    then OK()
    else die "unexpected script runs or proof mode stamps"
  val _ = tprint "Mtime mode preserves a timestamp-current theory"
  val _ = if build ["--no-cache", "--rebuild=mtime", "--fast"] false = normal
             andalso OS.FileSys.fileSize "mode-runs" = expected_runs then OK()
          else die "mtime strategy changed proof mode"
  val _ = tprint "Quiet cachekey queries print only the key"
  val _ = write_file "Holmakefile"
    (mode_hmf ^ "$(info message from Holmakefile)\n")
  val status = Systeml.systeml_out {outfile = "mode-key"}
      ([Holmake] @ holstate_args @
       ["--fast", "-q", "--no-cache", "--cachekey", "modeTheory"])
  val _ = if OS.Process.isSuccess status andalso read_file "mode-key" = fast
          then OK() else die "expected only the fast proof mode key"
in
  if poly then () else let
    val _ = tprint "A source prerequisite of one theory output changes the key"
    val _ = write_file "modeInput.sml" "val marker = 2\n"
    val changed = cached [] false
    val status = Systeml.systeml_out {outfile = "mode-key"}
      [Holmake, "-q", "--no-cache", "--cachekey", "modeTheory"]
  in
    if OS.Process.isSuccess status andalso read_file "mode-key" = changed
       andalso changed <> normal andalso cached [] false = changed andalso
       OS.FileSys.fileSize "mode-runs" = expected_runs + Position.fromInt 4
    then OK() else die "unexpected stamp or script runs after prerequisite edit"
  end
end

(* --- cleanup -------------------------------------------------------- *)

val _ = HOLFileSys.chDir testRoot
val _ = rm_rf scratch
val _ = rm_rf cacheDir
