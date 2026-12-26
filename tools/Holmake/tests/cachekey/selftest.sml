open testutils

val op++ = OS.Path.concat
val Holmake = Globals.HOLDIR ++ "bin" ++ "Holmake"
val holstate_args =
    if Systeml.ML_SYSNAME = "poly" then
      ["--holstate", Globals.HOLDIR ++ "bin" ++ "hol.state0"]
    else []

fun write_file path contents =
    let val strm = TextIO.openOut path
    in TextIO.output(strm, contents); TextIO.closeOut strm end

(* depdir/baseScript.sml is generated rather than stored under version
   control: test 7 rewrites it, so a tracked copy would be reported as
   modified for the duration of every run, and would be left modified by
   any run that died before reaching the restore at the end. *)
val baseScript_v1 =
    "Theory base[bare]\n\
    \Ancestors bool\n\
    \Theorem base_thm = TRUTH\n"

val baseScript_v2 =
    "Theory base[bare]\n\
    \Ancestors bool\n\
    \Theorem base_thm = TRUTH\n\
    \Theorem base_thm2 = TRUTH\n"

fun run_holmake args =
    Systeml.systeml ([Holmake] @ holstate_args @ args)

val signature_file = "fooScript.sig"
val _ = HOLFileSys.chDir "subdir"
val _ =
    if OS.FileSys.access (signature_file, []) then
      (OS.FileSys.remove signature_file;
       ignore (run_holmake ["-q", "cleanAll"]))
    else ()

(* Test 1: --cachekey produces output *)
val _ = tprint "Checking --cachekey produces a hash"
val tmpfile1 = OS.FileSys.tmpName ()
val result1 =
    Systeml.systeml_out {outfile = tmpfile1}
      ([Holmake] @ holstate_args @ ["-q", "--cachekey", "fooTheory"])
fun read_line f =
    let val strm = TextIO.openIn f
        val line = TextIO.inputLine strm
        val result = case (line, TextIO.inputLine strm) of
                         (SOME s, NONE) => String.substring (s, 0, size s - 1)
                       | _ => ""
    in TextIO.closeIn strm; result end
    handle IO.Io _ => ""

val line1 = if OS.Process.isSuccess result1 then read_line tmpfile1 else ""
val _ = OS.FileSys.remove tmpfile1 handle OS.SysErr _ => ()
val _ = if size line1 = 40 andalso
           CharVector.all Char.isHexDigit line1 then OK()
        else die ("Expected 40 hex chars, got: \"" ^ line1 ^ "\"")

(* Test 2: --cachekey is deterministic *)
val _ = tprint "Checking --cachekey is deterministic"
val tmpfile2 = OS.FileSys.tmpName ()
val result2 =
    Systeml.systeml_out {outfile = tmpfile2}
      ([Holmake] @ holstate_args @ ["-q", "--cachekey", "fooTheory"])
val line2 = if OS.Process.isSuccess result2 then read_line tmpfile2 else ""
val _ = OS.FileSys.remove tmpfile2 handle OS.SysErr _ => ()
val _ = if line1 = line2 then OK()
        else die ("Hashes differ: " ^ line1 ^ " vs " ^ line2)

(* Test 3: --cachekey fails on non-theory target *)
val _ = tprint "Checking --cachekey rejects non-theory target"
val tmpfile3 = OS.FileSys.tmpName ()
val result3 =
    Systeml.systeml_out {outfile = tmpfile3}
      ([Holmake] @ holstate_args @ ["--cachekey", "fooScript"])
val _ = OS.FileSys.remove tmpfile3 handle OS.SysErr _ => ()
val _ = if not (OS.Process.isSuccess result3) then OK()
        else die "Expected failure for non-theory target"

(* Tests 4-7: dependency chain scenarios *)
val _ = HOLFileSys.chDir "../depdir"
val _ = write_file "baseScript.sml" baseScript_v1

fun run_cachekey thy =
    let val tmp = OS.FileSys.tmpName ()
        val result =
            Systeml.systeml_out {outfile = tmp}
              ([Holmake] @ holstate_args @ ["-q", "--cachekey", thy])
        val line = if OS.Process.isSuccess result then read_line tmp else ""
    in
      OS.FileSys.remove tmp handle OS.SysErr _ => ();
      (OS.Process.isSuccess result, line)
    end

(* Test 4: --cachekey fails when ancestor is not built *)
val _ = tprint "Checking --cachekey fails when ancestor not built"
val _ = run_holmake ["cleanAll"]
val (ok4, _) = run_cachekey "childTheory"
val _ = if not ok4 then OK()
        else die "Expected failure when ancestor not built"

(* Test 5: build base, then --cachekey childTheory succeeds *)
val _ = tprint "Checking --cachekey succeeds after building ancestor"
val _ = run_holmake ["baseTheory"]
val (ok5, key5) = run_cachekey "childTheory"
val _ = if ok5 andalso size key5 = 40 then OK()
        else die ("Expected success with 40-char hash, got: \"" ^ key5 ^ "\"")

(* Test 6: only Poly/ML interprets .ui files as load records. *)
val _ = tprint "Checking --cachekey ignores non-load input in .ui"
val _ = let val strm = HOLFileSys.openAppend "baseTheory.ui"
            val extra = if Systeml.ML_SYSNAME = "poly" then "\n"
                        else "extra junk\n"
        in TextIO.output(strm, extra);
           TextIO.closeOut strm
        end
val (ok6, key6) = run_cachekey "childTheory"
val _ = if ok6 andalso key6 = key5 then OK()
        else die ("Expected same hash " ^ key5 ^ ", got: \"" ^ key6 ^ "\"")

(* Test 7: modify baseScript.sml without rebuilding -> same cachekey
   (the .dat file hasn't changed, so the cachekey shouldn't either) *)
val _ = tprint "Checking --cachekey unchanged when source modified but not rebuilt"
val _ = write_file "baseScript.sml" baseScript_v2
val (ok7, key7) = run_cachekey "childTheory"
val _ = if ok7 andalso key7 = key5 then OK()
        else die ("Expected same hash " ^ key5 ^ ", got: \"" ^ key7 ^ "\"")

(* Test 8: rebuild base with modified source -> cachekey changes
   (the .dat file now contains a new theorem, so its hash differs) *)
val _ = tprint "Checking --cachekey changes after rebuilding modified ancestor"
(* Ensure baseScript.sml timestamp is strictly after baseTheory.dat
   so that Holmake sees it as needing a rebuild *)
val _ = OS.Process.sleep (Time.fromSeconds 1)
val _ = OS.FileSys.setTime ("baseScript.sml", NONE)
val _ = run_holmake ["baseTheory"]
val (ok8, key8) = run_cachekey "childTheory"
val _ = if ok8 andalso size key8 = 40 andalso key8 <> key5 then OK()
        else die ("Expected different hash from " ^ key5 ^ ", got: \"" ^
                  key8 ^ "\"")

(* Test 9: --cachekey succeeds when dependency is a Theory in sigobj
   (regression test for GitHub issue #1828: sigobj only has symlinks
   for .uo/.ui, not .dat, so the symlink must be resolved) *)
val _ = HOLFileSys.chDir "../sigobj_symlink"
val _ = tprint "Checking --cachekey resolves sigobj symlinks for .dat (GH #1828)"
val (ok9, key9) = run_cachekey "sigtestTheory"
val _ = if ok9 andalso size key9 = 40 then OK()
        else die ("Expected success with 40-char hash, got: \"" ^ key9 ^ "\"")

val _ = HOLFileSys.chDir "../depdir"

(* Clean up depdir.  baseScript.sml is generated, so remove it rather
   than restoring it; the next run writes it afresh. *)
val _ = run_holmake ["cleanAll"]
val _ = OS.FileSys.remove "baseScript.sml" handle OS.SysErr _ => ()

(* The script's compiled signature is part of the Poly/ML load record. *)
val _ =
    if Systeml.ML_SYSNAME <> "poly" then ()
    else
      let
        val _ = HOLFileSys.chDir "../subdir"
        val _ = tprint "Checking --cachekey after building a script signature"
        val _ = run_holmake ["-q", "cleanAll"]
        val _ = write_file signature_file "signature CACHEKEY_FOO = sig end\n"
        val status = run_holmake ["--no-cache", "fooTheory.uo"]
        val (ok, key) = run_cachekey "fooTheory"
        val datfile =
            case HFS_NameMunge.HOLtoFS "fooTheory.dat" of
                SOME {fullfile, ...} => fullfile
              | NONE => "fooTheory.dat"
        val stamp = read_line (OS.Path.base datfile ^ ".cachekey")
        val kept = HOLFileSys.access ("fooScript.ui", [])
        val _ = OS.FileSys.remove signature_file
        val _ = run_holmake ["-q", "cleanAll"]
      in
        if not (OS.Process.isSuccess status) then die "Theory build failed"
        else if kept andalso ok andalso key = stamp andalso size key = 40
        then OK()
        else die ("Expected query to match the producer stamp, got " ^ key)
      end
