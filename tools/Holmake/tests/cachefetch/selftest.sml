open testutils

val op++ = OS.Path.concat
val Holmake = Globals.HOLDIR ++ "bin" ++ "Holmake"
val holstate_args =
    if Systeml.ML_SYSNAME = "poly" then
      ["--holstate", Globals.HOLDIR ++ "bin" ++ "hol.state0"]
    else []

fun read_all f =
    let val strm = TextIO.openIn f
        val s = TextIO.inputAll strm
    in TextIO.closeIn strm; s end
    handle IO.Io _ => ""

fun run_holmake args =
    Systeml.systeml ([Holmake] @ holstate_args @ args)

fun run_holmake_out args =
    let val tmp = OS.FileSys.tmpName ()
        val result =
            Systeml.systeml_out {outfile = tmp}
              ([Holmake] @ holstate_args @ args)
        val output = read_all tmp
    in
      OS.FileSys.remove tmp handle OS.SysErr _ => ();
      (result, output)
    end

(* Create a fresh temporary directory for use as a cache *)
fun fresh_cache () =
    let val base = OS.FileSys.tmpName ()
        (* tmpName gives us a filename; remove and recreate as dir *)
        val _ = OS.FileSys.remove base handle OS.SysErr _ => ()
        val _ = OS.FileSys.mkDir base
    in base end

fun rm_rf path =
    let
      fun rm p =
          if OS.FileSys.isDir p handle OS.SysErr _ => false then
            let val ds = OS.FileSys.openDir p
                fun loop () =
                    case OS.FileSys.readDir ds of
                        NONE => (OS.FileSys.closeDir ds;
                                 OS.FileSys.rmDir p)
                      | SOME f => (rm (p ++ f); loop ())
            in loop () end
          else
            OS.FileSys.remove p handle OS.SysErr _ => ()
    in rm path end

val _ = HOLFileSys.chDir "subdir"

(* ------------------------------------------------------------ *)
(* Test 1: --cache-dir populates cache after building            *)
(* ------------------------------------------------------------ *)
val _ = tprint "cache-dir populates cache directory structure"
val _ = run_holmake ["cleanAll"]
val cache_populates = fresh_cache ()
val (res1, _) = run_holmake_out ["--cache-dir", cache_populates, "fooTheory"]
val _ =
    if OS.Process.isSuccess res1 andalso
       OS.FileSys.isDir (cache_populates ++ "data") andalso
       OS.FileSys.isDir (cache_populates ++ "key")
    then OK()
    else die "Expected cache/data and cache/key directories"
val stamp_path =
    case HFS_NameMunge.HOLtoFS "fooTheory.dat" of
        SOME {fullfile, ...} => OS.Path.base fullfile ^ ".cachekey"
      | NONE => "fooTheory.cachekey"
val seed_stamp = read_all stamp_path

(* ------------------------------------------------------------ *)
(* Test 2: clean and rebuild fetches from populated cache        *)
(* ------------------------------------------------------------ *)
val _ = tprint "cache-dir fetches from populated cache"
val _ = run_holmake ["cleanAll"]
val (res2, out2) = run_holmake_out ["--cache-dir", cache_populates, "fooTheory"]
val _ =
    if OS.Process.isSuccess res2 andalso
       String.isSubstring "CACHED" out2
    then OK()
    else die ("Expected success with cache hit, got: " ^ out2)

val _ = tprint "serial cache restore records the stamp and cleans up"
val _ = run_holmake ["cleanAll"]
val (serial, serial_log) = run_holmake_out
    ["-j1", "--cache-dir", cache_populates, "fooTheory.sig"]
val _ =
    if OS.Process.isSuccess serial andalso
       String.isSubstring "Cache hit!" serial_log andalso
       seed_stamp <> "" andalso read_all stamp_path = seed_stamp andalso
       not (HOLFileSys.access ("fooScript.ui", [])) andalso
       not (HOLFileSys.access ("fooScript.uo", []))
    then OK()
    else die ("Serial restore did not finish the script job: " ^ serial_log)

(* ------------------------------------------------------------ *)
(* Test 3: corrupt manifest falls back to local build            *)
(* ------------------------------------------------------------ *)
val _ = tprint "cache-dir falls back on corrupt manifest"
val _ = run_holmake ["cleanAll"]
val cache_corrupt = fresh_cache ()
val _ = run_holmake_out ["--cache-dir", cache_corrupt, "fooTheory"]
(* Corrupt every manifest in the key dir *)
val keydir = cache_corrupt ++ "key"
val ds = OS.FileSys.openDir keydir
fun corrupt_all () =
    case OS.FileSys.readDir ds of
        NONE => OS.FileSys.closeDir ds
      | SOME f =>
        let val path = keydir ++ f
            val strm = TextIO.openOut path
        in
          TextIO.output(strm, "THIS IS NOT JSON{{{");
          TextIO.closeOut strm;
          corrupt_all ()
        end
val _ = corrupt_all ()
val _ = run_holmake ["cleanAll"]
val (res3, out3) = run_holmake_out ["--cache-dir", cache_corrupt, "fooTheory"]
val _ =
    if OS.Process.isSuccess res3 andalso
       HOLFileSys.access ("fooTheory.dat", [OS.FileSys.A_READ])
    then OK()
    else die ("Expected fallback after corrupt manifest, got: " ^ out3)

(* ------------------------------------------------------------ *)
(* Test 4: missing data files falls back to local build          *)
(* ------------------------------------------------------------ *)
val _ = tprint "cache-dir falls back when all data files missing"
val _ = run_holmake ["cleanAll"]
val cache_nodata = fresh_cache ()
val _ = run_holmake_out ["--cache-dir", cache_nodata, "fooTheory"]
(* Delete all files under data/ so manifest points to nothing *)
val datadir4 = cache_nodata ++ "data"
val dds4 = OS.FileSys.openDir datadir4
fun delete_all () =
    case OS.FileSys.readDir dds4 of
        NONE => OS.FileSys.closeDir dds4
      | SOME f => (OS.FileSys.remove (datadir4 ++ f) handle OS.SysErr _ => ();
                   delete_all ())
val _ = delete_all ()
val _ = run_holmake ["cleanAll"]
val (res4, out4) = run_holmake_out ["--cache-dir", cache_nodata, "fooTheory"]
val _ =
    if OS.Process.isSuccess res4 andalso
       HOLFileSys.access ("fooTheory.dat", [OS.FileSys.A_READ]) andalso
       not (String.isSubstring "cp:" out4)
    then OK()
    else die ("Expected fallback after missing data, got: " ^ out4)

(* ------------------------------------------------------------ *)
(* Test 5: partial cache hit (one data file missing) falls back  *)
(* ------------------------------------------------------------ *)
val _ = tprint "cache-dir falls back on partial cache hit"
val _ = run_holmake ["cleanAll"]
val cache_partial = fresh_cache ()
val _ = run_holmake_out ["--cache-dir", cache_partial, "fooTheory"]
(* Delete just the first data file *)
val datadir5 = cache_partial ++ "data"
val dds5 = OS.FileSys.openDir datadir5
val _ = case OS.FileSys.readDir dds5 of
            SOME f => OS.FileSys.remove (datadir5 ++ f)
          | NONE => ()
val _ = OS.FileSys.closeDir dds5
val _ = run_holmake ["cleanAll"]
val (res5, out5) = run_holmake_out ["--cache-dir", cache_partial, "fooTheory"]
val _ =
    if OS.Process.isSuccess res5 andalso
       HOLFileSys.access ("fooTheory.dat", [OS.FileSys.A_READ]) andalso
       not (String.isSubstring "cp:" out5)
    then OK()
    else die ("Expected fallback after partial cache hit, got: " ^ out5)

(* ------------------------------------------------------------ *)
(* Test 6: empty cache dir is a miss, not an error               *)
(* ------------------------------------------------------------ *)
val _ = tprint "cache-dir on empty cache dir is a clean miss"
val _ = run_holmake ["cleanAll"]
val cache_empty = fresh_cache ()
val (res6, out6) = run_holmake_out ["--cache-dir", cache_empty, "fooTheory"]
val _ =
    if OS.Process.isSuccess res6 andalso
       HOLFileSys.access ("fooTheory.dat", [OS.FileSys.A_READ]) andalso
       not (String.isSubstring "cp:" out6)
    then OK()
    else die ("Expected clean miss and local build, got: " ^ out6)

(* ------------------------------------------------------------ *)
(* Test 7: --no-cache disables caching entirely                  *)
(* ------------------------------------------------------------ *)
val _ = tprint "--no-cache disables caching"
val _ = run_holmake ["cleanAll"]
val cache_nocache = fresh_cache ()
val (res7, _) = run_holmake_out ["--no-cache", "fooTheory"]
val _ =
    if OS.Process.isSuccess res7 andalso
       not (OS.FileSys.isDir (cache_nocache ++ "data") handle OS.SysErr _ => false)
    then OK()
    else die "Expected no cache directory to be created"

(* ------------------------------------------------------------ *)
(* Test 8: cached dependency doesn't break dependent build       *)
(*   Build fooTheory alone (populating cache), clean everything, *)
(*   then build barTheory (which depends on foo).  fooTheory     *)
(*   should come from cache; barTheory should still build.       *)
(* ------------------------------------------------------------ *)
val _ = tprint "cached dependency doesn't break dependent build"
val _ = run_holmake ["cleanAll"]
val cache_dep = fresh_cache ()
(* Build only fooTheory to populate the cache *)
val _ = run_holmake_out ["--cache-dir", cache_dep, "fooTheory"]
(* Clean everything so foo must come from cache *)
val _ = run_holmake ["cleanAll"]
(* Now build barTheory which depends on fooTheory *)
val (res8, out8) = run_holmake_out ["--cache-dir", cache_dep, "barTheory"]
val _ =
    if OS.Process.isSuccess res8 andalso
       HOLFileSys.access ("barTheory.dat", [OS.FileSys.A_READ])
    then OK()
    else die ("Expected cached foo + successful bar build, got: " ^ out8)

(* ------------------------------------------------------------ *)
(* Test 9: false cache hit from different directory              *)
(*   Build fooTheory in subdir (populating cache), then create   *)
(*   a sibling directory with an identical fooScript.sml and a   *)
(*   dependent barScript.sml.  The cache key matches (same       *)
(*   script content + same deps), but the cached fooTheory.sml   *)
(*   embeds a .dat path pointing back at subdir/, so loading it  *)
(*   in the sibling directory fails.                             *)
(* ------------------------------------------------------------ *)
val _ = tprint "cross-directory false cache hit is detected"
val _ = run_holmake ["cleanAll"]
val cache_crossdir = fresh_cache ()
(* Build fooTheory in subdir to populate the cache *)
val _ = run_holmake_out ["--cache-dir", cache_crossdir, "fooTheory"]
val _ = run_holmake ["cleanAll"]
(* Create a sibling directory with identical script + dependent *)
val sibling = OS.Path.concat(OS.Path.concat(OS.FileSys.getDir(), ".."),
                             "subdir2")
val _ = OS.FileSys.mkDir sibling handle OS.SysErr _ => ()
fun write_file path contents =
    let val strm = TextIO.openOut path
    in TextIO.output(strm, contents); TextIO.closeOut strm end
val _ = write_file (sibling ++ "fooScript.sml")
                   "Theory foo[bare]\nAncestors bool\nTheorem foo_thm = TRUTH\n"
val _ = write_file (sibling ++ "barScript.sml")
                   "Theory bar[bare]\nAncestors foo\nTheorem bar_thm = foo_thm\n"
val _ = HOLFileSys.chDir sibling
val (res9, out9) = run_holmake_out ["--cache-dir", cache_crossdir, "barTheory"]
val _ = HOLFileSys.chDir ".."
val _ = HOLFileSys.chDir "subdir"
val _ =
    if OS.Process.isSuccess res9 andalso
       HOLFileSys.access (sibling ++ "barTheory.dat", [OS.FileSys.A_READ])
    then OK()
    else die ("Cross-directory cache hit broke dependent build: " ^ out9)

fun test_fixture name check =
    let
      val _ = tprint name
      val root = fresh_cache ()
      val result = check root
    in
      rm_rf root;
      case result of NONE => OK () | SOME log => die log
    end

fun output_path dir file = HFS_NameMunge.objdir_for dir ++ file

val _ = test_fixture "a failed staged install does not report a cache hit"
    (fn dir =>
        let
          val _ = write_file (dir ++ "fooScript.sml")
                             (read_all "fooScript.sml")
          val dat = output_path dir "fooTheory.dat"
          val _ = HOLFS_dtype.createDirIfNecessary dat
          val _ = write_file (dat ++ "blocker") ""
          val (status, log) = run_holmake_out
              ["-C", dir, "-j1", "--cache-dir", cache_populates,
               "fooTheory.sig"]
        in
          if not (OS.Process.isSuccess status) andalso
             String.isSubstring "Cache restore could not install" log andalso
             not (OS.FileSys.access (output_path dir "fooTheory.cachekey", []))
          then NONE
          else SOME log
        end)

val _ = test_fixture "a producer hashes the regenerated source"
    (fn dir =>
        let
          val args = ["-C", dir, "-j1", "--cache-dir", dir ++ "cache"]
          fun install name text = write_file (dir ++ name) text
          fun toggle value =
              "structure Toggle :> Toggle = struct val value = " ^ value ^
              " end\n"
          val _ = install "Holmakefile"
              "Toggle.sml: Toggle.ML\n\tcp $< $@\n\n\
              \aTheory.sml aTheory.sig aTheory.dat: Toggle.ui\n"
          val _ = install "Toggle.sig"
              "signature Toggle = sig val value : bool end\n"
          val _ = install "Toggle.ML" (toggle "false")
          val _ = install "aScript.sml"
              "Theory a[bare]\nAncestors bool\nTheorem marker = TRUTH\n"
          val _ = install "bScript.sml"
              "Theory b[bare]\nAncestors bool\nLibs Toggle\n\
              \val _ = print (\"value=\" ^ Bool.toString Toggle.value ^\n\
              \               \"\\n\")\n\
              \Theorem marker = TRUTH\n"
          val (object, object_log) = run_holmake_out (args @ ["Toggle.uo"])
          val (seed, seed_log) =
              run_holmake_out (args @ ["aTheory", "bTheory"])
          val stamp = output_path dir "bTheory.cachekey"
          val old_key = read_all stamp
          (* Holmake may see mtimes at whole-second resolution. *)
          val now = Time.now ()
          val gap = Time.fromSeconds 2
          val seed_time = SOME (Time.- (now, gap))
          val _ = List.app
              (fn ext => OS.FileSys.setTime
                           (output_path dir ("bTheory." ^ ext), seed_time))
              ["sml", "sig", "dat"]
          val _ = install "Toggle.ML" (toggle "true")
          val time = SOME (Time.+ (now, gap))
          val _ = List.app (fn file => OS.FileSys.setTime (dir ++ file, time))
                           ["aScript.sml", "Toggle.ML"]
          val (built, log) =
              run_holmake_out ("--use-cache" :: args @ ["bTheory"])
          val key = read_all stamp
        in
          if List.all OS.Process.isSuccess [object, seed, built] andalso
             old_key <> "" andalso key <> "" andalso key <> old_key andalso
             String.isSubstring "value=false\n" seed_log andalso
             String.isSubstring "value=true\n" log
          then NONE
          else SOME (object_log ^ seed_log ^ log)
        end)

val _ = test_fixture "a project cache-key query matches the producer"
    (fn root =>
        let
          val project = root ++ "p"
          val vendor = root ++ "a-vendor"
          val main = project ++ "main"
          val library = project ++ "lib"
          val _ = List.app OS.FileSys.mkDir [project, vendor, main, library]
          val _ = write_file (project ++ "holproject.toml")
              "name = \"shadow\"\nexternal_includes = [\"../a-vendor\"]\n"
          val _ = write_file (library ++ "Choice.sml")
              "structure Choice = struct val value = true end\n"
          val _ = write_file (vendor ++ "Choice.sml")
              "structure Choice = struct val value = false end\n"
          val _ = write_file (main ++ "choiceScript.sml")
              "Theory choice[bare]\nAncestors bool\nLibs Choice\n\
              \val _ = print (\"value=\" ^ Bool.toString Choice.value ^\n\
              \               \"\\n\")\n\
              \Theorem marker = TRUTH\n"
          val (external, external_log) =
              run_holmake_out ["-C", vendor, "-j1", "Choice.uo"]
          val (built, log) =
              run_holmake_out ["-C", main, "-j1", "choiceTheory"]
          val (query, key) =
              run_holmake_out ["-C", main, "-q", "--cachekey", "choiceTheory"]
        in
          if List.all OS.Process.isSuccess [external, built, query] andalso
             String.isSubstring "value=true\n" log andalso
             size key = 41 andalso
             key = read_all (output_path main "choiceTheory.cachekey")
          then NONE
          else SOME (external_log ^ log ^ key)
        end)

val _ = tprint "script group missing its signature does not publish a bundle"
val _ =
    let
      val project = fresh_cache ()
      val cache = project ++ "cache"
      val _ = write_file (project ++ "fooScript.sml")
                         (read_all "fooScript.sml")
      val _ = write_file (project ++ "Holmakefile")
                         "fooTheory.sig:\n\ttouch $@\n"
      val (status, log) = run_holmake_out
          ["-C", project, "--cache-dir", cache, "fooTheory.dat"]
      val built = HOLFileSys.access (project ++ "fooTheory.dat", [])
      val published = OS.FileSys.access (cache ++ "key", [])
    in
      rm_rf project;
      if OS.Process.isSuccess status andalso built andalso not published
      then OK ()
      else die ("Expected a local build without publication: " ^ log)
    end

val _ = tprint "cache manifest missing a signature falls back to a build"
val _ =
    let
      val key = hd (String.tokens Char.isSpace seed_stamp)
      val manifest = cache_populates ++ "key" ++ key
      val json = JSONParser.parseFile manifest
      fun keep file =
          JSONUtil.asString (JSONUtil.lookupField file "name")
          <> "fooTheory.sig"
      val files = JSONUtil.arrayMap (fn x => x)
                                     (JSONUtil.lookupField json "files")
      val partial =
          JSON.OBJECT [("files", JSON.ARRAY (List.filter keep files))]
      val _ = write_file manifest (JSONPrinter.valueToString partial)
      val (status, log) = run_holmake_out
          ["--cache-dir", cache_populates, "fooTheory.sig"]
    in
      if OS.Process.isSuccess status andalso
         HOLFileSys.access ("fooTheory.sig", [])
      then OK ()
      else die ("Expected a local build of the missing signature: " ^ log)
    end

(* ------------------------------------------------------------ *)
(* Cleanup                                                       *)
(* ------------------------------------------------------------ *)
val _ = run_holmake ["cleanAll"]
val _ = List.app (fn c => rm_rf c handle _ => ())
        [cache_populates, cache_corrupt, cache_nodata, cache_partial,
         cache_empty, cache_nocache, cache_dep, cache_crossdir]
val _ = rm_rf sibling handle _ => ()

val _ = tprint "theory cache hit still runs a starred rule with extra outputs"
val _ =
    let
      val root = fresh_cache ()
      val args = ["--cache-dir", root ++ "cache", "--nolmbc", "-j2"]
      val saved = HOLFileSys.getDir ()
      fun build dir rules target =
          let
            val project = root ++ dir
            val _ = OS.FileSys.mkDir project
            val _ = write_file (project ++ "Holmakefile") rules
            val _ = write_file (project ++ "producerScript.sml")
              "Theory producer[bare]\nAncestors bool\n\
              \Theorem marker = TRUTH\n\
              \val _ = TextIO.closeOut (TextIO.openOut \"side-product\")\n"
            val _ = HOLFileSys.chDir project
            val result = run_holmake_out (args @ [target])
          in
            HOLFileSys.chDir saved;
            result
          end
      val (seedStatus, seedLog) = build "seed" "" "producerTheory.dat"
      val (starStatus, starLog) = build "starred"
          "side-product: *producerScript.sml producerTheory.dat\n" "side-product"
      val built = HOLFileSys.access (root ++ "starred" ++ "side-product", [])
    in
      rm_rf root;
      if OS.Process.isSuccess seedStatus andalso
         OS.Process.isSuccess starStatus andalso built then OK ()
      else die (seedLog ^ "\n" ^ starLog)
    end

val _ = tprint "cache key follows transitive library load order"

val orderRoot = fresh_cache ()
val _ =
    let
      val cache = orderRoot ++ "cache"
      val reader = orderRoot ++ "read.sml"
      val _ = write_file reader
          "val _ = load \"cacheLoadOrderTheory\";\n\
          \val eq = Thm.concl cacheLoadOrderTheory.observed_def;\n\
          \val seen = Parse.term_to_string (boolSyntax.rhs eq);\n\
          \val _ = print (\"observed=\" ^ seen ^ \"\\n\");\n"
      fun build name (readDir, writeDir) cacheArgs expectedHit expectedValue =
          let
            val project = orderRoot ++ name
            fun install dir file contents =
                write_file (project ++ dir ++ file) contents
            val _ = OS.FileSys.mkDir project
            val _ = List.app (fn dir => OS.FileSys.mkDir (project ++ dir))
                             ["a", "z", "main"]
            val _ = install "" "holproject.toml" "name = \"cacheorder\"\n"
            val _ = install "main" "OrderState.sml"
              "structure OrderState = struct val changed = ref false end\n"
            val _ = install readDir "OrderRead.sml"
              "structure OrderRead =\n\
              \struct val observed = !OrderState.changed end\n"
            val _ = install writeDir "OrderWrite.sml"
              "structure OrderWrite =\n\
              \struct val changed = OrderState.changed := true end\n"
            val _ = install "main" "OrderGroup.sml"
              "structure OrderGroup = struct\n\
              \  val observed = OrderRead.observed\n\
              \  val _ = OrderWrite.changed\n\
              \end\n"
            val _ = install "main" "cacheLoadOrderScript.sml"
              "Theory cacheLoadOrder[bare]\n\
              \Ancestors bool\n\
              \Libs OrderGroup\n\
              \val value = if OrderGroup.observed then boolSyntax.T\n\
              \                                  else boolSyntax.F\n\
              \val lhs = Term.mk_var (\"observed\", Term.type_of value)\n\
              \val _ = Theory.Definition.new_definition\n\
              \          (\"observed_def\", boolSyntax.mk_eq (lhs, value))\n"
            val saved = HOLFileSys.getDir ()
            val _ = HOLFileSys.chDir (project ++ "main")
            val (status, log) = run_holmake_out
              (["--nolmbc"] @ cacheArgs @ ["cacheLoadOrderTheory.uo"])
            val tmp = OS.FileSys.tmpName ()
            val readStatus = Systeml.systeml_out {outfile = tmp}
                ([Globals.HOLDIR ++ "bin" ++ "hol", "--gcthreads=1", "run"] @
                 holstate_args @ [reader])
            val value = read_all tmp
            val _ = OS.FileSys.remove tmp
            val _ = HOLFileSys.chDir saved
          in
            if OS.Process.isSuccess status andalso
               String.isSubstring "CACHED" log = expectedHit andalso
               OS.Process.isSuccess readStatus andalso
               String.isSubstring ("observed=" ^ expectedValue ^ "\n")
                                  value
            then ()
            else raise Fail (name ^ "\n" ^ log ^ "\n" ^ value)
          end
    in
      build "seed" ("a", "z") ["--cache-dir", cache] false "F";
      build "relocated" ("a", "z") ["--cache-dir", cache] true "F";
      build "fresh" ("z", "a") ["--no-cache"] false "T";
      build "reordered" ("z", "a") ["--cache-dir", cache] false "T";
      rm_rf orderRoot;
      OK ()
    end
    handle Fail msg => (rm_rf orderRoot; die msg)
