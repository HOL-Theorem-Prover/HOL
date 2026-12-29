open testutils
val op++ = OS.Path.concat
val holmake = Globals.HOLDIR ++ "bin" ++ "Holmake"

fun write path text =
    let val out = TextIO.openOut path
    in TextIO.output (out, text); TextIO.closeOut out end

fun read path =
    let val inp = TextIO.openIn path
    in TextIO.inputAll inp before TextIO.closeIn inp end

fun mkdir path = (OS.FileSys.mkDir path; path)

fun project root name holpath extra =
    write (root ++ "holproject.toml")
          (name ^ "holpath = \"" ^ holpath ^ "\"\n" ^ extra)

fun external id path =
    "[projects." ^ id ^ "]\npath = \"" ^ path ^ "\"\n"

datatype mode = Named | Unnamed | Duplicate | Unowned | Undeclared | Classical

fun check swapped mode =
    let
      val root = HMTestPaths.mk_root ()
      val left = mkdir (root ++ "a")
      val right = mkdir (root ++ "b")
      val amber = if swapped then right else left
      val quartz = if swapped then left else right
      val top = mkdir (root ++ "c")
      val consumerRoot = mkdir (root ++ "consumer")
      val consumer = mkdir (consumerRoot ++ "use")
      val quartzName =
          case mode of
              Unnamed => ""
            | Duplicate => "name = \"amber\"\n"
            | _ => "name = \"quartz\"\n"
      val _ = project amber "name = \"amber\"\n" "amber" ""
      val _ = project quartz quartzName "quartz" ""
      val _ = project top "name = \"aaa\"\n" "top"
                       (external "amber" amber)
      val _ = project consumerRoot "name = \"consumer\"\n" "consumer"
                       (external "amber" amber ^ external "quartz" quartz ^
                        external "top" top)
      val _ = write (amber ++ "AmberInit.sml")
          ("structure AmberInit = struct type t = unit\n" ^
           "val x = Globals.linewidth := 61 end\n")
      val _ = write (quartz ++ "QuartzInit.sml")
          ("structure QuartzInit = struct type t = unit\n" ^
           "val x = Globals.linewidth := 91 end\n")
      val _ = write (top ++ "TopInit.sml")
          ("structure TopInit = struct\n" ^
           "val width = !Globals.linewidth\n" ^
           "val bitFirst = List.exists (fn n => n = \"bitLib\") (Meta.loaded())\n" ^
           "end\n")
      val _ = write (consumer ++ "OrderedSig.sig")
          "signature OrderedSig = sig val x : AmberInit.t * QuartzInit.t end\n"
      val _ = write (consumer ++ "Observation.sml")
          ("structure Observation = struct\n" ^
           "val _ = (AmberInit.x, QuartzInit.x)\n" ^
           "val width = TopInit.width val bitFirst = TopInit.bitFirst end\n")
      val script = consumer ++ "probeScript.sml"
      val _ = write script
          ("Theory probe\nLibs bitLib Observation\n\n" ^
           "val out = TextIO.openOut \"observed\"\n" ^
           "val _ = TextIO.output (out, Int.toString Observation.width ^ \" \" ^\n" ^
           "                        Bool.toString Observation.bitFirst ^ \"\\n\")\n" ^
           "val _ = TextIO.closeOut out\n")
      val outside = root ++ "external"
      val _ =
          if mode = Classical then
            write (consumer ++ "Holmakefile")
                  ("INCLUDES = " ^ String.concatWith " " [amber, quartz, top] ^
                   "\n")
          else if mode = Unowned orelse mode = Undeclared then
            (ignore (mkdir outside);
             write (consumer ++ "Holmakefile") ("INCLUDES = " ^ outside ^ "\n");
             if mode = Undeclared then
               (project outside "name = \"external\"\n" "external" "";
                write (outside ++ "External.sml")
                      "structure External = struct end\n")
             else ())
          else ()
      val args = [holmake, "--nolmbc", "--no-cache", "--qof", "-j2"]
      val cwd = OS.FileSys.getDir ()
      val expectedWidth = if mode = Named orelse not swapped then 91 else 61
      val expectedBit = mode = Named orelse
                        String.compare (Globals.HOLDIR ++ "sigobj", consumer) =
                        LESS
      val expected = Int.toString expectedWidth ^ " " ^
                     Bool.toString expectedBit ^ "\n"
      val modules = ["AmberInit", "QuartzInit"]
      val expectedUI = if mode = Named orelse not swapped then modules
                       else List.rev modules
      fun ui dir name =
          List.filter (fn m => List.exists (fn n => n = m) modules)
            (map OS.Path.file (String.tokens Char.isSpace
              (read (dir ++ ".hol" ++ "objs" ++ (name ^ ".ui")))))
      fun run dir extra =
          (OS.FileSys.chDir dir;
           if OS.Process.isSuccess (Systeml.systeml (args @ extra)) then ()
           else die "Holmake failed")
      fun observe extra =
          (run consumer extra;
           if read (consumer ++ "observed") = expected then ()
           else die ("unexpected observed state: " ^
                     read (consumer ++ "observed"));
           if ui consumer "OrderedSig" = expectedUI then ()
           else die "unexpected signature dependency order")
      val other = root ++ "other"
      val _ = if mode = Named andalso swapped then
          (let val aux = mkdir (consumerRoot ++ "aux") in
             write (aux ++ "Holmakefile")
                   ("INCLUDES = " ^ mkdir outside ^ "\n");
             write (aux ++ "Aux.sml") "structure Aux = struct end\n"
           end;
           ignore (mkdir other);
           project other "" "other"
                   (external "amber" amber ^ external "quartz" quartz);
           write (other ++ "OtherSig.sig")
                 ("signature OtherSig = sig\n" ^
                  "val x : AmberInit.t * QuartzInit.t end\n"))
          else ()
      val _ = observe
          (if mode = Undeclared then ["--dirs", consumer, outside]
           else ["probeTheory.uo", "OrderedSig.ui"] @
                (if mode = Classical then ["--no-project"]
                 else if mode = Named andalso swapped then
                   ["--holdir=" ^ Globals.HOLDIR ^ "/."]
                 else []))
      val _ = if mode = Named andalso swapped then
          let
            val manifest = consumer ++ ".hol" ++ "objs" ++ "Observation.uo"
            val mtime = OS.FileSys.modTime manifest
            val dirs = ["--dirs", consumer, other]
            fun check_other () =
                if ui other "OtherSig" = List.rev modules then ()
                else die "unrelated unnamed project changed order"
            fun edit () =
                (OS.Process.sleep (Time.fromMilliseconds 1100);
                 write script (read script ^ "\n(* ordinary edit *)\n");
                 OS.FileSys.remove (consumer ++ "observed"))
            val _ = edit ()
            val _ = observe ["--dirs", consumer]
            val _ = edit ()
            val _ = observe dirs
            val _ = check_other ()
            val _ = if OS.FileSys.modTime manifest = mtime then ()
                    else die "expected retained Observation.uo"
            val _ = List.app (fn d => run d ["-r", "cleanAll"])
                             [consumerRoot, amber, quartz, top, other]
            val _ = OS.FileSys.remove (consumer ++ "observed")
            val _ = observe dirs
            val _ = check_other ()
            fun key () =
                let
                  val tmp = OS.FileSys.tmpName ()
                  val status = Systeml.systeml_out {outfile = tmp}
                        (args @ ["--cachekey", "probeTheory"])
                  val key = read tmp
                  val _ = OS.FileSys.remove tmp
                  val _ = if OS.Process.isSuccess status then ()
                          else die ("cachekey query failed: " ^ key)
                in key end
            val stamp = consumer ++ ".hol" ++ "objs" ++ "probeTheory.cachekey"
            val firstKey = key ()
            val _ = if firstKey = read stamp then ()
                    else die "cachekey differs from the build stamp"
            val lines = String.tokens (fn c => c = #"\n") (read manifest)
            val source :: deps = List.rev lines
            val _ = write manifest (String.concatWith "\n" (deps @ [source, ""]))
          in
            if key () <> firstKey then ()
            else die "cachekey ignored a change in transitive module order"
          end
          else ()
      val _ = OS.FileSys.chDir cwd
      val _ = Systeml.systeml ["rm", "-r", root]
    in OK () end

fun check_shadow () =
    let
      val root = HMTestPaths.mk_root ()
      val left = mkdir (root ++ "a")
      val right = mkdir (root ++ "b")
      val left_impl = mkdir (root ++ "a-impl")
      val right_impl = mkdir (root ++ "b-impl")
      val consumer = mkdir (root ++ "consumer")
      val _ = project left "name = \"zeta\"\n" "zeta" ""
      val _ = project right "name = \"alpha\"\n" "alpha" ""
      val _ = project consumer "name = \"consumer\"\n" "consumer"
                      (external "left" left ^ external "right" right)
      val _ = write (left ++ "Holmakefile") ("INCLUDES = " ^ left_impl ^ "\n")
      val _ = write (right ++ "Holmakefile")
                    ("INCLUDES = " ^ right_impl ^ "\n")
      val _ = write (left_impl ++ "Twin.sml")
                    ("structure Twin = struct val common = 1 " ^
                     "val mine = 73 end\n")
      val _ = write (right_impl ++ "Twin.sml")
                    "structure Twin = struct val common = 2 end\n"
      val _ = write (left ++ "Left.sml")
                    "structure Left = struct val mine = Twin.mine end\n"
      val _ = write (right ++ "Right.sml")
                    "structure Right = struct val value = Twin.common end\n"
      val _ = write (consumer ++ "probeScript.sml")
                    ("Theory probe\nLibs Left Right\n" ^
                     "val expected = (Left.mine, Right.value) = (73, 1)\n" ^
                     "val _ = if expected then () else raise Fail \"Twin\"\n")
      val cwd = OS.FileSys.getDir ()
      val () = OS.FileSys.chDir consumer
      val status = Systeml.systeml
                     [holmake, "--nolmbc", "--no-cache", "--qof", "-j2",
                      "probeTheory.uo"]
      val () = OS.FileSys.chDir cwd
      val _ = Systeml.systeml ["rm", "-r", root]
    in
      if OS.Process.isSuccess status then OK ()
      else die "unexpected provider for Twin"
    end

val _ = tprint "named project load order (forward checkouts)"
val _ = check false Named
val _ = tprint "swapped checkouts, dotted HOLDIR and --dirs traversals"
val _ = check true Named
val _ = tprint "unnamed project preserves path order"
val _ = check true Unnamed
val _ = tprint "duplicate project name preserves path order"
val _ = check true Duplicate
val _ = tprint "unowned include preserves path order"
val _ = check true Unowned
val _ = tprint "undeclared registered project preserves path order"
val _ = check true Undeclared
val _ = tprint "non-project build preserves path order"
val _ = check true Classical
val _ = tprint "transitive module providers preserve path order on ambiguity"
val _ = check_shadow ()
