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

datatype mode = Named | Unnamed | Duplicate | Unowned | Classical

fun check swapped mode =
    let
      val temp = OS.FileSys.tmpName ()
      val _ = OS.FileSys.remove temp
      val root = OS.FileSys.fullPath (mkdir temp)
      val left = mkdir (root ++ "a")
      val right = mkdir (root ++ "b")
      val amber = if swapped then right else left
      val quartz = if swapped then left else right
      val top = mkdir (root ++ "c")
      val consumer = mkdir (root ++ "consumer")
      val quartzName =
          case mode of
              Unnamed => ""
            | Duplicate => "name = \"amber\"\n"
            | _ => "name = \"quartz\"\n"
      val _ = project amber "name = \"amber\"\n" "amber" ""
      val _ = project quartz quartzName "quartz" ""
      val _ = project top "name = \"aaa\"\n" "top"
                       (external "amber" amber)
      val _ = project consumer "name = \"consumer\"\n" "consumer"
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
      val _ = write (consumer ++ "probeScript.sml")
          ("Theory probe\nLibs bitLib AmberInit QuartzInit TopInit\n\n" ^
           "val out = TextIO.openOut \"observed\"\n" ^
           "val _ = TextIO.output (out, Int.toString TopInit.width ^ \" \" ^\n" ^
           "                        Bool.toString TopInit.bitFirst ^ \"\\n\")\n" ^
           "val _ = TextIO.closeOut out\n")
      val _ =
          if mode = Classical then
            write (consumer ++ "Holmakefile")
                  ("INCLUDES = " ^ String.concatWith " " [amber, quartz, top] ^
                   "\n")
          else if mode = Unowned then
            write (consumer ++ "Holmakefile")
                  ("INCLUDES = " ^ mkdir (root ++ "external") ^ "\n")
          else ()
      val args = [holmake, "--nolmbc", "--no-cache", "--qof",
                  "-j2", "probeTheory.uo", "OrderedSig.ui"] @
                 (if mode = Classical then ["--no-project"] else [])
      val cwd = OS.FileSys.getDir ()
      val _ = OS.FileSys.chDir consumer
      val status = Systeml.systeml args
      val _ = OS.FileSys.chDir cwd
      val expectedWidth = if mode = Named orelse not swapped then 91 else 61
      val expectedBit = mode = Named orelse
                        String.compare (Globals.HOLDIR ++ "sigobj", top) = LESS
      val expected = Int.toString expectedWidth ^ " " ^
                     Bool.toString expectedBit ^ "\n"
      val actual = if OS.Process.isSuccess status
                   then read (consumer ++ "observed") else "build failed"
      val modules = ["AmberInit", "QuartzInit"]
      val expectedUI = if mode = Named orelse not swapped then modules
                       else List.rev modules
      val actualUI =
          if OS.Process.isSuccess status then
            List.filter (fn m => List.exists (fn n => n = m) modules)
              (map OS.Path.file (String.tokens Char.isSpace
                (read (consumer ++ ".hol" ++ "objs" ++ "OrderedSig.ui"))))
          else []
      val _ = Systeml.systeml ["rm", "-r", root]
    in
      if actual <> expected then die ("expected " ^ expected ^ ", got " ^ actual)
      else if actualUI <> expectedUI then
        die ("unexpected signature dependency list: " ^
             String.concatWith " " actualUI)
      else OK ()
    end

val _ = tprint "named project load order (forward checkouts)"
val _ = check false Named
val _ = tprint "named project load order (swapped checkouts)"
val _ = check true Named
val _ = tprint "unnamed project preserves path order"
val _ = check true Unnamed
val _ = tprint "duplicate project name preserves path order"
val _ = check true Duplicate
val _ = tprint "unowned include preserves path order"
val _ = check true Unowned
val _ = tprint "non-project build preserves path order"
val _ = check true Classical
