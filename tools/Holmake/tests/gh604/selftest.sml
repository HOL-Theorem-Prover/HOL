open testutils
val _ = tprint "Test loadPath initialisation and Holmakefile diagnostics"
val _ = OS.FileSys.chDir "final"
fun HOL s = OS.Path.concat(Globals.HOLDIR, s)
val holswitch = if Systeml.ML_SYSNAME = "poly" then " --noconfig" else ""
val stdout = OS.FileSys.tmpName ()
val stderr = OS.FileSys.tmpName ()
val res = Systeml.system_ps
            (Systeml.protect (HOL "bin/hol") ^ " --bare" ^ holswitch ^
             " < ../testfile.ML > " ^ Systeml.protect stdout ^
             " 2> " ^ Systeml.protect stderr)

fun read_log path =
    let
      val ins = TextIO.openIn path
      val log = TextIO.inputAll ins
    in
      TextIO.closeIn ins;
      OS.FileSys.remove path;
      log
    end

fun count message log =
    length (List.filter (String.isSubstring message)
                        (String.tokens (fn c => c = #"\n") log))

val output = read_log stdout
val errors = read_log stderr
val _ =
    if OS.Process.isSuccess res andalso
       count "gh604 startup info" output = 1 andalso
       count "gh604 startup warning" errors = 1
    then OK()
    else die (output ^ errors)
