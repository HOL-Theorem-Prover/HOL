open testutils;

val _ = OS.FileSys.chDir "testdir";
val hol = OS.Path.concat (Systeml.HOLDIR, "bin/hol");
val holmake = OS.Path.concat (Systeml.HOLDIR, "bin/Holmake");

fun command args =
  if OS.Process.isSuccess (Systeml.systeml args) then ()
  else die (String.concatWith " " args);
fun read path =
  let val input = HOLFileSys.openIn path
  in HOLFileSys.inputAll input before HOLFileSys.closeIn input end;
fun remove path = OS.FileSys.remove path handle OS.SysErr _ => ();
fun children directory =
  let
    val input = OS.FileSys.openDir directory
    fun loop () =
      case OS.FileSys.readDir input of
          NONE => []
        | SOME name => name :: loop ()
  in
    loop () before OS.FileSys.closeDir input
  end;
fun clear directory =
  (app (fn name => remove (OS.Path.concat (directory, name)))
       (children directory);
   OS.FileSys.rmDir directory) handle OS.SysErr _ => ();
fun probe args =
  (remove "module-stats";
   command ["/usr/bin/env", "PROBE_ARGS=" ^ String.concatWith " " args,
            hol, "run", "--noconfig", "probe.sml"]);
fun outputs () = map (read o (fn ext => "moduleProbeTheory." ^ ext))
                     ["dat", "sig", "sml"];
fun stats () = List.mapPartial Int.fromString
                (String.tokens Char.isSpace (read "module-stats"));
fun modules () = List.filter (String.isSuffix ".pmo") (children "modules");
val reference = ref [] : string list ref;
fun expect what (want : int list) =
  if stats () = want andalso outputs () = !reference then OK ()
  else die (what ^ ": stats " ^
            String.concatWith " " (map Int.toString (stats ())));

val _ = command [holmake, "--no-cache", "cleanAll"];
val _ = command [holmake, "--no-cache", "moduleDTheory.uo"];
val _ = clear "modules";
val _ = tprint "source loads in both orders agree";
val _ = probe ["abcd", "nocache"];
val _ = reference := outputs ();
val _ = probe ["cbda", "nocache"];
val _ = if outputs () = !reference then OK ()
        else die "load order changed theory outputs";

fun writer limit =
  (remove "module-stats"; clear "written";
   command ["/usr/bin/env", "WRITER_LIMIT=" ^ Int.toString limit,
            hol, "run", "--noconfig", "writer.sml"]);
fun move_written () =
  app (fn f => OS.FileSys.rename {old = OS.Path.concat ("written", f),
                                  new = OS.Path.concat ("modules", f)})
      (List.filter (String.isSuffix ".pmo") (children "written"));
val _ = probe ["abcd", "nocache", "dborder"];
val source_fingerprint = read "fingerprint";
val source_db_order = read "db-order";

fun rollback args =
  command ["/usr/bin/env", "ROLLBACK_ARGS=" ^ args,
           hol, "run", "--noconfig", "rollback.sml"];
val _ = tprint "a failed theory load is rolled back"
val _ = (rollback ""; OK ());

val supported = (probe ["abcd"]; OS.FileSys.access ("module-stats", []));
val _ = if not supported then () else
  let
    val _ = tprint "first load saves a module per theory"
    val _ = expect "cold" [0, 5, 5]
    val _ = tprint "module names carry each .dat file's SHA-1"
    fun named_digest m =
      case String.fields (fn c => c = #"-") (OS.Path.base m) of
          [_, thy, digest] =>
          digest = SHA1.sha1_file
                     {filename = ".hol/objs/" ^ thy ^ "Theory.dat"}
        | _ => false
    fun names_ok () =
      not (null (modules ())) andalso List.all named_digest (modules ())
    val _ = if names_ok () then OK ()
            else die "a module name has another digest"
    val _ = tprint "modules load in another order"
    val _ = probe ["cbda"]
    val _ = expect "warm, reversed diamond" [5, 0, 0]
    val _ = tprint "warm theorems are the source load's"
    val _ = if read "fingerprint" = source_fingerprint then OK ()
            else die "warm fingerprint differs"
    val _ = tprint "warm indexes preserve name and reverse lookup order"
    val _ = probe ["abcd", "dborder"]
    val _ = if stats () = [5, 0, 0] andalso read "db-order" = source_db_order
            then OK ()
            else die "warm database order differs"
    val _ = tprint "prepared data leaves nested anonymous theorems to load"
    val _ = (probe ["abcd", "prepared"]; expect "prepared" [5, 0, 0])
    val _ = tprint "modules load in the original order"
    val _ = probe ["dcba"]
    val _ = expect "warm" [5, 0, 0]
    val _ = tprint "a missing module is rebuilt beside warm ones"
    val _ = remove (OS.Path.concat ("modules", hd (modules ())))
    val _ = probe ["bcad"]
    val _ = expect "mixed" [4, 1, 1]
    val _ = tprint "a corrupt module is rejected and replaced"
    val victim = OS.Path.concat ("modules", hd (modules ()))
    val output = BinIO.openOut victim
    val _ = BinIO.output (output, Byte.stringToBytes "corrupt")
            before BinIO.closeOut output
    val _ = probe ["abcd"]
    val _ = expect "corrupt" [4, 1, 1]
    val _ = probe ["abcd"]
    val _ = expect "replaced" [5, 0, 0]
    val _ = tprint "a rebound structure forces source loads"
    val _ = probe ["abcd", "shadow"]
    val _ = expect "shadowed" [0, 5, 0]
    val _ = tprint "refused modules don't stay loaded"
    val _ = if read "loaded-modules" = "0" then OK ()
            else die (read "loaded-modules" ^ " modules still loaded")
    val _ = tprint "a custom theorem source bypasses modules"
    val _ = probe ["abcd", "customloader"]
    val _ = expect "custom loader" [0, 0, 0]
    val _ = tprint "a process writes at most its limit"
    val _ = clear "modules"
    val _ = probe ["abcd", "limit2"]
    val _ = expect "limit, first" [0, 5, 2]
    val _ = probe ["abcd", "limit2"]
    val _ = expect "limit, second" [2, 3, 2]
    val _ = probe ["abcd", "limit0"]
    val _ = expect "read-only" [4, 1, 0]
    val _ = tprint "the writer saves up to its limit, from .dat files"
    val _ = (clear "modules"; OS.FileSys.mkDir "modules")
    val _ = writer 3
    val _ = if read "module-stats" = "3" andalso null (modules ()) then OK ()
            else die ("writer wrote " ^ read "module-stats")
    val _ = tprint "the writer skips theories with modules"
    val _ = move_written ()
    val _ = writer 5
    val _ = if read "module-stats" = "2" then OK ()
            else die ("writer wrote " ^ read "module-stats")
    val _ = tprint "the writer's modules load as the loader's"
    val _ = move_written ()
    val _ = probe ["abcd"]
    val _ = expect "writer's modules" [5, 0, 0]
    val _ = if read "fingerprint" = source_fingerprint then OK ()
            else die "writer's modules give other theorems"
    val _ = tprint "the writer writes nothing when every module is there"
    val _ = writer 5
    val _ = if read "module-stats" = "0" then OK ()
            else die ("writer wrote " ^ read "module-stats")
    val _ = tprint "a failed load from a module is rolled back"
    val _ = (rollback "modules"; OK ())
    val _ = tprint "module names keep the SHA-1 when libcrypto refuses it"
    (* default properties naming a missing provider make libcrypto's
       SHA1 return NULL *)
    val output = TextIO.openOut "nosha1.cnf"
    val _ = TextIO.output (output,
              "openssl_conf = init\n[init]\nalg_section = props\n\
              \[props]\ndefault_properties = provider=missing\n")
            before TextIO.closeOut output
    val _ = clear "modules"
    val _ = (remove "module-stats";
             command ["/usr/bin/env", "OPENSSL_CONF=" ^
                        OS.Path.mkAbsolute {path = "nosha1.cnf",
                                            relativeTo = OS.FileSys.getDir ()},
                      "PROBE_ARGS=abcd", hol, "run", "--noconfig",
                      "probe.sml"])
    val _ = expect "cold, no libcrypto SHA-1" [0, 5, 5]
    val _ = if names_ok () then OK ()
            else die "a module name has another digest"
    val _ = tprint "the writer leaves modules it can't use"
    (* moduleA gets a constant named like its type but keeps its hash, as
       a build tool hashing theories its own way may: moduleB and moduleC
       keep their .dat files and modules, which no longer fit the kernel *)
    val a_sml = ".hol/objs/moduleATheory.sml"
    fun hash_of text =
      let
        val (_, rest) = Substring.position "hash = \"" (Substring.full text)
      in
        Substring.string
          (Substring.takel (fn c => c <> #"\"") (Substring.triml 8 rest))
      end
    fun read_sml () =
      let val input = TextIO.openIn a_sml
      in TextIO.inputAll input before TextIO.closeIn input end
    val old_hash = hash_of (read_sml ())
    val _ = app (fn ext => remove (".hol/objs/moduleATheory." ^ ext))
                ["sml", "sig", "dat", "uo", "ui"]
    val _ = command ["/usr/bin/env", "MODULE_A_CONSTANT=1", holmake,
                     "--no-cache", "moduleATheory.uo"]
    val text = read_sml ()
    val new_hash = hash_of text
    val (prefix, rest) = Substring.position new_hash (Substring.full text)
    val output = TextIO.openOut a_sml
    val _ = TextIO.output (output, Substring.string prefix ^ old_hash ^
                                   Substring.string
                                     (Substring.triml (size new_hash) rest))
            before TextIO.closeOut output
    fun theory_of m = List.nth (String.fields (fn c => c = #"-") m, 1)
    val _ = app (fn m => if theory_of m = "moduleD"
                         then remove (OS.Path.concat ("modules", m)) else ())
                (modules ())
    val _ = writer 2
    val written =
        map theory_of (List.filter (String.isSuffix ".pmo")
                                   (children "written"))
    val _ = if read "module-stats" = "2" andalso
               Listsort.sort String.compare written = ["moduleA", "moduleD"]
            then OK ()
            else die ("writer wrote " ^ String.concatWith " " written)
    val _ = tprint "the loader leaves modules it can't use"
    val _ = probe ["abcd"]
    val _ = expect "refused, writable" [1, 4, 2]
    val _ = tprint "long-named headers stay on one line; read after 4 KiB"
    val long = "moduleLongNameThatTheGeneratedTheoryHeaderMustKeepOnOneLine"
    val _ = command [holmake, "--no-cache", long ^ "Theory.uo"]
    val _ = (clear "modules"; OS.FileSys.mkDir "modules"; clear "written")
    val _ = (remove "module-stats";
             command [hol, "run", "--noconfig", "header.sml"])
    val stats = String.fields (fn c => c = #"\n") (read "module-stats")
    val _ = if List.take (stats, 3) = [long ^ " dat-sha1", long ^ " dat-sha1",
                                        "none"]
            then OK ()
            else die ("headers read: " ^ String.concatWith "; " stats)
    val _ = tprint "an unreadable header or .dat skips only its theory"
    val _ = if List.drop (stats, 3) = ["6"] then OK ()
            else die ("writer wrote " ^
                      String.concatWith " " (List.drop (stats, 3)))
    val _ = tprint "warm replay uses prepared data only with its reader"
    val _ = clear "modules"
    val bare = OS.Path.concat (Systeml.HOLDIR, "bin/hol.state0")
    val _ = command [hol, "run", "--holstate=" ^ bare, "--noconfig",
                     "prepared-base.sml"]
    fun prepared mode =
        command ["/usr/bin/env", "PREPARED_MODE=" ^ mode,
                 hol, "run", "--holstate=prepared.state", "--noconfig",
                 "prepared.sml"]
    val _ = app prepared ["write", "reuse", "replace"]
    val _ = app remove ["prepared.state", "modulePreparedTheory.dat",
                        "modulePreparedTheory.sig", "modulePreparedTheory.sml"]
  in
    OK ()
  end;
val _ = clear "modules";
val _ = clear "written";
val _ = app remove ["module-stats", "loaded-modules",
                    "fingerprint", "db-order",
                    "probe-fingerprint", "nosha1.cnf"];
val _ = command [holmake, "--no-cache", "cleanAll"];
