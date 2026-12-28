(* poly-init.ML - Poly/ML Bootstrap Initialization
   ===============================================

   This file provides early bootstrap initialization for Poly/ML builds.
   It loads compatibility shims and core infrastructure before the main
   HOL sources can be compiled:

   - Moscow ML compatibility layer (Mosml.sml, Binarymap, Binaryset, Listsort)
   - Path database (holpathdb)
   - Compiler-specific hooks (CompilerSpecific.ML)
   - System interface (Systeml)

   This is one of the first files loaded during HOL build and is used
   before the full kernel is available.
*)

(* this is an -*- sml -*- file *)

val _ = use "poly/Mosml.sml";
val _ = use "poly/Binarymap.sig";
val _ = use "poly/Binarymap.sml";
val _ = use "poly/Binaryset.sig";
val _ = use "poly/Binaryset.sml";
val _ = use "poly/Listsort.sig";
val _ = use "poly/Listsort.sml";
val _ = use "../src/portableML/DString.sig";
val _ = use "../src/portableML/DString.sml";
val _ = use "../src/portableML/DArray.sig";
val _ = use "../src/portableML/DArray.sml";
val _ = use "../tools/Holmake/toml/TOMLerror.sml";
val _ = use "../tools/Holmake/toml/TOMLvalue_dtype.sml";
val _ = use "../tools/Holmake/toml/TOMLvalue.sig";
val _ = use "../tools/Holmake/toml/TOMLvalue.sml";
val _ = use "../tools/Holmake/toml/parseTOMLUtil.sml";
val _ = use "../tools/Holmake/toml/parseTOMLFunctor.sml";
val _ = use "../tools/Holmake/toml/parseTOML.sml";
val _ = use "../tools/Holmake/toml/TOML.sig";
val _ = use "../tools/Holmake/toml/TOML.sml";
val _ = use "../tools/Holmake/hfs/holpathdb.sig";
val _ = use "../tools/Holmake/hfs/holpathdb.sml";
val _ = use "../tools-poly/Holmake/CompilerSpecific.ML";
val _ = use "../tools/Holmake/Systeml.sig";
val _ = use "../tools/Holmake/Systeml.sml";

(* What the loader (poly-init2.ML) is doing, for Portable to report: the
   modules whose source this thread is running, innermost first, and each
   loaded module's direct dependencies (the module names in its .ui/.uo
   files).  The functions in at_run are called with a module's name when its
   source starts to run, and again if that fails. *)
structure HOLLoadTrack =
struct
  val running_tag : string list Universal.tag = Universal.tag ()
  fun running () = getOpt (Thread.Thread.getLocal running_tag, [])
  fun set_running ms = Thread.Thread.setLocal (running_tag, ms)
  val at_run : (string -> unit) list ref = ref []
  fun announce m = List.app (fn f => f m) (!at_run)
  val deps : (string, string list) Binarymap.dict ref =
      ref (Binarymap.mkDict String.compare)
  fun forget_deps m =
      deps := #1 (Binarymap.remove (!deps, m)) handle Binarymap.NotFound => ()
end

val polyInitStatus = 1;
