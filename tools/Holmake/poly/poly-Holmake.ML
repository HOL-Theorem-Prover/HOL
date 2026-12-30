val _ = PolyML.Compiler.prompt1:="";
val _ = PolyML.Compiler.prompt2:="";
val _ = PolyML.print_depth 0;
val origdir = OS.FileSys.getDir();
OS.FileSys.chDir "../../../tools-poly";
val _ = use "poly/poly-init.ML";
val _ = use "poly/poly-load-names.sml";
OS.FileSys.chDir origdir;

structure BasicIO = SML90;
exception Interrupt = SML90.Interrupt

fun useC f = (use ("../" ^ f ^ ".sig"); use ("../" ^ f ^ ".sml"))

fun useS f = use ("../" ^ f ^ ".sml")

val _ = use "../hmcore.ML";

val _ = useC "util/tailbuffer";
val _ = (use "../../util/GetOpt.sig"; use "../../util/GetOpt.sml");
val _ = use "../../util/FunctionalRecordUpdate.sml";
val _ = useC "util/fspathTrie";
val _ = useC "core/HM_Core_Cline";
val _ = useC "deps/HM_DepGraph";
val _ = useC "core/HM_BuildLock";
val _ = use "../../../src/portableML/DatHeader.sig";
val _ = use "../../../src/portableML/DatHeader.sml";
val _ = useC "core/HM_TheoryDat";
val _ = useC "core/HM_Cachekey";
val _ = useS "poly/HM_CacheFetch";
val _ = useC "core/HM_Progress";
val _ = useC "core/HM_GraphBuildJ1";
val _ = useC "poly/HM_Cline";
val _ = useC "poly/GraphExtra";
val _ = useC "poly/HM_BaseEnv";
val _ = use  "../BuildCommand.sig";
val _ = useC "poly/ProcessMultiplexor";
val _ = useC "poly/MB_Monitor";
val _ = useS "poly/multibuild";
val _ = useS "poly/BuildCommand";
val _ = useC "core/HostName";
val _ = useS "core/Holmake";

val die_with = Holmake.die_with

fun printPosn (l,pos) = FixedInt.toString l ^ ":" ^ FixedInt.toString pos

fun main() =
  Holmake.main()
  handle SML90.Interrupt => die_with "Holmake interrupted"
       | e =>
         let
           val msgpfx = "Holmake failed with exception: "^ exnMessage e
         in
           case PolyML.Exception.exceptionLocation e of
               SOME {file,startLine,startPosition,endLine,endPosition} =>
               let
               in
                 die_with (msgpfx ^ "\nRaised from: "^
                           file ^ ": " ^ printPosn(startLine, startPosition) ^
                           " - " ^ printPosn(endLine, endPosition))
               end
             | NONE => die_with (msgpfx ^ "\nRaised from unknown location")
         end
