(* this is an -*- sml -*- file *)
val _ = use "poly/poly-init.ML";

val _ = use "../tools/parsing/AttributeSyntax.sig";
val _ = use "../tools/parsing/AttributeSyntax.sml";
val _ = use "../tools/parsing/HolLex.sml";
val _ = use "../tools/util/SimpleBuffer.sig";
val _ = use "../tools/util/SimpleBuffer.sml";
val _ = use "../tools/Holmake/hfs/HOLFS_dtype.sml";
val _ = use "../tools/Holmake/hfs/HFS_NameMunge.sig";
val _ = use "../tools/Holmake/poly/HFS_NameMunge.sml";
val _ = use "../tools/Holmake/hfs/HOLFileSys.sig";
val _ = use "../tools/Holmake/hfs/HOLFileSys.sml";
val _ = use "../tools/parsing/HOLSourceAST.sig";
val _ = use "../tools/parsing/HOLSourceAST.sml";
val _ = use "../tools/parsing/HOLSourceParser.sig";
val _ = use "../tools/parsing/HOLSourceParser.sml";
val _ = use "../tools/parsing/HOLSourceExpand.sig";
val _ = use "../tools/parsing/HOLSourceExpand.sml";
val _ = use "../tools/parsing/HOLSourcePrinter.sig";
val _ = use "../tools/parsing/HOLSourcePrinter.sml";
val _ = use "../tools/parsing/HOLSource.sig";
val _ = use "../tools/parsing/HOLSource.sml";
(* Reads what HOLSourceParser produces and nothing from the kernel, so
   it belongs in the executable rather than in sigobj, where `hol lsp'
   had to `Meta.load' it at every server start. *)
val _ = use "../tools/parsing/TacticParse.sig";
val _ = use "../tools/parsing/TacticParse.sml";
val _ = use "../tools/parsing/ProofStepPlan.sig";
val _ = use "../tools/parsing/ProofStepPlan.sml";
val _ = use "../tools/parsing/TacticLeafSource.sig";
val _ = use "../tools/parsing/TacticLeafSource.sml";
val _ = use "poly/sref-bootstrap.ML";

val _ = use "../src/portableML/UniversalType.sig";
val _ = use "../src/portableML/UniversalType.sml";
val _ = use "../src/portableML/poly/PrettyImpl.sml";
val _ = use "lsp/LSPExtension.sig";
val _ = use "lsp/LSPExtension.sml";
val _ = use "poly/quse.sig";
val _ = use "poly/quse.sml";

local

  val quiet_load = ref false;
  fun maybeWriteStderr s =
    if !quiet_load then () else
    (TextIO.output(TextIO.stdErr, s ^ "\n");
     TextIO.flushOut TextIO.stdErr);

  fun die s = (maybeWriteStderr s; raise Fail s)

  fun warn s = maybeWriteStderr ("WARNING: " ^ s)

  val meta_debug = ref false

  fun MDBG s = if !meta_debug then
                 TextIO.print("META_DEBUG: " ^ s() ^ "\n")
               else ()

  infix ++
  fun p1 ++ p2 = OS.Path.concat (p1, p2)
  open Systeml

structure HFS = HOLFileSys

val loadpathdb =
    ref (Binarymap.mkDict String.compare : (string,string) Binarymap.dict)

val moduleSourceLoader : ((string -> unit) -> string -> unit) ref =
    ref (fn use => use)
val moduleCacheConfigure :
    ({directory : string, base_state : string} -> bool) option ref = ref NONE
val moduleWriter :
    ({theories : string list, directory : string, base_state : string,
      output : string, limit : int} -> int) option ref = ref NONE

fun quseWith sourceUse s = let
  val _ = if HFS.access (s, [HFS.A_READ]) then ()
          else die ("Use: non-existent file "^s)
  val _ = MDBG (fn _ => "Call quse " ^ s)
  val full = OS.Path.mkCanonical
               (OS.Path.mkAbsolute{path = s, relativeTo = HFS.getDir()})
in
  sourceUse s ;
  loadpathdb := Binarymap.insert(!loadpathdb,OS.Path.file full,OS.Path.dir full)
end handle
    OS.Path.Path => die ("Path exception in quse "^s)
  | e => (
    maybeWriteStderr("error in quse " ^ s ^ " : " ^ General.exnMessage e);
    PolyML.Exception.reraise e)

(* use f, with the module it holds recorded as running *)
fun useModuleWith sourceUse f =
  let val module = OS.Path.base (OS.Path.file f)
      val running = HOLLoadTrack.running ()
      fun run restore_attributes () =
        (HOLLoadTrack.announce module;
         HOLLoadTrack.set_running (module :: running);
         restore_attributes sourceUse f
           handle e => (HOLLoadTrack.set_running running;
                        PolyML.Exception.reraise e);
         HOLLoadTrack.set_running running)
  in
    Thread_Attributes.uninterruptible run ()
  end

fun myuseWith sourceUse f =
  let val op ++ = OS.Path.concat
      val file = OS.Path.file f
      val pd = !PolyML.Compiler.printDepth
  in
    PolyML.print_depth 0;
    (useModuleWith (quseWith sourceUse) f
       handle e => (PolyML.print_depth pd; PolyML.Exception.reraise e));
    PolyML.print_depth pd
  end handle OS.Path.Path => die ("Path exception in myuse "^f)

val loadPath : string list ref = ref [OS.Path.concat(HOLDIR, "sigobj")];

val loadedMods = ref (Binaryset.empty String.compare);
val _ = loadedMods := Binaryset.addList (!loadedMods, [
  "Real", "Int", "List", "Binaryset", "Binarymap", "Listsort",
  "Array", "Array2", "Vector", "UniversalType", "DArray", "DString",
  "HOLSourceAST", "HOLSourceParser", "HOLSourceExpand", "HOLSourcePrinter",
  "HOLSource", "TacticParse", "ProofStepPlan", "TacticLeafSource",
  "Systeml", "PrettyImpl", "LSPExtension", "SHA1"])

fun findUo modPath [] = NONE
  | findUo modPath (search::rest) =
      let val path =
         OS.Path.mkAbsolute
           {path = modPath,
            relativeTo = OS.Path.mkAbsolute
                           {path=search, relativeTo = HFS.getDir ()}};
      in
        if HFS.access (path, []) then
          SOME path
        else
          findUo modPath rest
      end;

val _ = holpathdb.extend_db {vname = "HOLDIR", path = Systeml.HOLDIR}

fun checkLoadCase modName files =
  let
    val lc = String.map Char.toLower
    val lcModName = lc modName
    fun srcBase f = OS.Path.base (OS.Path.file f)
    fun mismatch f =
      let val b = srcBase f
      in b <> modName andalso lc b = lcModName end
  in
    case List.find mismatch files of
        NONE => ()
      | SOME f =>
          die ("load: requested \"" ^ modName ^
               "\" but module is registered as \"" ^ srcBase f ^ "\"")
  end

fun loadUo ps use modName uo =
  let
    val i = HFS.openIn uo
    val files =
      String.tokens (fn c => c = #"\n") (HFS.inputAll i)
    val _ = HFS.closeIn i
    val _ = checkLoadCase modName files
    fun isSource f =
        OS.Path.ext f = SOME "sml" orelse OS.Path.ext f = SOME "sig"
    (* .ui is read first *)
    val uiDeps = if OS.Path.ext uo = SOME "ui" then []
                 else Binarymap.find (!HOLLoadTrack.deps, modName)
    val depNames =
        map (OS.Path.file o holpathdb.subst_pathvars)
            (List.filter (not o isSource) files)
    val _ = HOLLoadTrack.deps :=
              Binarymap.insert (!HOLLoadTrack.deps, modName,
                                uiDeps @ depNames)
    fun str f = ">" ^ f ^ "< -- " ^ String.concatWith " -- " ps
    fun loadOne f =
      (case OS.Path.ext f of
         SOME "sml" => use f
       | SOME "sig" => use f
       | _ => load (uo::ps) use f)
      handle
        OS.Path.InvalidArc => die ("Invalid arc exception in loading "^str f)
      | OS.Path.Path => die ("Path exception in loading "^str f)
      | OS.SysErr(msg,_) => die ("System error '"^msg^"' in loading "^str f)
  in
    List.app loadOne files
  end
and load ps use modPath =
  let
    val _ = MDBG (fn _ => "Call load " ^ modPath)
    val modPath = holpathdb.subst_pathvars modPath
    val modName = OS.Path.file modPath
    fun l ext =
      case findUo (modPath ^ ext) ("."::(!loadPath)) of
          NONE => die ("Cannot find file " ^ modPath ^ ext)
        | SOME uo => loadUo ps use modName uo
  in
    if Binaryset.member (!loadedMods, modName) then
      ()
    else
      (loadedMods := Binaryset.add (!loadedMods, modName);
       (l ".ui"; l ".uo")
       handle e =>
              (loadedMods := Binaryset.delete (!loadedMods, modName);
               PolyML.Exception.reraise e))
  end handle e => (
    maybeWriteStderr("error in load " ^ modPath ^ " : " ^ General.exnMessage e);
    PolyML.Exception.reraise e)
in

  structure Meta = struct
    val meta_debug = meta_debug
    val quiet_load = quiet_load
    val loadPlan = load []
    val qquse = myuseWith QUse.use o holpathdb.subst_pathvars
    val useModule = useModuleWith QUse.use
    val load = loadPlan
      (myuseWith (fn path => (!moduleSourceLoader) QUse.use path) o
       holpathdb.subst_pathvars)
    val moduleCacheConfigure = moduleCacheConfigure
    val moduleSourceLoader = moduleSourceLoader
    val moduleWriter = moduleWriter
    (* How many theory modules a process may write as it loads theories
       from .dat files; 0 makes the module cache read-only. *)
    val theoryModuleWriteLimit = ref 8
    (* Optional acceleration for generated theory initializers.  Older Poly/ML
       runtimes and installations without the helper keep source loading.
       NONE once the helper is loaded; otherwise why it can't be. *)
    fun moduleHelperMissing () =
      let
        fun sub (ns : PolyML.NameSpace.nameSpace) name =
                          Option.map PolyML.NameSpace.Structures.contents
                          (#lookupStruct ns name)
        val saveState = Option.mapPartial (fn ns => sub ns "SaveState")
                          (sub PolyML.globalNameSpace "PolyML")
        val supported =
          case saveState of
              NONE => false
            | SOME ns =>
              List.all (Option.isSome o #lookupVal ns)
                ["showHierarchyWithIds", "saveDependentModuleBasic"]
        val helper = HOLDIR ++ "tools-poly/poly/theory_modules.ML"
      in
        if Option.isSome (!moduleCacheConfigure) then NONE
        else if not supported then
          SOME "this Poly/ML lacks PolyML.SaveState.showHierarchyWithIds \
               \or saveDependentModuleBasic"
        else if not (HFS.access (helper, [HFS.A_READ])) then
          SOME ("can't read " ^ helper)
        else (PolyML.use helper;
              if Option.isSome (!moduleCacheConfigure) then NONE
              else SOME (helper ^ " didn't install the cache"))
      end
    fun moduleHelper () = not (Option.isSome (moduleHelperMissing ()))
    (* Stderr says why when the cache isn't enabled. *)
    fun configureTheoryModuleCache options =
      case moduleHelperMissing () of
          NONE => valOf (!moduleCacheConfigure) options
        | SOME reason =>
          (TextIO.output (TextIO.stdErr,
                          "theory modules: cache not enabled: " ^ reason ^
                          "\n");
           false)
    (* Writes, to [output], the modules of up to [limit] theories of a
       load set ([theories], their FooTheory.sml paths in load order)
       that [directory] lacks, from their .dat files alone; returns how
       many it wrote. *)
    fun writeTheoryModules options =
      if moduleHelper () then valOf (!moduleWriter) options else 0
    fun qload s = let
      val x = !quiet_load
      in quiet_load := true; load s; quiet_load := x end
    val loadPath = loadPath;
    fun loaded () = Binaryset.listItems (!loadedMods);
    fun fakeload s =
        loadedMods := Binaryset.add(!loadedMods,s)
    (* Snapshot / restore of what the loader tracks.  Used by the LSP
       to keep loadedMods in sync with Context: on Context.restore
       ancestor theory data disappears from the graph, so their entries
       must also come out of loadedMods or subsequent `load`s see them
       as already-loaded and skip re-populating the graph.  *)
    fun snapshotLoaded () =
      let val s = !loadedMods
          val deps = !HOLLoadTrack.deps
      in fn () => (loadedMods := s; HOLLoadTrack.deps := deps) end
    fun findMod modname = findUo (modname ^ ".uo") ("." :: !loadPath)
    fun fileDirMap () = !loadpathdb
  end;

open Meta;

end;


structure PolyWord8 = Word8;
(* awfulness to make the environment look like Moscow ML's *)

(* In Poly/ML "before" is 'a * 'b -> 'a and General.before is 'a * unit -> 'a.
   The Basis library says both should be 'a * unit -> 'a, but in Moscow ML,
   before is 'a * 'b -> 'a too.  Ick. *)

structure Word8 = struct
  open PolyWord8;
  fun toLargeWord w =
    Word.fromLargeWord (PolyWord8.toLargeWord w);
end;

structure Path = OS.Path;
structure Process = OS.Process;
structure FileSys = HOLFileSys;

exception Interrupt = SML90.Interrupt;
exception Io = IO.Io;
exception SysErr = OS.SysErr;

val polyInitStatus = 2;
