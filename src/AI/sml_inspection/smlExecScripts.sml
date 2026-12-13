(* ========================================================================  *)
(* FILE          : smlExecScripts.sml                                        *)
(* DESCRIPTION   : Execute a script from a given file                        *)
(* AUTHOR        : (c) Thibault Gauthier, University of Innsbruck            *)
(* DATE          : 2018                                                      *)
(* ========================================================================= *)

structure smlExecScripts :> smlExecScripts =
struct

open HolKernel boolLib aiLib

val ERR = mk_HOL_ERR "smlExecScripts"

(* -------------------------------------------------------------------------
   Helper functions
   ------------------------------------------------------------------------- *)

fun bare file = OS.Path.base (OS.Path.file file)
fun remove_err s = FileSys.remove s handle SysErr _ => ()
fun current_dir_if_empty dir =
  if dir = "" then OS.FileSys.getDir () else dir
fun script_dir file = current_dir_if_empty (OS.Path.dir file)

(* -------------------------------------------------------------------------
   Find the right heap for running a script
   ------------------------------------------------------------------------- *)

fun heapname_dir () = scratch_dir_of () ^ "/sml_inspection/heapname"
val use_state0 = ref false
val hol_bin = HOLDIR ^ "/bin/hol"

fun script_arg file =
    if OS.Path.isAbsolute file then file else OS.Path.file file

fun find_heapname_in_dir dir file =
  if !use_state0 then HOLDIR ^ "/bin/hol.state0" else
  let
    val dir = current_dir_if_empty dir
    val _ = mkDir_err (heapname_dir ())
    val fileout = heapname_dir () ^ "/heapname_" ^ bare file
    val cmd = String.concatWith " "
      [shell_quote hol_bin, "heapname", ">", shell_quote fileout]
  in
    cmd_in_dir dir cmd;
    hd (readl fileout)
  end
  handle Interrupt => raise Interrupt | _ => raise ERR "find_heapname" file

fun find_heapname file = find_heapname_in_dir (script_dir file) file

val core_scripts = map (fn x => x ^ "Script_ttt")
  ["ConseqConv", "quantHeuristics", "patternMatches", "while",
   "one", "sum", "option", "pair", "combin", "sat", "normalForms",
   "relation", "min", "bool", "marker", "num", "prim_rec", "arithmetic",
   "numeral", "basicSize", "numpair", "pred_set", "list", "rich_list",
   "indexedLists"];

fun find_tttheapname_in_dir dir file =
  if mem (bare file) core_scripts
  then HOLDIR ^ "/bin/hol.state0"
  else find_heapname_in_dir dir file

(* -------------------------------------------------------------------------
   Find script dependencies
   ------------------------------------------------------------------------- *)

fun genscriptdep_dir () = scratch_dir_of () ^ "/sml_inspection/genscriptdep"
val script_includes = ref ([] : string list)

fun genscriptdep_env_prefix () =
  case !script_includes of
    [] => ""
  | l => "HOL_GENSCRIPTDEP_INCLUDES=" ^
         shell_quote (String.concatWith ":" l) ^ " "

fun find_genscriptdep_in_dir dir file =
  let
    val dir = current_dir_if_empty dir
    val _ = mkDir_err (genscriptdep_dir ())
    val genscriptdep_bin = HOLDIR ^ "/bin/genscriptdep"
    val fileout = genscriptdep_dir () ^ "/genscriptdep_" ^ bare file
    val cmd = String.concatWith " "
      [genscriptdep_env_prefix () ^ shell_quote genscriptdep_bin,
       shell_quote (script_arg file), ">",
       shell_quote fileout]
  in
    cmd_in_dir dir cmd;
    map holpathdb.subst_pathvars (readl fileout)
  end
  handle Interrupt => raise Interrupt
    | _ => raise ERR "find_genscriptdep" file

fun find_genscriptdep file = find_genscriptdep_in_dir (script_dir file) file

(* -------------------------------------------------------------------------
   Execute the script (for its side effects)
   ------------------------------------------------------------------------- *)

val buildheap_options = ref ""
fun buildheap_dir () = scratch_dir_of () ^ "/sml_inspection/buildheap"

(* NONE while the child is still starting: it writes the file just before
   it execs. *)
fun pid_in_file file =
  let val ins = TextIO.openIn file in
    (case Int.fromString (TextIO.inputAll ins) of
       SOME n =>
         if n > 0 then SOME (Posix.Process.wordToPid (SysWord.fromInt n))
         else NONE
     | NONE => NONE)
    before TextIO.closeIn ins
  end
  handle Interrupt => raise Interrupt | _ => NONE

(* Launching the child goes through OS.Process.system because the runtime
   is the only part of the system that knows about its own threads, so it
   is the only part that can fork safely.  Calling Posix.Process.fork here
   instead, and running ML in the forked child before it execs, is not
   sound once there is more than one thread: the child keeps whatever
   locks the other threads held at the instant of the fork.  These callers
   are launcher threads, several at a time, each of which has just been
   inside OS.Process.system -- which Poly/ML implements with vfork -- for
   genscriptdep and heapname, so the overlap is the normal case rather
   than a corner.  Linux tolerates it; macOS does not.  The forked copy
   there dies before reaching the exec, still holding the fds it
   inherited, so the crash is followed by a parent that never sees the
   end of its own output.

   A caller that wants to terminate the child still needs its pid, so the
   shell records it and then execs: after that exec the recorded pid *is*
   the HOL process.  smlParallel.cancel_worker is the reader. *)
fun run_in_dir pidfile dir cmd =
  let
    val record = case pidfile of
        NONE => ""
      | SOME file =>
          (remove_err file; "echo $$ > " ^ shell_quote file ^ "; ")
    val full = String.concat
      ["cd ", shell_quote (current_dir_if_empty dir), " || exit 127; ",
       record, "exec ", cmd]
    (* An interrupt escaping OS.Process.system leaves the child running;
       the fork this replaced killed and reaped it, so do the same. *)
    fun abandon e =
      ((case Option.mapPartial pid_in_file pidfile of
          NONE => ()
        | SOME child =>
            ((Posix.Process.kill (Posix.Process.K_GROUP child,
                                  Posix.Signal.kill) handle _ => ());
             (Posix.Process.kill (Posix.Process.K_PROC child,
                                  Posix.Signal.kill) handle _ => ());
             ignore (Posix.Process.waitpid
               (Posix.Process.W_CHILD child,[])) handle _ => ()));
       raise e)
    val status = OS.Process.system full handle e => abandon e
  in
    if OS.Process.isSuccess status then ()
    else raise ERR "run_in_dir" "external command failed"
  end

fun exec_scriptb_in_dir_with_pidfile pidfile b dir script =
  let
    val _ = mkDir_err (buildheap_dir ())
    val fileout = buildheap_dir () ^ "/buildheap_" ^ bare script
    val depl = find_genscriptdep_in_dir dir script
    val heap = if b then find_tttheapname_in_dir dir script
               else find_heapname_in_dir dir script
    (* Poly/ML runtime options must come before subcommand *)
    val cmd = String.concatWith " "
      ([shell_quote hol_bin,"--gcthreads=1"] @ [!buildheap_options] @
       ["run","--holstate=" ^ shell_quote heap] @
       map shell_quote depl @
       [shell_quote (script_arg script), ">", shell_quote fileout])
    val _ = run_in_dir pidfile dir cmd
  in
    ()
  end
  handle Interrupt => raise Interrupt
       | e => raise ERR "exec_scriptb_in_dir"
           ("HOL child failed while running " ^ script ^ ": " ^
            exnMessage e)

fun exec_script_with_pidfile pidfile script =
  exec_scriptb_in_dir_with_pidfile (SOME pidfile) false
    (script_dir script) script

fun exec_scriptb_in_dir b dir script =
  exec_scriptb_in_dir_with_pidfile NONE b dir script

fun exec_script_in_dir dir script = exec_scriptb_in_dir false dir script

fun exec_script script = exec_script_in_dir (script_dir script) script

(* -------------------------------------------------------------------------
   Execute tactictoe scripts.
   The recording script is erased at the end of the execution.
   ------------------------------------------------------------------------- *)

fun exec_tttrecord_in_dir dir script =
  let fun cleanup () = remove_err script in
    ((exec_scriptb_in_dir true dir script; cleanup ())
    handle Interrupt => (cleanup (); raise Interrupt)
         | e => (cleanup (); raise e))
  end

fun exec_tttrecord script = exec_tttrecord_in_dir (script_dir script) script

fun exec_ttteval dirout script =
  let
    val _ = mkDir_err dirout
    val fileout = dirout ^ "/buildheap_" ^ bare script
    val heap = HOLDIR ^ "/bin/hol.state0"
    (* Poly/ML runtime options must come before subcommand *)
    val cmd = String.concatWith " "
      ([shell_quote hol_bin,"--gcthreads=1"] @ [!buildheap_options] @
       ["run","--holstate=" ^ shell_quote heap,
        shell_quote (script_arg script),">",shell_quote fileout])
  in
    cmd_in_dir (script_dir script) cmd
  end


end (* struct *)
