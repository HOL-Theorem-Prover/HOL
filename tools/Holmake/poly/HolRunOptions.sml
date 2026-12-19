structure HolRunOptions =
struct

datatype option_record = OR of {
  all_forced : bool,
  bare : bool,
  base_state : string option,
  checkfors : string list,
  (* LSP only: replay the proofs a compile pass cheated, on the worker
     pool, instead of discarding them. *)
  check_proofs : bool,
  checkerr : string option,
  debug : bool,
  defaultout : string option,
  exe : string option,
  extra_data : string option,
  forced_objs : string list,
  help : bool,
  multithread : int option,
  objroot : string option,
  output : string option,
  quietp : bool,
  srcroot : string option,
  thmsrc : string option,
  z_repl : bool
}

val keepGoingFlag = "keep-going-on-parse-errors"

local
local
  open FunctionalRecordUpdate
  fun makeUpdateT z = makeUpdate19 z
in
fun updateT z = let
  fun from all_forced bare base_state check_proofs checkerr checkfors debug
           defaultout exe
           extra_data forced_objs help multithread objroot output quietp
           srcroot thmsrc z_repl =
    {all_forced = all_forced, bare = bare, base_state = base_state,
     check_proofs = check_proofs,
     checkerr = checkerr, checkfors = checkfors, debug = debug,
     defaultout = defaultout, exe = exe,
     extra_data = extra_data, forced_objs = forced_objs, help = help,
     multithread = multithread, objroot = objroot,
     output = output, quietp = quietp, srcroot = srcroot, thmsrc = thmsrc,
     z_repl = z_repl}
  fun from' z_repl thmsrc srcroot quietp output objroot multithread help
            forced_objs extra_data exe
            defaultout debug checkfors checkerr check_proofs base_state bare
            all_forced =
    {all_forced = all_forced, bare = bare, base_state = base_state,
     check_proofs = check_proofs,
     checkfors = checkfors, checkerr = checkerr, debug = debug,
     defaultout = defaultout, exe = exe,
     extra_data = extra_data, forced_objs = forced_objs, help = help,
     multithread = multithread, objroot = objroot,
     output = output, quietp = quietp, srcroot = srcroot, thmsrc = thmsrc,
     z_repl = z_repl}
  fun to f {all_forced, bare, base_state, check_proofs, checkerr, checkfors,
            debug, defaultout,
            exe, extra_data,
            forced_objs, help, multithread, objroot, output, quietp, srcroot,
            thmsrc, z_repl} =
    f all_forced bare base_state check_proofs checkerr checkfors debug
      defaultout exe extra_data
      forced_objs help multithread objroot
      output quietp srcroot thmsrc z_repl
in
  makeUpdateT (from, from', to)
end z
val U = U
val $$ = $$
end (* FRU local *)

local
  open GetOpt
 fun mkBoolT sel = NoArg (fn () => fn (OR r) => OR (updateT r (U sel true) $$))
 fun setStringOpt argnm sel =
   ReqArg ((fn s => fn (OR r) => OR (updateT r (U sel (SOME s)) $$)), argnm)
 val setBaseNone =
     NoArg (fn () => fn (OR r) => OR (updateT r (U #base_state NONE) $$))
 val setBaseMin =
     NoArg (fn () => fn (OR r) =>
       OR (updateT r (U #base_state
             (SOME (OS.Path.concat(Systeml.HOLDIR, "bin/hol.state.min")))) $$))
 val ConsForced =
   ReqArg ((fn s => fn (OR r) =>
               OR (updateT r (U #forced_objs (#forced_objs r @ [s])) $$)),
           "file.uo")
 fun addString argnm =
   ReqArg((fn s => fn (OR r) =>
              OR (updateT r (U #checkfors (#checkfors r @ [s])) $$)),
          argnm)
 fun set_threadcount warn sopt =
   case sopt of
       NONE => (fn (OR r) => OR (updateT r (U #multithread (SOME 0)) $$))
     | SOME s =>
       (case Int.fromString s of
            NONE => (warn ("Ignoring malformed thread count"); fn x => x)
          | SOME i =>
            (fn (OR r) => OR (updateT r (U #multithread (SOME i)) $$)))
in
fun cline_opts warn = [
  {help = "use minimal (bare) heap without bossLib", long = ["bare"],
   short = "",
   desc = mkBoolT #bare},
  {help = "use min-only heap (just the kernel, no boolTheory)",
   long = ["min"], short = "", desc = setBaseMin},
  {help = "LSP: replay cheated proofs on the worker pool",
   long = ["lsp-check-proofs"], short = "", desc = mkBoolT #check_proofs},
  {help = "error if checked for file is absent", long = ["checkerr"],
   short = "e", desc = setStringOpt "message" #checkerr},
  {help = "check file exists afterwards (can repeat)", long = ["checkfor"],
   short = "c", desc = addString "filename"},
  {help = "provide debug output & preserve temp files",
   long = ["dbg"], short = "", desc = mkBoolT #debug},
  {help = "default outputname", long = ["defaultout"], short = "",
   desc = setStringOpt "filename" #defaultout},
  {help = "create executable with given main fn (buildheap only)",
   long = ["exe"], short = "", desc = setStringOpt "fn-name" #exe},
  {help = "pass 'extra data' to code", long = ["extra"], short = "",
   desc = setStringOpt "data" #extra_data},
  {help = "force all object files", long = [], short = "F",
   desc = mkBoolT #all_forced},
  {help = "force file (will load before others)", long = [], short = "f",
   desc = ConsForced},
  {help = "show this message", long = ["help"], short = "h?",
   desc = mkBoolT #help},
  {help = "load holstate as base", long = ["holstate"], short = "b",
   desc = setStringOpt "filename" #base_state},
  {help = "list every parse error rather than aborting on the first \
          \(run only)",
   long = [keepGoingFlag], short = "",
   desc = NoArg (fn () => fn r => r)}, (* see RUN case *)
  {help = "thread count", long = ["mt"], short = "",
   desc = OptArg (set_threadcount warn, "c")},
  {help = "Don't use user config file in HOL repl", long = ["noconfig"],
   short = "", desc = NoArg (fn () => fn r => r)}, (* handled by HOL repl *)
  {help = "put build products under directory (see --srcroot)",
   long = ["objroot"], short = "", desc = setStringOpt "directory" #objroot},
  {help = "output heap/munger name", long = [], short = "o",
   desc = setStringOpt "filename" #output},
  {help = "use poly as base (no HOL state)", long = ["poly"], short = "",
   desc = setBaseNone},
  {help = "reduce verbosity", long = ["quiet"], short = "q",
   desc = mkBoolT #quietp},
  {help = "source tree mapped to --objroot (default: project root)",
   long = ["srcroot"], short = "", desc = setStringOpt "directory" #srcroot},
  {help = "theorem source (dat or tr)", long = ["thmsrc"], short = "",
   desc = setStringOpt "src" #thmsrc},
  {help = "use zero-terminated REPL style", long = ["zero"], short = "z",
   desc = mkBoolT #z_repl}
]
val initial_cline = OR {all_forced = false,
                        bare = false,
                        base_state = SOME Systeml.DEFAULT_STATE,
                        check_proofs = false,
                        checkerr = NONE,
                        checkfors = [],
                        debug = false,
                        defaultout = NONE,
                        exe = NONE,
                        extra_data = NONE,
                        forced_objs = [],
                        help = false,
                        multithread = NONE,
                        objroot = NONE,
                        output = NONE,
                        quietp = false,
                        srcroot = NONE,
                        thmsrc = NONE,
                        z_repl = false}
end
in

fun usage warn header =
    GetOpt.usageInfo {header = header, options = cline_opts warn}

fun parse {warn, errFn} args =
    let
      open GetOpt
      fun tag {help, long, short, desc} =
          let
            val supported =
                case long of
                    ["bare"] => true
                  | ["min"] => true
                  | ["holstate"] => true
                  | ["poly"] => true
                  | ["thmsrc"] => true
                  | _ => false
            fun tagged f arg = (f arg, supported)
            val desc =
                case desc of
                    NoArg f => NoArg (tagged f)
                  | ReqArg (f, name) => ReqArg (tagged f, name)
                  | OptArg (f, name) => OptArg (tagged f, name)
          in {help = help, long = long, short = short, desc = desc} end
      val (updates, objects) =
          getOpt {argOrder = Permute, options = map tag (cline_opts warn),
                  errFn = errFn} args
      val options = List.foldl (fn ((f, _), opts) => f opts)
                               initial_cline updates
    in
      {options = options, objects = objects,
       keyable = List.all #2 updates}
    end

fun select_state {bare, base_state} =
    if bare then SOME (OS.Path.concat (Systeml.HOLDIR, "bin/hol.state0"))
    else base_state

end

end
