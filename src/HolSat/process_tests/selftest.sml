open HolKernel Parse boolLib testutils HolSatLib satConfig SatSolvers

fun read_file path =
    dimacsTools.bracket_file (fn () => TextIO.openIn path)
      TextIO.closeIn TextIO.inputAll

fun poll ready =
    let val deadline = Time.now () + Time.fromSeconds 60
        fun wait () =
            ready () orelse
            (Time.now () < deadline andalso
             (OS.Process.sleep (Time.fromMilliseconds 20); wait ()))
    in wait () end

fun alive pid =
    if OS.FileSys.isDir "/proc/self" handle OS.SysErr _ => false
    then
      (let val (_,state) = Substring.splitr (fn c => c <> #")")
             (Substring.full (read_file ("/proc/" ^ pid ^ "/stat")))
       in not (Substring.isPrefix " Z" state) end
       handle IO.Io _ => false)
    else OS.Process.isSuccess
      (OS.Process.system
        ("ps -A -o pid= -o stat= | awk -v pid=" ^ pid ^
         " '$1 == pid && $2 !~ /^Z/ { live = 1 } END { exit !live }'"))

fun interrupted_solver name base pending =
    let
      val ready = base ^ ".pid"
      val paths = Synchronized.var "solver paths" ([] : string list)
      val result = Synchronized.var "SAT result" (NONE : thm Exn.result option)
      val exists = fn path => OS.FileSys.access (path,[])
      fun protect s = "'" ^ String.translate
        (fn #"'" => "'\\''" | c => str c) s ^ "'"
      val fallback = base ^ ".scratch"
      val inherited = protect (getOpt (OS.Process.getEnv "TMPDIR",""))
      fun command _ (cnf,outfile) =
          let val outputs = [outfile,outfile ^ ".proof",outfile ^ ".stats"]
              val _ = Synchronized.change paths
                        (fn _ => #base (OS.Path.splitBaseExt cnf) ::
                                 cnf :: outputs)
          in "ulimit -f 1; if [ \"${TMPDIR-}\" = " ^ inherited
             ^ " ]; then scratch=" ^ protect fallback
             ^ "; else scratch=\"$TMPDIR/proof\"; fi\n"
             ^ "touch \"$scratch\" "
             ^ String.concatWith " " (map protect outputs)
             ^ " && printf '%s\\n' \"$$\" \"$scratch\" > " ^ protect pending
             ^ " && mv " ^ protect pending ^ " " ^ protect ready
             ^ " && exec sleep 120"
          end
      val SatSolver fields = minisatp
      val solver = SatSolver
        {name = name, URL = #URL fields, executable = "/bin/sh",
         post_exe = NONE, notime_run = command, time_run = #time_run fields,
         post_run = #post_run fields, only_true = #only_true fields,
         failure_string = #failure_string fields,
         start_string = #start_string fields, end_string = #end_string fields}
      val conf = set_solver solver (set_term ``~(p /\ q)`` base_config)
      fun check () =
          let
            val worker = Thread.fork
              (fn () =>
                let val outcome = Exn.capture GEN_SAT conf
                in Synchronized.change result (fn _ => SOME outcome) end,
               [Thread.InterruptState Thread.InterruptAsynchOnce])
            val _ = poll (fn () =>
              exists ready orelse isSome (Synchronized.value result))
            val (pid,scratch) =
                case String.fields (fn c => c = #"\n") (read_file ready) of
                    [pid,path,""] =>
                      (Int.toString (valOf (Int.fromString pid)),path)
                  | _ => raise Fail "invalid solver startup record"
            val _ = alive pid andalso exists scratch andalso
                    List.all exists (Synchronized.value paths)
                    orelse raise Fail "solver did not start with its files"
            val _ = Thread.interrupt worker
            val _ = poll (fn () => isSome (Synchronized.value result))
            val _ = case Synchronized.value result of
                        SOME (Exn.Exn Interrupt) => ()
                      | _ => raise Fail "SAT call did not return Interrupt"
            val _ = poll (fn () => not (alive pid))
                    orelse raise Fail "solver survived interruption"
          in
            List.all (not o exists) (Synchronized.value paths)
              orelse raise Fail "solver files survived interruption";
            scratch <> fallback andalso not (exists (OS.Path.dir scratch))
              orelse raise Fail "solver scratch directory was not removed";
            OS.Path.dir (OS.Path.dir scratch) =
              OS.FileSys.fullPath (getOpt (OS.Process.getEnv "TMPDIR","/tmp"))
              orelse raise Fail "solver scratch directory was not in TMPDIR"; ()
          end
      fun cleanup () = dimacsTools.clean_files
          (ready :: fallback :: Synchronized.value paths)
    in Portable.finally cleanup check () end

fun test name =
    (tprint ("Interrupting " ^ name ^ " stops it and cleans up its files");
     (let
        fun remove path = dimacsTools.clean_files [path]
      in
        Portable.bracket OS.FileSys.tmpName remove (fn base =>
          Portable.bracket OS.FileSys.tmpName remove
            (interrupted_solver name base))
      end;
      OK ())
      handle e => die (Feedback.exn_to_string e))

val _ = if Systeml.isUnix then List.app test ["minisat","minisatp"] else ()
