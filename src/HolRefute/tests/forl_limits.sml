(* Isolated processes let the transcript regressions override the launcher. *)
val _ = Thm.setCT "scratch"
open HolKernel Parse boolLib bossLib Refute_Forl
val mode = Option.getOpt (OS.Process.getEnv "FORL_LIMIT_CASE", "cnf")
(* Only the real solver's run reads the solver setting; a test launcher
   ignores the problem it is given. *)
val solver =
  if mode = "cnf" then
    #2 (Refute_ForlSat.sat_solver_spec (Time.fromSeconds 60) "MiniSat")
  else ["MiniSat"]
val problem : problem =
  {comment = "file limit regression",
   settings = [("solver", String.concatWith ", " (map Lib.quote solver)),
               ("symmetry_breaking", "0")],
   univ_card = 500, tuple_assigns = [],
   bounds = [([((2, 0), "")], [TupleSet [],
     TupleProduct (TupleAtomSeq (500, 0), TupleAtomSeq (500, 0))])],
   int_bounds = [], expr_assigns = [],
   formula = Function ((2, 0), Univ, Univ)}
(* The batch is a solver session, drained here:
   the results in the order they arrived, then how the solver ended. *)
fun session_for seconds limit problems =
  submit {debug = false, overlord = false,
          deadline = Time.now () + Time.fromSeconds seconds,
          max_threads = 1, max_file_size = limit, max_solutions = 1,
          problems = problems}
fun collect (session : session) =
  let
    fun loop events =
      case #next session () of
          Ended ended => (rev events, ended)
        | event => loop (event :: events)
  in loop [] end
fun solve_for seconds limit problems =
  let val session = session_for seconds limit problems
  in
    Portable.finally (fn () => ignore (#close session ()))
      (fn () => collect session) ()
  end
fun solve limit problems = solve_for 60 limit problems
fun check name condition =
  if condition then print (name ^ ": PASS\n") else raise Fail name
val pidfile = Option.getOpt (OS.Process.getEnv "FORL_PIDFILE", "")
fun alive () =
  let
    val stream = TextIO.openIn pidfile
    val pid = TextIO.inputLine stream
    val _ = TextIO.closeIn stream
  in
    OS.Process.isSuccess (OS.Process.system
      ("kill -0 " ^ String.translate
         (fn #"\n" => "" | c => String.str c) (Option.getOpt (pid, "0")) ^
       " 2>/dev/null"))
  end

val _ =
  if mode = "cnf" then
    let
      val limit = #max_file_size (#mf Refute_Core.default_config)
      (* Kodkodi 1.5.7 writes 24,862,426 bytes for this function relation.
         The model pins that the external solver actually ran. *)
      val accepted = case solve limit [problem] of
          ([Sat (_, [((2, 0), rows)])],
           {ending = Finished, message = "", ...}) => length rows = 500
        | _ => false
      val low = #max_file_size (#mf
        (Refute_Core.upd_max_file_size 16 Refute_Core.default_config))
      (* Same problem, same session: a cached success must not hide the
         smaller file limit. Kodkodi reports the write error with exit 0. *)
      val refused = case solve low [problem] of
          ([], {ending = Finished, message, ...}) =>
            String.isSubstring "File too large" message
        | ([], {ending = Failed message, ...}) =>
            String.isSubstring "File too large" message
        | _ => false
    in
      check "CNF above 16 MiB reaches external MiniSat" accepted;
      check "lower file limit is enforced after cached success" refused
    end
  else if mode = "inherited" then
    check "inherited hard limit returns a solver error"
      (case solve 256 [problem] of
           ([], {ending = Failed message, ...}) =>
             String.isSubstring "ulimit" message
         | _ => false)
  else if mode = "stream" then
    (* The first problem's result arrives while the solver still runs, and
       cancelling stops the solver. *)
    let
      val session = session_for 60 256 [problem, problem]
      val first = #next session ()
      val running = alive ()
      val _ = #cancel session ()
      val leftover = #close session ()
    in
      check "a finished problem is delivered while the solver still runs"
        (first = Unsat 0 andalso running);
      check "cancel stops the solver" (not (alive ()) andalso leftover = 0)
    end
  else if mode = "stubborn" then
    let
      val session = session_for 60 256 [problem, problem]
      val first = #next session ()
      val running = alive ()
      val _ = #cancel session ()
      val _ = #close session ()
      fun gone tries =
        not (alive ()) orelse
        (tries > 0 andalso (OS.Process.sleep (Time.fromMilliseconds 100);
                            gone (tries - 1)))
    in
      check "cancel stops a descendant that ignores TERM"
        (first = Unsat 0 andalso running andalso gone 30)
    end
  else if mode = "deadline" then
    let
      val (events, ended) = solve_for 4 256 [problem, problem]
    in
      check
        "everything finished before the deadline counts, then the batch is cut"
        (events = [Unsat 0] andalso #ending ended = Cut andalso
         not (alive ()))
    end
  else if mode = "cut" then
    let
      (* The launcher marks this file once it has written its errors. *)
      val marker = valOf (OS.Process.getEnv "FORL_LIMITFILE")
      val _ = OS.FileSys.remove marker handle OS.SysErr _ => ()
      val (events, ended) = solve_for 4 256 [problem, problem]
    in
      check "what the solver writes once it is cut is not counted as errors"
        (events = [Unsat 0] andalso #ending ended = Cut andalso
         #errors ended = [("before", 1)] andalso
         OS.FileSys.access (marker, []))
    end
  else if mode = "timer" then
    let val (events, ended) = solve 256 [problem, problem]
    in
      check "what the solver writes from its own timeout on is not counted"
        (events = [Unsat 0] andalso #ending ended = Cut andalso
         #errors ended = [("before", 1)])
    end
  else if mode = "timer_model" then
    let
      (* The second solve reaches the empty session only if the stopped
         batch was not cached. *)
      val requests = ref 0
      fun first_then_empty request =
        (requests := !requests + 1;
         if !requests = 1 then kodkodi_session request
         else static_session [Ended {ending = Finished, message = "",
                                     errors = []}])
      val (first, again) = with_backend first_then_empty (fn () =>
        let val first = solve 256 [problem, problem]
        in (first, solve 256 [problem, problem]) end)
    in
      check "a batch its own timer stopped after a model is not cached"
        (case first of
             ([Unsat 0, Sat (1, _)], {ending = Finished, errors = [], ...}) =>
               #1 again = []
           | _ => false)
    end
  else if mode = "errors" then
    let
      val (events, ended) = solve 256 [problem, problem, problem]
      (* Messages are quoted to 80 characters: their start and their end. *)
      val zeros = CharVector.tabulate (50, fn _ => #"0")
      fun long last =
        zeros ^ "..." ^ CharVector.tabulate (29, fn _ => #"0") ^ last
      val spawn = "SAT solver aborted: java.io.IOException: Cannot ru" ^
                  "...1, signal: 15, error: 0 (none)"
    in
      check "errors are counted by message and the batch ended by itself"
        (events = [Unsat 0] andalso #ending ended = Finished andalso
         #errors ended = [("boom", 2), ("other", 1),
                          ("standalone notice", 1), (spawn, 2),
                          ("java.lang.IllegalStateException: bad", 1),
                          (long "x", 1), (long "y", 1)])
    end
  else if mode = "malformed" then
    check "a result before an unreadable block is kept"
      (case solve 256 [problem, problem] of
           ([Unsat 0], {message, ...}) =>
             String.isSubstring "unknown outcome" message
         | _ => false)
  else if mode = "limit" then
    let
      val limitfile = valOf (OS.Process.getEnv "FORL_LIMITFILE")
      fun limit_of file =
        let val stream = TextIO.openIn file
            val text = TextIO.inputLine stream
            val _ = TextIO.closeIn stream
        in String.translate (fn #"\n" => "" | c => String.str c)
             (Option.getOpt (text, "")) end
      val _ = solve 77 [problem]
      val small = limit_of limitfile
      val _ = solve 256 [problem]
      val default = limit_of limitfile
    in
      check
        "the child's file-size limit is the option's value, in 512-byte blocks"
        (small = Int.toString (77 * 2048) andalso
         default = Int.toString (256 * 2048))
    end
  else if mode = "split" then
    check "a satisfiable block split across two reads is one model"
      (case solve 256 [problem, problem] of
           ([Unsat 0, Sat (1, [((2, 0), [[0, 0]])])],
            {ending = Finished, message = "", ...}) => true
         | _ => false)
  else
    let
      val expected = if mode = "stderr" then "stderr" else "output"
      val bounded = case solve 256 [problem, problem] of
          ([Unsat 0], {message, ...}) =>
            String.isSubstring ("Kodkodi " ^ expected ^ " was truncated")
              message andalso not (String.isSubstring "AFTER_LIMIT" message)
        | _ => false
    in
      check (mode ^ " keeps only complete outcomes within 16 MiB") bounded
    end
