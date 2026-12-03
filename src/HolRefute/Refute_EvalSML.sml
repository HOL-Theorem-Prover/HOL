structure Refute_EvalSML :> Refute_EvalSML = struct
  structure Names = Refute_ModelFinder_Names

  type term = Term.term

  exception Stuck of string

  (* A native [OWHILE] stops after as many iterations as Compute's
     default step budget and the sample is stuck: whether a loop ends is
     undecidable, and without a bound a sample whose loop doesn't end
     would hold the search until its deadline. *)
  val owhile_iterations = 1000000
  (* A position is the constructor-field path from the quantified root.
     Narrowing catches this precise sentinel and re-runs from scratch after
     refining that position; unrelated exceptions must remain unrelated. *)
  exception Hole of int list
  exception Deadline

  fun lazy_hole position = Susp.delay (fn () => raise Hole position)

  (* What generated code calls in place of a constant extraction found no
     equations for: the sample is stuck. *)
  fun unextractable name =
    if Refute_Eval.hands_over () then raise Refute_Eval.HandOver name
    else
      (Refute_Eval.note_stuck_reason
         ("native code has no equations for " ^ name ^
          "; samples reaching it were stuck");
       raise Stuck ("no equations for " ^ name))

  type reconstruction = unit -> term
  type generated_environment = (int * reconstruction) list
  type generated_hit =
    generated_environment * generated_environment option *
    Refute_Eval.case_tree option * bool
  type generated_answer =
    { hit : generated_hit option,
      complete : bool,
      state : IntInf.int,
      tests : int,
      match_failures : int,
      assumption_satisfied : int,
      conclusion_evaluated : int,
      candidates_generated : int }
  type generated_dispatch =
    int -> bool -> int -> int -> IntInf.int -> generated_answer

  (* Generated code reaches its deadline, ignored-hit filter and term
     tables through the accessors below.  That state is dynamically scoped,
     and holding it per thread rather than per process is what lets several
     backends run compiled tests at once: a lock spanning a whole test
     window would serialize them and let one consume the entire budget. *)
  type native_state =
    { installed : generated_dispatch option ref,
      deadline : Time.time option ref,
      ignored : (generated_hit -> bool) ref,
      constructors : term vector ref,
      raw_terms : term vector ref }

  val native_var : native_state Thread_Data.var = Thread_Data.var ()

  fun new_native_state () : native_state =
    { installed = ref NONE,
      deadline = ref NONE,
      ignored = ref (fn _ => false),
      constructors = ref (Vector.fromList []),
      raw_terms = ref (Vector.fromList []) }

  (* [Thread_Data.setmp] cannot serve here: generated code assigns into the
     slot it finds, so each thread keeps its own cells and saves and
     restores their contents in the scoping combinators below. *)
  fun native_state () =
    case Thread_Data.get native_var of
        SOME state => state
      | NONE =>
          let val state = new_native_state ()
          in Thread_Data.put native_var (SOME state); state end

  (* Generated code installs its dispatch into the compiling thread's own
     slot, which [compile_install] reads back under the compiler lock. *)
  fun install_dispatch dispatch =
    #installed (native_state ()) := SOME dispatch

  (* The constructor and raw terms generated code refers to by index. *)
  type term_tables = {constructors : term vector, terms : term vector}

  fun term_tables constructor_terms terms : term_tables =
    {constructors = Vector.fromList constructor_terms,
     terms = Vector.fromList terms}

  val compiler_mutex = Mutex.mutex ()

  fun lock_interruptibly restore lock =
    Refute_Util.acquire_interruptibly restore (fn () => Mutex.trylock lock)

  datatype install_result =
      Installed of generated_dispatch
    | CompileError of string list

  datatype extraction_result =
      Extracted of {source : string, entry : string, table : term_tables}
    | ExtractionFailed of string list

  (* The tables go into the calling thread's own cells, so the action
     runs unlocked. *)
  fun with_term_tables ({constructors = constructor_table,
                         terms = term_table} : term_tables) action =
    let
      val {constructors, raw_terms, ...} = native_state ()
    in
      Thread_Attributes.uninterruptible
        (fn restore => fn () =>
          let
            val old_constructors = !constructors
            val old_terms = !raw_terms
            val _ = constructors := constructor_table
            val _ = raw_terms := term_table
            val result = Exn.capture (restore action) ()
            val _ = constructors := old_constructors
            val _ = raw_terms := old_terms
          in
            Exn.release result
          end) ()
    end

  fun check_deadline () =
    case !(#deadline (native_state ())) of
        NONE => ()
      | SOME limit =>
          if Time.compare (Time.now (), limit) = LESS then ()
          else raise Deadline

  (* Generated code tests every candidate hit against this filter. *)
  fun ignored_hit_now found = !(#ignored (native_state ())) found

  fun table_term ({terms, ...} : term_tables) index =
    Vector.sub (terms, index)

  fun raw_term index = Vector.sub (!(#raw_terms (native_state ())), index)

  fun con_term index arguments =
    Term.list_mk_comb
      (Vector.sub (!(#constructors (native_state ())), index), arguments)

  fun num_term value = numSyntax.mk_numeral (Arbnum.fromLargeInt value)

  fun int_term value = intSyntax.term_of_int (Arbint.fromLargeInt value)

  val char_term = stringSyntax.fromMLchar

  val string_term = stringSyntax.fromMLstring

  fun is_char_list_type ty =
    Type.compare (ty, stringSyntax.string_ty) = EQUAL

  fun char_list_head_source value =
    "String.sub (" ^ value ^ ", 0)"

  fun char_list_tail_source value =
    "(if String.size (" ^ value ^ ") = 0 then \"\" else " ^
    "String.extract (" ^ value ^ ", 1, NONE))"

  fun char_list_value_parts value =
    let val text = Literal.relaxed_dest_string_lit value
    in
      if text = "" then NONE
      else SOME (String.sub (text, 0), String.extract (text, 1, NONE))
    end

  (* Narrowing holes use the M3 model-display marker constructor. *)
  fun hole_term type_index =
    Names.irrelevant_marker (Term.type_of (raw_term type_index))

  fun replay_variable type_index position =
    let
      val suffix = String.concatWith "$" (map Int.toString position)
      val name = Names.reserved_prefix ^ "case$" ^ suffix
    in
      Term.mk_var (name, Term.type_of (raw_term type_index))
    end

  fun word_term width value =
    wordsSyntax.mk_wordi (Arbnum.fromLargeInt value, width)

  (* The abstraction is the constant function returning [default], so the
     binder is display only.  Vary it away from the free variables of the
     body: extraction cannot know them, and a name they already use would
     read as a capture. *)
  fun fun_term variable default updates =
    List.foldl (fn ((point, value), result) =>
      Refute_Util.update_term point value result)
      (Term.mk_abs (Term.variant (Term.free_vars default) variable, default))
      updates

  (* Generated extraction code reaches the shared builder under this name;
     [Refute_Extract] emits the call. *)
  val update_term = Refute_Util.update_term

  fun instantiate template environment =
    Term.subst (List.map (fn (index, thunk) =>
      {redex = raw_term index, residue = thunk ()}) environment) template

  fun eval_term index environment =
    let
      val application = instantiate (raw_term index) environment
      val theorem = computeLib.EVAL_CONV application
    in
      boolSyntax.rhs (Thm.concl theorem)
    end

  (* The reconstruction and split paths differ only in where the value comes
     from.  A char-list CONS reaches here as a string literal, which has to
     be taken apart textually rather than by [strip_comb]; a value that is
     not a literal falls back to the ordinary destructuring. *)
  fun constructor_argument constructor_index argument_index value =
    let
      val expected =
        Vector.sub (!(#constructors (native_state ())), constructor_index)
      val expected_name =
        let val {Thy, Name, ...} = Term.dest_thy_const expected
        in (Thy, Name) end
      val string_parts =
        if expected_name = ("list", "CONS") andalso
           is_char_list_type (Term.type_of value) then
          Lib.total char_list_value_parts value
        else NONE
    in
      case string_parts of
          SOME NONE => raise Stuck "empty string reconstruction"
        | SOME (SOME (head, tail)) =>
            if argument_index = 0 then char_term head
            else if argument_index = 1 then string_term tail
            else raise Subscript
        | NONE =>
            let val (constructor, arguments) = boolSyntax.strip_comb value
            in
              if Term.same_const constructor expected then
                List.nth (arguments, argument_index)
              else raise Stuck "constructor reconstruction mismatch"
            end
    end

  fun reconstruction_arg constructor_index argument_index rebuild () =
    constructor_argument constructor_index argument_index (rebuild ())

  (* The scrutinee is evaluated with the definitions it reaches, as native
     code ran: a constant only its theory defines stays folded under
     [EVAL_CONV], and the constructor would not match. *)
  fun split_term constructor_index argument_index expression_index
      environment =
    constructor_argument constructor_index argument_index
      (boolSyntax.rhs (Thm.concl
         (Refute_Cert.eval_rebuilding owhile_iterations
            (instantiate (raw_term expression_index) environment))))

  fun pretty_string pretty =
    let
      val chunks = ref []
      val _ = PolyML.prettyPrint
        (fn chunk => chunks := chunk :: !chunks, 80) pretty
    in
      String.concat (rev (!chunks))
    end

  fun exception_text error =
    let val text = General.exnMessage error
    in if text = "" then "Poly/ML compiler failure" else text end

  fun compiler_errors source entry =
    let
      (* Rebinding this private compilation slot releases the previous
         namespace binding once its dispatch is no longer retained. *)
      val structure_name = "RefuteNative"
      val program =
        "structure " ^ structure_name ^ " = struct\n" ^ source ^
        "end\nval _ = " ^ structure_name ^ "." ^ entry ^ "\n"
      val stream = TextIO.openString program
      val chunks = ref []
      fun input () = TextIO.input1 stream
      fun error_message {context, hard, message, ...} =
        if not hard then ()
        else
          let
            val parts =
              (case context of NONE => [] | SOME pretty => [pretty]) @
              [message]
            val text = String.concat (List.map pretty_string parts)
          in
            (* Keep every hard-error chunk: Poly/ML may emit blank framing
               before the useful diagnostic. *)
            chunks := !chunks @ [text]
          end
      val parameters =
        [PolyML.Compiler.CPOutStream (fn _ => ()),
         PolyML.Compiler.CPErrorMessageProc error_message]
      fun loop () =
        if TextIO.endOfStream stream then ()
        else (PolyML.compiler (input, parameters) (); loop ())
      val result = Exn.capture loop ()
      val _ = TextIO.closeIn stream
    in
      case result of
          Exn.Res _ => if null (!chunks) then NONE else SOME (!chunks)
        | Exn.Exn Interrupt => raise Interrupt
        | Exn.Exn error =>
            SOME (if null (!chunks) then [exception_text error]
                  else !chunks)
    end

  (* Poly/ML enters generated structures in the global namespace.  Rebind
     one private slot instead of accumulating a fresh top-level name. *)
  fun compile_install source entry =
    Thread_Attributes.uninterruptible
      (fn restore => fn () =>
        let
          val _ = Refute_Core.off_the_clock (fn () =>
            lock_interruptibly restore compiler_mutex)
          val installed = #installed (native_state ())
          val old_dispatch = !installed
          val _ = installed := NONE
          (* The lock acquisition above fixes [restore] at unit, so the
             compiler's diagnosis comes back through a slot. *)
          val slot = ref NONE
          val result = Exn.capture (restore (fn () =>
            slot := SOME (compiler_errors source entry))) ()
          val answer =
            case (result, !slot) of
                (Exn.Res _, SOME NONE) =>
                  (case !installed of
                       SOME dispatch => Installed dispatch
                     | NONE => CompileError
                         ["generated code did not install its dispatch"])
              | (Exn.Res _, SOME (SOME errors)) => CompileError errors
              | (Exn.Res _, NONE) =>
                  CompileError ["compilation reported no diagnosis"]
              | (Exn.Exn Interrupt, _) =>
                  (installed := old_dispatch;
                   Mutex.unlock compiler_mutex;
                   raise Interrupt)
              | (Exn.Exn error, _) => CompileError [exception_text error]
          val _ =
            (case answer of
                 Installed _ => ()
               | CompileError _ => installed := old_dispatch)
          val _ = Mutex.unlock compiler_mutex
        in
          answer
        end) ()

  fun ignored_hit run_depth ignored
        (environment, grounding, case_tree, genuine) =
    let
      fun rebuild values = List.map (fn (index, reconstruction) =>
        (raw_term index, reconstruction ())) values
      val candidate =
        {env = rebuild environment,
         ground_env = Option.map rebuild grounding,
         case_tree = case_tree, genuine = genuine,
         run_depth = run_depth}
    in
      Refute_Eval.ignored_candidate candidate ignored
    end

  (* No lock: the hooks live in the calling thread's own state, so a test
     window no longer excludes the other backends for its whole duration. *)
  fun with_native_hooks limit run_depth ignored action =
    let
      val {deadline, ignored = filter, ...} = native_state ()
    in
      Thread_Attributes.uninterruptible
        (fn restore => fn () =>
          let
            val old_deadline = !deadline
            val old_filter = !filter
            val _ = deadline := SOME limit
            val _ = filter := ignored_hit run_depth ignored
            val result = Exn.capture (restore action) ()
            val _ = deadline := old_deadline
            val _ = filter := old_filter
          in
            Exn.release result
          end) ()
    end

  fun positive_time time = Time.compare (time, Time.zeroTime) = GREATER

  fun run_before limit action =
    let val remaining = Time.- (limit, Time.now ())
    in
      if positive_time remaining then
        Refute_ModelFinder_Util.apply_within_wall_time remaining action ()
      else raise Deadline
    end

  val before_extract = ref (fn (_ : Refute_Eval.strategy) => ())

  (* Extraction needs no lock: it builds its state per call and reads
     only synchronized or unchanging shared state.  Exhaustive's
     extraction waits, off its clock, for random's, so the two don't
     share the cores random needs to check its counterexample in time. *)
  fun compile_problem extract (config : Refute_Core.config) strategy problem =
    let
      fun extraction () = (!before_extract strategy;
                           extract config strategy problem)
      val extracted =
        case strategy of
            Refute_Eval.Random _ =>
              Portable.finally (fn () => Refute_Core.settle_backend "random")
                extraction ()
          | Refute_Eval.Exhaustive =>
              (Refute_Core.await_backend "random"; extraction ())
          | Refute_Eval.Narrowing => extraction ()
    in
      case extracted of
          ExtractionFailed reasons => Refute_Eval.Inapplicable reasons
        | Extracted {source, entry, table} =>
          (let
            val _ =
              if Refute_Core.Private.enabled 3 then
                Refute_Core.Private.say 3
                  ("Refute generated SML:\n" ^ source ^ "\n")
              else ()
          in
          case Exn.capture (fn () => compile_install source entry) () of
          Exn.Exn error => raise error
        | Exn.Res (CompileError chunks) =>
            let
              val detail = String.concat chunks
              val reason = "native: internal: " ^
                (if detail = "" then "generated code did not compile"
                 else detail)
              val _ = Refute_Core.Private.say 2 (reason ^ "\n")
            in
              Refute_Eval.Inapplicable [reason]
            end
        | Exn.Res (Installed dispatch) =>
            let
              val last_stats = ref []
              val state = ref
                (case strategy of
                     Refute_Eval.Exhaustive => 0
                   | Refute_Eval.Random {seed} => seed
                   | Refute_Eval.Narrowing => 0)
              fun run input =
                let
                  val limit = #deadline
                    (Refute_Core.search_context_for config
                      (Refute_Eval.strategy_name strategy)) ()
                  fun invoke () = with_term_tables table (fn () =>
                    dispatch (#card input) (#genuine_only input)
                      (#size input) (#draws input) (!state))
                  fun rebuilt (index, rebuild) =
                    (table_term table index, with_term_tables table rebuild)
                  val run_depth =
                    case strategy of
                        Refute_Eval.Narrowing => SOME (#size input)
                      | _ => NONE
                  val answer = with_native_hooks limit run_depth
                    (#ignored input) (fn () => run_before limit invoke)
                  val _ = state := #state answer
                  val _ = last_stats := Refute_Core.substrate_stats
                    {tests = #tests answer,
                     match_failures = #match_failures answer,
                     counters =
                       {generated = #candidates_generated answer,
                        satisfied = #assumption_satisfied answer,
                        evaluated = #conclusion_evaluated answer}}
                in
                  case #hit answer of
                      NONE => Refute_Eval.Exhausted
                        {complete = #complete answer}
                    | SOME (environment, grounding, case_tree, genuine) =>
                        Refute_Eval.CexFound
                          {env = List.map rebuilt environment,
                           ground_env =
                             Option.map (List.map rebuilt) grounding,
                           case_tree = case_tree,
                           genuine = genuine,
                           run_depth = run_depth}
                end
                handle Deadline => Refute_Eval.GaveUp "deadline"
                     | Timeout.TIMEOUT _ => Refute_Eval.GaveUp "deadline"

              fun close () = ()
            in
              Refute_Eval.Compiled
                {run = run, close = close, max_chunk = NONE,
                 last_stats = last_stats}
            end
          end)
    end
    handle Interrupt => raise Interrupt
         | e as Refute_RegistrationData.Invalid _ => raise e
         | error =>
             let
               val reason = "native: internal: " ^ exception_text error
               val _ = Refute_Core.Private.say 2 (reason ^ "\n")
             in
               Refute_Eval.Inapplicable [reason]
             end

  fun native_substrate {preflight, extract} : Refute_Eval.substrate =
    {name = "native", priority = 10,
     accepts = fn _ => true,
     preflight = SOME preflight,
     compile = compile_problem extract}

  fun register_substrate dependencies =
    Refute_Eval.register_substrate (native_substrate dependencies)

  structure Private = struct
    val before_extract = before_extract
    fun with_compiler_lock action =
      (Mutex.lock compiler_mutex;
       Portable.finally (fn () => Mutex.unlock compiler_mutex) action ())
  end
end
