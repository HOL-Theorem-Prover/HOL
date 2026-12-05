structure Refute_ModelFinder_Util :> Refute_ModelFinder_Util = struct
  datatype polarity = Pos | Neg | Neut

  exception ARG of string * string
  exception BAD of string * string
  exception TOO_SMALL of string * string
  exception TOO_LARGE of string * string
  exception NOT_SUPPORTED of string
  exception SAME of unit

  fun signed_string_of_int value =
    let val string = Int.toString value
    in
      if String.isPrefix "~" string then
        "-" ^ String.extract (string, 1, NONE)
      else
        string
    end

  fun curry3 f x y z = f (x, y, z)

  fun pair_from_fun f = (f false, f true)

  fun fun_from_pair (false_value, true_value) value =
    if value then true_value else false_value

  fun int_from_bool value = if value then 1 else 0

  fun nat_minus i j = if i > j then i - j else 0

  local
    val function_name = "Refute_ModelFinder_Util.reasonable_power"
    val max_exponent = 16384

    fun power _ 0 = 1
      | power base 1 = base
      | power 0 _ = 0
      | power 1 _ = 1
      | power base exponent =
          if exponent < 0 then
            raise ARG
              (function_name,
               "negative exponent (" ^ signed_string_of_int exponent ^ ")")
          else if exponent > max_exponent then
            raise TOO_LARGE
              (function_name,
               "too large exponent (" ^ signed_string_of_int base ^ " ^ " ^
               signed_string_of_int exponent ^ ")")
          else
            let
              val half = power base (exponent div 2)
            in
              half * half * power base (exponent mod 2)
            end
  in
    fun reasonable_power base exponent =
      power base exponent
      handle Overflow =>
        raise TOO_LARGE
          (function_name,
           "result does not fit in int (" ^
           signed_string_of_int base ^ " ^ " ^
           signed_string_of_int exponent ^ ")")
  end

  local
    fun arguments first second =
      String.concatWith ", "
        (List.map signed_string_of_int [first, second])
  in
    fun exact_log base value =
      let
        val result = Real.round
          (Math.ln (Real.fromInt value) / Math.ln (Real.fromInt base))
      in
        if reasonable_power base result = value then result
        else
          raise ARG
            ("Refute_ModelFinder_Util.exact_log", arguments base value)
      end

    fun exact_root degree value =
      let
        val result = Real.round
          (Math.pow (Real.fromInt value, 1.0 / Real.fromInt degree))
      in
        if reasonable_power result degree = value then result
        else
          raise ARG
            ("Refute_ModelFinder_Util.exact_root",
             arguments degree value)
      end
  end

  fun offset_list values =
    let
      fun accumulate [] _ offsets = rev offsets
        | accumulate (value :: rest) offset offsets =
            accumulate rest (offset + value) (offset :: offsets)
    in
      accumulate values 0 []
    end

  fun index_seq start count =
    if count <= 0 then []
    else if start < 0 then List.tabulate (count, fn index => start - index)
    else List.tabulate (count, fn index => start + index)

  fun filter_indices indices values =
    let
      fun filter _ [] _ = []
        | filter index (wanted :: rest) (value :: values) =
            if index = wanted then
              value :: filter (index + 1) rest values
            else
              filter (index + 1) (wanted :: rest) values
        | filter _ _ _ =
            raise ARG
              ("Refute_ModelFinder_Util.filter_indices",
               "indices unordered or out of range")
    in
      filter 0 indices values
    end

  fun filter_out_indices indices values =
    let
      fun filter _ [] values = values
        | filter index (wanted :: rest) (value :: values) =
            if index = wanted then
              filter (index + 1) rest values
            else
              value :: filter (index + 1) (wanted :: rest) values
        | filter _ _ _ =
            raise ARG
              ("Refute_ModelFinder_Util.filter_out_indices",
               "indices unordered or out of range")
    in
      filter 0 indices values
    end

  fun fold1 _ [] = raise List.Empty
    | fold1 f (value :: values) =
        List.foldl (fn (next, result) => f result next) value values

  fun replicate_list count values =
    if count < 0 then
      raise ARG
        ("Refute_ModelFinder_Util.replicate_list", "negative count")
    else
      let
        fun replicate 0 result = result
          | replicate remaining result =
              replicate (remaining - 1) (List.revAppend (values, result))
      in
        rev (replicate count [])
      end

  fun all_distinct_unordered_pairs_of [] = []
    | all_distinct_unordered_pairs_of (value :: values) =
        List.map (fn other => (value, other)) values @
        all_distinct_unordered_pairs_of values

  fun nth_combination cards index =
    let
      fun combination [] remaining = ([], remaining)
        | combination ((card, offset) :: rest) remaining =
            let
              val (indices, quotient) = combination rest remaining
            in
              ((quotient mod card) + offset :: indices,
               quotient div card)
            end
    in
      #1 (combination cards index)
    end

  local
    fun cartesian_product [] _ = []
      | cartesian_product (value :: values) products =
          List.map (fn product => value :: product) products @
          cartesian_product values products

    fun product [] = [[]]
      | product (values :: value_lists) =
          cartesian_product values (product value_lists)
  in
    fun all_combinations cards =
      product (List.map (fn (card, offset) => index_seq offset card) cards)
  end

  fun remove_nth index values =
    let
      fun remove _ [] = raise Subscript
        | remove 0 (_ :: rest) = rest
        | remove remaining (value :: rest) =
            value :: remove (remaining - 1) rest
    in
      if index < 0 then raise Subscript else remove index values
    end

  fun all_permutations [] = [[]]
    | all_permutations values =
        List.concat (List.map (fn index =>
          List.map (fn permutation =>
            List.nth (values, index) :: permutation)
            (all_permutations (remove_nth index values)))
          (index_seq 0 (length values)))

  fun chop count values =
    let
      fun split 0 front rest = (rev front, rest)
        | split _ front [] = (rev front, [])
        | split remaining front (value :: rest) =
            split (remaining - 1) (value :: front) rest
    in
      if count < 0 then
        raise ARG ("Refute_ModelFinder_Util.chop", "negative count")
      else
        split count [] values
    end

  fun chunk_list size values =
    if size <= 0 then
      raise ARG
        ("Refute_ModelFinder_Util.chunk_list", "nonpositive chunk size")
    else
      let
        fun chunks [] = []
          | chunks values =
              let val (chunk, rest) = chop size values
              in chunk :: chunks rest end
      in
        chunks values
      end

  fun chunk_list_unevenly _ [] = []
    | chunk_list_unevenly [] values = List.map (fn value => [value]) values
    | chunk_list_unevenly (size :: sizes) values =
        let val (chunk, rest) = chop size values
        in chunk :: chunk_list_unevenly sizes rest end

  fun double_lookup equal pairs key =
    case AList.lookup
      (fn (SOME left, SOME right) => equal (left, right) | _ => false)
      pairs (SOME key) of
        SOME value => SOME value
      | NONE =>
          Option.map #2
            (List.find (fn (NONE, _) => true | _ => false) pairs)

  fun triple_lookup _ [(NONE, value)] _ = SOME value
    | triple_lookup equal pairs key =
        case AList.lookup (op =) pairs (SOME key) of
          SOME value => SOME value
        | NONE => double_lookup equal pairs key

  fun plural_s_for_list values = if length values = 1 then "" else "s"

  (* [apply_within_budget budget work argument] runs [work argument] on the
     calling thread, as Timeout.apply does, but stops it with TIMEOUT once
     that thread has used [budget] of CPU time, so that a proof needing
     milliseconds still gets them on a loaded machine.  Work that uses no
     CPU (blocked on a lock, say) is stopped after [backstop_factor] times
     [budget] of wall time, or never when that is past the largest time
     Time can hold.

     A watcher thread reads the caller's clock in wall slices of the CPU
     budget left and interrupts the caller at most once, deciding under
     [lock] against the caller having finished; the caller marks itself
     finished with interrupts deferred, so no interrupt lands after the
     call returns.  As in Timeout.apply, an interrupt this call didn't
     send (an outer deadline's) is passed on, not turned into TIMEOUT.
     The watcher is a thread of its own rather than an Event_Timer
     request because a timer event cannot request another: the timer runs
     its events under the lock [Event_Timer.request] takes.

     A non-positive budget raises TIMEOUT up front, since the work could
     otherwise beat an already-spent budget. *)
  val backstop_factor = 20.0

  datatype watch = Watching | Fired | Finished

  fun apply_within_budget budget work argument =
    if Time.<= (budget, Time.zeroTime) then raise Timeout.TIMEOUT budget
    else
      Thread_Attributes.with_attributes Thread_Attributes.no_interrupts
        (fn caller_attributes =>
          let
            val caller = Thread.self ()
            val started = Time.now ()
            val limit = Time.toReal budget
            val backstop =
              SOME (Time.+ (started, Time.fromReal (backstop_factor * limit)))
              handle Time.Time => NONE
            fun reached now =
              case backstop of SOME b => Time.>= (now, b) | NONE => false
            val clock = Refute_ThreadClock.start ()
            val lock = Mutex.mutex ()
            val wake = ConditionVar.conditionVar ()
            val state = ref Watching
            (* with [lock] held *)
            fun watch () =
              if !state <> Watching then ()
              else
                let
                  val left = limit - Refute_ThreadClock.seconds clock
                  val now = Time.now ()
                in
                  if left <= 0.0 orelse reached now then
                    (state := Fired;
                     Standard_Thread.interrupt_unsynchronized caller)
                  else
                    let
                      (* at least a tick, the clock's resolution *)
                      val slice = Time.+ (now, Time.fromReal
                        (Real.max (left, Refute_ThreadClock.tick)))
                    in
                      ignore (ConditionVar.waitUntil (wake, lock,
                        case backstop of
                            SOME b => if Time.< (slice, b) then slice else b
                          | NONE => slice));
                      watch ()
                    end
                end
            fun watcher () = (Mutex.lock lock; watch (); Mutex.unlock lock)
            val _ = Thread.fork (watcher,
                      [Thread.InterruptState Thread.InterruptDefer])
            val result =
              Exn.capture (fn () =>
                Thread_Attributes.with_attributes caller_attributes
                  (fn _ => work argument)) ()
            val _ = Mutex.lock lock
            (* after the watcher's last decision, so that a TIMEOUT it sent
               at the backstop reports at least the backstop *)
            val stop = Time.now ()
            val fired = !state = Fired
            val _ = state := Finished
            val _ = ConditionVar.signal wake
            val _ = Mutex.unlock lock
            val test = Exn.capture Thread_Attributes.expose_interrupt ()
          in
            if fired andalso
               (Exn.is_interrupt_exn result orelse Exn.is_interrupt_exn test)
            then raise Timeout.TIMEOUT (Time.- (stop, started))
            else (Exn.release test; Exn.release result)
          end)

  (* [apply_within_wall_time time work argument] is Timeout.apply: it runs
     [work argument] and stops it with TIMEOUT after [time] of wall time.
     HolRefute's library code calls Timeout.apply only here; a backend's
     own limit runs out on a clock in Refute_Core that a wait can stop.
     Unlike [apply_within_budget], a non-positive [time] raises nothing up
     front. *)
  fun apply_within_wall_time time work argument =
    Timeout.apply time work argument

  fun flip_polarity Pos = Neg
    | flip_polarity Neg = Pos
    | flip_polarity Neut = Neut

  (* Re-exported from Refute_Util so the model-finder modules can reach the
     shared type/term helpers through their usual Util alias. *)
  val same_type = Refute_Util.same_type
  val member_type = Refute_Util.member_type
  val add_type = Refute_Util.add_type
  val aconv_member = Refute_Util.aconv_member
  val distinct_terms = Refute_Util.distinct_terms
  val update_term = Refute_Util.update_term

  (* *)
  fun identity_memo f =
    let
      val last = ref NONE
    in
      fn argument =>
        case !last of
            SOME (previous, result) =>
              if Portable.pointer_eq (previous, argument) then result
              else
                let val result = f argument
                in last := SOME (argument, result); result end
          | NONE =>
              let val result = f argument
              in last := SOME (argument, result); result end
    end

  (* *)
  fun by_context compare f =
    let
      val state = ref NONE
      fun table_for context =
        case !state of
            SOME (previous, table) =>
              if Portable.pointer_eq (previous, context) then table
              else fresh context
          | NONE => fresh context
      and fresh context =
        let val table = ref (Redblackmap.mkDict compare)
        in state := SOME (context, table); table end
    in
      fn context => fn key =>
        let val table = table_for context
        in
          case Redblackmap.peek (!table, key) of
              SOME result => result
            | NONE =>
                let val result = f context key
                in table := Redblackmap.insert (!table, key, result); result
                end
        end
    end

  (* *)
  val stage_counts = ref ([] : (string * int ref) list)
  fun stage_count name =
    case List.find (fn (other, _) => other = name) (!stage_counts) of
        SOME (_, counter) => counter
      | NONE =>
          let val counter = ref 0
          in stage_counts := (name, counter) :: !stage_counts; counter end
  fun count_stage name =
    let val counter = stage_count name in counter := !counter + 1 end

end
