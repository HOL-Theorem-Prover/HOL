structure RWLock :> RWLock =
struct

  (* state:
       0    idle
       n>0  n readers hold the lock
       ~1   a writer holds the lock
     waiting_writers: writers currently blocked in acquire; new readers
       stall while this is positive so writers don't starve. *)
  type t = {
    name            : string,
    mutex           : Mutex.mutex,
    cond            : ConditionVar.conditionVar,
    state           : int ref,
    waiting_writers : int ref
  }

  fun new name : t =
      {name = name,
       mutex = Mutex.mutex (),
       cond = ConditionVar.conditionVar (),
       state = ref 0,
       waiting_writers = ref 0}

  (* The lock is taken and released with interrupts deferred (see
     [locked]), but waiting for it stays interruptible: the wait takes
     the caller's interrupts, synchronously, as Poly/ML asks of
     [ConditionVar.wait]. *)
  fun wait atts (cond, mutex) =
      Thread_Attributes.with_attributes
        (Thread_Attributes.sync_interrupts atts)
        (fn _ => ConditionVar.wait (cond, mutex))

  fun acquire_read atts ({name, mutex, cond, state, waiting_writers} : t) =
      Multithreading.synchronized (name ^ ".acquire_read") mutex (fn () =>
        let fun loop () =
              if !state < 0 orelse !waiting_writers > 0 then
                (wait atts (cond, mutex); loop ())
              else
                state := !state + 1
        in loop () end)

  fun release_read ({name, mutex, cond, state, ...} : t) =
      Multithreading.synchronized (name ^ ".release_read") mutex (fn () =>
        (state := !state - 1;
         if !state = 0 then ConditionVar.broadcast cond else ()))

  (* A writer interrupted while it waits stops counting as waiting, and
     wakes the readers it was holding back. *)
  fun acquire_write atts ({name, mutex, cond, state, waiting_writers} : t) =
      Multithreading.synchronized (name ^ ".acquire_write") mutex (fn () =>
        let fun loop () =
              if !state <> 0 then (wait atts (cond, mutex); loop ()) else ()
            val () = waiting_writers := !waiting_writers + 1
            val r = Exn.capture loop ()
        in
          waiting_writers := !waiting_writers - 1;
          case r of
              Exn.Res () => state := ~1
            | Exn.Exn e => (ConditionVar.broadcast cond; Exn.reraise e)
        end)

  fun release_write ({name, mutex, cond, state, ...} : t) =
      Multithreading.synchronized (name ^ ".release_write") mutex (fn () =>
        (state := 0; ConditionVar.broadcast cond))

  (* An interrupt cannot land between taking the lock and running
     [body], nor cut the release short. *)
  fun locked acquire release lk body =
      let val atts = Thread_Attributes.get_attributes ()
      in Portable.bracket (fn () => acquire atts lk) (fn () => release lk) body
      end

  fun read_locked lk = locked acquire_read release_read lk
  fun write_locked lk = locked acquire_write release_write lk

end
