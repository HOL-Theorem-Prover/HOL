signature LoadLog =
sig

  (* What modules declare as they load, such as their updates of a table,
     kept by module so that a table can be rebuilt from chosen modules in a
     chosen order.  A module's entries are dropped when it is loaded again. *)
  type 'a t

  val new     : string -> 'a t

  (* record an entry under the named module *)
  val add     : 'a t -> string -> 'a -> unit

  (* record an entry under the module this thread is loading, if any *)
  val loading : 'a t -> 'a -> unit

  (* the entries so far: the modules in the order given, each one's entries
     in the order it made them *)
  val entries : 'a t -> string list -> 'a list

  (* every module's entries, in the order it made them *)
  val dest    : 'a t -> (string * 'a list) list

end
