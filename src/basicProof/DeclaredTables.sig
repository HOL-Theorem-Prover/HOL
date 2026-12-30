signature DeclaredTables =
sig

  (* Called by the header of every theory that is not bare: stores the
     ancestors it declares, for its descendants' set_from_declarations. *)
  val record_ancestors      : string list -> unit

  (* set_from_declarations ancestors libs, called by the header of every
     theory that is neither bare nor marked loaded_rules, sets the stateful
     simpset and the compset to what the header declares, whatever else is
     loaded: the updates made by the visible modules as they loaded,
     starting from the empty tables.  The compset is built when it is
     first read.

     Visible are holTheory, bossLib, and the declared ancestors and
     libraries; for a visible theory, the ancestors it declared (all its
     parents, if its script had no such header) and the libraries it
     loads; for a visible library, those it re-exports.

     Updates are applied in the order just listed, a module's after those
     of the modules that it makes visible.  Only updates that reached the
     tables' hooks count: a datatype recorded before computeLib was loaded
     isn't in the compset.  A visible theory's updates include all that it
     saved, such as a TypeBase entry that it read with an undeclared
     library's rule in it.

     Does nothing where Portable.tracks_loads is false.  A loaded_rules or
     bare theory, or a script without a header, keeps the tables that the
     session has, so in one that ran another script, what that one left. *)
  val set_from_declarations : string list -> string list -> unit

  (* Called by a library as it loads: scripts that declare it also see
     the updates of the libraries named, or of all those it loads.  Does
     nothing outside a library's load.  Refuses theories, which only a
     script's own Ancestors make visible. *)
  val reexport              : string list -> unit
  val reexport_loaded       : unit -> unit

end
