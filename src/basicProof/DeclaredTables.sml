structure DeclaredTables :> DeclaredTables =
struct

open HolKernel

val {export = export_ancestors, segment_data = stored_ancestors, ...} =
    ThyDataSexp.new {thydataty = "DeclaredTables.ancestors",
                     merge = #new, load = fn _ => (),
                     other_tds = SOME o #1}

fun record_ancestors ancestors =
    export_ancestors
      (ThyDataSexp.List (map ThyDataSexp.String ("hol" :: ancestors)))

fun declared_ancestors thy =
    case stored_ancestors {thyname = thy} of
        NONE => parents thy
      | SOME d => valOf (ThyDataSexp.list_decode ThyDataSexp.string_decode d)

val reexports : string list LoadLog.t =
    LoadLog.new "DeclaredTables.reexports"
fun reexports_of lib = List.concat (LoadLog.entries reexports [lib])

fun theory_module thy = thy ^ "Theory"
fun is_theory_module m = String.isSuffix "Theory" m andalso m <> "Theory"
fun libraries_of m =
    Listsort.sort
      String.compare
      (List.filter (not o is_theory_module) (Portable.module_deps m))

(* The modules reachable from ms, each after those it leads to *)
fun reachable next ms =
    let
      fun visit (m, (seen, order)) =
          if HOLset.member (seen, m) then (seen, order)
          else
            let
              val (seen, order) =
                  List.foldl visit (HOLset.add (seen, m), order) (next m)
            in
              (seen, m :: order)
            end
    in
      List.rev (#2 (List.foldl visit (HOLset.empty String.compare, []) ms))
    end

fun leads_to m =
    if is_theory_module m then
      map theory_module
          (declared_ancestors (String.substring (m, 0, size m - 6))) @
      libraries_of m
    else reexports_of m

fun visible_modules ancestors libs =
    reachable leads_to
              (theory_module "hol" :: "bossLib" ::
               map theory_module ancestors @ libs)

fun set_from_declarations ancestors libs =
    if Portable.tracks_loads then
      let
        val modules = visible_modules ancestors libs
      in
        BasicProvers.temp_setsimpset (BasicProvers.simpset_of_modules modules);
        computeLib.set_compset_from_modules modules
      end
    else ()

fun reexport libs =
    case List.find is_theory_module libs of
        NONE => LoadLog.loading reexports libs
      | SOME m => raise mk_HOL_ERR "DeclaredTables" "reexport"
                        (m ^ " is a theory, not a library")
fun reexport_loaded () =
    Option.app (fn lib => LoadLog.add reexports lib
                            (reachable libraries_of (libraries_of lib)))
               (Portable.loading_module ())

end
