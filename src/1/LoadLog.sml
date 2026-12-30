structure LoadLog :> LoadLog =
struct

type 'a t = 'a list Symtab.table Context.Data.slot

fun new name =
    let val log = Context.Data.new {name = name, empty = Symtab.empty,
                                    pp = fn _ => "<" ^ name ^ ">"}
    in
      Portable.at_module_run (Context.Data.modify log o Symtab.delete_safe);
      log
    end

fun add log m x = Context.Data.modify log (Symtab.cons_list (m, x))

fun loading log x =
    case Portable.loading_module () of
        NONE => ()
      | SOME m => add log m x

fun table log = Context.Data.get log (Context.snapshot())

fun entries log ms =
    List.concat (map (List.rev o Symtab.lookup_list (table log)) ms)

fun dest log = map (fn (m, xs) => (m, List.rev xs)) (Symtab.dest (table log))

end
