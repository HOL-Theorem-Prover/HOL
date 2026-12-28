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

fun entries log ms =
    let val table = Context.Data.get log (Context.snapshot())
    in
      List.concat (map (List.rev o Symtab.lookup_list table) ms)
    end

end
