signature GraphExtra =
sig


type t = {holheap : Holmake_tools.dep option,
          configured : Holmake_tools.dep option, heap_arg : string,
          poly_args : string list, keyable : bool}
val extra_deps : {runs_script : bool, target : Holmake_tools.dep} ->
                 t -> Holmake_tools.dep list
val get_extra : {master_dir : Holmake_tools.hmdir.t,
                 master_cline : HM_Cline.t,
                 envlist: string -> string list} -> t
val toString : t -> string

end
