signature BuildCommand =
sig

  include HM_GraphBuildJ1

  val make_build_command :
      (string -> string list -> string list) ->
      HM_Cline.t buildinfo_t ->
      {extra_impl_deps : dep list,
       build_graph : GraphExtra.t HM_DepGraph.t ->
                     OS.Process.status * GraphExtra.t HM_DepGraph.t}

end
