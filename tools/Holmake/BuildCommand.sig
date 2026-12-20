signature BuildCommand =
sig

  include HM_GraphBuildJ1

  val cachekey : string option -> GraphExtra.t HM_DepGraph.t ->
      Holmake_tools.include_info ->
      GraphExtra.t -> string -> dep list ->
      HM_Cachekey.compute_result * GraphExtra.t HM_DepGraph.t

  val make_build_command :
      HM_Cline.t buildinfo_t ->
      {extra_impl_deps : dep list,
       build_graph : GraphExtra.t HM_DepGraph.t ->
                     OS.Process.status * GraphExtra.t HM_DepGraph.t}

end
