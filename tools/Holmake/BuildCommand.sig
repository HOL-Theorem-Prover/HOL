signature BuildCommand =
sig

  include HM_GraphBuildJ1

  val make_build_command :
      HM_Cline.t buildinfo_t ->
      {extra_impl_deps : dep list,
       cachekey : HM_LoadOrder.order -> GraphExtra.t HM_DepGraph.t ->
                  HM_DepGraph.node ->
                  HM_Cachekey.compute_result * GraphExtra.t HM_DepGraph.t,
       build_graph : HM_LoadOrder.order ->
                     GraphExtra.t HM_DepGraph.t ->
                     OS.Process.status * GraphExtra.t HM_DepGraph.t}

end
