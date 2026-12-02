open PreparedProbe;
val mode = valOf (OS.Process.getEnv "PREPARED_MODE");
val base = "prepared.state";
val sml = thy ^ "Theory.sml";
val _ = if mode = "write" then
  (Meta.writeTheoryModules
     {theories = [sml], directory = "modules", output = "modules",
      base_state = base, limit = 1} = 1 andalso !calls = 0 orelse
   raise Fail "did not write a prepared module"; ())
else
  let
    val replace = mode = "replace"
    val (_, dest) = if replace then register new else original
    val _ = Meta.configureTheoryModuleCache
              {directory = "modules", base_state = base} orelse
            raise Fail "did not configure prepared module cache"
    val _ = app ((!Meta.moduleSourceLoader) QUse.use) [thy ^ "Theory.sig", sml]
    val installed = Option.mapPartial dest
                      (segment_data {thy = thy, thydataty = thydataty})
  in
    installed = SOME value andalso !calls = (if replace then 1 else 0) orelse
    raise Fail "prepared replay chose the wrong reader";
    CompilerSpecific.quietbind
      "val _ = #hits (TheoryModules.statistics ()) = 1 orelse \
      \raise Fail \"did not load the prepared module\""
  end;
