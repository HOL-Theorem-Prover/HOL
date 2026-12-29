Theory dtLoaded[loaded_rules]
Ancestors
  localthB
Libs
  testutils[qualified] dtReexpLib[qualified]

val _ = testutils.convtest ("simp, loaded only", SIMP_CONV (srw_ss()) [],
                            “delsimps1$foo n”, “n * 2 + 1n”)
val _ = testutils.convtest ("EVAL, loaded only", EVAL,
                            “delsimps1$foo 2”, “5n”)
