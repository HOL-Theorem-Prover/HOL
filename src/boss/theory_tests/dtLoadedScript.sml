Theory dtLoaded[loaded_rules]
Ancestors
  localthB
Libs
  testutils[qualified] dtReexpLib[qualified]

val _ = testutils.convtest ("simp, loaded only", SIMP_CONV (srw_ss()) [],
                            “theory1$f n”, “n + 1n”)
val _ = testutils.convtest ("EVAL, loaded only", EVAL,
                            “theory1$f 2”, “3n”)
