val trace = ".hol/objs/replayInputTheory.tr.gz";
val replacement = "replacement.tr.gz";

val () = use (source ^ "ProofTraceReplay.sig");
val () = use (source ^ "ProofTraceReplay.sml");

val () = if phase = "replay" then let
  val () = ProofTraceReplay.replay_with_input
    (fn _ => OS.FileSys.rename {old = replacement, new = trace}) trace;
  val (named, _) = ProofTraceReplay.replayed_thms "replayInput";
  val th = valOf (Symtab.lookup named "RESULT");
  val () = check_sequent "RESULT" [] (Thm.concl (Thm.REFL boolSyntax.T)) th;
in
  case Thm.proof th of
      Thm.REFL_prf _ => ()
    | _ => raise Fail "replayed the replacement trace"
end else let
  val () = TraceMode.mode := TraceMode.TraceAndExport;
  val () = Theory.new_theory "replayInput";
  val th = Thm.REFL boolSyntax.T;
  val _ = Theory.save_thm ("RESULT", if phase = "sym" then Thm.SYM th else th);
  val () = Theory.export_theory ();
in
  if phase = "sym" then OS.FileSys.rename {old = trace, new = replacement}
  else ()
end;
