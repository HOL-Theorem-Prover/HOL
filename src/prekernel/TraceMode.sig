signature TraceMode = sig

  (* Runtime switch for proof-trace machinery. Live reference; writers are
     responsible for not switching mid-theory (intermediate thms built under
     NoTrace have deleted_prf as their proof, which would leave
     holes if referenced by later thms built under TraceOnly/TraceAndExport). *)
  datatype trace_mode = NoTrace | TraceOnly | TraceAndExport

  (* Default TraceAndExport, overridable at process start via the
     HOL_TRACE_MODE env var. Recognised values (case-sensitive):
       "none"   / "off"      → NoTrace
       "trace"  / "memory"   → TraceOnly
       "export" / "on" / ""  → TraceAndExport
     anything else is treated as TraceAndExport. *)
  val mode : trace_mode ref

  (* Retain full intermediate sequents for diagnostic EXPECT records.
     Set before tracing starts; ordinary tracing keeps only used operands.
     HOL_TRACE_FULL_SEQUENTS=1 sets the initial value when this structure
     is loaded. Set the reference explicitly when using a saved HOL heap. *)
  val full_sequents : bool ref

end
