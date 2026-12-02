load "Theory";
structure PreparedProbe =
struct
  open Theory.LoadableThyData
  val thydataty = "prepared-probe"
  val calls = ref 0
  fun decode _ (HOLsexp.Integer i) = SOME i
    | decode _ _ = NONE
  fun register new =
      new {thydataty = thydataty, pp = Int.toString, merge = #2,
           terms = fn _ => [], strings = fn _ => [],
           read = fn maps => fn data =>
             (calls := !calls + 1; decode maps data),
           write = fn _ => HOLsexp.Integer}
  val original = register (new_preparable decode)
  val thy = "modulePrepared"
  val value = 17
end;
load "bossLib";
val _ = PolyML.SaveState.saveChild
  ("prepared.state", length (PolyML.SaveState.showHierarchy ()));
val _ = Theory.new_theory PreparedProbe.thy;
val _ = Theory.LoadableThyData.set_theory_data
  {thydataty = PreparedProbe.thydataty,
   data = #1 PreparedProbe.original PreparedProbe.value};
val _ = Theory.export_theory ();
