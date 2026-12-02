(* Loading Refute declares no value or type at the top level.  A file of
   Refute's once opened bossLib there, which put [simp], [metis_tac] and the
   rest into every session that loaded it.  Refute is loaded here, not
   compiled in, so that the names can be taken before and after the load. *)
fun top_level () =
  map (fn (name, _) => "val " ^ name) (#allVal PolyML.globalNameSpace ()) @
  map (fn (name, _) => "type " ^ name) (#allType PolyML.globalNameSpace ())
val declared =
  let val before_load = top_level ()
  in
    load "Refute";
    List.filter (fn name => not (Lib.mem name before_load)) (top_level ())
  end
val _ = testutils.tprint "loading Refute declares nothing at the top level"
val _ =
  if null declared then testutils.OK ()
  else testutils.die ("declared " ^ String.concatWith " "
                        (List.take (declared, Int.min (5, length declared))))
