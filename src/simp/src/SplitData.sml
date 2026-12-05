structure SplitData :> SplitData =
struct

open HolKernel
val apiERR = mk_HOL_ERR "splitLib"

type rules = thm Symtab.table
type registration = (ThmSetData.setdelta, rules) AncestryData.fullresult

(* Kept in the Context, as the attribute and the theory data of the
   registration are, so a restored context has all of them or none *)
val registration_slot : registration option Context.Data.slot =
  Context.Data.new {name="splitLib.registration", empty=NONE,
                   pp=fn _ => "<splitLib.registration>"}
fun active ctxt = Context.Data.get registration_slot ctxt

fun rules_of ctxt =
  case active ctxt of
      NONE => Symtab.empty
    | SOME r => #get_global_value_of r ctxt
fun named_rules_of ctxt = Symtab.dest (rules_of ctxt)
fun named_rules () = named_rules_of (Context.snapshot ())

(* Rules are keyed "Thy$Name", the spelling of splitLib.split_thm_name
   and of simpLib's ExclX "split:Thy$Name" *)
val key = KernelSig.name_toString
fun apply_delta (ThmSetData.ADD (name,th)) = Symtab.update (key name, th)
  | apply_delta (ThmSetData.REMOVE k) = Symtab.delete_safe k

(* A recorded addition whose name is now bound to a different theorem
   (the table still holds the rule under that name) is out of date, so
   the theory does not pass the new theorem on as a split rule *)
fun uptodate (ThmSetData.ADD (name,th)) =
      (case Symtab.lookup (rules_of (Context.snapshot ())) (key name) of
           NONE => true
         | SOME rule => aconv (concl rule) (concl th))
  | uptodate (ThmSetData.REMOVE _) = true

fun initialize {validate} =
  if Context.is_pinned () then
    raise apiERR "enable_split_attribute"
      "cannot initialize in a pinned context"
  else if Option.isSome (active (Context.snapshot ())) then ()
  else if ThmAttribute.is_attribute "split" then
    raise apiERR "enable_split_attribute"
      "settype or attribute split already exists"
  else
    let
      fun apply_to_global (d as ThmSetData.ADD (_,th)) =
            (validate th; apply_delta d)
        | apply_to_global d = apply_delta d
      val r = ThmSetData.export_with_ancestry
        {settype="split",
         delta_ops={apply_to_global=apply_to_global,
                    apply_delta=apply_delta, thy_finaliser=NONE,
                    uptodate_delta=uptodate, initial_value=Symtab.empty}}
    in
      Context.Data.write registration_slot (SOME r)
    end

fun exclude name =
  if Context.is_pinned () then
    raise apiERR "exclude_split" "cannot retract in a pinned context"
  else
    case active (Context.snapshot ()) of
        NONE => raise apiERR "exclude_split"
                  "persistent split registration not enabled"
      | SOME r =>
          let val d = ThmSetData.REMOVE (key (ThmSetData.toKName name))
          in #update_global_value r (apply_delta d); #record_delta r d end

end
