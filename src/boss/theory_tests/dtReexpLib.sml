structure dtReexpLib =
struct

(* passes on dtLeakLib's updates, but not dtExtraLib's *)
local open dtLeakLib dtExtraLib in end
val () = DeclaredTables.reexport ["dtLeakLib"]

end
