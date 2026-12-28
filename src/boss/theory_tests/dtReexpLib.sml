structure dtReexpLib =
struct
(* loads dtLeakLib and dtExtraLib and passes their updates on, in two steps *)
local open dtLeakLib dtExtraLib in end
val () = DeclaredTables.reexport ["dtLeakLib"]
val () = DeclaredTables.reexport ["dtExtraLib"]
end
