structure GraphExtra :> GraphExtra =
struct

type t = unit
fun extra_deps _ _ = []
val get_extra = fn _ => ()
val toString = fn () => "*"

end
