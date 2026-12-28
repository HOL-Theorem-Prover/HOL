structure dtSealLib =
struct
(* As it loads, seals the session's compset *)
val () = computeLib.put_compset (computeLib.seal (computeLib.the_compset ()))
end
