structure HM_LoadOrder :> HM_LoadOrder =
struct

open Holmake_tools

fun sorter {projects, owning_root, holdir, load_dirs} =
    let
      val named = List.filter (fn (p : HMProject.config) =>
                                  #root p <> holdir) projects
      val names = List.mapPartial #name named
      val distinct = List.length names =
                     Binaryset.numItems
                       (Binaryset.addList (empty_strset, names))
      fun find root = List.find (fn p => #root p = root) named
      fun eligible (p : HMProject.config) =
          #holmake p andalso isSome (#name p) andalso
          List.all (fn e => #path e = holdir orelse isSome (find (#path e)))
                   (#externals p)
    in
      if null named orelse not distinct orelse
         not (List.all eligible named) then (fn xs => xs)
      else
        let
          (* The tier is one plus the deepest external dependency. A
             project can refer back to an ancestor in the current walk. *)
          fun tier visiting root =
              if root = holdir then 0
              else if member root visiting then 1
              else
                case find root of
                    NONE => raise Fail "unregistered project in load order"
                  | SOME p =>
                    1 + List.foldl Int.max 0
                          (map (tier (root :: visiting) o #path) (#externals p))
          val project_keys =
              map (fn p => (#root p, (tier [] (#root p), valOf (#name p))))
                  named
          fun directory_key dir =
              let
                fun relative root =
                    let
                      val d = OS.Path.mkRelative {path = dir, relativeTo = root}
                    in if d = OS.Path.currentArc then "" else d end
                fun holkey () = SOME (0, ("", relative holdir))
                val in_hol = HMProject.is_path_under holdir dir
              in
                case owning_root dir of
                    SOME root =>
                    if in_hol andalso HMProject.is_path_under root holdir then
                      holkey ()
                    else
                      (case List.find (fn (r, _) => r = root) project_keys of
                           SOME (_, (t, name)) =>
                             SOME (t, (name, relative root))
                         | NONE => NONE)
                  | NONE => if in_hol then holkey () else NONE
              end
          fun key path =
              let val {dir, file} = OS.Path.splitDirFile path
              in
                case directory_key dir of
                    SOME (t, (name, relative)) => (t, (name, (relative, file)))
                  | NONE => raise Fail ("unowned load dependency " ^ path)
              end
          val cmp =
              pair_compare (Int.compare,
                pair_compare (String.compare,
                  pair_compare (String.compare, String.compare)))
        in
          if List.all (isSome o directory_key) load_dirs then
            fn paths =>
                map #2 (Listsort.sort (inv_img_cmp #1 cmp)
                                      (map (fn p => (key p, p)) paths))
          else (fn xs => xs)
        end
    end

end
