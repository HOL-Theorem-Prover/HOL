structure HM_LoadOrder :> HM_LoadOrder =
struct

open Holmake_tools

type order = {source : string, includes : string list option,
              objects : string list, deps : string list} -> string list

fun sorter {projects, owning_root, source_includes, holdir = holdir0} =
    let
      val holdir = OS.Path.mkCanonical holdir0
      fun find root = List.find (fn (p : HMProject.config) => #root p = root)
                                projects
      fun closure [] seen configs = SOME configs
        | closure (root :: rest) seen configs =
          if root = holdir orelse Binaryset.member (seen, root) then
            closure rest seen configs
          else
            case find root of
                SOME p =>
                  if #holmake p andalso isSome (#name p) then
                    closure (map #path (#externals p) @ rest)
                            (set_add root seen) (p :: configs)
                  else NONE
              | NONE => NONE
      (* A reference back to a project already on the current walk
         contributes tier one. HOL contributes tier zero. *)
      fun tier visiting root =
          if root = holdir then 0
          else if member root visiting then 1
          else
            case find root of
                NONE => raise Fail "unregistered project in load order"
              | SOME p =>
                1 + List.foldl Int.max 0
                      (map (tier (root :: visiting) o #path) (#externals p))
      fun project_key (p : HMProject.config) =
          (#root p, (tier [] (#root p), valOf (#name p)))
      fun project_keys root =
          case closure [root] empty_strset [] of
              NONE => NONE
            | SOME configs =>
              let
                val names = map (valOf o #name) configs
              in
                if length names = Binaryset.numItems
                                    (Binaryset.addList (empty_strset, names))
                then SOME (map project_key configs)
                else NONE
              end
      val keys_by_root =
          map (fn (p : HMProject.config) => (#root p, project_keys (#root p)))
              projects
      fun directory_key keys dir0 =
          let
            val dir = OS.Path.mkCanonical dir0
            fun relative root =
                let val d = OS.Path.mkRelative {path = dir, relativeTo = root}
                in if d = OS.Path.currentArc then "" else d end
            fun holkey () = SOME (0, ("", relative holdir))
            val in_hol = HMProject.is_path_under holdir dir
          in
            case owning_root dir of
                SOME root =>
                if in_hol andalso HMProject.is_path_under root holdir then
                  holkey ()
                else
                  (case List.find (fn (r, _) => r = root) keys of
                       SOME (_, (t, name)) => SOME (t, (name, relative root))
                     | NONE => NONE)
              | NONE => if in_hol then holkey () else NONE
          end
      val cmp =
          pair_compare (Int.compare,
            pair_compare (String.compare,
              pair_compare (String.compare, String.compare)))
      fun order {source, includes, objects, deps} =
          case owning_root (OS.Path.dir source) of
              NONE => deps
            | SOME root =>
              case List.find (fn (r, _) => r = root) keys_by_root of
                  SOME (_, SOME keys) =>
                  let
                    val dirkey = directory_key keys
                    fun key path =
                        let val {dir, file} = OS.Path.splitDirFile path
                        in
                          Option.map
                            (fn (t, (n, d)) => ((t, (n, (d, file))), path))
                            (dirkey dir)
                        end
                    val includes =
                        case includes of
                            SOME _ => includes
                          | NONE => source_includes (OS.Path.dir source)
                    val eligible_incs =
                        Option.map (List.all (isSome o dirkey)) includes
                    val keyed = List.mapPartial key deps
                  in
                    if not (HMProject.is_path_under holdir (OS.Path.dir source)
                            andalso HMProject.is_path_under root holdir)
                       andalso eligible_incs = SOME true
                       andalso List.all (isSome o dirkey o OS.Path.dir) objects
                       andalso length keyed = length deps then
                      map #2 (Listsort.sort (inv_img_cmp #1 cmp) keyed)
                    else deps
                  end
                | _ => deps
    in
      order
    end

end
