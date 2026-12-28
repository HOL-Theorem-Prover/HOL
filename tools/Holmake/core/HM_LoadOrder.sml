structure HM_LoadOrder :> HM_LoadOrder =
struct

open Holmake_tools

type order = {source : string, includes : string list option,
              objects : string list, deps : string list} -> string list

fun sorter {projects, owning_root, source_includes, project_dirs,
            generated_modules, holdir = holdir0} =
    let
      val holdir = OS.Path.mkCanonical holdir0
      val sigobj = OS.Path.concat (holdir, "sigobj")
      fun is_hol_dir dir owner =
          HMProject.is_path_under holdir dir andalso
          (case owner of
               NONE => true
             | SOME root => HMProject.is_path_under root holdir)
      fun source_names f =
          case toFile f of
              SML (Script s) => [s ^ "Script", s ^ "Theory"]
            | SIG (Script s) => [s ^ "Script", s ^ "Theory"]
            | _ => [OS.Path.base f]
      val source_modules = memoise String.compare (fn dir =>
          List.concat (map source_names (HMProject.source_files dir)) @
          generated_modules dir)
      val hol_modules = memoise String.compare (fn dir =>
          let
            fun object f =
                OS.Path.ext f = SOME "ui" orelse OS.Path.ext f = SOME "uo"
            fun add {base, physdir = _} = set_add (OS.Path.base base)
            val sources = set_addList (source_modules dir) empty_strset
          in
            HOLFileSys.read_files_with_objs {dirname = dir} object add sources
            handle HOLFileSys.DirNotFound => sources
          end)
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
                then
                  let
                    val dirs = List.concat (map (project_dirs o #root) configs)
                    val modules =
                        List.foldl
                          (fn (d, m) => set_addList (source_modules d) m)
                          empty_strset dirs
                    val incs = List.concat
                          (map #external_includes configs @
                           List.mapPartial source_includes dirs)
                    val hol_dirs =
                        List.filter (fn dir => is_hol_dir dir (owning_root dir))
                                    incs
                    val shadows = memoise String.compare (fn d =>
                          set_exists (set_member modules) (hol_modules d))
                  in
                    SOME (map project_key configs, shadows,
                          List.exists shadows (sigobj :: hol_dirs))
                  end
                else NONE
              end
      val keys_by_root = memoise String.compare project_keys
      fun directory_key keys dir0 =
          let
            val dir = OS.Path.mkCanonical dir0
            fun relative root =
                let val d = OS.Path.mkRelative {path = dir, relativeTo = root}
                in if d = OS.Path.currentArc then "" else d end
            fun holkey () = SOME (0, ("", relative holdir))
            val owner = owning_root dir
          in
            if is_hol_dir dir owner then holkey ()
            else
              case owner of
                  NONE => NONE
                | SOME root =>
                    (case List.find (fn (r, _) => r = root) keys of
                         SOME (_, (t, name)) => SOME (t, (name, relative root))
                       | NONE => NONE)
          end
      val cmp =
          pair_compare (Int.compare,
            pair_compare (String.compare,
              pair_compare (String.compare, String.compare)))
      fun order {source, includes, objects, deps} =
          if not (null objects) then deps else
          case owning_root (OS.Path.dir source) of
              NONE => deps
            | SOME root =>
              case keys_by_root root of
                  SOME (keys, shadows, false) =>
                  let
                    val dirkey = directory_key keys
                    fun key path =
                        let val {dir, file} = OS.Path.splitDirFile path
                        in
                          case dirkey dir of
                              SOME (t, (n, d)) =>
                                if t = 0 andalso shadows dir then NONE
                                else SOME ((t, (n, (d, file))), path)
                            | NONE => NONE
                        end
                    val includes =
                        case includes of
                            SOME _ => includes
                          | NONE => source_includes (OS.Path.dir source)
                    fun eligible dir =
                        case dirkey dir of
                            SOME (0, _) => not (shadows dir)
                          | SOME _ => true
                          | NONE => false
                    val eligible_incs = Option.map (List.all eligible) includes
                    val keyed = List.mapPartial key deps
                  in
                    if not (is_hol_dir (OS.Path.dir source) (SOME root))
                       andalso eligible_incs = SOME true
                       andalso length keyed = length deps then
                      map #2 (Listsort.sort (inv_img_cmp #1 cmp) keyed)
                    else deps
                  end
                | _ => deps
    in
      order
    end

end
