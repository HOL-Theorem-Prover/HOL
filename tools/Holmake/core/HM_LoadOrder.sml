structure HM_LoadOrder :> HM_LoadOrder =
struct

open Holmake_tools

type order = {source : string, includes : string list option,
              objects : string list, deps : string list,
              unambiguous : string list -> bool} -> string list

fun read_record path =
    let
      open HOLFileSys
      val stream = openIn path
      val text = inputAll stream handle e => (closeIn stream; raise e)
      val () = closeIn stream
    in
      String.tokens (fn c => c = #"\n") text
    end

fun unambiguous {source, modules, preloaded} =
    let
      open OS.Path
      val self = mkCanonical (base source)
      val providers = ref (Binarymap.mkDict String.compare)
      fun real path =
          OS.FileSys.realPath
            (case HFS_NameMunge.HOLtoFS path of
                 SOME {fullfile, ...} => fullfile
               | NONE => path)
      val resolve = memoise String.compare (fn path =>
          let val ui = path ^ ".ui" and uo = path ^ ".uo"
          in
            SOME (real ui, real uo) handle e as OS.SysErr _ =>
              if HOLFileSys.access (ui, []) andalso
                 HOLFileSys.access (uo, []) then raise e else NONE
          end)
      fun visit raw =
          let
            val path = mkCanonical (holpathdb.subst_pathvars raw)
            val name = file path
          in
            if path = self orelse set_member preloaded name then true
            else if name = file self orelse not (isAbsolute path) then false
            else
              (case (Binarymap.peek (!providers, name), resolve path) of
                   (SOME prior, SOME records) => records = prior
                 (* An explicit operand can name an absent local record
                    whose basename an earlier prerequisite already loaded. *)
                 | (SOME _, NONE) => true
                 | (NONE, NONE) => false
                 | (NONE, SOME records) =>
                    (providers := Binarymap.insert (!providers, name, records);
                     List.all entry (read_record (path ^ ".ui")) andalso
                     List.all entry (read_record (path ^ ".uo"))))
          end
      and entry path =
          case ext path of
              SOME "sig" => true
            | SOME "sml" => true
            | _ => visit path
    in
      List.all visit modules
    end handle IO.Io _ => false
             | OS.SysErr _ => false
             | Fail _ => false (* An inaccessible HOL object directory. *)
             | OS.Path.InvalidArc => false
             | OS.Path.Path => false

fun sorter {projects, owning_root, source_includes, holdir = holdir0} =
    let
      val holdir = OS.Path.mkCanonical holdir0
      fun is_hol_dir dir owner =
          HMProject.is_path_under holdir dir andalso
          (case owner of
               NONE => true
             | SOME root => HMProject.is_path_under root holdir)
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
                  SOME (map project_key configs)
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
      fun order {source, includes, objects, deps, unambiguous} =
          if not (null objects) then deps else
          case owning_root (OS.Path.dir source) of
              NONE => deps
            | SOME root =>
              case keys_by_root root of
                  SOME keys =>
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
                    if not (is_hol_dir (OS.Path.dir source) (SOME root))
                       andalso eligible_incs = SOME true
                       andalso length keyed = length deps then
                      let val sorted =
                              map #2 (Listsort.sort (inv_img_cmp #1 cmp) keyed)
                      in
                        if deps = sorted orelse unambiguous sorted then sorted
                        else deps
                      end
                    else deps
                  end
                | _ => deps
    in
      order
    end

end
