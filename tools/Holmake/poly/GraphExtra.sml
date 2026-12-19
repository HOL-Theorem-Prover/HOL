structure GraphExtra :> GraphExtra =
struct

open Holmake_tools
open hm_target
type t = {holheap : dep option, configured : dep option, heap_arg : string,
          poly_args : string list, keyable : bool}

fun extra_deps {runs_script, target} ({holheap, configured, ...} : t) =
    case (if runs_script then holheap else configured) of
        SOME d => if hm_target.compare (target, d) = EQUAL then [] else [d]
      | NONE => []

fun configured_heap master_dir (master_cline : HM_Cline.t) envlist =
    case envlist "HOLHEAP" of
        [] =>
        if #poly_not_hol master_cline then NONE
        else (
          case #holstate master_cline of
              NONE => SOME (filestr_to_tgt
                              (fullPath[Systeml.HOLDIR, "bin",
                                        "hol.state"]))
            | SOME s =>
              let
                val fp = hmdir.extendp {base = master_dir, extension = s}
                val {dir,file} = OS.Path.splitDirFile (hmdir.toAbsPath fp)
              in
                SOME (mk(hmdir.fromPath{origin="", path = dir}, toFile file))
              end
        )
      | [s] => SOME (filestr_to_tgt s)
      | _ => die_with ("Can't interpret HOLHEAP spec. in " ^
                       HOLFileSys.getDir())

fun get_extra {master_dir, master_cline, envlist} =
    let
      val configured = configured_heap master_dir master_cline envlist
      val heap_arg = case configured of
                         NONE => "--poly"
                       | SOME d => "--holstate=" ^ tgt_toString d
      val poly_args = envlist "POLY_CLINE_OPTIONS"
      val {jobs, thmsrc = parallel_thmsrc, ...} = #core master_cline
      fun uses_dat NONE = true
        | uses_dat (SOME src) = src = "dat"
      fun env_uses_dat () =
          uses_dat (OS.Process.getEnv "HOL_THMSRC") andalso
          (jobs = 1 orelse uses_dat parallel_thmsrc)
      val (holheap, keyable) =
          if null poly_args then (configured, env_uses_dat ())
          else
            let
              val invalid = ref false
              fun no_key _ = invalid := true
              val {options = HolRunOptions.OR {bare, base_state, thmsrc, ...},
                   objects, keyable} =
                  HolRunOptions.parse {warn = no_key, errFn = no_key}
                                      (heap_arg :: poly_args)
              val state = HolRunOptions.select_state
                            {bare = bare, base_state = base_state}
              val data_only = if isSome thmsrc then uses_dat thmsrc
                              else env_uses_dat ()
            in
              if !invalid then (configured, false)
              else
                (Option.map filestr_to_tgt state,
                 keyable andalso data_only andalso null objects andalso
                 not (List.exists (fn arg => arg = "--") poly_args))
            end
            handle Subscript => (configured, false)
                 | Overflow => (configured, false)
    in
      {holheap = holheap, configured = configured, heap_arg = heap_arg,
       poly_args = poly_args, keyable = keyable}
    end

fun toString ({holheap = SOME d, ...} : t) = "heap="^tgt_toString d
  | toString {holheap = NONE, ...} = "heap=*"

end
