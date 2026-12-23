structure MiniSatProcess :> MiniSatProcess =
struct
local
  fun remove_file path = OS.FileSys.remove path handle OS.SysErr _ => ()

  (* MiniSat's scratch files can be large, so they stay under TMPDIR, which
     tmpName ignores. *)
  fun make_solver_tmp () =
      let val base = OS.FileSys.tmpName ()
          val {dir = default,file} = OS.Path.splitDirFile base
          fun is_dir path = OS.FileSys.isDir path handle OS.SysErr _ => false
          val parent = case OS.Process.getEnv "TMPDIR" of
                           SOME path => if is_dir path then path else default
                         | NONE => default
          val dir = OS.Path.concat (parent,file ^ ".d")
      in (Posix.FileSys.mkdir (dir,Posix.FileSys.S.irwxu); (base,dir))
         handle e => (remove_file base; Exn.reraise e)
      end

  fun remove_solver_tmp (base,dir) =
      let
        fun drain retries =
          (List.app (fn file => remove_file (OS.Path.concat (dir,file)))
                    (Portable.listDir dir);
           OS.FileSys.rmDir dir
           handle e as OS.SysErr (_,SOME code) =>
             (* A create already in progress when the group was killed can
                complete after the directory was read. *)
             if code = Posix.Error.notempty andalso retries > 0
             then drain (retries-1) else raise e)
      in Portable.finally (fn () => remove_file base) drain 2 end
in
  fun system command =
      if not Systeml.isUnix then InterruptibleProcess.system command
      else
        let
          fun quote s = "'" ^ String.translate
            (fn #"'" => "'\\''" | c => str c) s ^ "'"
          val cleaned = ref (Exn.Res ())
          val status = Portable.bracket make_solver_tmp
            (fn tmp => cleaned := Exn.capture remove_solver_tmp tmp)
            (fn (_,dir) =>
              InterruptibleProcess.system
                ("export TMPDIR=" ^ quote dir ^ "; " ^ command))
        in Exn.release (!cleaned); status end
end

end
