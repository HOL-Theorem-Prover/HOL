structure MiniSatProcess :> MiniSatProcess =
struct
local
  fun remove_file path = OS.FileSys.remove path handle OS.SysErr _ => ()

  (* MiniSat's scratch files can be large, so they stay under TMPDIR, which
     tmpName ignores. The path is absolute because the solver command may
     change directory. *)
  fun make_solver_tmp () =
      let
        fun is_dir path = OS.FileSys.isDir path handle OS.SysErr _ => false
        val parent = case OS.Process.getEnv "TMPDIR" of
                         SOME path => if is_dir path then path else "/tmp"
                       | NONE => "/tmp"
        val pid = SysWord.fmt StringCvt.DEC
                    (Posix.Process.pidToWord (Posix.ProcEnv.getpid ()))
        val stem = OS.Path.concat
                     (OS.FileSys.fullPath parent,"holsat-" ^ pid ^ "-")
        fun make n =
          let val dir = stem ^ Int.toString n
          in Posix.FileSys.mkdir (dir,Posix.FileSys.S.irwxu); dir end
          handle e as OS.SysErr (_,SOME code) =>
            if code = Posix.Error.exist then make (n+1) else raise e
      in make 0 end

  fun remove_solver_tmp dir =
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
      in drain 2 end
in
  fun system command =
      if not Systeml.isUnix then InterruptibleProcess.system command
      else
        let
          fun quote s = "'" ^ String.translate
            (fn #"'" => "'\\''" | c => str c) s ^ "'"
          val cleaned = ref (Exn.Res ())
          val status = Portable.bracket make_solver_tmp
            (fn dir => cleaned := Exn.capture remove_solver_tmp dir)
            (fn dir =>
              InterruptibleProcess.system
                ("export TMPDIR=" ^ quote dir ^ "; " ^ command))
        in Exn.release (!cleaned); status end
end

end
