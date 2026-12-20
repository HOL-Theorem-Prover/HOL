structure HM_HeapKey :> HM_HeapKey =
struct

structure FS = OS.FileSys
structure Path = OS.Path
structure ST = Posix.FileSys.ST

type file_digest = string * string
datatype terminal = NoState of string | Standard of string * string
type identity =
    {key : string, files : file_digest list, terminal : terminal,
     absolute : bool, may_replay : bool}

exception Invalid

fun encode fields =
    String.concat (map (fn s => Int.toString (size s) ^ ":" ^ s) fields)

fun digest_bytes bytes =
    let
      val len = Word8Vector.length bytes
      fun next (i, n) =
          let val k = Int.min (n, len - i)
          in (Word8VectorSlice.vector
                  (Word8VectorSlice.slice (bytes, i, SOME k)),
              i + k)
          end
    in SHA1.sha1String next 0 end

val digest = digest_bytes o Byte.stringToBytes o encode

fun decode text =
    let
      val len = size text
      fun fieldEnd j =
          if j = len then raise Invalid
          else if String.sub (text, j) = #":" then j
          else if Char.isDigit (String.sub (text, j)) then fieldEnd (j + 1)
          else raise Invalid
      fun loop i fields =
          if i = len then rev fields
          else
            let
              val j = fieldEnd i
              val n = case Int.fromString (String.substring (text, i, j - i)) of
                          SOME n => n
                        | NONE => raise Invalid
              val k = j + 1
            in
              if n > len - k then raise Invalid
              else loop (k + n) (String.substring (text, k, n) :: fields)
            end
    in loop 0 [] end

fun protect f x =
    SOME (f x)
    handle IO.Io _ => NONE | OS.SysErr _ => NONE | Fail _ => NONE
         | Overflow => NONE | Invalid => NONE
         | Path.Path => NONE | Path.InvalidArc => NONE

val standards = map (fn (tag, file) =>
    (tag, Path.concat (Path.concat (Systeml.HOLDIR, "bin"), file)))
    [("min", "hol.state.min"), ("bare", "hol.state0"), ("full", "hol.state")]

fun standard path =
    case protect FS.realPath path of
        NONE => NONE
      | SOME actual =>
          Option.map #1
            (List.find (fn (_, expected) =>
                protect FS.realPath expected = SOME actual) standards)

fun is_standard path = isSome (standard path)

fun info path =
    let
      val st = Posix.FileSys.stat path
    in
      (ST.dev st, ST.ino st, ST.size st, ST.mtime st, ST.ctime st)
    end

val file_hashes = ref (Binarymap.mkDict String.compare :
    (string, (Posix.FileSys.dev * Posix.FileSys.ino * Position.int *
              Time.time * Time.time) * string) Binarymap.dict)

fun clear_file_hashes () = file_hashes := Binarymap.mkDict String.compare

fun hash_file path =
    let
      val current = info path
      fun hash () =
          let
            val h = SHA1.sha1_file {filename = path}
            val _ = if info path = current then () else raise Invalid
          in file_hashes := Binarymap.insert (!file_hashes, path, (current, h));
             h
          end
    in
      case Binarymap.peek (!file_hashes, path) of
          SOME (previous, h) => if previous = current then h else hash ()
        | NONE => hash ()
    end

fun sidecar path = path ^ ".heapkey"
val version = "hol-heapkey:3"

fun valid_digest s =
    size s = 40 andalso
    CharVector.all (fn c => Char.isDigit c orelse (#"a" <= c andalso c <= #"f"))
                   s

fun installation () = FS.realPath Systeml.HOLDIR

fun terminal_fields (NoState root) = ["no-state", root]
  | terminal_fields (Standard (tag, path)) = ["standard", tag, path]

fun valid_file (path, recorded) =
    Path.isAbsolute path andalso hash_file path = recorded

fun valid_terminal (NoState root) = installation () = root
  | valid_terminal (Standard (tag, path)) =
      Path.isAbsolute path andalso standard path = SOME tag

fun read path =
    let
      val stream = TextIO.openIn (sidecar path)
      val text = TextIO.inputAll stream
                 handle e => (TextIO.closeIn stream; raise e)
      val _ = TextIO.closeIn stream
      fun fields ["no-state", root] = ([], NoState root)
        | fields ["standard", tag, path] = ([], Standard (tag, path))
        | fields ("ancestor" :: path :: hash :: rest) =
            let val (files, terminal) = fields rest
            in ((path, hash) :: files, terminal) end
        | fields _ = raise Invalid
    in
      case decode text of
          ver :: key :: h :: replay :: rest =>
            let
              val may_replay = case replay of
                                   "true" => true
                                 | "false" => false
                                 | _ => raise Invalid
              val (parents, terminal) = fields rest
              val files = (path, h) :: parents
              val _ = if ver = version andalso valid_digest key andalso
                         valid_terminal terminal andalso
                         List.all valid_file files
                      then () else raise Invalid
            in {key = "recorded:" ^ key, files = files, terminal = terminal,
                absolute = true, may_replay = may_replay}
            end
        | _ => raise Invalid
    end

fun builtin tag terminal : identity =
    {key = "standard:" ^ tag, files = [], terminal = terminal,
     absolute = true, may_replay = false}

fun opaque path =
    let
      fun walk seen files absolute path =
          case standard path of
              SOME tag => finish files (Standard (tag, path)) absolute
            | NONE =>
              let
                val resolved = FS.realPath path
                val _ = if Binaryset.member (seen, resolved)
                        then raise Invalid else ()
                val files = (path, hash_file path) :: files
              in
                case PolyML.SaveState.showParent path of
                    NONE => finish files (NoState (installation ())) absolute
                  | SOME parent =>
                      walk (Binaryset.add (seen, resolved)) files
                           (absolute andalso Path.isAbsolute parent) parent
              end
      and finish rev_files terminal absolute =
          let
            val files = rev rev_files
            val root = case terminal of
                           NoState root => ["no-state", root]
                         | Standard (tag, _) => [tag]
          in {key = "opaque:" ^ digest (root @ map #2 files),
              files = files, terminal = terminal, absolute = absolute,
              may_replay = true}
          end
    in walk (Binaryset.empty String.compare) [] true path end

fun identify NONE = protect (fn () =>
      builtin "poly" (NoState (installation ()))) ()
  | identify (SOME path) =
      case standard path of
          SOME tag => SOME (builtin tag (Standard (tag, path)))
        | NONE =>
            case protect read path of
                SOME identity => SOME identity
              | NONE => protect opaque path

fun key ({key, ...} : identity) = key
fun may_replay ({may_replay, ...} : identity) = may_replay

fun remove path = FS.remove path handle OS.SysErr _ => ()
fun invalidate path = remove (sidecar path)

fun publish path ({files, terminal, absolute, ...} : identity)
            {key, may_replay} =
    let
      fun write () =
          if absolute andalso List.all valid_file files andalso
             valid_terminal terminal then
            let
              val temp = FS.tmpName ()
              val _ = remove temp
              val dest = sidecar path
              val staged = dest ^ "." ^ Path.file temp
              val payload = encode
                  ([version, key, hash_file path, Bool.toString may_replay] @
                   List.concat (map (fn (p, h) => ["ancestor", p, h]) files) @
                   terminal_fields terminal)
            in
              (let
                 val stream = TextIO.openOut staged
                 val _ = TextIO.output (stream, payload)
                         handle e => (TextIO.closeOut stream; raise e)
                 val _ = TextIO.closeOut stream
               in FS.rename {old = staged, new = dest} end)
              handle e => (remove staged; raise e)
            end
          else ()
    in ignore (protect write ()) end

end
