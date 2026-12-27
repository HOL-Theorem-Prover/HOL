structure PFTMerge :> PFTMerge = struct

datatype thm_ref = NamedThm of string | AnonThm of int

datatype target = ThyThm of string * string * bool
                | ThyAll of string * bool

(* No command graph is kept: commands are decoded in blocks in three walks.
     index  first to last command: names and block offsets
     reach  last to first command: which ones the targets need. Commands only
            use what earlier ones made, so an id's uses are all known by the
            time its producer is met.
     emit   first to last command: write the needed ones with fresh ids
   Reach scans each block to recover the command lengths. It leaves emit
   a stack of distances between the commands to keep. *)

(* ========================================================================= *)
(* Commands                                                                  *)
(* ========================================================================= *)

val ns_names = Vector.fromList ["ty", "tm", "th"]
fun ns_name ns = Vector.sub (ns_names, ns)
fun ns_index name =
  case Vector.findi (fn (_, name') => name' = name) ns_names of
    SOME (ns, _) => ns
  | NONE => raise Fail ("PFTMerge: bad namespace " ^ name)
val TH = ns_index "th"

datatype name = Plain | NewType | NewConst | UsesType | UsesConst

datatype field =
    Id of int                  (* its namespace *)
  | Value
  | Name of name
  | Many of field list         (* a count, then these fields that often *)

datatype kind = Pure | Save | Load | Delete | Introduce | Init | Compute

type command = {
  kind: kind,
  ns: int, results: int,       (* it makes this many consecutive ids in ns *)
  fields: field list,          (* after the result id *)
  fixed: int option,           (* number of varints, if these are all fields *)
  constants: string list       (* used by the rule without being named *)
}

fun fixed_arity results fields =
  if List.all (fn Id _ => true | Value => true | _ => false) fields
  then SOME (length fields + (if results = 0 then 0 else 1))
  else NONE

fun implicit_constants tag =
  case tag of
    "CONJ" => ["bool$/\\"]
  | "CONJUNCT1" => ["bool$/\\"]
  | "CONJUNCT2" => ["bool$/\\"]
  | "DISJ1" => ["bool$\\/"]
  | "DISJ2" => ["bool$\\/"]
  | "DISJ_CASES" => ["bool$\\/"]
  | "GEN" => ["bool$!"]
  | "GENL" => ["bool$!"]
  | "SPEC" => ["bool$!"]
  | "Specialize" => ["bool$!"]
  | "EXISTS" => ["bool$?"]
  | "CHOOSE" => ["bool$?"]
  | "DEF_SPEC" => ["bool$?"]
  | "DEF_TYOP" => ["bool$TYPE_DEFINITION", "bool$?"]
  | "NOT_INTRO" => ["bool$~", "bool$F"]
  | "NOT_ELIM" => ["bool$~", "bool$F"]
  | "CCONTR" => ["bool$~", "bool$F"]
  | _ => []

local open PFTOpcodes in
fun command ({tag, results, args}: opcode_desc) : command =
  let
    fun name RNormal = Plain
      | name RNewType = NewType
      | name RNewConst = NewConst
      | name RNewConsts = NewConst
      | name RType = UsesType
      | name RConst = UsesConst
    fun id ns = Id (ns_index ns)
    fun field ({shape, role, ...}: arg_spec) =
      case shape of
        AId ns => id ns
      | AVal => Value
      | AIdList ns => Many [id ns]
      | AIdPairs (ns1, ns2) => Many [id ns1, id ns2]
      | AStrIdPairs ns => Many [Name Plain, id ns]
      | AName => Name (name role)
      | ANameList => Many [Name (name role)]
    fun introduces ({role, ...}: arg_spec) =
      case name role of NewType => true | NewConst => true | _ => false
    val fields = map field args
  in
    {kind = case tag of
              "SAVE" => Save
            | "LOAD" => Load
            | "COMPUTE_INIT" => Init
            | "COMPUTE" => Compute
            | _ => if List.exists introduces args then Introduce else Pure,
     ns = case results of ns :: _ => ns_index ns | [] => 0,
     results = length results,
     fields = fields,
     fixed = fixed_arity (length results) fields,
     constants = implicit_constants tag}
  end

(* Indexed by opcode. *)
fun command_table ruleset : command option vector =
  let
    val descs = format_descs @ descs_for_ruleset ruleset
    fun delete fields = SOME {kind = Delete, ns = 0, results = 0,
                              fields = fields, fixed = fixed_arity 0 fields,
                              constants = []}
    fun entry opc =
      if opc >= 0xE0 andalso opc <= 0xE2 then delete [Value]
      else if opc >= 0xF0 andalso opc <= 0xF2 then delete [Value, Value]
      else Option.map (command o #2)
                      (List.find (fn (opc', _) => opc' = opc) descs)
  in Vector.tabulate (256, entry) end
end

(* ========================================================================= *)
(* Decoding                                                                  *)
(* ========================================================================= *)

type cursor = {bytes: Word8Vector.vector, pos: int ref}

fun byte bytes i = Word8.toInt (Word8Vector.sub (bytes, i))

fun varint ({bytes, pos}: cursor) =
  let
    fun loop i acc shift =
      let val b = byte bytes i
      in if b < 128 then (pos := i + 1; acc + b * shift)
         else loop (i + 1) (acc + (b - 128) * shift) (shift * 128) end
  in loop (!pos) 0 1 end

fun skip_varints ({bytes, pos}: cursor) n =
  let
    fun loop 0 i = pos := i
      | loop k i =
          loop (if byte bytes i < 128 then k - 1 else k) (i + 1)
  in loop n (!pos) end

fun skip_varint c = skip_varints c 1

fun name_slice (c as {bytes, pos}: cursor) =
  let val n = varint c
      val start = !pos
  in pos := start + n; Word8VectorSlice.slice (bytes, start, SOME n) end

fun name c = Byte.bytesToString (Word8VectorSlice.vector (name_slice c))

fun skip_name (c as {pos, ...}: cursor) =
  let val n = varint c in pos := !pos + n end

(* Visits a command's fields. The handlers move the cursor past them. *)
fun app_fields (h as {id, value, name}) fields =
  case fields of
    [] => ()
  | field :: rest =>
      (case field of
         Id ns => id ns
       | Value => ignore (value () : int)
       | Name role => name role
       | Many fields =>
           let fun repeat n = if n = 0 then () else
                 (app_fields h fields; repeat (n - 1))
           in repeat (value ()) end;
       app_fields h rest)

(* Moves the cursor to the first field after the opcode. *)
fun decode table ({bytes, pos}: cursor) start : command =
  case Vector.sub (table, byte bytes start) of
    SOME command => (pos := start + 1; command)
  | NONE => raise Fail ("PFTMerge: unknown opcode 0x" ^
                        Int.fmt StringCvt.HEX (byte bytes start))

fun skip_fields c name =
  app_fields {id = fn _ => skip_varint c, value = fn () => varint c,
              name = name}

(* Return the end of the last whole command in this block. *)
fun scan_commands table bytes visit =
  let
    val c as {pos, ...} = {bytes = bytes, pos = ref 0}
    val size = Word8Vector.length bytes
    val skip = skip_fields c (fn _ => skip_name c)
    fun skip_command ({results, fields, fixed, ...}: command) =
      (case fixed of
         SOME n => skip_varints c n
       | NONE => (if results > 0 then skip_varint c else (); skip fields);
       !pos) handle Subscript => ~1
    fun loop start =
      if start = size then start else
        let
          val command = decode table c start
          val stop = skip_command command
        in
          if stop < 0 orelse stop > size then start
          else (visit c command start stop; loop stop)
        end
  in loop 0 end

(* Fits in a single Poly/ML BinPrimIO vector read. *)
val block_size = 96 * 1024

(* ========================================================================= *)
(* Tables                                                                    *)
(* ========================================================================= *)

(* A stack of numbers, one byte each when below 128. *)
structure Stack = struct
  type t = {bytes: Word8Array.array ref, size: int ref}
  fun new () : t = {bytes = ref (Word8Array.array (1024, 0w0)), size = ref 0}
  fun isEmpty ({size, ...}: t) = !size = 0
  fun push_byte ({bytes, size}: t) b =
    let val n = !size
        val () = if n < Word8Array.length (!bytes) then () else
          let val larger = Word8Array.array (n + n div 2, 0w0)
          in Word8Array.copy {src = !bytes, dst = larger, di = 0};
             bytes := larger end
    in Word8Array.update (!bytes, n, Word8.fromInt b); size := n + 1 end
  fun push s n =
    if n < 128 then push_byte s n
    else (push s (n div 128); push_byte s (128 + n mod 128))
  fun pop (s as {bytes, size}: t) =
    let val () = size := !size - 1
        val b = Word8.toInt (Word8Array.sub (!bytes, !size))
    in if b < 128 then b else b - 128 + 128 * pop s end
end

(* A number for each id of one file, 0 at first. Footers and ids need not be
   dense, so ids beyond the array go in a map. *)
structure IdTable = struct
  type t = {dense: int array, sparse: (int, int) Redblackmap.dict ref}
  fun new n : t = {dense = Array.array (n, 0),
                   sparse = ref (Redblackmap.mkDict Int.compare)}
  fun sub ({dense, sparse}: t, id) =
    if id < Array.length dense then Array.sub (dense, id)
    else case Redblackmap.peek (!sparse, id) of SOME n => n | NONE => 0
  fun update ({dense, sparse}: t, id, n) =
    if id < Array.length dense then Array.update (dense, id, n)
    else sparse := Redblackmap.insert (!sparse, id, n)
  fun find_nonzero ({dense, sparse}: t) =
    case Array.findi (fn (_, n) => n <> 0) dense of
      SOME (id, _) => SOME id
    | NONE => Option.map #1 (List.find (fn (_, n) => n <> 0)
                                       (Redblackmap.listItems (!sparse)))
end

(* One table per namespace. A command takes more than one byte, so the size
   of its file bounds the ids a file can sensibly use. *)
fun id_tables input =
  let val {n_ty, n_tm, n_th, ...} = PFTReader.input_info input
      val size = PFTReader.command_size input
      fun table n = IdTable.new (Int.min (n, 1024 + size))
  in Vector.fromList [table n_ty, table n_tm, table n_th] end

(* The output ids of one namespace, with the uses still to come of each. *)
structure Pool = struct
  (* free has a flag per node of a binary tree, set if an id below the node is
     free. The root is 1, the children of n are 2n and 2n+1, and the leaf of
     an id is id + the length of uses. *)
  type t = {uses: int array ref, free: Word8Array.array ref, next: int ref}

  fun new () : t = {uses = ref (Array.array (1024, 0)),
                    free = ref (Word8Array.array (2048, 0w0)), next = ref 0}

  fun is_set free n = Word8Array.sub (free, n) <> 0w0
  fun set free n =
    if n = 0 orelse is_set free n then ()
    else (Word8Array.update (free, n, 0w1); set free (n div 2))
  fun clear free n =
    (Word8Array.update (free, n, 0w0);
     if n = 1 orelse is_set free (if n mod 2 = 0 then n + 1 else n - 1) then ()
     else clear free (n div 2))

  fun leaf ({uses, ...}: t) id = Array.length (!uses) + id
  fun release (p: t) id = set (!(#free p)) (leaf p id)
  fun take (p: t) id = clear (!(#free p)) (leaf p id)
  fun is_free (p: t) id = is_set (!(#free p)) (leaf p id)

  fun set_uses ({uses, ...}: t) id n = Array.update (!uses, id, n)
  (* Whether that was the last use. *)
  fun drop ({uses, ...}: t) id =
    let val n = Array.sub (!uses, id) - 1
    in Array.update (!uses, id, n); n = 0 end

  fun first_free ({uses, free, ...}: t) =
    let val leaves = Array.length (!uses)
        fun down n =
          if n >= leaves then n - leaves
          else down (if is_set (!free) (2 * n) then 2 * n else 2 * n + 1)
    in down 1 end

  (* Only called when no id is free or too few are consecutive. *)
  fun fresh (p as {uses, free, next}: t) n =
    let val id = !next
        val size = Array.length (!uses)
    in
      if id + n <= size then (next := id + n; id) else
      let
        val larger = Array.array (2 * size, 0)
        val released = List.filter (is_free p) (List.tabulate (id, fn i => i))
      in
        Array.copy {src = !uses, dst = larger, di = 0};
        uses := larger;
        free := Word8Array.array (4 * size, 0w0);
        List.app (release p) released;
        fresh p n
      end
    end

  (* The lowest free id, or the first of the lowest n consecutive ones. *)
  fun alloc (p as {free, next, ...}: t) n =
    let
      fun taken id = (Portable.for_se 0 (n - 1) (fn i => take p (id + i)); id)
      fun search id found =
        if found = n then taken (id - n)
        else if id = !next then fresh p n
        else search (id + 1) (if is_free p id then found + 1 else 0)
    in if not (is_set (!free) 1) then fresh p n
       else if n = 1 then taken (first_free p)
       else search 0 0 end
end

(* ========================================================================= *)
(* Files                                                                     *)
(* ========================================================================= *)

(* How much something is needed: twice the number of uses, plus 1 if one of
   them is for a target whose definitions are to be saved. *)
fun is_odd n = n mod 2 <> 0
fun plus (m, n) = if is_odd m andalso is_odd n then m + n - 1 else m + n

(* A command that others refer to without an id: a SAVE, or one that introduces
   names or sets up COMPUTE. *)
type node = {file: int, start: int, need: int ref,
             out: int ref}     (* a SAVE's output theorem, once emitted *)

(* Nodes and blocks start with the last in the file. *)
type file = {
  name: string, input: PFTReader.input,
  blocks: int list ref,
  nodes: node list ref,
  loads: node option list ref, (* the SAVE that each LOAD refers to *)
  needed: bool ref,
  (* The distance to the first needed command, then for each its results' uses,
     for an introduction whether to save them, and the distance to the next. *)
  kept: Stack.t,
  links: node list ref         (* the needed SAVEs, and SAVEs of LOADs *)
}

fun next items =
  case !items of
    item :: rest => (items := rest; item)
  | [] => raise Fail "PFTMerge: input changed while merging"

fun open_file name : file =
  {name = name, input = PFTReader.inspect {file=name, binary=true},
   blocks = ref [], nodes = ref [], loads = ref [],
   needed = ref false, kept = Stack.new (), links = ref []}

fun need_node files (node: node) need =
  (#need node := plus (!(#need node), need);
   #needed (Vector.sub (files, #file node): file) := true)

(* ========================================================================= *)
(* Index                                                                     *)
(* ========================================================================= *)

type index = {
  saves: (string, node) Redblackmap.dict ref,
  types: (string, node) Redblackmap.dict ref,
  constants: (string, node) Redblackmap.dict ref,
  inits: node list ref         (* last first *)
}

fun new_index () : index =
  let fun names () = ref (Redblackmap.mkDict String.compare)
  in {saves = names (), types = names (), constants = names (),
      inits = ref []} end

fun index_file table ({saves, types, constants, inits}: index)
               (fi, {name=file, input, blocks, nodes, loads, ...}: file) =
  let
    val size = PFTReader.command_size input
    fun new_node start =
      let val node = {file = fi, start = start, need = ref 0, out = ref 0}
      in nodes := node :: !nodes; node end
    fun index offset (c as {pos, ...}: cursor)
              ({kind, results, fields, ...}: command) start _ =
      let
        fun operands () =
          (pos := start + 1; if results > 0 then skip_varint c else ())
        fun define names node =
          names := Redblackmap.insert (!names, name c, node)
        fun node () = new_node (offset + start)
      in
        case kind of
          Save => (operands (); define saves (node ()))
        | Load =>
            (operands (); loads := Redblackmap.peek (!saves, name c) :: !loads)
        | Introduce =>
            let val n = node ()
            in operands ();
               skip_fields c (fn NewType => define types n
                               | NewConst => define constants n
                               | _ => skip_name c) fields end
        | Init => inits := node () :: !inits
        | _ => ()
      end
    fun scan read offset want =
      if offset = size then () else
        let
          val left = size - offset
          val count = Int.min (want, left)
          val bytes = read (offset, count)
          val stop = scan_commands table bytes (index offset)
        in
          if stop > 0 then
            (blocks := offset :: !blocks; scan read (offset + stop) block_size)
          else if count = left then
            raise Fail ("PFTMerge: truncated command in " ^ file)
          else scan read offset (count + Int.min (count, left - count))
        end
  in
    PFTReader.with_commands input (fn read => scan read 0 block_size)
  end

(* ========================================================================= *)
(* Reach                                                                     *)
(* ========================================================================= *)

fun precedes ({file, start, ...}: node) (fi, here) =
  file < fi orelse (file = fi andalso start < here)

fun reach_file table ({saves, types, constants, inits}: index) files
               (fi, {name=file, input, blocks, nodes, loads,
                     kept, links, ...}: file) =
  let
    val size = PFTReader.command_size input
    val needs = id_tables input
    val lengths = Stack.new ()

    fun need_id ns id need =
      let val t = Vector.sub (needs, ns)
      in IdTable.update (t, id, plus (IdTable.sub (t, id), need)) end
    (* What is above the producer of an id no longer concerns it. *)
    fun take_need ns id =
      let val t = Vector.sub (needs, ns)
          val need = IdTable.sub (t, id)
      in if need = 0 then () else IdTable.update (t, id, 0); need end

    fun need_name names here need name =
      case Redblackmap.peek (!names, name) of
        NONE => ()             (* supplied by the replay environment *)
      | SOME node =>
          if precedes node (fi, here) then need_node files node need
          else raise Fail ("PFTMerge: name used before introduction: " ^ name ^
                           "; inputs must be in dependency order")

    fun reach_block read (offset, (later, stop)) =
      let
        val count = stop - offset
        val bytes = read (offset, count)
        val c = {bytes = bytes, pos = ref 0}
        val scanned = scan_commands table bytes
                        (fn _ => fn _ => fn start => fn stop =>
                          Stack.push lengths (stop - start))
        val () = if scanned = count then ()
                 else raise Fail ("PFTMerge: input changed while merging: " ^
                                  file)

        fun reach_operands here need ({kind, fields, constants=implicit, ...}
                                      : command) =
          (app_fields
             {id = fn ns => need_id ns (varint c) need,
              value = fn () => varint c,
              name = fn UsesType => need_name types here need (name c)
                      | UsesConst => need_name constants here need (name c)
                      | _ => skip_name c} fields;
           List.app (need_name constants here need) implicit;
           if kind <> Compute then () else
           case List.find (fn node => precedes node (fi, here)) (!inits) of
             SOME node => need_node files node need
           | NONE => raise Fail "PFTMerge: COMPUTE before COMPUTE_INIT")

        fun reach_load need =
          fn SOME node => (need_node files node need; links := node :: !links)
           | NONE =>
               let val name = name c in
                 if Redblackmap.inDomain (!saves, name) then
                   raise Fail ("PFTMerge: LOAD before SAVE: " ^ name ^
                               "; inputs must be in dependency order")
                 else raise Fail ("PFTMerge: unknown LOAD: " ^ name)
               end

        (* stop is block-local. later is relative to the command area. *)
        fun loop later stop =
          if Stack.isEmpty lengths then later else
          let
            val start = stop - Stack.pop lengths
            val here = offset + start
            val command as {kind, ns, results, ...} = decode table c start
            val id = if results > 0 then varint c else 0
            val result_needs =
              List.tabulate (results, fn i => take_need ns (id + i))
            val node = case kind of
                         Save => SOME (next nodes)
                       | Introduce => SOME (next nodes)
                       | Init => SOME (next nodes)
                       | _ => NONE
            val source = case kind of Load => next loads | _ => NONE
            val node_need = case node of SOME n => !(#need n) | NONE => 0
            val need = foldl plus node_need result_needs
            (* Each operand is used once more. *)
            val use = if is_odd need then 3 else 2
            fun keep_results save =
              let val extra = if kind = Introduce then save else 0
              in List.app (fn n => Stack.push kept (n div 2 + extra))
                          (rev result_needs);
                 if kind = Introduce then Stack.push kept save else () end
          in
            if need = 0 then loop later start else
            (Stack.push kept (later - here);
             case kind of
               Save => (skip_name c; need_id TH (varint c) need;
                        links := valOf node :: !links)
             | Load => reach_load need source
             | _ => (keep_results (if is_odd need then 1 else 0);
                     reach_operands here use command);
             loop here start)
          end
      in (loop later count, offset) end

    val (first, _) = PFTReader.with_commands input (fn read =>
      foldl (reach_block read) (size, size) (!blocks))
    val () = blocks := rev (size :: !blocks)
  in
    Stack.push kept first;
    Vector.appi (fn (ns, t) =>
      case IdTable.find_nonzero t of
        NONE => ()
      | SOME id =>
          raise Fail ("PFTMerge: no producer for " ^ ns_name ns ^ "#" ^
                      Int.toString id ^ " in " ^ file)) needs
  end

(* ========================================================================= *)
(* Emit                                                                      *)
(* ========================================================================= *)

fun delete out pools ns id =
  (PFTWriter.del out (ns_name ns) id; Pool.release (Vector.sub (pools, ns)) id)

fun drop out pools ns id =
  if Pool.drop (Vector.sub (pools, ns)) id then delete out pools ns id else ()

(* definitions: the output theorems to save, last first *)
fun emit_file table out pools definitions
              ({input, blocks, kept, links, ...}: file) =
  let
    val renamed = id_tables input
    fun rename ns id new = IdTable.update (Vector.sub (renamed, ns), id, new)

    fun emit_block read offset stop next_start =
      let
        val bytes = read (offset, stop - offset)
        val c as {pos, ...} = {bytes = bytes, pos = ref 0}
        fun new_id ns = IdTable.sub (Vector.sub (renamed, ns), varint c)

        fun copy_value () =
          let val n = varint c in PFTWriter.varint out n; n end
        fun copy_name _ =
          let val slice = name_slice c
          in PFTWriter.varint out (Word8VectorSlice.length slice);
             PFTWriter.bytes out slice end
        val write_fields =
          app_fields {id = fn ns => PFTWriter.varint out (new_id ns),
                      value = copy_value, name = copy_name}
        val drop_fields =
          app_fields {id = fn ns => drop out pools ns (new_id ns),
                      value = fn () => varint c, name = fn _ => skip_name c}

        fun emit_command start ({kind, ns, results, fields, ...}: command) id =
          let
            val pool = Vector.sub (pools, ns)
            val new = if results > 0 then Pool.alloc pool results else 0
            val operands = !pos
            val save = kind = Introduce andalso Stack.pop kept = 1
            fun finish_result i =
              let val uses = Stack.pop kept
              in rename ns (id + i) (new + i);
                 Pool.set_uses pool (new + i) uses;
                 if save then definitions := (new + i) :: !definitions else ();
                 if uses = 0 then delete out pools ns (new + i) else () end
          in
            PFTWriter.opcode out (byte bytes start);
            if results > 0 then PFTWriter.varint out new else ();
            write_fields fields;
            pos := operands;
            drop_fields fields;
            Portable.for_se 0 (results - 1) finish_result
          end

        fun loop next_start =
          if next_start >= stop then next_start else
          let
            val start = next_start - offset
            val command as {kind, results, ...} = decode table c start
            val id = if results > 0 then varint c else 0
          in
            case kind of
              Save => (skip_name c; #out (next links) := new_id TH)
            | Load => rename TH id (!(#out (next links)))
            | _ => emit_command start command id;
            loop (next_start + Stack.pop kept)
          end
      in loop next_start end

    fun walk read (offset :: (rest as stop :: _)) next_start =
          let val next_start = if next_start < stop then
                                 emit_block read offset stop next_start
                               else next_start
          in walk read rest next_start end
      | walk _ _ _ = ()
  in
    PFTReader.with_commands input (fn read =>
      walk read (!blocks) (Stack.pop kept));
    blocks := []
  end

(* ========================================================================= *)
(* Main entry point                                                          *)
(* ========================================================================= *)

fun resolve_target saves target : (string * node * bool) list =
  case target of
    ThyThm (thy, name, save_defs) =>
      let val key = thy ^ "$" ^ name in
        case Redblackmap.peek (saves, key) of
          SOME node => [(key, node, save_defs)]
        | NONE => raise Fail ("PFTMerge: target not found: " ^ key)
      end
  | ThyAll (thy, save_defs) =>
      case List.filter (String.isPrefix (thy ^ "$") o #1)
                       (Redblackmap.listItems saves) of
        [] => raise Fail ("PFTMerge: no exports for theory " ^ thy)
      | exports => map (fn (key, node) => (key, node, save_defs)) exports

fun merge {inputs, targets, output, binary} =
  let
    val () = if not binary
             then raise Fail "PFTMerge: only binary mode is supported"
             else ()
    val () = if null inputs
             then raise Fail "PFTMerge: no input files"
             else ()
    val () = if null targets then raise Fail "PFTMerge: no targets" else ()
    val () = if OS.FileSys.access(output, []) andalso
                List.exists (fn file => OS.FileSys.fileId file =
                                        OS.FileSys.fileId output) inputs
             then raise Fail "PFTMerge: output is an input file" else ()

    val files = Vector.fromList (map open_file inputs)
    val {version=the_version, ruleset=the_ruleset, ...} =
      PFTReader.input_info (#input (Vector.sub (files, 0)))
    val () = Vector.app (fn {name, input, ...} =>
      let val {version, ruleset, ...} = PFTReader.input_info input
      in if version <> the_version then
           raise Fail ("PFTMerge: unsupported version " ^
                       version ^ " in " ^ name ^ "; expected " ^ the_version)
         else if ruleset <> the_ruleset then
           raise Fail ("PFTMerge: ruleset " ^ ruleset ^ " in " ^ name ^
                       "; expected " ^ the_ruleset)
         else ()
      end) files
    val table = command_table the_ruleset

    val index = new_index ()
    val () = Vector.appi (index_file table index) files

    val target_saves =
      List.concat (map (resolve_target (!(#saves index))) targets)
    val () = List.app (fn (_, node, save_defs) =>
      need_node files node (if save_defs then 3 else 2)) target_saves
    val () = Vector.foldri (fn (fi, file, ()) =>
      if !(#needed file) then reach_file table index files (fi, file)
      else #blocks file := []) () files

    val out = PFTWriter.openOut {file=output,
                                 version=the_version, ruleset=the_ruleset}
    val pools = Vector.tabulate (Vector.length ns_names, fn _ => Pool.new ())
    val definitions = ref []
    val () = Vector.app (fn file =>
      if !(#needed file) then emit_file table out pools definitions file
      else ()) files

    fun save (name, id) = (PFTWriter.save out name id; drop out pools TH id)
    val () = List.app (fn (name, node, _) => save (name, !(#out node)))
                      target_saves
    val () = List.app (fn id => save ("def:" ^ Int.toString id, id))
                      (rev (!definitions))
    fun peak ns = !(#next (Vector.sub (pools, ns_index ns)))
  in
    PFTWriter.closeOut out
      {n_ty = peak "ty", n_tm = peak "tm", n_th = peak "th"}
  end

end
