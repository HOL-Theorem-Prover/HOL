open JSONStreamParser

fun die s =
    (print s; OS.Process.exit OS.Process.failure)

fun id x = x
val cbs : string list callbacks =
    {null = id,
     string = (fn (ss,s) => s :: ss),
     integer = #1,
     float = #1,
     boolean = #1,
     objectKey = #1,
     startArray = id,
     endArray = id,
     startObject = id,
     endObject = id,
     error = fn _ => ()}

val _ = print (StringCvt.padRight #" " 70
                                  "Checking strings present in test.json")

val _ = case Exn.capture (parse cbs) (openFile "test.json", []) of
            Exn.Exn e => die ("\nUnexpected exception: "^General.exnMessage e)
          | Exn.Res r =>
            if r = ["another string", "¬(∃x. x ≤ 3)"] then print "OK\n"
            else die ("\nIncorrect output: [" ^
                      String.concatWith ", " r ^ "]\n")

fun checkStringChars (name, read) = let
  fun checkControl n = let
    val accepted = (ignore (read ("\"" ^ str (Char.chr n) ^ "\"")); true)
                   handle Fail _ => false
  in
    if accepted then
      die ("\nAccepted unescaped ASCII character " ^ Int.toString n ^ "\n")
    else ()
  end
in
  print (StringCvt.padRight #" " 70 (name ^ " ASCII string characters"));
  if read "\"\127\"" = ["\127"] andalso read "\"\\u007f\"" = ["\127"]
  then ()
  else die "\nIncorrect decoding of U+007F\n";
  List.app checkControl (List.tabulate (32, id));
  print "OK\n"
end

val _ = checkStringChars
          ("JSONParser", fn s =>
            case JSONParser.parse (JSONParser.openString s) of
                JSON.STRING s => [s]
              | _ => [])

val _ = checkStringChars
          ("JSONStreamParser", fn s => parse cbs (openString s, []))
