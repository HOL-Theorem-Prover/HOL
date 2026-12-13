open HolKernel Parse boolLib bossLib testutils
open arithmeticTheory listTheory
open statementDossierLib

fun check label b = (tprint label; if b then OK () else die "FAILED")
fun contains text part = String.isSubstring part text
fun read path =
  let val input = TextIO.openIn path
      val text = TextIO.inputAll input
  in TextIO.closeIn input; text end
fun write path text =
  let val output = TextIO.openOut path
  in TextIO.output (output, text); TextIO.closeOut output end

(* Rendering prose to HTML shells out to pandoc, an optional tool; the
   checks that need it are skipped where it is absent rather than
   failing the directory.  A skipped check still prints a line. *)
val have_pandoc =
  let
    val sepc = if Systeml.isUnix then #":" else #";"
    val exe = if Systeml.isUnix then "pandoc" else "pandoc.exe"
    fun executable dir =
      let val path = OS.Path.concat (dir, exe) in
        OS.FileSys.access (path, [OS.FileSys.A_EXEC]) andalso
        not (OS.FileSys.isDir path)
      end handle OS.SysErr _ => false
    val dirs =
      case OS.Process.getEnv "PATH" of
        NONE => []
      | SOME path => String.fields (fn c => c = sepc) path
  in
    List.exists executable (if Systeml.isUnix then dirs else "." :: dirs)
  end
fun skip label why = (tprint label; print (dim ("SKIPPED: " ^ why) ^ "\n"))

(* A report must also work in a session with no current theory. *)
val boot_output = OS.FileSys.tmpName ()
val _ = run {
  title = "Stored lists", preamble = "",
  theorems = [{Thy = "list", Name = "REVERSE_APPEND"}],
  expand_theories = [], expand_consts = [], stop_theories = [],
  stop_consts = [], equation_lemmas = [], source_dirs = [],
  outputs = [(Markdown, boot_output)], assumptions = [],
  supporting = [], snippets = NONE
}
val _ = check "Stored reports need no current theory"
  (contains (read boot_output) "REVERSE_APPEND")
val _ = check "Report tags do not claim an independent proof audit"
  (contains (read boot_output)
    "alone is not an independent proof audit")
val _ = OS.FileSys.remove boot_output

val _ = new_theory "dossierTest"
val _ = Define `first (n:num) = n`
val _ = Define `second n = first n`
val _ = Define `admissible (n:num) = (0 < n)`
val _ = save_thm ("first_equation",
  prove (``first n = second n``, REWRITE_TAC [definition "second_def"]))
val root = save_thm ("root",
  prove (``admissible n ==> second n = n``,
         REWRITE_TAC [definition "second_def", definition "first_def"]))
val _ = save_thm ("quantified", GEN_ALL root)
val _ = save_thm ("repeated_head",
  prove (``admissible n /\ admissible m ==> second n = n``,
         REWRITE_TAC [definition "second_def", definition "first_def"]))
val _ = save_thm ("curried",
  prove (``admissible n ==> n = m ==> second n = m``,
         REWRITE_TAC [definition "second_def", definition "first_def"]
         THEN PROVE_TAC []))
val _ = save_thm ("literal_argument",
  prove (``admissible 3 ==> second 3 = 3``,
         REWRITE_TAC [definition "second_def", definition "first_def"]))
val _ = Define `third (n:num) = n`
val _ = save_thm ("closed_equation",
  prove (``third 3 = 3 ==> second 3 = 3``,
         REWRITE_TAC [definition "second_def", definition "first_def"]))
val _ = save_thm ("shadowed", ADD_ASSUM ``admissible n`` (GEN_ALL root))
val _ = save_thm ("kernel_hypothesis", ADD_ASSUM ``admissible hidden``
  (REFL ``second n``))
val _ = save_thm ("oracle_result", Thm.mk_oracle_thm "dossier-test"
  ([], ``second n = n``))
val _ = new_axiom ("axiom_result", ``second n = n``)
val _ = Datatype `sample = <| contents : num; label : bool |>`
val _ = save_thm ("record_result", REFL ``(r:sample).contents``)
val _ = save_thm ("recursive_result", REFL ``LENGTH (xs:num list)``)

val markdown_path = OS.FileSys.tmpName ()
val html_path = OS.FileSys.tmpName ()
val prose_path = OS.FileSys.tmpName ()
val snippets_in = OS.FileSys.tmpName ()
val snippets_out = OS.FileSys.tmpName ()
val _ = List.app (fn p => write p "")
  [markdown_path, html_path, prose_path, snippets_in, snippets_out]
fun named s = {Thy = "dossierTest", Name = s}

fun config {theorems, expand_theories, expand_consts, stop_theories,
            stop_consts, assumptions, supporting, snippets} : config = {
  title = "Statements <&\" >",
  preamble =
    "First paragraph.\n\nSee [the `list` notes](https://example.org/?a&b).",
  theorems = theorems, expand_theories = expand_theories,
  expand_consts = expand_consts, stop_theories = stop_theories,
  stop_consts = stop_consts, equation_lemmas = [], source_dirs = [],
  outputs = [(Markdown, markdown_path), (Html, html_path)],
  snippets = snippets, assumptions = assumptions, supporting = supporting
}
fun basic ns = config {
  theorems = map named ns, expand_theories = ["dossierTest"],
  expand_consts = [], stop_theories = [], stop_consts = [],
  assumptions = [], supporting = [], snippets = NONE
}
fun generate cfg = (run cfg; (read markdown_path, read html_path))
fun count text part =
  let
    val n = size part
    fun go i k =
      if i + n > size text then k
      else if String.substring (text, i, n) = part then go (i + n) (k + 1)
      else go (i + 1) k
  in go 0 0 end

val (md, html) = Lib.with_flag (Globals.max_print_depth, 0)
  generate (basic ["root"])
val stored = HOLFlags.with_bflags [(Parse.avoid_unicode, false)]
  (Lib.with_flag (current_backend, PPBackEnd.raw_terminal)
    (HOLFlags.with_bflags [(Parse.show_assums, true)]
                          (Lib.ppstring pp_thm))) root
val _ = check "Stored statement printed verbatim" (contains md stored)
val _ = check "Cyclic equation-lemma closure visits each definition once"
  (count html "id=\"def-dossierTest-first\"" = 1 andalso
   count html "id=\"def-dossierTest-second\"" = 1)
val _ = check "Equation lemmas are discovered" (contains md "first_equation")
val _ = check "Free variable types are printed"
  (contains md "Free variables:" andalso contains md "n : num")
val _ = check "HTML title and text are escaped"
  (contains html "Statements &lt;&amp;&quot; &gt;" andalso
   not (contains html "Statements <&\" >"))
val _ = check "Opening paragraph breaks and links survive HTML rendering"
  (contains html "<p>First paragraph.</p>" andalso
   contains html ("<p>See <a href=\"https://example.org/?a&amp;b\">the \
                  \<code>list</code> notes</a>.</p>"))
val _ = check "Markdown ends with one newline"
  (String.isSuffix "\n" md andalso not (String.isSuffix "\n\n" md))
val _ = check "Structured statement precedes the folded stored statement"
  (contains html "</pre>\n<details><summary>As stored</summary>")
val _ = check "Routine tag and missing-location noise is omitted"
  (not (contains html "Tag status:") andalso
   not (contains html "no source location recorded"))
val _ = check "Printed constants have type tooltips and definition links"
  (contains html "href=\"#def-dossierTest-second\" title=\"" andalso
   contains html "dossierTest$second : num -&gt; num")

(* Check all generated fragment links, including anchors in folded content. *)
fun attributes marker text =
  let
    val n = size text
    val m = size marker
    fun ending i =
      if i >= n orelse String.sub (text, i) = #"\"" then i
      else ending (i + 1)
    fun go i acc =
      if i + m > n then rev acc
      else if String.substring (text, i, m) = marker then
        let val start = i + m
            val stop = ending start
        in go (stop + 1) (String.substring (text, start, stop-start) :: acc)
        end
      else go (i + 1) acc
  in go 0 [] end
val ids = attributes "id=\"" html
val refs = attributes "href=\"#" html
val _ = check "Every HTML fragment link has one target"
  (List.all (fn r => length (List.filter (fn i => i = r) ids) = 1) refs)
val _ = check "HTML anchor IDs are unique"
  (length ids = length (op_mk_set (fn x => fn y => x = y) ids))
val _ = check "Markdown fragment links retain boundary anchors"
  (List.all (fn r => contains md ("id=\"" ^ r ^ "\""))
     (List.filter (String.isPrefix "nx-") refs))

val stopped = config {
  theorems = [named "root"], expand_theories = ["dossierTest"],
  expand_consts = [named "first"], stop_theories = [],
  stop_consts = [named "first"], assumptions = [],
  supporting = [], snippets = NONE
}
val (_, boundary_html) = generate stopped
val _ = check "An explicit stop wins over expansion"
  (not (contains boundary_html "id=\"def-dossierTest-first\"") andalso
   contains boundary_html "id=\"nx-dossierTest-first\"")
val (_, theory_stop_html) = generate (config {
  theorems = [named "root"], expand_theories = ["dossierTest"],
  expand_consts = [named "second"], stop_theories = ["dossierTest"],
  stop_consts = [], assumptions = [], supporting = [], snippets = NONE
})
val _ = check "A theory stop wins over explicit constants"
  (not (contains theory_stop_html "id=\"def-dossierTest-second\""))
val (_, explicit_html) = generate (config {
  theorems = [named "root"], expand_theories = [],
  expand_consts = [named "second"], stop_theories = [], stop_consts = [],
  assumptions = [], supporting = [], snippets = NONE
})
val _ = check "Single-constant expansion stops at other definitions"
  (contains explicit_html "id=\"def-dossierTest-second\"" andalso
   contains explicit_html "id=\"nx-dossierTest-first\"")

val (curried_md, _) = generate (basic ["curried"])
val _ = check "Curried implication antecedents are listed separately"
  (contains curried_md "Assumptions and implication antecedents (2)")

val (shadowed_md, _) = generate (basic ["shadowed"])
val _ = check "Bound variables are renamed away from hypothesis variables"
  (contains shadowed_md "second n' = n'" andalso
   contains shadowed_md "n' : num")

val (hyp_md, hyp_html) = generate (basic ["kernel_hypothesis"])
val _ = check "Kernel assumptions are shown and traversed"
  (contains hyp_md "hidden" andalso contains hyp_md "1 assumption(s)" andalso
   contains hyp_html "id=\"def-dossierTest-admissible\"")
val _ = check "Variables only in kernel assumptions retain their types"
  (contains hyp_md "hidden : num")
val (trust_md, _) = generate (basic ["oracle_result", "axiom_result"])
val _ = check "Oracle and axiom tags remain visible"
  (contains trust_md "dossier-test" andalso contains trust_md "axiom(s)" andalso
   contains trust_md "axiom_result" andalso contains trust_md "NOT CLEAN")
val (_, record_html) = generate (basic ["record_result"])
val _ = check "Record selectors link to their field descriptions"
  (contains record_html "id=\"type-dossierTest-sample\"" andalso
   contains record_html "contents" andalso contains record_html "label")
(* About prose is the one block pandoc renders here; with no pandoc the
   dossier is generated without it, which leaves the omitted-type check
   below its HTML to read. *)
val about_text = "Verification\n\n```sh\nholbuild -j1 buildhol\n```"
val _ = run_with_presentation {
  about = if have_pandoc then about_text else "",
  omit_types = [{Thy = "num", Name = "num"}],
  reader_view = false, theory_sources = []
} (basic ["record_result"])
val compact_html = read html_path
val _ =
  if have_pandoc then
    let
      val about_html = Substring.string (#1 (Substring.position
        "Recorded oracle tags" (#2 (Substring.position "Verification"
                                        (Substring.full compact_html)))))
    in
      check "About preserves executable fenced commands"
        (contains about_html "<pre" andalso
         contains about_html "holbuild" andalso
         contains about_html "-j1" andalso
         contains about_html "buildhol" andalso
         contains (read markdown_path) "```sh\nholbuild -j1 buildhol\n```")
    end
  else skip "About preserves executable fenced commands" "no pandoc in PATH"
val _ = check "Omitting a built-in type keeps record fields and valid links"
  (not (contains compact_html "id=\"type-num-num\"") andalso
   not (contains compact_html "href=\"#type-num-num\"") andalso
   contains compact_html "id=\"type-dossierTest-sample\"" andalso
   contains compact_html "contents" andalso contains compact_html "label")
val (recursive_md, _) = generate (config {
  theorems = [named "recursive_result"], expand_theories = ["list"],
  expand_consts = [], stop_theories = [], stop_consts = [],
  assumptions = [], supporting = [], snippets = NONE
})
val _ = check "Recursive equations are shown without primitive encoding"
  (contains recursive_md "LENGTH" andalso
   not (contains recursive_md "LENGTH_def_primitive"))

(* Markdown generation with prose never needs pandoc. *)
fun with_prose theorem : config = {
  title = "Assumptions", preamble = "", theorems = [named "root"],
  expand_theories = ["dossierTest"], expand_consts = [],
  stop_theories = [], stop_consts = [], equation_lemmas = [],
  source_dirs = [], outputs = [(Markdown, markdown_path)], snippets = NONE,
  assumptions = [{theorem = theorem, prose = prose_path}], supporting = []
}
val good_prose = "# Inputs\nA condition on `n`.\n\n## admissible\n\n\
  \The input `n` satisfies `admissible`.\n\nPinned by: `root`.\n"
val _ = write prose_path
  "## admissible\nInput.\n\nPinned by: `dossierTest$root`.\n"
val _ = run (with_prose (named "root"))
val _ = check "Qualified pinning names identify the stored theorem"
  (contains (read markdown_path) stored)
val _ = write prose_path good_prose
val _ = run (with_prose (named "root"))
val prose_md = read markdown_path
val _ = check "Checked assumption prose includes the stored pinning theorem"
  (contains prose_md "The input" andalso contains prose_md stored)
val _ = run {
  title = "Quantified inputs", preamble = "",
  theorems = [named "quantified"], expand_theories = ["dossierTest"],
  expand_consts = [], stop_theories = [], stop_consts = [],
  equation_lemmas = [], source_dirs = [],
  outputs = [(Markdown, markdown_path)], supporting = [], snippets = NONE,
  assumptions = [{theorem = named "quantified", prose = prose_path}]
}
val _ = check "Prose can name outer quantified variables"
  (contains (read markdown_path) "The input")
fun rejects label expected cfg =
  (tprint label;
   ((run cfg; die "accepted invalid input")
    handle Fail msg => if contains msg expected then OK () else die msg))
fun bad_prose label expected text =
  (write prose_path text;
   rejects label expected (with_prose (named "root")))
val _ = bad_prose "Missing assumption prose is rejected" "no prose"
  "# Inputs\n"
val _ = bad_prose "Duplicate prose sections are rejected" "two sections"
  (good_prose ^ "\n## admissible\nDuplicate.\n")
val _ = bad_prose "Extra prose sections are rejected" "key of no hypothesis"
  (good_prose ^ "\n## absent\nExtra.\n")
val _ = bad_prose "Unknown formal names are rejected" "HOL does not know"
  "## admissible\n`not_a_HOL_name_28471`\n"
val _ = bad_prose "Unknown qualified prose names are rejected"
  "HOL does not know"
  "## admissible\n`noSuchTheory$noSuchConstant`\n"
val _ = bad_prose "Unknown qualified names in a loaded theory are rejected"
  "HOL does not know"
  "## admissible\n`dossierTest$not_a_HOL_name_28471`\n"
val _ = write prose_path
  "## admissible\n`dossierTest$first`, `list$list`, `arithmetic$<=`, \
  \and `dossierTest$root` are known.\n"
val _ = run (with_prose (named "root"))
val _ = check "Qualified constants, types and theorems are accepted"
  (contains (read markdown_path) "are known")
val _ = bad_prose "Unknown pinning theorems are rejected" "no stored theorem"
  "## admissible\nAn input.\n\nPinned by: `not_a_theorem_28471`.\n"
val _ = bad_prose "Duplicate pinning names are rejected" "duplicate pinning"
  "## admissible\nInput.\n\nPinned by: `root`, `root`.\n"
val _ = bad_prose "Aliased duplicate pinning names are rejected"
  "duplicate pinning"
  "## admissible\nInput.\n\nPinned by: `root`, `dossierTest$root`.\n"
val _ = bad_prose "Pinning references in the introduction are rejected"
  "last paragraph"
  "Pinned by: `root`.\n\n## admissible\nInput.\n"
val _ = bad_prose "Misplaced pinning paragraphs are rejected" "last paragraph"
  "## admissible\nPinned by: `root`.\n\nMore prose.\n"
val _ = bad_prose "Fenced code is rejected" "fenced code block"
  "## admissible\n```\nn\n```\n"
val _ = write prose_path good_prose
val _ = rejects "Assumptions must belong to a selected theorem"
  "not in theorems" (with_prose (named "kernel_hypothesis"))
val _ = rejects "Duplicate selected theorems are rejected" "duplicate theorem"
  (basic ["root", "root"])
val _ = run
  {title = "Repeated heads", preamble = "",
   theorems = [named "repeated_head"], expand_theories = [],
   expand_consts = [], stop_theories = [], stop_consts = [],
   equation_lemmas = [], source_dirs = [],
   outputs = [(Markdown, markdown_path)], supporting = [], snippets = NONE,
   assumptions = [{theorem = named "repeated_head", prose = prose_path}]}
val _ = check "Hypotheses with one key share a section"
  (count (read markdown_path) "<a id=\"hyp-admissible\"></a>" = 1)
val curried_prose = OS.FileSys.tmpName ()
val _ = write curried_prose "## admissible\nAn input.\n\n## n\nIt is `m`.\n"
val _ = run {
  title = "Several", preamble = "", theorems = [named "root", named "curried"],
  expand_theories = ["dossierTest"], expand_consts = [], stop_theories = [],
  stop_consts = [], equation_lemmas = [], source_dirs = [],
  outputs = [(Markdown, markdown_path)], supporting = [], snippets = NONE,
  assumptions = [{theorem = named "root", prose = prose_path},
                 {theorem = named "curried", prose = curried_prose}]}
val _ = check "Several theorems' assumption ids carry the theorem name"
  (List.all (contains (read markdown_path))
     ["id=\"assumptions-root\"", "id=\"hyp-root-admissible\"",
      "id=\"assumptions-curried\"", "id=\"hyp-curried-n\""])
val _ = OS.FileSys.remove curried_prose
val literal_prose = OS.FileSys.tmpName ()
val _ = write literal_prose "## admissible\nThe input is admissible.\n"
val _ = run {
  title = "Literal", preamble = "", theorems = [named "literal_argument"],
  expand_theories = ["dossierTest"], expand_consts = [], stop_theories = [],
  stop_consts = [], equation_lemmas = [], source_dirs = [],
  outputs = [(Markdown, markdown_path)], supporting = [], snippets = NONE,
  assumptions = [{theorem = named "literal_argument",
                  prose = literal_prose}]}
val _ = check "A predicate applied to a numeral keys by the predicate"
  (contains (read markdown_path) "<a id=\"hyp-admissible\"></a>")
val _ = write literal_prose "## third\nThird is fixed.\n"
val _ = run {
  title = "Closed", preamble = "", theorems = [named "closed_equation"],
  expand_theories = ["dossierTest"], expand_consts = [], stop_theories = [],
  stop_consts = [], equation_lemmas = [], source_dirs = [],
  outputs = [(Markdown, markdown_path)], supporting = [], snippets = NONE,
  assumptions = [{theorem = named "closed_equation",
                  prose = literal_prose}]}
val _ = check "A function applied to a numeral keys by the function"
  (contains (read markdown_path) "<a id=\"hyp-third\"></a>")
val _ = OS.FileSys.remove literal_prose
val _ = save_thm ("TRUTH", boolTheory.TRUTH)
val _ = bad_prose "Ambiguous pinning names are rejected" "ambiguous theorem"
  "## admissible\nInput.\n\nPinned by: `TRUTH`.\n"
val _ = rejects "Unknown selected theorems are rejected" "not found"
  (basic ["does_not_exist"])
val _ = rejects "Misspelled expansion theories are rejected" "not found"
  (config {theorems = [named "root"], expand_theories = ["dossierTset"],
           expand_consts = [], stop_theories = [], stop_consts = [],
           assumptions = [], supporting = [], snippets = NONE})

(* A later database addition must be visible in the same HOL session. *)
val _ = save_thm ("first_new_equation",
  prove (``first n = n``, REWRITE_TAC [definition "first_def"]))
val (fresh_md, _) = generate (basic ["root"])
val _ = check "Repeated runs see new stored equation lemmas"
  (contains fresh_md "first_new_equation")

val _ = write snippets_in "i(second (3:num))\000bTheorem root: ignored text"
val (_, _) = generate (config {
  theorems = [named "root"], expand_theories = ["dossierTest"],
  expand_consts = [], stop_theories = [], stop_consts = [],
  assumptions = [], supporting = [],
  snippets = SOME (snippets_in, snippets_out)
})
val snippet_json = read snippets_out
val _ = check "Snippets use stored statements and definition links"
  (contains snippet_json "def-dossierTest-second" andalso
   contains snippet_json "thm-dossierTest-root" andalso
   contains snippet_json "admissible")

val source_dir = OS.FileSys.tmpName ()
(* tmpName creates a file in Poly/ML, but only returns a path in Moscow ML. *)
val _ = write source_dir ""
val _ = OS.FileSys.remove source_dir
val _ = OS.FileSys.mkDir source_dir
val source_script = OS.Path.concat (source_dir, "arithmeticScript.sml")
fun source_config theorem : config = {
  title = "Source locations", preamble = "",
  theorems = [theorem],
  expand_theories = [], expand_consts = [], stop_theories = [],
  stop_consts = [], equation_lemmas = [],
  source_dirs = [("sources", source_dir)],
  outputs = [(Markdown, markdown_path)], assumptions = [],
  supporting = [], snippets = NONE
}
val _ = write source_script "Theorem LESS_EQ_IMP_LESS_SUC:\n"
val _ = run (source_config
  {Thy = "arithmetic", Name = "LESS_EQ_IMP_LESS_SUC"})
val _ = check "Source declarations override recorded line numbers"
  (contains (read markdown_path) "sources/arithmeticScript.sml:1")
val _ = write source_script "\n\nTheorem LESS_EQ_IMP_LESS_SUC:\n"
val _ = run (source_config
  {Thy = "arithmetic", Name = "LESS_EQ_IMP_LESS_SUC"})
val _ = check "Repeated runs see source edits"
  (contains (read markdown_path) "sources/arithmeticScript.sml:3")
val _ = save_thm_at
  (DB.Located {scriptpath = "dossierTestScript.sml0", linenum = 900,
               exact = true}) ("source_alias", root)
val alias_script = OS.Path.concat (source_dir, "dossierTestScript.sml")
val _ = write alias_script "Theorem source_alias:\n"
val _ = run (source_config (named "source_alias"))
val _ = check "Renamed sources fall back to the theory script"
  (contains (read markdown_path) "sources/dossierTestScript.sml:1")
val _ = OS.FileSys.remove alias_script
val _ = OS.FileSys.remove source_script

val _ = OS.FileSys.rmDir source_dir

(* Reader presentation must preserve the logic while removing duplicate
   formula and traversal noise observed in generated reports. *)
val _ = Define `(claused ([]:bool list) = T) /\
                (claused (h::t) = (h /\ claused t))`
val _ = save_thm ("claused_result", REFL ``claused xs``)
val reader_options = {about = "", omit_types = [], reader_view = true,
  theory_sources =
    [("dossierTest", "https://example.org/dossierTestScript.sml")]}
val _ = run_with_presentation reader_options (basic ["claused_result"])
val reader_md = read markdown_path
val reader_html = read html_path
val _ = check "Reader clauses retain RHS logic and implicit variables"
  (contains reader_md "claused []" andalso contains reader_md "claused (h::t)"
   andalso contains reader_md "h ∧ claused t" andalso
   not (contains reader_md "[] ⊢") andalso
   not (contains reader_md "Bucket:") andalso
   not (contains reader_md "first reached from") andalso
   not (contains reader_md "As stored"))
val _ = run_with_presentation reader_options (config {
  theorems = [named "root"], expand_theories = [], expand_consts = [],
  stop_theories = [], stop_consts = [], assumptions = [],
  supporting = [], snippets = NONE
})
val _ = check "Boundary sources retain URLs in both formats"
  (contains (read markdown_path) "](https://example.org/dossierTestScript.sml)"
   andalso contains (read html_path)
     "href=\"https://example.org/dossierTestScript.sml\"")
val _ = write prose_path good_prose
val _ = run_with_presentation reader_options (with_prose (named "root"))
val _ = check "Reader prose omits pinning formulas"
  (contains (read markdown_path) "The input" andalso
   not (contains (read markdown_path) "Internal equivalence"))
val _ = run_with_presentation reader_options (basic ["kernel_hypothesis"])
val _ = check "Reader view retains genuine kernel assumptions"
  (contains (read markdown_path) "hidden" andalso
   contains (read markdown_path) "1 assumption(s)")

(* A mutual recursion's equations are stored once, under the name it is
   given; the definitions of its constants over a union function mention
   a deleted constant, so exporting the theory drops them. *)
Definition mutual_def:
  (mut_even 0 = T) /\ (mut_even (SUC n) = mut_odd n) /\
  (mut_odd 0 = F) /\ (mut_odd (SUC n) = mut_even n)
End
val _ = save_thm ("mutual_result", REFL ``mut_odd n``)
val _ = run (basic ["mutual_result"])
fun entry_of text name =
  let
    val start = "id=\"def-dossierTest-" ^ name ^ "\""
    val (_, rest) = Substring.position start (Substring.full text)
    val rest = Substring.triml (size start) rest
    fun upto mark s = #1 (Substring.position mark s)
  in Substring.string (upto "<h2" (upto "id=\"def-" rest)) end
val _ = check "Each constant of a mutual recursion shows its equations"
  (List.all
     (fn name =>
        contains (entry_of (read html_path) name) "<code>mutual_def</code>")
     ["mut_even", "mut_odd"])

(* Arms sharing a right-hand side that uses none of their pattern
   variables print as one final wildcard arm. *)
val _ = Define `pick (m:num) n x =
  (case (m, n) of (0, 0) => 1 | _ => 2) +
  (case x of NONE => 0 | SOME (INL k) => k | SOME (INR k) => k)`
val _ = save_thm ("pick_result", REFL ``pick m n x``)
val pick_md = #1 (generate (basic ["pick_result"]))
val _ = check "Repeated case arms print as one wildcard arm"
  (contains pick_md "| _ => 2" andalso not (contains pick_md "(_, _)") andalso
   contains pick_md "SOME (INR k') => k'")

(* A catch-all that binds a variable under a constructor, which pattern
   completion expanded into one arm per constructor, prints as written. *)
val _ = Datatype `colour = Red | Green | Paint num`
val _ = Define `paint (x:num + colour) =
  case x of INL k => [] | INR Red => [Red; Red] | INR c => [c]`
val _ = save_thm ("paint_result", REFL ``paint x``)
val paint_md = #1 (generate (basic ["paint_result"]))
val _ = check "A variable catch-all under a constructor prints as written"
  (contains paint_md "INR Red => [Red; Red] | INR v1 => [v1] | _ => []" andalso
   not (contains paint_md "INR (Paint"))

(* A pattern variable with the name of a constant would read back as
   that constant, so the case prints as stored. *)
val _ = temp_overload_on ("v1", ``SUC``)
val paint_ovl_md = #1 (generate (basic ["paint_result"]))
val _ = temp_remove_ovl_mapping "v1" {Name = "SUC", Thy = "num"}
val _ = check "Pattern variables named like constants print as stored"
  (not (contains paint_ovl_md "| _ =>") andalso
   contains paint_ovl_md "INR (Paint")

(* Arms that do not compile back to the stored case, here nested in
   another order than the parser nests them, print as stored. *)
val _ = save_thm ("order_result", REFL
  ``case (m:num, n:num) of
      (a, b) => case b of
                  0 => (case a of 0 => 1 | SUC _ => 2)
                | SUC _ => 2``)
val order_md = #1 (generate (basic ["order_result"]))
val _ = check "Arms that give another term print as stored"
  (not (contains order_md "_ =>") andalso contains order_md "(SUC")
val pick_off_md =
  #1 (HOLFlags.with_bflags [(case_wildcards, false)] generate
                           (basic ["pick_result"]))
val _ = check "With case_wildcards off, every arm prints"
  (not (contains pick_off_md "_ =>") andalso
   not (contains pick_off_md "read back as the stored term"))

(* case2pmatch drops ARB arms, which the parser puts back: a case left
   with one arm prints it alone, and one left with none prints as
   stored. *)
val _ = save_thm ("arb_result", REFL
  ``(option_CASE (x:num option) (ARB:num) (\n. ARB),
     case (y:num option) of NONE => (ARB:num) | SOME n => n)``)
val arb_md = #1 (generate (basic ["arb_result"]))
val _ = check "Cases left with one arm or none print and read back"
  (contains arb_md "case y of SOME n => n" andalso
   contains arb_md "case x of NONE => ARB | SOME n => ARB" andalso
   not (contains arb_md "of |"))

(* With an overloaded name left in the patterns, which the merged arms
   may have been all that resolved, the case gives the type of what it
   splits on. *)
val typed_t =
  ``case (x:(num + num) option) of
      NONE => 0 | SOME (INL 0) => 2
    | SOME (INL (SUC k)) => 1 | SOME (INR m) => 1``
val _ = save_thm ("typed_result", REFL typed_t)
val _ = temp_overload_on ("NONE", ``[] : num list``)
val typed_md = #1 (generate (basic ["typed_result"]))
val _ = temp_remove_ovl_mapping "NONE" {Name = "NIL", Thy = "list"}
val _ = check "Overloaded names left in the patterns fix the type"
  (contains typed_md "case (x :(num + num) option) of" andalso
   contains typed_md "| _ => 1")

(* The same when a compound pattern prints through such a name. *)
val _ = save_thm ("compound_result", REFL
  ``case (x:num option) of NONE => 2 | SOME 0 => 1 | SOME (SUC k) => 2``)
val _ = temp_overload_on ("foo", ``SOME (0:num)``)
val _ = temp_overload_on ("foo", ``F``)
val compound_md = #1 (generate (basic ["compound_result"]))
val _ = temp_remove_ovl_mapping "foo" {Name = "F", Thy = "bool"}
val _ = temp_clear_overloads_on "foo"
val _ = check "Compound patterns printed through overloaded names fix the type"
  (contains compound_md "case (x :num option) of" andalso
   contains compound_md "| _ => 2")

(* A printed _ would bind the free _0 the merged arms return, so the case
   fails the check and prints every arm. *)
val uscore = mk_var ("_0", ``:num``)
val _ = save_thm ("capture_result", REFL
  ``case (x:(num + num) option) of
      NONE => (y:num) | SOME (INL 0) => z
    | SOME (INL (SUC k)) => ^uscore | SOME (INR m) => ^uscore``)
val capture_md = #1 (generate (basic ["capture_result"]))
val _ = check "Merged arms that fail the check print in full"
  (not (contains capture_md "_ =>") andalso
   contains capture_md "SOME (INR m) => _0")

val _ = List.app OS.FileSys.remove
  [markdown_path, html_path, prose_path, snippets_in, snippets_out]
val _ = print "statementDossierLib selftests passed\n"
