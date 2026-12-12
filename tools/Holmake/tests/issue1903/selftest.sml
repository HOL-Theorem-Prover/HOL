(* Test for github issue 1903: parallel-build error reporting.

   When a parallel build is aborted by a job failure, the output should:
     1. Use a low-key "killed" notice for collateral kills (not the loud
        red "MKILLED" the issue complains about).
     2. Keep the real failure's detail out of the way of those notices,
        by deferring it to a single closing "*** Holmake aborted - N
        target(s) failed" block.  Under --keep-going, where there are no
        collateral kills to bury it, the detail also appears inline at
        the moment of failure, so a live build still surfaces it
        promptly.

   The fixture is deliberately heap-free: the behaviour under test is
   the monitor's reporting, which is the same whether a job is a theory
   build or a shell rule, and `--poly_not_hol` shell rules put the
   margin between "bad" failing and its peers finishing at a minute
   rather than at whatever the spread between four concurrent HOL
   startups happens to be on the day. *)

open testutils

val op++ = OS.Path.concat
val Holmake = Globals.HOLDIR ++ "bin" ++ "Holmake"
val testdir = OS.FileSys.getDir() ++ "testdir"

fun read_file f =
    let val s = TextIO.openIn f
    in TextIO.inputAll s before TextIO.closeIn s end

fun run_holmake_in dir args =
    let
      val saved = OS.FileSys.getDir()
      val _ = OS.FileSys.chDir dir
      val cmd = String.concatWith " "
                  (Holmake :: args @ [">", "output", "2>&1"])
      val res = OS.Process.system cmd
    in
      OS.FileSys.chDir saved;
      (res, read_file (dir ++ "output"))
    end

val banner = "*** Holmake aborted"
fun lines s = String.fields (fn c => c = #"\n") s

(* The output either side of the closing report's banner: what the
   build said as it happened, and what the report said afterwards. *)
fun split_at_banner out =
    let
      fun recurse pfx [] = (List.rev pfx, [])
        | recurse pfx (l :: ls) =
            if String.isPrefix banner l then (List.rev pfx, l :: ls)
            else recurse (l :: pfx) ls
    in
      recurse [] (lines out)
    end

fun count p l = length (List.filter p l)
fun containing s = count (String.isSubstring s)
fun missing s out = not (String.isSubstring s out)

(* A target's name occurs twice over: once when its job is announced,
   once when the job's verdict is reported.  Matching the verdict too
   picks out just the latter. *)
fun completed verdict t =
    count (fn l => String.isSubstring t l andalso
                   String.isSubstring verdict l)

fun expect_failure (label, args, checks) =
    let
      val _ = tprint label
      val (res, output) = run_holmake_in testdir args
      val (inline, report) = split_at_banner output
      fun fail msg =
          (print "\n--- captured Holmake output ---\n";
           print output;
           print "--- end captured output ---\n";
           die ("FAILED: " ^ msg))
    in
      if OS.Process.isSuccess res then
        fail "sub-Holmake unexpectedly succeeded"
      else if null report then
        fail ("no " ^ banner ^ " line in the output")
      else
        case List.find (fn (_, p) => not (p (output, inline, report)))
                       checks of
            SOME (msg, _) => fail msg
          | NONE => OK()
    end

fun whole p (out, _, _) = p out
fun inline p (_, i, _) = p i
fun report p (_, _, r) = p r

(* Targets are phony and write nothing, so no run can leave the next
   one stale; this is just insurance against an interrupted run. *)
val _ = ignore (OS.Process.system
                  ("cd " ^ testdir ^ " && " ^ Holmake ^
                   " cleanAll > /dev/null 2>&1"))

(* Default mode: the first failure aborts the build, and the three
   sleepers are killed mid-flight.  Their notices are what the real
   failure has to be reported around. *)
val _ = expect_failure (
  "Default mode: collateral 'killed' (not MKILLED), failure deferred",
  ["--no-cache", "-j", "4"],
  [("output should NOT contain 'MKILLED'", whole (missing "MKILLED")),
   ("the three collateral jobs should each report 'killed'",
    whole (fn out => completed "killed" "slow" (lines out) = 3)),
   ("only the one real failure should be reported",
    report (fn r => containing "*** bad" r = 1)),
   ("the closing report should quote the failure and its log",
    report (fn r => containing "deliberate failure in bad" r = 1 andalso
                    containing "Full log:" r = 1)),
   ("the failure should NOT also be reported inline",
    inline (fn i => containing "deliberate failure in bad" i = 0))])

(* keep-going mode: every failing job reports its full block inline AND
   in the closing summary; the other jobs run to completion, so nothing
   is killed. *)
val _ = expect_failure (
  "Keep-going mode: failures appear inline AND in final summary",
  ["--no-cache", "-k", "-j", "4", "bad", "bad2", "good1", "good2"],
  [("output should NOT contain 'MKILLED'", whole (missing "MKILLED")),
   ("output should NOT contain 'killed' (no job is cut short)",
    whole (missing "killed")),
   ("both non-failing targets should have completed",
    inline (fn i => completed "OK" "good1" i = 1 andalso
                    completed "OK" "good2" i = 1)),
   ("both failures should be reported inline as they happen",
    inline (fn i => containing "deliberate failure in bad" i = 2)),
   ("both failures should be reported again in the summary",
    report (fn r => containing "*** bad" r = 2 andalso
                    containing "deliberate failure in bad" r = 2 andalso
                    containing "Full log:" r = 2))])

val _ = ignore (OS.Process.system
                  ("cd " ^ testdir ^ " && " ^ Holmake ^
                   " cleanAll > /dev/null 2>&1"))
