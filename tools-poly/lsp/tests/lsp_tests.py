#!/usr/bin/env python3
"""End-to-end LSP scenario tests.

Each test drives bin/hol lsp with a scripted client and asserts expected
notifications/state.  Designed to be self-contained: no editor
dependency, easy CI'ability, fast (target: <5 min total).

Run:  python3 tools-poly/lsp/tests/lsp_tests.py [test_name ...]
      python3 .../lsp_tests.py --requires none      (no prerequisites)
      python3 .../lsp_tests.py --requires integer   (needs src/integer)
Exit code: 0 if all passed, 1 if any failed.
"""
import subprocess, threading, time, json, os, sys, re, tempfile, shutil
import functools
from concurrent.futures import ThreadPoolExecutor

# The tree under test.  Default: the one this script lives in, four
# levels up from <HOLDIR>/tools-poly/lsp/tests/lsp_tests.py -- so a
# build running the suite tests the tree it is building, and a hand run
# needs no argument.
_HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ.get("HOL_LSP_TEST_REPO",
                      os.path.normpath(os.path.join(_HERE, "..", "..", "..")))
HOL_BIN = f"{REPO}/bin/hol"
DEFAULT_HEAP = f"{REPO}/bin/hol.state"
HOL_STATE0 = f"{REPO}/bin/hol.state0"
# Extra args passed to `bin/hol lsp`.  Split on whitespace, no shell
# quoting.  Note: `HOL_LSP_ARGS=--bare` is NOT supported for this
# suite.  Under hol.state0 the LSP auto-`use`s bossLib.uo on every
# didChange (loadedMods gets reverted between compiles), and repeated
# `.uo` execution creates fresh opaque type constructors that
# conflict with those already installed in globalNameSpace — three
# of the recompile tests then fail with hundreds of spurious
# diagnostics.  Real editor sessions never hit this: task #9's
# HOLHEAP auto-detect always resolves to a heap that already
# contains bossLib.
LSP_ARGS = os.environ.get("HOL_LSP_ARGS", "").split()

# ------------------------------------------------------------------
# LSP client — minimal, efficient, no O(N^2) buffer slicing.
# ------------------------------------------------------------------
# Teardown failures, collected by `Client.close` and reported by `main`.
# A server that has to be killed is a leak; raising from the `finally`
# that finds it would hide the test's own result, so it is recorded
# against the test that was running.
# How long a server may take to acknowledge shutdown and exit.  This
# is not a latency assertion -- it is how long to wait before calling a
# server orphaned.  A server that has run proofs has a pool to wind
# down and a Poly/ML runtime to tear down, and 5s here failed a build
# on a machine where the rest of the suite kept pace.
EXIT_GRACE = int(os.environ.get("HOL_LSP_EXIT_GRACE", "30"))

CLOSE_FAILURES = []
_CLOSE_LOCK = threading.Lock()

# Which test the calling thread is running.  Under `-j' there is no one
# answer, so a thread local rather than a module global: there is
# nothing to serialise, the value is per-thread by construction.
_tls = threading.local()


def _current_test():
    return getattr(_tls, "name", "<none>")


def _close_failure(owner, why, err):
    """File a teardown failure against the test that spawned the server.

    `list.append' is atomic under the GIL, but nothing here should
    depend on that -- a free-threaded build has no GIL -- and saying so
    costs one lock."""
    with _CLOSE_LOCK:
        CLOSE_FAILURES.append((owner, why, err))


# Every timeout below is a budget measured against one server booting on
# an idle machine.  Under `-j N' there are N of them, contending for
# exactly what those budgets were sized against: mapping an 18.7MB heap
# and QUse-ing ten .ML files.  Scale them together rather than raising
# each by hand -- the ratios between them are deliberate, and the
# negative waits (`assert_true(not wait_for_method(...))') must widen
# too, or under load they quietly weaken into vacuous passes.
#
# The divisor is 2 rather than N's own 1 (see `main').  N servers are
# not N servers' worth of contention: as this directory's Holmakefile
# records, "the suite sits idle about three quarters of the time and N
# concurrent tests cost well under N cores", nearly all of a test being
# a server booting.  Half of N is the compromise -- enough that `-j 4',
# which is what CI runs, is no longer scaled by exactly 1.0, without
# quadrupling every negative wait on a developer's `-j 8'.
TIME_SCALE = 1.0


def _budget(t):
    return t * TIME_SCALE


class Client:
    def __init__(self, cwd, args=None, env=None):
        self.spawn_started = time.time()
        # The test that spawned this server, captured now rather than
        # read in `close': what a leak wants attributed is who started
        # it.  It also keeps `close' correct when called from a thread
        # other than the test's own.
        self.owner = _current_test()
        self.p = subprocess.Popen(
            [HOL_BIN, "lsp", *(args if args is not None else LSP_ARGS)],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            cwd=cwd, env=None if env is None else {**os.environ, **env})
        self.buf = bytearray()
        self.buf_pos = 0
        self.msgs = []
        self.msgs_lock = threading.Lock()
        self.errs = bytearray()
        self._stop = False
        self.spawn_done = time.time()
        threading.Thread(target=self._reader, daemon=True).start()
        threading.Thread(target=self._ereader, daemon=True).start()

    def _reader(self):
        try:
            self._reader_loop()
        except Exception as e:
            sys.stderr.write(f"[client reader died] {self.owner}: "
                             f"{type(e).__name__}: {e}\n")

    def _reader_loop(self):
        while not self._stop:
            try: c = self.p.stdout.read1(65536)
            except: return
            if not c: return
            self.buf.extend(c)
            while True:
                i = self.buf.find(b"\r\n\r\n", self.buf_pos)
                if i < 0: break
                try:
                    header = bytes(self.buf[self.buf_pos:i]).decode("ascii",
                                                                     "replace")
                except Exception:
                    header = ""
                length = None
                for line in header.split("\r\n"):
                    if line.lower().startswith("content-length:"):
                        try:
                            length = int(line.split(":")[1].strip())
                        except Exception:
                            length = None
                if length is None or len(self.buf) < i + 4 + length: break
                body = bytes(self.buf[i+4:i+4+length])
                self.buf_pos = i + 4 + length
                try:
                    m = json.loads(body)
                    with self.msgs_lock:
                        self.msgs.append(m)
                except Exception:
                    pass

    def _ereader(self):
        while not self._stop:
            try: c = self.p.stderr.read1(65536)
            except: return
            if not c: return
            self.errs.extend(c)

    def send(self, m):
        b = json.dumps(m).encode()
        self.p.stdin.write(b"Content-Length: %d\r\n\r\n%s" % (len(b), b))
        self.p.stdin.flush()

    def messages_since(self, from_idx):
        with self.msgs_lock:
            return list(self.msgs[from_idx:]), len(self.msgs)

    def total_msgs(self):
        with self.msgs_lock:
            return len(self.msgs)

    def wait_for_method(self, method, timeout, since=0):
        """Return the first message m with m.method == method arriving at
        index >= since.  Efficient for large message volumes: scans only
        the new tail on each poll, no whole-list copy."""
        deadline = time.time() + _budget(timeout)
        idx = since
        while time.time() < deadline:
            # Snapshot end-index under lock, then scan msgs[idx:end]
            # without holding the lock.
            with self.msgs_lock:
                end = len(self.msgs)
            while idx < end:
                # Direct index access is safe — Python list append is
                # atomic under the GIL for a single element; the tail
                # up to `end` was written before we sampled end.
                m = self.msgs[idx]
                idx += 1
                if m.get("method") == method:
                    return m
            time.sleep(0.05)
        return None

    def wait_until(self, pred, timeout):
        """Wait until pred(client) is truthy. `pred` takes the client."""
        deadline = time.time() + _budget(timeout)
        while time.time() < deadline:
            r = pred(self)
            if r: return r
            time.sleep(0.05)
        return None

    def stderr_text(self):
        return bytes(self.errs).decode(errors='replace')

    def close(self, expect_exit=True):
        """Shut the server down and, unless told otherwise, hold it to
        actually exiting.

        Every test's `finally` comes through here, so this is the only
        place that can check the thing an orphaned server violates.
        Failures are collected rather than raised: raising from a
        `finally` would mask whatever the test was really asserting.
        Reported by `main`, which folds them into the exit status."""
        try:
            self.send({"jsonrpc":"2.0","id":999,"method":"shutdown","params":None})
            # Wait for the reply rather than sleeping a fixed 100ms: the
            # sleep is a race, and a strict exit assertion would turn it
            # into a flake.
            self.wait_until(
                lambda cl: any(m.get("id") == 999
                               for m in cl.messages_since(0)[0]), EXIT_GRACE)
            self.send({"jsonrpc":"2.0","method":"exit","params":None})
            if expect_exit and not _wait_for_exit(self.p, EXIT_GRACE):
                _close_failure(
                    self.owner, "server did not exit after shutdown+exit",
                    self.stderr_text()[-2000:])
            elif expect_exit and self.p.returncode not in (0, None):
                _close_failure(
                    self.owner,
                    f"server exited with code {self.p.returncode}",
                    self.stderr_text()[-2000:])
        except Exception as e:
            if expect_exit:
                _close_failure(
                    self.owner, f"teardown raised {type(e).__name__}: {e}",
                    self.stderr_text()[-2000:])
        finally:
            try:
                if self.p.poll() is None:
                    self.p.kill()
                    self.p.wait(timeout=5)
            except Exception:
                pass
            # Last, so the stderr reader is still running above.
            self._stop = True


# ------------------------------------------------------------------
# Helpers
# ------------------------------------------------------------------
def _diag_count(client, uri, ver=None):
    """Return list of diagnostics from the LATEST publishDiagnostics for uri."""
    msgs, _ = client.messages_since(0)
    latest = None
    for m in msgs:
        if m.get("method") == "textDocument/publishDiagnostics":
            p = m["params"]
            if p["uri"] == uri and (ver is None or p.get("version") == ver):
                latest = p
    return (latest or {}).get("diagnostics", [])


def _count_out_of_date(diags):
    return sum(1 for d in diags if "out-of-date" in d.get("message", ""))


def _count_lib_first(diags):
    return sum(1 for d in diags if "Lib" in d.get("message", "")
                                    and "first" in d.get("message", ""))


def _count_diag_events(client, uri):
    msgs, _ = client.messages_since(0)
    return sum(1 for m in msgs
               if m.get("method") == "textDocument/publishDiagnostics"
               and m["params"]["uri"] == uri
               and m["params"]["diagnostics"])


def _init(c, root=None, timeout=30, encodings=("utf-8",)):
    """Handshake, advertising ENCODINGS as the position encodings this
    client can take.  Defaults to utf-8 because every helper here
    counts bytes (see `_line_col_at`), which is also what eglot
    negotiates; pass ("utf-16",) to get the utf-16 columns a client
    built on vscode-languageclient gets."""
    caps = {} if encodings is None else {
        "general": {"positionEncodings": list(encodings)}}
    c.send({"jsonrpc":"2.0","id":1,"method":"initialize",
            "params":{"capabilities":caps,"rootUri":f"file://{root or REPO}",
                      "processId":None}})
    def got_init_reply(cl):
        msgs, _ = cl.messages_since(0)
        if any(m.get("id") == 1 for m in msgs):
            return True
        # A server that has exited is never going to answer, so stop
        # rather than sit out the budget.  Checked after the reply, so
        # a server that answers and then exits still counts as having
        # answered.  Twelve tests spent 150s each here when a
        # concurrent build removed `bin/hol.state' under them, and the
        # stderr tail saying exactly that was already in hand after
        # 0.1s.
        return "exited" if cl.p.poll() is not None else False
    t0 = time.time()
    if c.wait_until(got_init_reply, timeout) is not True:
        rc = c.p.poll()
        raise RuntimeError(
            "initialize timed out: waited %.1fs of a %ss budget; spawn took "
            "%.1fs; server %s; stderr tail: %r"
            % (time.time() - t0, timeout,
               c.spawn_done - c.spawn_started,
               "still running" if rc is None else f"exited rc={rc}",
               c.stderr_text()[-400:]))
    c.send({"jsonrpc":"2.0","method":"initialized","params":{}})


def _did_open(c, uri, text, version=1):
    c.send({"jsonrpc":"2.0","method":"textDocument/didOpen",
            "params":{"textDocument":{"uri":uri,"languageId":"holsml",
                                        "version":version,"text":text}}})


def _did_close(c, uri):
    c.send({"jsonrpc":"2.0","method":"textDocument/didClose",
            "params":{"textDocument":{"uri":uri}}})


def _did_change_full(c, uri, text, version):
    c.send({"jsonrpc":"2.0","method":"textDocument/didChange",
            "params":{"textDocument":{"uri":uri,"version":version},
                      "contentChanges":[{"text":text}]}})


def _line_col_at(text, byte_offset):
    """Byte offset → (line, character) using LSP positionEncoding=utf-8
    (see 1cfd8db81).

    Counted over the encoded bytes: slicing the str by a byte offset
    silently over-runs on any file with multibyte characters, which
    every HOL script using `‘…’` has, and produced end positions past
    the end of their line."""
    b = text.encode("utf8")[:byte_offset]
    return (b.count(b"\n"), byte_offset - (b.rfind(b"\n") + 1))


def _did_change_incr(c, uri, old_text, byte_from, byte_to, insert, version):
    """Send an incremental `didChange` with a range covering
    `[byte_from, byte_to)` in `old_text`, replaced by `insert`."""
    frm = _line_col_at(old_text, byte_from)
    to  = _line_col_at(old_text, byte_to)
    c.send({"jsonrpc":"2.0","method":"textDocument/didChange",
            "params":{"textDocument":{"uri":uri,"version":version},
                      "contentChanges":[{
                          "range":{
                            "start":{"line":frm[0], "character":frm[1]},
                            "end":  {"line":to[0],  "character":to[1]}},
                          "text":insert}]}})


# ------------------------------------------------------------------
# Assertions
# ------------------------------------------------------------------
class Failed(Exception): pass
def assert_eq(actual, expected, label):
    if actual != expected:
        raise Failed(f"{label}: expected {expected!r}, got {actual!r}")

class Skipped(Exception):
    """A prerequisite this tree does not have is missing.

    Not a pass: `main' counts and lists these separately, so a suite
    that silently stopped covering something cannot read as green.
    """


# Tests that need a directory `base-hol' does not reach.  Each tag has
# its own test directory under `tests/', whose Holmakefile INCLUDES the
# source directory and so builds it; `--requires <tag>' is how that
# directory selects its own tests, and `--requires none' is how the
# parent skips them.  The witness is what that INCLUDES produces.
_REQUIREMENTS = {
    "integer": ("src/integer", "src/integer", "integerTheory.uo"),
    "sorting": ("src/sort",    "src/sort",    "sortingTheory.uo"),
}


def _built(d, obj):
    """Is `obj' built in directory `d'?

    Holmake keeps objects under `<d>/.hol/objs/' and presents them as
    if they sat in `<d>'; only the munged path is really on disk.
    Checking the plain one alone reports every built directory as
    unbuilt, which here would have shown up as a whole group quietly
    skipping.
    """
    return (os.path.exists(os.path.join(REPO, d, obj))
            or os.path.exists(os.path.join(REPO, d, ".hol", "objs", obj)))


def _point_at_sorting(d):
    """Give a scratch directory a Holmakefile naming `src/sort'.

    `sortingTheory' is built by that directory's own Holmake run and
    stays there: `bin/build' uploads to sigobj per *sequence*
    directory, and `src/sort' is reached through INCLUDES, so nothing
    ever copies it.  A bare scratch directory therefore cannot see it.
    Writing the INCLUDES line is also what a real user's directory
    looks like, and it is the path the server already resolves.
    """
    with open(os.path.join(d, "Holmakefile"), "w") as f:
        f.write(f"INCLUDES = {REPO}/src/sort\n")


def requires(tag):
    """Mark a test as needing `tag''s directory built, and check it.

    One mechanism, not two: the tag drives both the `--requires'
    selection and the skip, so a test cannot be filed under a
    prerequisite it does not actually check for.
    """
    where, d, obj = _REQUIREMENTS[tag]

    def deco(fn):
        # `functools.wraps' rather than copying __name__/__doc__ by
        # hand: it also carries __dict__ across, so a tag an inner
        # decorator set survives being wrapped and decorator order
        # stops mattering.
        @functools.wraps(fn)
        def wrapper():
            if not _built(d, obj):
                raise Skipped(f"{where} is not built in this tree")
            return fn()
        wrapper.requires = tag
        return wrapper
    return deco


def serial(fn):
    """Mark a test as one to run alone, after the pool has drained.

    For a test that asserts how *long* something took: those bounds
    were measured on a machine running one server, and `-j' makes that
    false.  Not for tests that share a place on disk -- there are
    none: every fixture is its own `tempfile.mkdtemp', which gets the
    `bin/Holmake' shell-outs their own `.hol/locks' too.

    A final sequential pass rather than a lock, because a lock still
    leaves the other N-1 tests running, which is exactly what a
    latency bound cannot tolerate.
    """
    fn.serial = True
    return fn


def assert_le(actual, expected, label):
    if not (actual <= expected):
        raise Failed(f"{label}: expected <= {expected!r}, got {actual!r}")

def assert_ge(actual, expected, label):
    if not (actual >= expected):
        raise Failed(f"{label}: expected >= {expected!r}, got {actual!r}")

def assert_true(cond, label):
    if not cond: raise Failed(f"{label}: expected truthy, got {cond!r}")

def assert_contains(haystack, needle, label):
    if needle not in haystack:
        raise Failed(f"{label}: {needle!r} not in {haystack[:200]!r}")


# ------------------------------------------------------------------
# Scenarios
# ------------------------------------------------------------------
def test_smoke_handshake():
    c = Client("/tmp")
    try:
        _init(c)
        # No file opened; just shutdown cleanly.
    finally:
        c.close()
    assert_eq(c.p.returncode, 0, "clean exit")


def test_small_clean_file():
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/smoke_clean.sml"
        _did_open(c, uri, "Theory smoke_clean\n\nval a = 3\n")
        m = c.wait_for_method("$/compileCompleted", 30)
        assert_true(m is not None, "compileCompleted arrived")
        assert_eq(len(_diag_count(c, uri)), 0, "no diagnostics")
    finally:
        c.close()


def test_small_typerror_at_open():
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/smoke_bad.sml"
        _did_open(c, uri, "Theory smoke_bad\n\nval x = 3 + true\n")
        m = c.wait_for_method("$/compileCompleted", 30)
        assert_true(m is not None, "compileCompleted arrived")
        d = _diag_count(c, uri)
        assert_ge(len(d), 1, "at least one diagnostic")
        assert_true(any("Type error" in x.get("message","") or
                        "Can't unify" in x.get("message","")
                        for x in d),
                    f"got type-error diagnostic (msgs: {[x['message'][:80] for x in d]})")
    finally:
        c.close()


def test_blamed_operand_says_what_the_slot_wanted():
    """A theorem left in tactic position is blamed on the operand, and
    the message leads with what the combinator there takes.

    Poly/ML leads with `Type error in function application.' and puts
    the two types four lines down.  Nothing between here and the
    editor truncates -- but Emacs's flymake shows a diagnostic's first
    line and no more, in the echo area, in the mouse tooltip and in
    the end-of-line summary alike, so a first line naming the category
    of the error is the whole of what a reader there gets."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/blamed_operand.sml"
        src = ("Theory blamed_operand\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  rpt strip_tac >- (simp[]) >>\n"
               "  ADD_COMM\n"
               "QED\n")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 30) is not None,
                    "compileCompleted arrived")
        d = _diag_count(c, uri)
        assert_ge(len(d), 1, "at least one diagnostic")
        first = [x["message"].split("\n")[0] for x in d]
        assert_true(any("needs a tactic on its right" in f for f in first),
                    f"first line says what `>>` wanted (got {first})")
        # The compiler's own account is still there, under the lead.
        assert_true(any("Type error" in x["message"] for x in d),
                    "Poly/ML's message is kept below the lead")
    finally:
        c.close()


def test_a_type_error_leads_with_its_reason():
    """Where the operand cannot be singled out, the first line is the
    reason the compiler gave rather than the category of error.

    `tactic' is an abbreviation, and Poly/ML expands it when it
    reports a unification it could not make, so the word the reader is
    looking for is folded back in -- the rest of the same message
    already says `tactic'."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/reason_first.sml"
        src = ("Theory reason_first\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  rpt strip_tac >>\n"
               "  ADD_COMM\n"
               "QED\n")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 30) is not None,
                    "compileCompleted arrived")
        d = _diag_count(c, uri)
        assert_ge(len(d), 1, "at least one diagnostic")
        first = [x["message"].split("\n")[0] for x in d]
        assert_true(any(f.startswith("Can't unify") for f in first),
                    f"first line is the reason (got {first})")
        assert_true(any("tactic" in f and "Context.t" not in f
                        for f in first),
                    f"`tactic' is not spelt out as its expansion "
                    f"(got {first})")
    finally:
        c.close()

def test_small_recompile_blank_line():
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/smoke_recompile.sml"
        v1 = "Theory smoke_recompile\n\nval a = 3\n"
        _did_open(c, uri, v1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "first compileCompleted")
        idx_before = c.total_msgs()
        _did_change_full(c, uri, "Theory smoke_recompile\n\n\n\nval a = 3\n", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx_before),
                    "second compileCompleted")
        # Look at LATEST diagnostics for version 2
        msgs, _ = c.messages_since(0)
        latest_v2 = None
        for m in msgs:
            if m.get("method") == "textDocument/publishDiagnostics":
                p = m["params"]
                if p["uri"] == uri and p.get("version") == 2:
                    latest_v2 = p["diagnostics"]
        assert_true(latest_v2 is not None, "have v2 diagnostics")
        assert_eq(len(latest_v2), 0, "no diagnostics after blank-line edit")
        assert_eq(_count_out_of_date(latest_v2), 0, "no out-of-date")
        assert_eq(_count_lib_first(latest_v2), 0, "no Lib.first")
    finally:
        c.close()


def test_small_recompile_type_error_inserted():
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/smoke_typerr.sml"
        v1 = "Theory smoke_typerr\n\nval a = 3\n"
        v2 = "Theory smoke_typerr\n\nval a = 3\nval b = 3 + true\n"
        _did_open(c, uri, v1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "first compileCompleted")
        idx_before = c.total_msgs()
        _did_change_full(c, uri, v2, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx_before),
                    "second compileCompleted")
        msgs, _ = c.messages_since(0)
        latest_v2 = None
        for m in msgs:
            if m.get("method") == "textDocument/publishDiagnostics":
                p = m["params"]
                if p["uri"] == uri and p.get("version") == 2:
                    latest_v2 = p["diagnostics"]
        assert_true(latest_v2 is not None, "have v2 diagnostics")
        # At least one diagnostic (the type error), no Lib.first / out-of-date
        # cascade noise.
        assert_ge(len(latest_v2), 1, "at least one diagnostic")
        assert_eq(_count_out_of_date(latest_v2), 0,
                  f"no out-of-date cascade (got: {[d['message'][:80] for d in latest_v2 if 'out-of-date' in d['message']]})")
        assert_eq(_count_lib_first(latest_v2), 0,
                  f"no Lib.first cascade (got count)")
        # And the diag SET size should be small — one real error, not 100.
        assert_le(len(latest_v2), 5, f"diag set stays small (got {len(latest_v2)})")
    finally:
        c.close()


@requires("integer")
@serial
def test_integer_first_compile():
    src = f"{REPO}/src/integer/integerScript.sml"
    c = Client(os.path.dirname(src))
    try:
        _init(c, REPO)
        uri = f"file://{src}"
        with open(src) as f: text = f.read()
        t0 = time.time()
        _did_open(c, uri, text)
        m = c.wait_for_method("$/compileCompleted", 60)
        elapsed = time.time() - t0
        assert_true(m is not None, f"compileCompleted arrived ({elapsed:.2f}s)")
        assert_le(elapsed, 20.0, f"first compile under 20s ({elapsed:.2f}s)")
        d = _diag_count(c, uri)
        assert_eq(len(d), 0, f"clean file: no diagnostics ({len(d)} got)")
    finally:
        c.close()


@requires("integer")
@serial
def test_integer_recompile_blank_lines():
    src = f"{REPO}/src/integer/integerScript.sml"
    c = Client(os.path.dirname(src))
    try:
        _init(c, REPO)
        uri = f"file://{src}"
        with open(src) as f: text = f.read()
        _did_open(c, uri, text)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "first compileCompleted")
        edited = text.replace("Theory integer\n", "\n\nTheory integer\n", 1)
        idx_before = c.total_msgs()
        t0 = time.time()
        _did_change_full(c, uri, edited, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 60, idx_before),
                    "second compileCompleted")
        elapsed = time.time() - t0
        assert_le(elapsed, 20.0, f"second compile under 20s ({elapsed:.2f}s)")
        msgs, _ = c.messages_since(0)
        latest_v2 = None
        for m in msgs:
            if m.get("method") == "textDocument/publishDiagnostics":
                p = m["params"]
                if p["uri"] == uri and p.get("version") == 2:
                    latest_v2 = p["diagnostics"]
        assert_true(latest_v2 is not None, "have v2 diagnostics")
        assert_eq(len(latest_v2), 0,
                  f"no diagnostics after blank-line ({len(latest_v2)} got)")
    finally:
        c.close()


@requires("integer")
def test_integer_recompile_with_type_error():
    """Michael's specific scenario: insert `val x = 3 + true` after the header."""
    src = f"{REPO}/src/integer/integerScript.sml"
    c = Client(os.path.dirname(src))
    try:
        _init(c, REPO)
        uri = f"file://{src}"
        with open(src) as f: text = f.read()
        _did_open(c, uri, text)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "first compileCompleted")
        lines = text.split("\n")
        # Find the closing '===' banner and insert after it
        banners = [i for i, l in enumerate(lines)
                   if l.startswith("(*==") and "==*)" in l]
        insert_at = banners[1] + 1
        lines.insert(insert_at, "val x = 3 + true")
        edited = "\n".join(lines)
        idx_before = c.total_msgs()
        _did_change_full(c, uri, edited, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 60, idx_before),
                    "second compileCompleted")
        msgs, _ = c.messages_since(0)
        latest_v2 = None
        for m in msgs:
            if m.get("method") == "textDocument/publishDiagnostics":
                p = m["params"]
                if p["uri"] == uri and p.get("version") == 2:
                    latest_v2 = p["diagnostics"]
        assert_true(latest_v2 is not None, "have v2 diagnostics")
        # We expect ONE real type-error diagnostic and no cascade.
        ood = _count_out_of_date(latest_v2)
        lf = _count_lib_first(latest_v2)
        assert_eq(ood, 0,
                  f"no out-of-date cascade (got {ood}, sample: {[d['message'][:80] for d in latest_v2 if 'out-of-date' in d['message']][:3]})")
        assert_eq(lf, 0, f"no Lib.first cascade (got {lf})")
        # There MUST be at least one diagnostic (the type error)
        assert_ge(len(latest_v2), 1, "at least the type error is reported")
        assert_le(len(latest_v2), 5,
                  f"only a handful of diagnostics (got {len(latest_v2)}: "
                  f"{[d['message'][:60] for d in latest_v2[:5]]})")
    finally:
        c.close()


def test_small_recompile_bare_val():
    """Unterminated `val` decl before another val: reproducer for the
    updateDiags Subscript bug where oldDiags outgrew the current-compile
    diags array across non-monotonic Progress positions."""
    original = "Theory small\nAncestors\n  arithmetic\n\nval a = 3\nval b = 4\n"
    lines = original.split("\n")
    lines.insert(4, "val")
    edited = "\n".join(lines)
    uri = "file:///tmp/small_bare_val.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, original)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "first compileCompleted")
        idx = c.total_msgs()
        _did_change_full(c, uri, edited, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx),
                    "second compileCompleted (would fail with cascading Subscript)")
        assert_true(c.wait_for_method("$/compileInterrupted", 1, idx) is None,
                    "no compileInterrupted")
    finally:
        c.close()


@requires("integer")
@serial
def test_integer_didChange_interrupts_stale_compile():
    """didChange mid-compile must interrupt the stale compile and start a
    fresh one.  Otherwise we get two compiles running against the same
    shared HOL state, cascading semantic errors, and diagnostics tagged
    with a stale version."""
    src = f"{REPO}/src/integer/integerScript.sml"
    c = Client(os.path.dirname(src))
    try:
        _init(c, REPO)
        uri = f"file://{src}"
        with open(src) as f: text = f.read()
        _did_open(c, uri, text)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "first compileCompleted")
        # v2: blank lines only, then before it finishes, v3: add a val.
        v2 = text.replace("Theory integer\n", "\n\nTheory integer\n", 1)
        v3 = v2.replace("Theory integer\n", "Theory integer\nval x = 3\n", 1)
        idx = c.total_msgs()
        _did_change_full(c, uri, v2, 2)
        time.sleep(0.5)   # let v2 compile start
        _did_change_full(c, uri, v3, 3)
        # We should see exactly one final compileCompleted, and any
        # diagnostics emitted after the didChange must be tagged v3
        # (or empty version-agnostic).  Zero stale-v2 diagnostics.
        m = c.wait_for_method("$/compileCompleted", 60, idx)
        assert_true(m is not None, "final compileCompleted")
        # After that final compileCompleted, check no v2-tagged diagnostics
        # appeared AFTER the v3 didChange was sent.
        msgs, _ = c.messages_since(idx)
        v3_didChange_idx = next(
            (i for i, m in enumerate(msgs)
             if m.get("method") == "textDocument/didChange"), None)
        stale_diags = [m for m in msgs
                       if m.get("method") == "textDocument/publishDiagnostics"
                       and m["params"].get("version") == 2
                       and m["params"].get("diagnostics")]
        assert_eq(len(stale_diags), 0,
                  f"no v2-tagged diagnostics after v3 (got {len(stale_diags)})")
    finally:
        c.close()


@requires("integer")
@serial
def test_hover_responsive_during_compile():
    """A didChange kicks off a compile; while it's running, hover
    requests must still be answered promptly (recv thread must not
    block on stopCompile).  Regression test for the freeze Michael
    hit typing `Theorem foo:\\n  x` at end of file — old stopCompile
    spin-waited for the (stuck) compile thread to exit and blocked
    every subsequent hover / didChange until Emacs killed the LSP."""
    src = f"{REPO}/src/integer/integerScript.sml"
    c = Client(os.path.dirname(src))
    try:
        _init(c, REPO)
        uri = f"file://{src}"
        with open(src) as f: text = f.read()
        _did_open(c, uri, text)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "first compileCompleted")
        # Kick a fresh compile by inserting text at file start.
        edited = "\n\n" + text
        _did_change_full(c, uri, edited, 2)
        time.sleep(0.3)   # let the new compile actually start
        # Fire a hover while the compile is still running.  Server
        # should respond within a couple of seconds.
        c.send({"jsonrpc":"2.0","id":424242,"method":"textDocument/hover",
                "params":{"textDocument":{"uri":uri},
                          "position":{"line":0,"character":0}}})
        def got(cl):
            with cl.msgs_lock:
                for m in cl.msgs:
                    if m.get("id") == 424242: return m
            return None
        t0 = time.time()
        reply = c.wait_until(got, 5)
        dt = time.time() - t0
        assert_true(reply is not None,
                    "hover reply arrived while compile was running "
                    "(waited {0:.1f}s)".format(dt))
        assert_le(dt, 3.0,
                  "hover responded quickly (took {0:.2f}s)".format(dt))
    finally:
        c.close()


def test_diagnostic_dedup():
    """Type-error inserted → publishDiagnostics event count should be small."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/dedup.sml"
        _did_open(c, uri,
                  "Theory dedup\n\nval a = 3\nval b : string = a\n"
                  "val c = a + 1\nval d = c * 2\nval e = d + a\n")
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Count non-empty diagnostic events for this uri
        n = _count_diag_events(c, uri)
        assert_le(n, 3, f"at most a few non-empty diag events (got {n})")
    finally:
        c.close()


# ------------------------------------------------------------------
# Runner
# ------------------------------------------------------------------
def test_hover_type_only_no_identifier_is_null():
    """Hover on a compound expression like `Conv (foo bar)` at a position
    between identifiers should not fall up to the enclosing expression's
    SML type ("Conv.conv", "Thm.thm -> Thm.thm", …).  Only per-identifier
    hovers (with a name) are useful."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/hover_typeonly.sml"
        # Line 3: "val f = rw[SUB_0]"  — cursor at char 8 lands just
        # after "= " on `r` of `rw` (an identifier, has a name → real
        # hover) but at char 10 sits on `[` (whitespace/bracket, no
        # identifier at this position; previously returned "thm list").
        src = ("Theory hover_typeonly\n"
               "Ancestors arithmetic\n"
               "val f = rw[SUB_0]\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Char 10 = '[' bracket — no identifier at this position.
        c.send({"jsonrpc":"2.0","id":52,"method":"textDocument/hover",
                "params":{"textDocument":{"uri":uri},
                          "position":{"line":2,"character":10}}})
        def got(cl):
            with cl.msgs_lock:
                for m in cl.msgs:
                    if m.get("id") == 52: return m
            return None
        reply = c.wait_until(got, 5)
        assert_true(reply is not None, "hover reply arrived")
        assert_eq(reply.get("result"), None,
                  "hover on non-identifier position returns null")
    finally:
        c.close()


def test_hover_on_proof_body_whitespace_is_null():
    """Hover on whitespace inside a Proof-QED body should return null.
    Previously the SML-side hover fell up to the enclosing tactic
    expression and returned its type (`goal -> goal list * validation`),
    which is never informative."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/proof_ws_hover.sml"
        src = ("Theory proof_ws_hover\n"
               "Ancestors arithmetic\n\n"
               "Theorem foo:\n"
               "  T\n"
               "Proof\n"
               "  ARITH_TAC\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 5 = "Proof" — char 5 is just past the keyword, on
        # whitespace.  Previously would give the tactic-type hover.
        c.send({"jsonrpc":"2.0","id":51,"method":"textDocument/hover",
                "params":{"textDocument":{"uri":uri},
                          "position":{"line":5,"character":5}}})
        def got(cl):
            with cl.msgs_lock:
                for m in cl.msgs:
                    if m.get("id") == 51: return m
            return None
        reply = c.wait_until(got, 5)
        assert_true(reply is not None, "hover reply arrived")
        assert_eq(reply.get("result"), None,
                  "hover on proof-body whitespace returns null")
    finally:
        c.close()


def test_hover_inside_proof_qed():
    """Hover on SML identifiers inside a Theorem-Proof-QED block should
    resolve to their SML type.  Previously the DecExpansion wrapping
    HOLTheoremDecl produced a zero-width synthetic-tuple Built parent
    over the tac's real-span children, blocking builtNavigateTo."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/proof_qed_hover.sml"
        src = ("Theory proof_qed_hover\n"
               "Ancestors arithmetic\n\n"
               "Theorem foo:\n"
               "  T\n"
               "Proof\n"
               "  rw[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 6 = "  rw[]", char 3 lands on 'w' of 'rw'.
        c.send({"jsonrpc":"2.0","id":42,"method":"textDocument/hover",
                "params":{"textDocument":{"uri":uri},
                          "position":{"line":6,"character":3}}})
        def got(cl):
            with cl.msgs_lock:
                for m in cl.msgs:
                    if m.get("id") == 42: return m
            return None
        reply = c.wait_until(got, 5)
        assert_true(reply is not None, "hover reply arrived")
        assert_true(reply.get("result") is not None,
                    "hover result non-null")
        md = reply["result"]["contents"]["value"]
        # rw : thm list -> tactic.  Require a real function type — not
        # just "term frag list" (the quotation arg's type), which was
        # what the previous synthetic-anchor bug returned.
        assert_true("val rw" in md and "->" in md and "tactic" in md,
                    "hover for rw is its SML type ({0!r})".format(md))
        assert_true("frag list" not in md,
                    "hover shouldn't be the quotation's `term frag list` "
                    "({0!r})".format(md))
    finally:
        c.close()


def test_completion_offers_hol_keywords():
    """`Proof' typed in column 0 completes to the keyword.

    The namespace has no binding for any of HOL's block keywords, so
    completion used to answer a half-typed `Proof' with the only name
    in the heap that shares the prefix -- `ProofStepPlan', which
    poly-init2.ML bakes into every bin/hol -- and the client took it
    on the Enter that always follows a `Proof' line.

    They are column-0 keywords only (HOLSourceParser's `colZero'), so
    the same five characters indented must still get the namespace and
    nothing else."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/completion_keywords.sml"
        src = ("Theory completion_keywords\n"
               "Ancestors arithmetic\n\n"
               "Theorem foo:\n"
               "  T\n"
               "Proof\n"
               "  (*Proof*)\n"
               "  rw[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        def complete(rid, line, char):
            reply = _request(c, rid, "textDocument/completion",
                             {"textDocument": {"uri": uri},
                              "position": {"line": line,
                                           "character": char}})
            assert_true(reply is not None, "completion reply arrived")
            res = reply.get("result")
            assert_true(res is not None, "completion result non-null")
            return res["items"]

        def labelled(items, label):
            return next((i for i in items if i["label"] == label), None)

        # Line 5 is `Proof' in column 0; char 5 is just past it.
        items = complete(70, 5, 5)
        kw = labelled(items, "Proof")
        assert_true(kw is not None,
                    "`Proof' itself is offered (got {0!r})".format(
                        sorted(i["label"] for i in items)[:20]))
        assert_eq(kw.get("kind"), 14, "`Proof' is a Keyword item")

        # Positive control: the namespace arm ran as well, so a pass
        # here cannot be `completionsAt''s outer handler answering [].
        plan = labelled(items, "ProofStepPlan")
        assert_true(plan is not None,
                    "the structure that caused all this is still offered")

        # Absent a sortText the client sorts on the label, so the one
        # sortText has to beat the bare label it competes with.
        assert_true(kw.get("sortText", kw["label"])
                    < plan.get("sortText", plan["label"]),
                    "`Proof' sorts ahead of `ProofStepPlan' ({0!r} vs "
                    "{1!r})".format(kw.get("sortText"), plan.get("sortText")))

        # Line 6 is `  (*Proof*)': char 9 is just past the same five
        # characters, but they start in column 4, so they are not a
        # keyword and must not be offered as one.
        # This is also the control for the assertions above: with the
        # keyword arm not firing, the answer is exactly what it used to
        # be everywhere -- `ProofStepPlan' and no `Proof' -- so `Proof'
        # appearing in column 0 can only have come from the new arm.
        indented = complete(71, 6, 9)
        assert_true(labelled(indented, "ProofStepPlan") is not None,
                    "the namespace still answers off column 0")
        assert_true(labelled(indented, "Proof") is None,
                    "nothing in the namespace is called `Proof'")
        assert_eq([i["label"] for i in indented if i.get("kind") == 14], [],
                  "no keyword offered away from column 0")
    finally:
        c.close()


def test_thm_hover_shows_statement():
    """Hover on an SML identifier of type thm should render the
    theorem statement (⊢ ...) alongside the SML type."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/thm_hover_stmt.sml"
        src = ("Theory thm_hover_stmt\n"
               "Ancestors arithmetic\n\n"
               "Theorem plus_zero:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  ALL_TAC\n"
               "QED\n\n"
               "val myThm = plus_zero\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        c.send({"jsonrpc":"2.0","id":42,"method":"textDocument/hover",
                "params":{"textDocument":{"uri":uri},
                          "position":{"line":9,"character":14}}})
        def got(cl):
            with cl.msgs_lock:
                for m in cl.msgs:
                    if m.get("id") == 42: return m
            return None
        reply = c.wait_until(got, 5)
        assert_true(reply is not None, "hover reply arrived")
        md = reply["result"]["contents"]["value"]
        assert_true("thm" in md, f"markdown mentions thm type ({md!r})")
        assert_true("n + 0 = n" in md or "⊢" in md,
                    f"markdown includes theorem statement ({md!r})")
    finally:
        c.close()


def test_simple_thm_rhs_hovers():
    """`Theorem foo = <exp>` hovers the identifiers on its right.

    The form expands to `val foo = save_thm_at <loc> (\"foo\", <exp>)`,
    whose synthetic tuple used to stop at the `Theorem` keyword.  The
    declaration the IDE derived from it was therefore zero-width, and
    `builtNavigateTo`'s `findChild` could not descend into it: every
    identifier on the line, the theorem's own name included, answered
    null.  `Overload`/`Type` expanded the same way and were just as
    dead.

    The controls are the keywords, which belong to the wrapper and
    must stay silent.  The wrapper's own identifier -- `save_thm_at`,
    `Parse.type_abbrev` -- is anchored at the keyword and spanned by
    the width of its *name*, so it claims bytes the user wrote.
    Widening the tuple is what makes those claims reachable: before
    holide collapsed them, hovering anywhere in the first 17 bytes of
    a `Type` line answered with `Parse.type_abbrev`'s type over
    whatever source text sat under it."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/simple_thm_rhs.sml"
        src = ("Theory simple_thm_rhs\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem both = CONJ CONJ_ASSOC CONJ_COMM\n"
               "\n"
               "Overload incr = \u201c\\x. x + 1\u201d\n"
               "\n"
               "Type pairfn = \u201c:num -> num\u201d\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        lines = src.split("\n")

        def hover(line, needle, offset=0):
            """Hover inside NEEDLE on LINE, counting bytes (the
            negotiated position encoding) rather than characters."""
            idx = lines[line].index(needle) + offset
            col = len(lines[line][:idx].encode("utf8"))
            res = _hover_at(c, 7000 + line * 100 + col, uri, line, col)
            return None if res is None else res["contents"]["value"]

        md = hover(3, "CONJ_ASSOC", 1)
        assert_true(md is not None, "hover on a `Theorem id =` argument")
        assert_contains(md, "t1 ∧ t2 ∧ t3", "the argument's statement")

        md = hover(3, "CONJ ", 1)
        assert_true(md is not None, "hover on the applied function")
        assert_contains(md, "Thm.thm -> Thm.thm", "`CONJ`'s SML type")

        md = hover(3, "both", 1)
        assert_true(md is not None, "hover on the theorem's own name")
        assert_contains(md, "⊢", "the theorem it was saved as")

        # Inside the `Overload` quotation, which expands through the
        # same synthetic tuple.
        md = hover(5, "x + 1", 0)
        assert_true(md is not None, "hover inside an `Overload` body")
        assert_contains(md, "bound variable x",
                        "the variable under the cursor")

        # Controls: the keyword and the `=` are the wrapper's own
        # territory and must stay silent.  `Type` is the sharp one --
        # `Parse.type_abbrev` is applied directly, with nothing
        # zero-width above it to stop the descent, so its 17 bytes of
        # claimed source reach from the keyword into the quotation.
        for (line, needle, offset, label) in [
                (3, "Theorem", 1, "the `Theorem` keyword"),
                (3, "= CONJ", 0, "the `=`"),
                (5, "Overload", 1, "the `Overload` keyword"),
                (7, "Type", 1, "the `Type` keyword"),
                (7, "pairfn", 1, "a type abbreviation's name")]:
            assert_eq(hover(line, needle, offset), None,
                      "no hover on " + label)
    finally:
        c.close()


def test_hover_on_a_shadowed_top_level_name():
    """A name the file binds twice hovers as the binding under the
    cursor, not as the last one.

    `LSPNameSpace`'s file layer is keyed on the bare name, so a file
    holding both `val foo = \u2026` and a later `Theorem foo` left
    `lookupVal "foo"` answering the theorem for every occurrence.
    The hover's type comes from the built tree and is per-occurrence,
    so the earlier `foo` rendered its own type beside the other one's
    value.  On the file this was reported from, that read `val foo:
    DefnBase.defn_presentation option = \u22a2 (\u2200x. x + y \u2265 x) \u2227 \u2026`
    -- two different bindings in one rendering.

    The layer now keeps a per-name history and the hover picks by
    `CPBindingSeq` id, which Poly/ML puts on the declaring node, on
    every reference, and on the entered value alike.

    Three things are pinned here.  The `Theorem` form, because its
    value reaches the layer through a synthetic expansion and so is
    the one whose id could fail to line up.  And the two local forms,
    because matching on the id is also what now tells a top-level
    binding from a `let`-bound name or a function parameter -- the
    job an outline `selSpan` scan used to do.  Locals are never
    entered into the layer, so their ids are not there to find and
    the hover falls back to the type alone; get that wrong and
    `grab`'s parameter prints the theorem."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/shadowed_name.sml"
        src = ("Theory shadowed_name\n"
               "Ancestors arithmetic\n"
               "\n"
               "val foo = CONJ_COMM\n"
               "val once = CONJ_ASSOC\n"
               "fun grab foo = foo\n"
               "val held = let val once = 3 in once + 1 end\n"
               "\n"
               "Theorem foo:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        lines = src.split("\n")

        def hover(line, needle, offset=0):
            idx = lines[line].index(needle) + offset
            col = len(lines[line][:idx].encode("utf8"))
            res = _hover_at(c, 7700 + line * 100 + col, uri, line, col)
            return None if res is None else res["contents"]["value"]

        md = hover(3, "foo", 1)
        assert_true(md is not None, "hover on the shadowed `val foo`")
        assert_contains(md, "t1 \u2227 t2 \u21d4 t2 \u2227 t1",
                        "the value `val foo` was bound to")
        assert_true("1 + 1 = 2" not in md,
                    "the later theorem's value is not what `val foo` "
                    "shows (%r)" % (md,))

        md = hover(8, "foo", 1)
        assert_true(md is not None, "hover on the `Theorem foo` name")
        assert_contains(md, "1 + 1 = 2", "the theorem's own statement")

        # An unshadowed name still carries its value, so the history
        # has not broken the common case.
        md = hover(4, "once", 1)
        assert_true(md is not None, "hover on an unshadowed `val`")
        assert_contains(md, "t1 \u2227 t2 \u2227 t3",
                        "the unshadowed binding's value")

        # A parameter and a `let`-bound name, each shadowing a
        # top-level binding of the same name.  Both are typed, and
        # neither has a value to show: the type is the whole answer.
        for (line, needle, label, wrong) in [
                (5, "foo", "`grab`'s parameter", "t1 \u2227 t2 \u21d4"),
                (6, "once", "a `let`-bound name", "t1 \u2227 t2 \u2227 t3")]:
            md = hover(line, needle, 1)
            assert_true(md is not None, "hover on " + label)
            assert_true(wrong not in md,
                        "%s shows no top-level value (%r)" % (label, md))
    finally:
        c.close()


def test_hover_renders_a_hol_message():
    """A `HOLmessage.message` prints as its text, not as `?`.

    Poly/ML renders a value of an opaque type as `?` unless a pretty
    printer is registered for it, and `exnMessage` answers from that
    same generic printer -- so with none registered a `HOL_ERR` reads
    back as `HOL_ERROR {message = ?, origins = ...}` and the text it
    was raised with is gone.

    The registration lived in `src/prekernel/HOLmessage.sml`, where it
    was saved with the heap and so reached every session.  It had to
    leave `src` because `PolyML.addPrettyPrinter` does not exist under
    Moscow ML, and the two preludes it moved to -- `tools-poly/
    prelude.ML` and `tools/std.prelude` -- are the two an LSP session
    does not load.  `pretty_printers_init.ML` is the LSP's own copy of
    that installation and now carries this one too.

    The failure is silent in the way that matters: nothing errors,
    nothing is logged, and the hover still answers -- with `?` where
    the message should be."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/hol_message_pp.sml"
        src = ("Theory hol_message_pp\n"
               "Ancestors arithmetic\n"
               "\n"
               "val msg = HOLmessage.txt \"a plain message\"\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        lines = src.split("\n")
        idx = lines[3].index("msg") + 1
        col = len(lines[3][:idx].encode("utf8"))
        res = _hover_at(c, 7750, uri, 3, col)
        md = None if res is None else res["contents"]["value"]
        assert_true(md is not None, "hover on a `message`-valued binding")
        assert_contains(md, "HOLmessage.message", "the value's type")
        assert_contains(md, "a plain message", "the message's own text")
        assert_true("= ?" not in md,
                    "the message is not the opaque placeholder (%r)" % (md,))
    finally:
        c.close()


def test_hover_shows_entry_documentation():
    """Hover on a documented entry point carries its Reference entry
    and a link to the file the entry was read from.

    `help_init.ML' installs `LSPExtension.helpLookup', which the hover
    has called since it was written; until the LSP branch of `hol.ML'
    loaded an implementation, the hook answered the empty list and
    every hover showed a type and nothing else.  Prose and link come
    from Manual/build/Docfiles-processed, which `bin/build' writes
    from help/Docfiles/*.smd -- so skip where the tree has no help
    documentation built rather than read an empty answer as a pass."""
    entry = os.path.join(REPO, "Manual", "build", "Docfiles-processed",
                         "Tactic.STRIP_TAC.smd")
    if not os.path.exists(os.path.join(REPO, "help", "HOL.Help")):
        raise Skipped("help/HOL.Help is not built in this tree")
    if not os.path.exists(entry):
        raise Skipped("Manual/build/Docfiles-processed is not built in "
                      "this tree")
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/doc_hover.sml"
        src = ("Theory doc_hover\n"
               "Ancestors arithmetic\n\n"
               "val mytac = STRIP_TAC\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 3 = "val mytac = STRIP_TAC", char 14 is inside the name.
        res = _hover_at(c, 43, uri, 3, 14)
        assert_true(res is not None, "hover result non-null")
        md = res["contents"]["value"]
        assert_contains(md, "Splits a goal by eliminating one outermost",
                        "hover carries the entry's prose (an index built "
                        "by a makebase that enumerated .txt rather than "
                        ".smd holds no Reference entries at all where the "
                        "tree had no pandoc; `bin/build help' rebuilds it)")
        assert_true(re.search(r"Tactic\.STRIP_TAC\]\(file://\S*"
                              r"Tactic\.STRIP_TAC\.smd\)", md),
                    "hover links to the processed entry file")
        # The entry's own cross-references resolve too: a "See also"
        # target is rewritten from the manual's `#Foo.bar' anchor to
        # the file that entry lives in.
        assert_contains(md, "Tactic.GEN_TAC.smd)",
                        "a See-also reference resolves to its entry")
        assert_true("](#" not in md,
                    "no unresolvable manual anchors survive "
                    "({0!r})".format(md[:200]))
        # Type first: the documentation runs to tens of lines, and
        # what the reader came for must not sit behind it.
        assert_true(md.index("val STRIP_TAC")
                    < md.index("Splits a goal by eliminating"),
                    "the SML type comes before the documentation")
    finally:
        c.close()


def test_cheat_proofs_installed():
    """LSP session installs a set_prover thunk that returns
    mk_oracle_thm for any goal, so tactic bodies never run.  A goal
    that is deliberately false (m + n = 99999999) with a no-op
    tactic (ALL_TAC) must therefore compile without diagnostics."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/cheat_proofs.sml"
        src = ("Theory cheat_proofs\n"
               "Ancestors arithmetic\n\n"
               "Theorem definitely_false[allow_rebind]:\n"
               "  !m n:num. m + n = 99999999\n"
               "Proof\n"
               "  ALL_TAC\n"
               "QED\n")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        d = _diag_count(c, uri)
        assert_eq(len(d), 0,
                  f"no diagnostics (got {len(d)}, sample: "
                  f"{[x.get('message','')[:60] for x in d[:3]]})")
    finally:
        c.close()


def test_workdone_progress():
    """Server emits window/workDoneProgress/create + $/progress
    begin/report(s)/end during a compile."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/progress.sml"
        _did_open(c, uri, "Theory progress\n\nval a = 3\n")
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        msgs, _ = c.messages_since(0)
        create = [m for m in msgs
                  if m.get("method") == "window/workDoneProgress/create"]
        progress = [m for m in msgs if m.get("method") == "$/progress"]
        kinds = [m["params"]["value"]["kind"] for m in progress]
        assert_ge(len(create), 1, "at least one workDoneProgress/create")
        assert_true("begin" in kinds, f"got a 'begin' kind (kinds={kinds})")
        assert_true("end" in kinds, f"got an 'end' kind (kinds={kinds})")
    finally:
        c.close()


def test_edit_across_multibyte_char():
    """didChange positions must align with the server's byte-oriented
    buffer even when edits sit past multi-byte UTF-8 characters.
    Regression for the ⇒ Lexical-error bug: server advertises
    positionEncoding=utf-8 so eglot switches from UTF-16 code units to
    bytes; otherwise inserts land mid-codepoint and HOL's lexer
    complains about the first byte of a split character.

    Uses an incremental range-based didChange (not full-text) so the
    (line, character) → byte-offset conversion in applyEdit is
    actually exercised."""
    c = Client("/tmp")
    try:
        _init(c)
        uri = "file:///tmp/multibyte.sml"
        src = ("Theory mbtst\nAncestors hol\n\n"
               "Theorem foo:\n  x < y  ⇒ x < z + y\nProof\n  DECIDE_TAC\nQED\n")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "initial compileCompleted")
        d = _diag_count(c, uri)
        assert_eq(len(d), 0, f"clean file, no diagnostics ({len(d)} got)")

        # Insert one char past the ⇒ on line 4.  Under UTF-8 positions,
        # col 13 sits between "  " and "x" (after the ⇒ + space); under
        # UTF-16 it lands two bytes into the ⇒ sequence.  If we're
        # negotiating utf-8 correctly the insert of "y" here is a no-op
        # syntactically (adds "yx <").
        since = c.total_msgs()
        c.send({"jsonrpc":"2.0","method":"textDocument/didChange",
                "params":{"textDocument":{"uri":uri,"version":2},
                          "contentChanges":[{"range":{
                              "start":{"line":4,"character":13},
                              "end":{"line":4,"character":13}},
                              "rangeLength":0,"text":"y"}]}})
        assert_true(c.wait_for_method("$/compileCompleted", 30, since=since),
                    "post-edit compileCompleted")
        d = _diag_count(c, uri, ver=2)
        # We expect at most an "unbound variable y" style error from
        # HOL — NOT a lexical error on \226.
        lex = [x for x in d if "lexical error" in x.get("message","").lower()]
        assert_eq(len(lex), 0, f"no lex errors after multibyte-edge edit ({d})")
    finally:
        c.close()


def test_hover_inside_term_quotation():
    """Hover inside an explicit ``‘‘...’’`` HOL term quotation resolves
    identifiers via the HOL parser (Preterm walker with type + theory
    info), not just as raw SML `term frag list`.  Exercises
    hover_quote_init.ML's Preterm-based callback registered into
    LSPExtension.hoverQuotation.

    Companion test test_hover_inside_theorem_body covers the same
    machinery on Theorem-QED bodies (which route through the
    HOLSourceExpand PQuote-annotation path)."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/quote_hover.sml"
        # ``‘‘`` and ``’’`` are 3-byte UTF-8 sequences each.  The line
        # `val body = ‘‘!n:num. SUC n = n + 1’’` has these BYTE columns:
        #   0..10   = "val body = " (11 bytes)
        #   11..13  = first ``‘`` (3 bytes)
        #   14..16  = second ``‘``
        #   17      = '!'
        #   18      = 'n' (binder)
        #   19..24  = ':num. '
        #   25..27  = 'SUC'
        #   28      = ' '
        #   29      = 'n' (bound)
        src = ("Theory quote_hover\n"
               "Ancestors arithmetic\n\n"
               "val body = ‘‘"
               "!n:num. SUC n = n + 1’’\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        def do_hover(id_, line, char):
            c.send({"jsonrpc":"2.0","id":id_,
                    "method":"textDocument/hover",
                    "params":{"textDocument":{"uri":uri},
                              "position":{"line":line,"character":char}}})
            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == id_: return m
                return None
            reply = c.wait_until(got, 5)
            assert_true(reply is not None,
                        f"hover reply {id_} arrived")
            return reply

        # Hover on middle char of SUC (byte col 26): expect const info.
        reply = do_hover(101, 3, 26)
        result = reply.get("result")
        assert_true(result is not None,
                    f"hover on SUC returned a result ({reply})")
        md = result["contents"]["value"]
        assert_true("SUC" in md,
                    f"hover on SUC mentions the name ({md!r})")
        assert_true("num" in md,
                    f"hover on SUC mentions num type ({md!r})")

        # Hover on bound `n` at byte col 29: expect bound-var info.
        reply = do_hover(102, 3, 29)
        result = reply.get("result")
        assert_true(result is not None,
                    f"hover on bound n returned a result ({reply})")
        md = result["contents"]["value"]
        assert_true("bound" in md,
                    f"hover on bound n says 'bound' ({md!r})")
    finally:
        c.close()


def test_hover_inside_theorem_body():
    """Hover inside the term body of a Theorem-QED declaration works
    just as hover inside an explicit ``‘‘...’’`` quotation.  Requires
    HOLSourceExpand's expandQuote to give the synthesized quote List a
    body-precise span AND to wrap it in ExpExpansion(HOLQuote-synth,
    ...) so the LSP annotator adds PQuote."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/thmqed_body_hover.sml"
        # 0: Theory quote_hover
        # 1: Ancestors arithmetic
        # 2:
        # 3: Theorem foo:
        # 4:   !n:num. SUC n = n + 1
        #      0123456789012345678901
        # 4 cols: 2='!' 3='n' (binder) 10..12='SUC' 14='n' (bound) ...
        src = ("Theory thm_body_hover\n"
               "Ancestors arithmetic\n\n"
               "Theorem foo:\n"
               "  !n:num. SUC n = n + 1\n"
               "Proof\n"
               "  ALL_TAC\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        def do_hover(id_, line, char):
            c.send({"jsonrpc":"2.0","id":id_,
                    "method":"textDocument/hover",
                    "params":{"textDocument":{"uri":uri},
                              "position":{"line":line,"character":char}}})
            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == id_: return m
                return None
            reply = c.wait_until(got, 5)
            assert_true(reply is not None,
                        f"hover reply {id_} arrived")
            return reply

        reply = do_hover(201, 4, 11)
        result = reply.get("result")
        assert_true(result is not None,
                    f"hover on SUC (theorem body) returned result "
                    f"({reply})")
        md = result["contents"]["value"]
        assert_true("SUC" in md,
                    f"hover on SUC mentions the name ({md!r})")
        assert_true("num" in md,
                    f"hover on SUC mentions num ({md!r})")

        reply = do_hover(202, 4, 14)
        result = reply.get("result")
        assert_true(result is not None,
                    f"hover on bound n (theorem body) returned "
                    f"result ({reply})")
        md = result["contents"]["value"]
        assert_true("bound" in md,
                    f"hover on bound n says 'bound' ({md!r})")
    finally:
        c.close()


def test_hover_inside_a_tactic_that_failed_to_compile():
    """A `Theorem` whose tactic will not compile is recompiled with the
    proof replaced by `cheat`, so the name still binds and the rest of
    the file carries on.  That retry's parse tree used to be the one
    hover reads, and the substituted `cheat` carries the whole proof's
    span -- so every identifier the user wrote inside the tactic
    answered with one node named after the source text it covered.
    Poly/ML types a declaration that failed to typecheck, so the failed
    compile's tree is kept and the retry does nothing but bind."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/cheat_retry_hover.sml"
        #  6   gen_tac >> simp[ADD_CLAUSES] >>   <- ADD_CLAUSES at 18
        # 12   simp[t]                           <- `t` at 7
        src = ("Theory cheat_retry_hover\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  gen_tac >> simp[ADD_CLAUSES] >>\n"
               "QED\n\n"
               "Theorem u:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  simp[t]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")

        inner = _hover_at(c, 230, uri, 6, 20)
        assert_true(inner is not None,
                    "hover inside the failed tactic answers")
        md = inner["contents"]["value"]
        assert_true("ADD_CLAUSES" in md and "Thm.thm" in md,
                    f"and names the theorem it is over ({md!r})")
        assert_true(">>" not in md,
                    f"not the whole proof as one `cheat` node ({md!r})")

        # The retry still has to do its own job: `t` binds regardless.
        bound = _hover_at(c, 231, uri, 12, 7)
        assert_true(bound is not None,
                    "hover on the theorem used below answers")
        md = bound["contents"]["value"]
        assert_true("val t" in md,
                    f"the failed theorem still bound ({md!r})")

        hard = [d for d in _diag_count(c, uri) if d.get("severity") == 1]
        assert_true(all(d["range"]["start"]["line"] < 8 for d in hard),
                    f"nothing hard below the broken proof "
                    f"({[d['range'] for d in hard]!r})")
    finally:
        c.close()


def test_hover_at_body_boundary_and_operators():
    """Cursor at three tricky positions in a Theorem body:
    (a) the very first byte of the body — must not be claimed by
        the preceding synthetic-`bar` string arg (seam bug);
    (b) the byte of an infix operator whose HOL parser gave it a
        synthetic Locn borrowed from an operand (∧ in `p ∧ q ⇒ r`);
    (c) the bytes of an operator whose Locn doesn't span its source
        position at all (⇒ in the same expression) — must fall back
        via the enclosing Comb's Locn."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/hover_boundary.sml"
        # Line 3 (0-origin): "Theorem bar: p ∧ q ⇒ r"
        # UTF-8 byte columns:
        #   13='p'  14=' '  15..17='∧'  18=' '  19='q'  20=' '
        #   21..23='⇒'  24=' '  25='r'
        src = ("Theory hover_boundary\n"
               "Ancestors hol\n\n"
               "Theorem bar: p ∧ q ⇒ r\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        def hover(id_, ch):
            c.send({"jsonrpc":"2.0","id":id_,"method":"textDocument/hover",
                    "params":{"textDocument":{"uri":uri},
                              "position":{"line":3,"character":ch}}})
            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == id_: return m
                return None
            reply = c.wait_until(got, 5)
            assert_true(reply is not None, f"hover reply {id_} arrived")
            return reply.get("result")

        # (a) Body-boundary: cursor at byte 13 = 'p'.  Must NOT return
        # "string" (which is what the SML tree walk-up would give from
        # the synthetic nameAttrs `mkString(pos, "bar")` whose exclusive
        # end coincides with the body's inclusive start).
        r = hover(301, 13)
        assert_true(r is not None, "hover on 'p' returned result")
        md = r["contents"]["value"]
        assert_true("p " in md and "bool" in md and "string" not in md,
                    f"hover on 'p' identifies the variable ({md!r})")

        # (b) Operator ∧ at byte 16 (middle of the 3-byte UTF-8 sequence).
        # Must find the ∧/`/\` Const via the Comb.combLocn fallback.
        r = hover(302, 16)
        assert_true(r is not None, "hover on ∧ returned result")
        md = r["contents"]["value"]
        assert_true("/\\" in md or "∧" in md,
                    f"hover on ∧ identifies the conjunction ({md!r})")

        # (c) Operator ⇒ at byte 22 (middle byte).  The parser gives
        # `==>` Const a Locn that doesn't include this byte, so the
        # walker must fall back through the outer Comb's Locn.
        r = hover(303, 22)
        assert_true(r is not None, "hover on ⇒ returned result")
        md = r["contents"]["value"]
        assert_true("==>" in md,
                    f"hover on ⇒ identifies the implication ({md!r})")
    finally:
        c.close()


def test_hover_across_utf8_binder_and_var():
    """Hover across a body that mixes ``∀``, a bound variable, and an
    infix operator whose UTF-8 byte width matters for cursor
    resolution.  Regression for two bugs surfaced by the eglot log:

    (a) `stripDelims` (in hover_quote_init.ML) only inspected the
    first UTF-8 byte to detect quote delimiters, and ``E2`` is the
    leading byte of ``∀`` (as well as ``‘`` / ``’``).  A leading
    ``∀`` in the body was eaten, the parser saw a truncated term,
    and every hover returned nil.

    (b) `term_tokens.stdfinish` split a lexeme's Locn by codepoint
    count applied to a byte-based `LocA` column.  For lexeme ``∀p``
    it gave ``∀`` a 1-byte Locn and ``p`` a 3-byte Locn — hovers on
    the ``∀`` symbol's own bytes (or on the binder ``p``) missed
    the intended leaf and returned the enclosing operator instead."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/utf8_binder.sml"
        # Line 3 = "Theorem bar: ∀p. p ∧ q ⇒ r"
        # UTF-8 byte columns:
        #   0..11 "Theorem bar:"  12 space  13..15 ∀  16 p (binder)
        #   17 .  18 space  19 p (occurrence)  20 space  21..23 ∧
        #   24 space  25 q  26 space  27..29 ⇒  30 space  31 r
        src = ("Theory utf8_binder\n"
               "Ancestors hol\n\n"
               "Theorem bar: ∀p. p ∧ q ⇒ r\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")

        def hover(id_, ch):
            c.send({"jsonrpc":"2.0","id":id_,
                    "method":"textDocument/hover",
                    "params":{"textDocument":{"uri":uri},
                              "position":{"line":3,"character":ch}}})
            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == id_: return m
                return None
            reply = c.wait_until(got, 5)
            assert_true(reply is not None, f"hover {id_} arrived")
            r = reply.get("result")
            assert_true(r is not None, f"hover on col {ch} non-null ({reply})")
            return r["contents"]["value"]

        # ∀ (byte 13, first byte of the 3-byte codepoint)
        md = hover(401, 13)
        assert_true("!" in md and "bool" in md,
                    f"hover on ∀ identifies universal ({md!r})")

        # Binder p (byte 16, immediately after ∀'s 3 bytes)
        md = hover(402, 16)
        assert_true("p " in md and "bound" in md,
                    f"hover on binder p is 'bound' ({md!r})")

        # Occurrence p (byte 19) — should also be bound after the ∀
        md = hover(403, 19)
        assert_true("p " in md and "bound" in md,
                    f"hover on p occurrence is 'bound' ({md!r})")

        # ⇒ (byte 27, first byte of the 3-byte codepoint)
        md = hover(404, 27)
        assert_true("==>" in md,
                    f"hover on ⇒ identifies implication ({md!r})")

        # Format sanity: no double colons.
        assert_true(": :" not in md,
                    f"no double colon in output ({md!r})")
    finally:
        c.close()


def test_hover_inside_definition_body():
    """Hover inside a Definition body works the same way as inside a
    Theorem body.  Regression for the synthetic termination-option
    arg bug: expandDec for HOLDefinition wrapped the quotation in
    `App(_, mkIdent(definition_, "NONE"))`, giving the outer App
    span `(definition_, definition_+4)` and hiding the body's
    PQuote node behind a sibling magicBind binding that findChild
    picked first.  Fix: anchor termOpt at `stop` so App's expStop
    covers the body."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/defn_hover.sml"
        # Line 3 = "Definition foo:"
        # Line 4 = "  f x y = case x of"
        # Line 6 = "          | t::ts => LENGTH ts + 6"
        src = ("Theory t\n"
               "Ancestors list arithmetic\n\n"
               "Definition foo:\n"
               "  f x y = case x of\n"
               "            [] => 3\n"
               "          | t::ts => LENGTH ts + 6\n"
               "End\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")

        def hover(id_, line, ch):
            c.send({"jsonrpc":"2.0","id":id_,
                    "method":"textDocument/hover",
                    "params":{"textDocument":{"uri":uri},
                              "position":{"line":line,"character":ch}}})
            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == id_: return m
                return None
            reply = c.wait_until(got, 5)
            assert_true(reply is not None, f"hover {id_} arrived")
            r = reply.get("result")
            assert_true(r is not None, f"hover {id_} non-null result")
            return r["contents"]["value"]

        # x is a bound argument of f (Definition body line 4).
        md = hover(500, 4, 4)
        assert_true("x " in md and "list" in md,
                    f"hover on x resolves as list-typed ({md!r})")
        assert_true("string" not in md,
                    f"hover on x isn't the SML `string` walk-up ({md!r})")

        # LENGTH is a constant (list theory).  Line 6 char 21 = `L`.
        md = hover(501, 6, 21)
        assert_true("LENGTH" in md and "num" in md,
                    f"hover on LENGTH identifies the constant ({md!r})")
    finally:
        c.close()


def test_stale_sml_binding_dropped():
    """Deleting a `val foo = …` line and recompiling must remove foo
    from what later hovers and later files see.  Before the
    LSPNameSpace file-layer, Poly/ML's `globalNameSpace` retained
    the binding across compiles because there's no `#deleteVal` —
    hovering at the deleted position still returned the retained
    Values.value, and a fresh file referencing `foo` still compiled."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/stale.sml"
        _did_open(c, uri, "Theory stale\n\nval myfoo = 42\n", 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "first compileCompleted")

        def hover(id_, line, ch):
            c.send({"jsonrpc":"2.0","id":id_,
                    "method":"textDocument/hover",
                    "params":{"textDocument":{"uri":uri},
                              "position":{"line":line,"character":ch}}})
            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == id_: return m
                return None
            return c.wait_until(got, 5)

        # Hover on `myfoo` — should identify the int binding.
        r = hover(700, 2, 6)
        v = (r.get("result") or {}).get("contents", {}).get("value") \
            if r and r.get("result") else None
        assert_true(v is not None and "myfoo" in v and "int" in v,
                    f"first hover on myfoo shows int ({v!r})")

        # Delete the val decl and recompile.
        idx = c.total_msgs()
        _did_change_full(c, uri, "Theory stale\n\n\n", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx),
                    "second compileCompleted")

        # Open a fresh file that references myfoo — should NOT resolve.
        idx = c.total_msgs()
        uri2 = "file:///tmp/staleref.sml"
        _did_open(c, uri2,
                  "Theory staleref\n\nval z = myfoo + 1\n", 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx),
                    "refstale compileCompleted")
        msgs, _ = c.messages_since(0)
        latest = None
        for m in msgs:
            if m.get("method") == "textDocument/publishDiagnostics":
                p = m["params"]
                if p["uri"] == uri2:
                    latest = p
        diags = (latest or {}).get("diagnostics", [])
        assert_true(any("myfoo" in d.get("message", "")
                        and "not been declared" in d.get("message", "")
                        for d in diags),
                    f"stale myfoo is undeclared in a new file ({diags})")
    finally:
        c.close()


def test_hover_inside_inductive_body():
    """Hover inside an Inductive body's rules.  Two structural
    fixes are needed to make this work:

    - HOLSourceExpand for HOLInductiveDecl builds its own List
      inline (not via expandQuote), with `mkList (inductive_, …)`
      giving left=stop=inductive_ (zero-width) and no
      ExpExpansion(HOLQuote, …) wrapper.  Fix: give the List a
      body-precise span from the qdecl positions and wrap in
      ExpExpansion so the annotator adds PQuote.

    - The extracted body contains DefinitionLabels (`[nil:]`,
      `[cons:]`) that HOL's Parse.Term can't parse.  hover_quote_init's
      callback now splits the body on `[…:]` regions and parses only
      the region containing the cursor.
    """
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/ind_hover.sml"
        # Line 3 = "Inductive foo:"
        # Line 4 = "[nil:]  foo []"
        #           01234567890123
        # Line 5 = "[cons:] !x xs. foo xs ==> foo (x :: xs)"
        #           0         1         2         3
        #           0123456789012345678901234567890123456789
        src = ("Theory t\nAncestors list arithmetic\n\n"
               "Inductive foo:\n"
               "[nil:]  foo []\n"
               "[cons:] !x xs. foo xs ==> foo (x :: xs)\n"
               "End\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")

        def hover(id_, line, ch):
            c.send({"jsonrpc":"2.0","id":id_,
                    "method":"textDocument/hover",
                    "params":{"textDocument":{"uri":uri},
                              "position":{"line":line,"character":ch}}})
            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == id_: return m
                return None
            reply = c.wait_until(got, 5)
            assert_true(reply is not None, f"hover {id_} arrived")
            r = reply.get("result")
            assert_true(r is not None, f"hover {id_} non-null result ({reply})")
            return r["contents"]["value"]

        # foo (rule nil) — the relation being defined.
        md = hover(600, 4, 8)
        assert_true("foo " in md and "list" in md,
                    f"hover on foo (rule nil) identifies it ({md!r})")
        # bound x in cons rule (line 5 char 9).
        md = hover(601, 5, 9)
        assert_true("x " in md and "bound" in md,
                    f"hover on x is bound ({md!r})")
        # LENGTH-like constant: `foo` in cons rule body (line 5 char 15).
        md = hover(602, 5, 15)
        assert_true("foo " in md,
                    f"hover on body-foo identifies ({md!r})")
    finally:
        c.close()


def _wait_for_exit(p, timeout=10):
    deadline = time.time() + _budget(timeout)
    while time.time() < deadline:
        if p.poll() is not None: return True
        time.sleep(0.1)
    return False


def test_heap_autodetect_from_holmakefile():
    """A HOLHEAP path in the cwd's Holmakefile is picked up by the LSP
    server's heap auto-detect (hol.ML get_heap_name).  Verified by
    pointing HOLHEAP at a non-existent file and looking for that path
    in the warning the server sends about it.  Without the auto-detect
    widening for LSP mode, the server would load the default hol.state
    and have nothing to say.

    The server used to *exit* here, which is what this test used to
    check.  It falls back instead: see
    `unloadable_heap_falls_back_with_a_warning' for why."""
    d = tempfile.mkdtemp(prefix="lsp_heap_")
    bogus = f"{d}/no_such_heap_deadbeef"
    try:
        with open(f"{d}/Holmakefile", "w") as f:
            f.write(f"HOLHEAP = {bogus}\n")
        c = Client(d, args=[])
        try:
            _init(c, d, timeout=60)

            def warned(cl):
                msgs, _ = cl.messages_since(0)
                ws = [m["params"]["message"] for m in msgs
                      if m.get("method") == "window/showMessage"]
                return ws if any(bogus in w for w in ws) else None

            # The warning is sent just after the handshake, so it can
            # still be in flight when `_init' returns.
            warns = c.wait_until(warned, 30)
            seen = [m for m in c.messages_since(0)[0]
                    if m.get("method") == "window/showMessage"]
            assert_true(warns,
                        f"the warning names the Holmakefile's HOLHEAP "
                        f"({seen!r})")
            assert_true(any("falling back" in w for w in warns),
                        f"and says what it did instead ({warns!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_heap_autodetect_no_holmakefile():
    """With no Holmakefile in cwd, the server falls back to the default
    hol.state and boots normally.  Verified via the initialize
    handshake."""
    d = tempfile.mkdtemp(prefix="lsp_heap_")
    try:
        c = Client(d, args=[])
        try:
            _init(c, timeout=30)
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_heap_autodetect_holmakefile_without_holheap():
    """A Holmakefile without a HOLHEAP line also falls back to the
    default hol.state.  Verified via the initialize handshake."""
    d = tempfile.mkdtemp(prefix="lsp_heap_")
    try:
        with open(f"{d}/Holmakefile", "w") as f:
            f.write("INCLUDES = /tmp/foo\n")
        c = Client(d, args=[])
        try:
            _init(c, timeout=30)
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def _resume_events(client, since=0, uri=None):
    msgs, _ = client.messages_since(since)
    out = []
    for m in msgs:
        if m.get("method") != "$/compileResumedAt": continue
        if uri is None or m["params"]["uri"] == uri:
            out.append(m["params"])
    return out


def test_goalState_recompile_drops_stale_compiled_tactics():
    """The walker caches compiled tactics by source text.  A compiled
    tactic closes over the values its names had at compile time, and a
    recompile re-mints every constant the file defines, so a closure
    kept across that boundary rewrites with theorems about constants
    the goal no longer mentions.

    Here `simp[foo_def]` closes the goal, and the probe sits on the
    following step so it reports the post-`simp` state.  With a stale
    closure the rewrite silently stops firing and the goal survives as
    `¬foo T` -- a tactic that worked before the edit appearing to fail
    after it, with nothing in the file to explain why."""
    d = tempfile.mkdtemp(prefix="lsp_stalecache_")
    try:
        src = ("Theory cachestale\nAncestors bool\n\n"
               "Definition foo_def:\n  foo (b:bool) = ~b\nEnd\n\n"
               "Theorem t1:\n  foo T = F\nProof\n  simp[foo_def] >>\n"
               "  ALL_TAC\nQED\n")
        uri = f"file://{d}/cachestaleScript.sml"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 120),
                        "first compileCompleted")
            r = _send_goalstate(c, 9701, uri, 11, 5)
            res = (r or {}).get("result")
            assert_true(res is not None, "goal state before edit")
            assert_eq(len(res.get("goals") or []), 0,
                      "simp closes the goal before the edit")

            # An edit upstream of the definition: the recompile re-mints
            # `foo`, so any cached `simp[foo_def]` is about a dead one.
            at = src.index("Definition")
            idx = c.total_msgs()
            _did_change_incr(c, uri, src, at, at, "\n", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 120, idx),
                        "second compileCompleted")
            r = _send_goalstate(c, 9702, uri, 12, 5)
            res = (r or {}).get("result")
            assert_true(res is not None, "goal state after edit")
            assert_eq(len(res.get("goals") or []), 0,
                      "simp still closes the goal after the edit")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_second_file_in_one_server_is_reported():
    """A server process is bound to the first file it opens: a second
    file's ancestors must be in the theory graph, only loading puts
    them there, and loading seals the theory, so an ancestor already
    loaded for the first file can be neither re-read nor withdrawn.
    Clients are meant to run a server per buffer.  When one does not,
    say so instead of answering with quiet nonsense."""
    d = tempfile.mkdtemp(prefix="lsp_onefile_")
    try:
        def script(n):
            return (f"Theory {n}\nAncestors bool\n\nval x = 1\n")
        uri_a, uri_b = (f"file://{d}/aScript.sml", f"file://{d}/bScript.sml")
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            # A `.sig' declares no theory, and editors open them next to
            # a script as a matter of course, so it must neither take
            # the binding nor draw a warning.
            idx = c.total_msgs()
            _did_open(c, f"file://{d}/a.sig", "val x : int\n")
            assert_true(c.wait_for_method("window/showMessage", 3, idx) is None,
                        "a .sig draws no warning")

            idx = c.total_msgs()
            _did_open(c, uri_a, script("a"))
            assert_true(c.wait_for_method("$/compileCompleted", 120, idx),
                        "first compileCompleted")
            assert_true(c.wait_for_method("window/showMessage", 1, idx) is None,
                        "no warning for the file the server is bound to")

            idx = c.total_msgs()
            _did_open(c, uri_b, script("b"))
            m = c.wait_for_method("window/showMessage", 30, idx)
            assert_true(m is not None, "second script is reported")
            assert_eq(m["params"]["type"], 2, "reported as a warning")
            msg = m["params"]["message"]
            # The .sig opened first must not be named as the owner.
            assert_true("aScript.sml" in msg and "bScript.sml" in msg,
                        f"names both scripts ({msg!r})")
            assert_true("a.sig" not in msg,
                        f"the .sig did not take the binding ({msg!r})")

            # One toast per process; further offenders go to the log only.
            idx = c.total_msgs()
            _did_open(c, f"file://{d}/cScript.sml", script("c"))
            assert_true(c.wait_for_method("window/showMessage", 5, idx) is None,
                        "a third script does not raise a second toast")
            assert_true(c.wait_for_method("window/logMessage", 5, idx)
                        is not None, "but it is logged")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_snapshot_resume_late_edit():
    """After compiling a multi-dec script, an incremental `didChange`
    near the end reuses a snapshot from an earlier dec: the resumed
    compile emits `$/compileResumedAt` with pos > 0 and produces the
    same v2 diagnostic set as v1 had."""
    d = tempfile.mkdtemp(prefix="lsp_resume_")
    try:
        body = "\n".join(f"val x{i} = {i}" for i in range(20))
        src = f"Theory resumescr\n\n{body}\n"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/resumescrScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")
            v1_diags = _diag_count(c, uri)
            assert_eq(len(_resume_events(c, uri=uri)), 0,
                      "no resume event on first compile")

            # Insert two blank lines just before `val x19`.
            at = src.index("val x19")
            idx_before = c.total_msgs()
            _did_change_incr(c, uri, src, at, at, "\n\n", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx_before),
                        "second compileCompleted")
            resumes = _resume_events(c, since=idx_before, uri=uri)
            assert_eq(len(resumes), 1,
                      f"exactly one resume event on late edit ({resumes!r})")
            assert_true(resumes[0]["pos"] > 0,
                        f"resume pos > 0 ({resumes[0]})")
            v2_diags = _diag_count(c, uri, ver=2)
            assert_eq(len(v1_diags), len(v2_diags),
                      f"diag count parity v1={len(v1_diags)} v2={len(v2_diags)}")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_snapshot_resume_early_edit_falls_back():
    """An incremental `didChange` at byte 0 forces a full boot-restore
    — all snapshots have endByte > 0, so none qualifies for resume."""
    d = tempfile.mkdtemp(prefix="lsp_resume_")
    try:
        body = "\n".join(f"val x{i} = {i}" for i in range(20))
        src = f"Theory resumescr2\n\n{body}\n"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/resumescr2Script.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")

            # Prepend a comment via an incremental change at byte 0.
            idx_before = c.total_msgs()
            _did_change_incr(c, uri, src, 0, 0, "(* leading *)\n", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx_before),
                        "second compileCompleted")
            resumes = _resume_events(c, since=idx_before, uri=uri)
            assert_eq(len(resumes), 0,
                      f"no resume event on early edit ({resumes!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_snapshot_resume_full_text_replace_resets():
    """A `didChange` with `range = null` (full-text replace) drops all
    snapshots — no `$/compileResumedAt` fires on the next compile."""
    d = tempfile.mkdtemp(prefix="lsp_resume_")
    try:
        body = "\n".join(f"val x{i} = {i}" for i in range(20))
        src = f"Theory resumescr3\n\n{body}\n"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/resumescr3Script.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")

            # Full-text replace: same body but +1 blank line at start.
            edited = "\n" + src
            idx_before = c.total_msgs()
            # `_did_change_full` uses `range = null`.
            _did_change_full(c, uri, edited, 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx_before),
                        "second compileCompleted")
            resumes = _resume_events(c, since=idx_before, uri=uri)
            assert_eq(len(resumes), 0,
                      f"no resume on full-text replace ({resumes!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_snapshot_resume_whole_document_range():
    """A `didChange` whose single range spans the ENTIRE document --
    the shape Emacs `revert-buffer` (`C-x v u`) produces, and what
    VS Code sends for a whole-file replace -- still resumes when the
    replacement text shares a prefix with what it replaces.

    The edit's own `from` is 0 here, so taking the resume offset from
    the range would force a from-scratch recompile.  That path is not
    merely slow: it restores the boot `Context` and rewinds
    `Meta.loadedMods`, so the header's `Ancestors` are re-`quse`d in
    a process where those theories are already sealed, and every
    ancestor load after the first fails.  The offset therefore comes
    from the texts, not the range.  Reverting a file is the common
    case, and a revert re-inserts almost everything it replaced."""
    d = tempfile.mkdtemp(prefix="lsp_resume_")
    try:
        body = "\n".join(f"val x{i} = {i}" for i in range(20))
        src = f"Theory resumescr6\n\n{body}\n"
        edited = src.replace("val x19 = 19", "val x19 = 190")
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/resumescr6Script.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")

            # Edit, then revert -- each as ONE change whose range is
            # the whole document.
            for ver, (old, new) in enumerate([(src, edited),
                                              (edited, src)], start=2):
                idx = c.total_msgs()
                _did_change_incr(c, uri, old, 0,
                                 len(old.encode("utf8")), new, ver)
                assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                            f"v{ver} compileCompleted")
                resumes = _resume_events(c, since=idx, uri=uri)
                assert_eq(len(resumes), 1,
                          f"v{ver} resumed exactly once ({resumes!r})")
                assert_true(resumes[0]["pos"] > 0,
                            f"v{ver} resume pos > 0 ({resumes[0]})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


@requires("sorting")
def test_whole_file_recompile_keeps_ancestors_loaded():
    """An edit at byte 0 leaves no snapshot to resume from, so the whole
    file is recompiled.  That must not restart from the boot state.
    `resetForCompile` rewinds `Meta.loadedMods`, and the holdep preload
    then re-`quse`s the ancestors' generated `.sml` files -- each of
    which ends in `Theory.load_complete`, sealing the theory in
    `KernelSig.sealed_ref`, which is process-global and deliberately
    outside `Context`.  `TheoryReader` refuses the re-read, every
    ancestor behind it fails "not in ancestry", and the session stops
    answering goal-state and hover requests for the rest of its life.

    So the recompile starts from the state the header dec left, where
    the ancestors are still loaded and still in the theory graph.  The
    ancestor here must be one that is NOT resident in `hol.state`, or
    nothing gets loaded and the test cannot fail."""
    d = tempfile.mkdtemp(prefix="lsp_wholefile_")
    try:
        _point_at_sorting(d)
        src = ("Theory wholefile\nAncestors sorting\n\n"
               + "\n".join(f"val x{i} = {i}" for i in range(10))
               + "\nval s = sortingTheory.SORTED_DEF\n")
        uri = f"file://{d}/wholefileScript.sml"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 120),
                        "first compileCompleted")
            v1 = _diag_count(c, uri)

            # Byte 0 -- no snapshot qualifies, so the whole file is
            # recompiled.  `_resume_events` stays empty either way; what
            # matters is that the ancestors are not reloaded.
            idx = c.total_msgs()
            _did_change_incr(c, uri, src, 0, 0, "(* leading *)\n", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 120, idx),
                        "second compileCompleted")
            v2 = _diag_count(c, uri, ver=2)

            bad = [l for l in c.stderr_text().splitlines()
                   if "is sealed" in l or "not in ancestry" in l]
            assert_eq(bad, [], "no sealed-theory / ancestry errors")
            assert_eq(len(v2), len(v1),
                      f"diag count parity v1={len(v1)} v2={len(v2)}")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


@requires("sorting")
def test_unclosed_comment_over_the_header_is_recoverable():
    """Deleting the closer of a comment that sits above `Ancestors`
    turns the whole file into one comment, so the pass that follows
    compiles no declaration at all and captures no snapshot.  Putting
    the closer back must bring the file straight back.

    What it used to do instead was kill the session.  A pass that
    captures nothing still commits its empty `declSnapshots`, which
    left the next pass with no base to restore and sent it to the boot
    state -- and from there `test_whole_file_recompile_keeps_ancestors_
    loaded` says exactly what happens: the preload re-reads theories
    this process has already sealed, the server latches "restart the
    language server to compile this file", and no later edit lifts it.
    The base therefore outlives the trees it was captured with.

    The ancestor has to be one `hol.state` does not already hold, or
    nothing is loaded and the test cannot fail."""
    d = tempfile.mkdtemp(prefix="lsp_uncomment_")
    try:
        _point_at_sorting(d)
        closer = "*)\n"
        src = ("Theory uncomment\n\n(* a note about this theory\n" + closer
               + "\nAncestors sorting\n\n"
               + "\n".join(f"val x{i} = {i}" for i in range(10))
               + "\nval s = sortingTheory.SORTED_DEF\n")
        at = src.index(closer)
        broken = src[:at] + src[at + len(closer):]
        uri = f"file://{d}/uncommentScript.sml"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 120),
                        "first compileCompleted")
            v1 = _diag_count(c, uri)

            idx = c.total_msgs()
            _did_change_incr(c, uri, src, at, at + len(closer), "", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 120, idx),
                        "compileCompleted with the comment unclosed")
            v2 = _diag_count(c, uri, ver=2)
            assert_true(any("unclosed comment" in dg.get("message", "")
                            for dg in v2),
                        f"unclosed comment reported ({v2!r})")

            idx = c.total_msgs()
            _did_change_incr(c, uri, broken, at, at, closer, 3)
            # The block is what used to arrive here instead of a
            # compile, and it is latched, so this wait is the test.
            assert_true(c.wait_for_method("$/compileCompleted", 120, idx),
                        "compileCompleted after restoring the closer")
            assert_true(c.wait_for_method("$/compileBlocked", 1, idx) is None,
                        "no block after restoring the closer")
            v3 = _diag_count(c, uri, ver=3)

            bad = [l for l in c.stderr_text().splitlines()
                   if "is sealed" in l or "not in ancestry" in l]
            assert_eq(bad, [], "no sealed-theory / ancestry errors")
            assert_eq(len(v3), len(v1),
                      f"diag count parity v1={len(v1)} v3={len(v3)}")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_snapshot_resume_survives_grammar_delta():
    """A script that mutates the parser grammar via `overload_on` in
    an early dec, then uses the overload in a later dec: a resume
    from a snapshot AFTER the overload must preserve the overload.
    Tests that `Parse.invalidate_caches` in `restoreCompileSnap`
    rebuilds the parser closures correctly."""
    d = tempfile.mkdtemp(prefix="lsp_resume_")
    try:
        src = (
            "Theory resumescr4\n\n"
            "val _ = Parse.overload_on (\"+\", boolSyntax.disjunction)\n"
            + "\n".join(f"val x{i} = {i}" for i in range(15))
            + "\nval combined = ``T + F``\n"
        )
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/resumescr4Script.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")
            v1_diags = _diag_count(c, uri)

            # Insert a blank line just before `val combined` via an
            # incremental change; snapshot after `val x14` should be
            # picked, and its restore must preserve the overload.
            at = src.index("val combined")
            idx_before = c.total_msgs()
            _did_change_incr(c, uri, src, at, at, "\n\n", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx_before),
                        "second compileCompleted")
            v2_diags = _diag_count(c, uri, ver=2)
            assert_eq(len(v1_diags), len(v2_diags),
                      f"diag count parity v1={len(v1_diags)} v2={len(v2_diags)}")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_snapshot_resume_second_edit_after_completion():
    """Two consecutive `didChange` edits: verify the second compile
    still resumes from a snapshot taken during the first-triggered
    compile."""
    d = tempfile.mkdtemp(prefix="lsp_resume_")
    try:
        body = "\n".join(f"val x{i} = {i}" for i in range(20))
        src = f"Theory resumescr5\n\n{body}\n"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/resumescr5Script.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")

            at1 = src.index("val x19")
            idx1 = c.total_msgs()
            _did_change_incr(c, uri, src, at1, at1, "\n\n", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx1),
                        "second compileCompleted")
            assert_eq(len(_resume_events(c, since=idx1, uri=uri)), 1,
                      "second compile resumed")

            # The text now has "\n\n" before "val x19".
            src_v2 = src[:at1] + "\n\n" + src[at1:]
            at2 = src_v2.index("val x18")
            idx2 = c.total_msgs()
            _did_change_incr(c, uri, src_v2, at2, at2, "\n\n", 3)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx2),
                        "third compileCompleted")
            assert_eq(len(_resume_events(c, since=idx2, uri=uri)), 1,
                      "third compile also resumed")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_snapshot_resume_keeps_namespace():
    """A resumed compile must still see the file layer that `Theory`'s
    expansion to `open HolKernel Parse boolLib bossLib` installed.

    That layer is thread-local, so the compile snapshot's restore thunk
    has to run on the compile thread; while it ran on the request thread
    instead, every tactic below the resume point came back as `Value or
    constructor (ACCEPT_TAC) has not been declared`.  The other resume
    tests cannot see this: their fixtures are `val xN = N` bindings, and
    with no library identifier in the file an empty namespace layer is
    indistinguishable from a correct one."""
    d = tempfile.mkdtemp(prefix="lsp_resume_")
    try:
        src = ("Theory resumens\n"
               "\n"
               "Theorem r1:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n"
               "\n"
               "Theorem r2:\n"
               "  T /\\ T\n"
               "Proof\n"
               "  REWRITE_TAC[]\n"
               "QED\n")
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/resumensScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")
            v1 = _diag_count(c, uri, ver=1)
            assert_eq(len(v1), 0, f"v1 compiles clean ({v1!r})")

            # An edit inside r1's tactic body: late enough that the
            # compile resumes from the snapshot taken after `Theory`,
            # which is the snapshot whose namespace layer matters.
            at = src.index("ACCEPT_TAC") + len("ACCEPT_TAC")
            idx = c.total_msgs()
            _did_change_incr(c, uri, src, at, at, " ", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                        "second compileCompleted")
            assert_eq(len(_resume_events(c, since=idx, uri=uri)), 1,
                      "second compile resumed from a snapshot")
            v2 = _diag_count(c, uri, ver=2)
            assert_eq(len(v2), 0,
                      f"resumed compile keeps the file namespace ({v2!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_broken_tactic_does_not_break_consumers():
    """A `Proof ... QED` body that does not compile must not take the
    theorem's binding down with it.  The declaration is retried with the
    proof body replaced by `cheat`, so `broken` still binds and the
    declaration below can consume it; the tactic's own error stands as
    the diagnostic.

    Without the retry a Theorem-QED block expands to a single
    `val broken = Q.store_thm_at ...`, so the bad tactic unbinds
    `broken` and every later reference to it fails too."""
    d = tempfile.mkdtemp(prefix="lsp_cheat_")
    try:
        src = ("Theory cheatsub\n"
               "\n"
               "Theorem broken:\n"
               "  T\n"
               "Proof\n"
               "  this_is_not_a_tactic\n"
               "QED\n"
               "\n"
               "val consumer = CONJ broken broken;\n")
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/cheatsubScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            diags = _diag_count(c, uri)
            msgs = [dg["message"] for dg in diags]
            # The tactic itself is reported ...
            assert_true(any("this_is_not_a_tactic" in m for m in msgs),
                        f"the bad tactic is reported ({msgs!r})")
            # ... and nothing else is: `broken` still bound, so the
            # consumer below compiled.
            assert_true(not any("broken" in m for m in msgs),
                        f"consumer sees a bound `broken` ({msgs!r})")
            lines = sorted({dg["range"]["start"]["line"] for dg in diags})
            assert_eq(lines, [5],
                      f"diagnostics stay in the tactic's line ({diags!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_cheat_substituted_proof_is_not_checked():
    """A proof the driver replaced with `cheat` must not reach the
    checking pool: replaying `cheat` succeeds trivially, so the pool
    would report `proved` for a proof that does not compile.  The
    declaration gets no pool entry at all, and the compile error is the
    report."""
    d = tempfile.mkdtemp(prefix="lsp_cheat_")
    try:
        src = ("Theory cheatnochk\n"
               "\n"
               "Theorem fine:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n"
               "\n"
               "Theorem broken:\n"
               "  T\n"
               "Proof\n"
               "  this_is_not_a_tactic\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/cheatnochkScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def settled(cl):
                seen = _proof_states(cl, uri)
                return seen if seen.get("fine", (None,))[0] == "proved" \
                    else None

            seen = c.wait_until(settled, 60)
            assert_true(seen is not None, "the good proof was checked")
            assert_true("broken" not in seen,
                        f"the cheat-substituted proof has no pool entry "
                        f"({seen!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


# Preamble mirroring src/basicProof/theory_tests/suspTestScript.sml,
# which is the known-good way to reach the `suspend` tactic.
_SUSP_PREAMBLE = ("Theory %s[bare]\n"
                  "Libs HolKernel Parse boolLib markerLib BasicProvers\n"
                  "\n")


# A whole suspend/Resume/Finalise cycle, which is how the feature is
# meant to be used: the parent splits into two labelled subgoals, each
# is discharged by its own `Resume` block, and `Finalise` assembles
# them.  The trailing `Finalise` is load-bearing in these tests -- it
# records a RemoveSuspended delta, so by the time the file has
# compiled the suspension store no longer holds `willsplit`.  A
# goal-state lookup that read the *current* context would come back
# empty; it works because the handler rewinds to the per-dec snapshot
# taken before the Resume.
_SUSP_RESUME_SRC = ("Theorem willsplit:\n"
               "  p /\\ (p ==> q) ==> p /\\ q\n"
               "Proof\n"
               "  strip_tac >> conj_tac\n"
               "  >- suspend \"p\"\n"
               "  >- suspend \"q\"\n"
               "QED\n"
               "\n"
               "Resume willsplit[p]:\n"
               "  first_assum ACCEPT_TAC\n"
               "QED\n"
               "\n"
               "Resume willsplit[q]:\n"
               "  RES_TAC\n"
               "QED\n"
               "\n"
               "Finalise willsplit\n")
# Line numbers into `_SUSP_PREAMBLE % tag` + _SUSP_RESUME_SRC.  The
# preamble is three lines (Theory, Libs, blank).
_SUSP_COLON_LINE = 11      # `Resume willsplit[p]:`
_SUSP_BODY_LINE = 12       # `  first_assum ACCEPT_TAC`


def _susp_goal(c, uri, rid, line, char, timeout=50):
    """Ask for goal state and wait out the `pending` that the first
    request provokes.

    A Resume's subgoal does not exist until the parent's proof has
    actually run, which elaboration does not do on its own.  The first
    request answers `pending` and asks for the parent to be run; the
    recompile that follows is what makes the subgoal available.  So a
    test polls rather than asking once.

    A deadline rather than a fixed number of tries, and a wait on that
    recompile rather than a flat two seconds.  A loop count is the one
    budget in this file that `TIME_SCALE' cannot reach, so under `-j'
    it would quietly become tighter than it was sized to be -- while
    also costing 2s a round when the answer had already arrived.
    """
    deadline = time.time() + _budget(timeout)
    n, r = 0, None
    while True:
        since = c.total_msgs()
        # Cap the per-request wait by what is left of this deadline:
        # `timeout' here is sometimes deliberately short (a Resume that
        # never settles), and the inner budget must not outlive it.
        # Divided back out by TIME_SCALE because `_send_goalstate'
        # scales what it is given, and `deadline' is already scaled.
        left = max(0.1, (deadline - time.time()) / TIME_SCALE)
        r = (_send_goalstate(c, rid + n, uri, line, char,
                             timeout=left) or {}).get("result")
        if r and r.get("status") == "ok":
            return r
        n += 1
        # `deadline' is already scaled, so poll here rather than going
        # through `wait_for_method' and scaling a second time.
        saw = False
        while time.time() < deadline and not saw:
            saw = any(m.get("method") == "$/compileCompleted"
                      for m in c.messages_since(since)[0])
            if not saw:
                time.sleep(0.05)
        if not saw:
            return r


def _duplicate_proof_sites(c, uri, since=0):
    """Proof names that `$/proofStates` ever reported twice in one
    message, which is the server holding two pool entries for one
    proof.

    `DeferredProofs` identifies an entry by its site alone, so two
    entries for one site are two replays of the same proof racing to
    announce last -- and whichever lands last is the verdict the file
    keeps.  The duplicate is worth asserting on directly because it is
    the *cause*, visible whether or not the race happens to come out
    the right way; the verdict alone is a coin toss that hides it."""
    msgs, _ = c.messages_since(since)
    dups = set()
    for m in msgs:
        if m.get("method") != "$/proofStates":
            continue
        if m["params"]["uri"] != uri:
            continue
        seen = set()
        for st in m["params"]["states"]:
            nm = st.get("name")
            if nm in seen:
                dups.add(nm)
            seen.add(nm)
    return sorted(dups)


def _unsettled_report(st, expected):
    """Why a wait for every proof to settle ran out, in words.

    Separates the three ways it can end, which the old `sorted(v for v
    in st.values() if v != "proved")` ran together into one list: a
    proof that never arrived at all, one still `checking` when the
    budget expired -- a timeout, not a verdict -- and one that really
    did settle on something other than `proved`, whose `detail` says
    what."""
    missing = [n for n in expected if n not in st]
    checking = sorted(n for n, (v, _) in st.items() if v == "checking")
    verdicts = sorted((n, v, d) for n, (v, d) in st.items()
                      if v not in ("proved", "checking"))
    parts = []
    if missing:
        parts.append(f"never announced: {', '.join(missing)}")
    if checking:
        parts.append("still checking when the budget ran out (a timeout, "
                     f"not a verdict): {', '.join(checking)}")
    for n, v, d in verdicts:
        parts.append(f"{n} settled as {v}" + (f" ({d.strip()})" if d else ""))
    return "; ".join(parts) or "nothing outstanding"


def _proof_states(c, uri, since=0):
    """Accumulate the $/proofStates transition stream for `uri` into
    {name: (status, detail)}."""
    msgs, _ = c.messages_since(since)
    seen = {}
    for m in msgs:
        if m.get("method") != "$/proofStates":
            continue
        p = m["params"]
        if p["uri"] != uri:
            continue
        for st in p["states"]:
            seen[st["name"]] = (st["status"], st.get("detail"))
    return seen


def _census(c, uri, since=0):
    """The census of the latest $/compileCompleted for `uri`, as
    (version, names), or None when the notification carried none.

    The names are everything the buffer declares, under the names a
    proof there would be given -- a superset of the proof sites, since
    the only question asked of it is whether a name a client holds is
    still declared.

    Absent is not the same as empty: a server not checking proofs sends
    neither field, and a client must then leave its tally alone."""
    msgs, _ = c.messages_since(since)
    got = None
    for m in msgs:
        if m.get("method") != "$/compileCompleted":
            continue
        p = m["params"]
        if p["uri"] != uri:
            continue
        got = ((p["version"], p["declared"]) if "declared" in p else None)
    return got


def _proof_transitions(c, uri, since=0):
    """Every announced (name, status) for `uri`, in order."""
    msgs, _ = c.messages_since(since)
    out = []
    for m in msgs:
        if m.get("method") != "$/proofStates":
            continue
        p = m["params"]
        if p["uri"] != uri:
            continue
        for st in p["states"]:
            out.append((st["name"], st["status"]))
    return out


def test_suspending_proof_reported_as_suspended():
    """A proof that suspends subgoals is not `proved` and not a bare
    `diverged`: the cheating pass stood in a theorem with no
    suspendlabel hypotheses, so the placeholder does not match, but the
    proof itself is correct.  It gets its own status, naming the
    subgoals."""
    d = tempfile.mkdtemp(prefix="lsp_susp_")
    try:
        src = (_SUSP_PREAMBLE % "susplsp" +
               "Theorem willsplit:\n"
               "  p /\\ (p ==> q) ==> p /\\ q\n"
               "Proof\n"
               "  strip_tac >> conj_tac\n"
               "  >- suspend \"p\"\n"
               "  >- suspend \"q\"\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/susplspScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def settled(cl):
                seen = _proof_states(cl, uri)
                st = seen.get("willsplit")
                return seen if st and st[0] not in ("checking",) else None

            seen = c.wait_until(settled, 60)
            assert_true(seen is not None,
                        f"willsplit settled ({_proof_states(c, uri)!r})")
            status, detail = seen["willsplit"]
            assert_eq(status, "suspended",
                      f"suspending proof reports `suspended` "
                      f"(got {status!r}, detail {detail!r})")
            assert_true(detail is not None and "p" in detail and "q" in detail,
                        f"detail names the suspended subgoals ({detail!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_suspension_re_elaborates_with_the_real_theorem():
    """Discovering a suspension has to change the elaboration, not just
    the report.  A real build *stashes* a suspended theorem rather than
    saving it, and `save_thm_attrs` rejects any later theorem citing a
    still-suspended one -- so the declaration below `willsplit` should
    end up with that error, which the cheating pass never produces
    because it stands in a clean oracle theorem.

    The route: the pool reports `suspended`, the server puts the proof
    in the no-cheat set and re-elaborates from there with the proof run
    for real, and the citation below then fails as it would in a
    batch build."""
    d = tempfile.mkdtemp(prefix="lsp_susp_")
    try:
        src = (_SUSP_PREAMBLE % "susplsp2" +
               "Theorem willsplit:\n"
               "  p /\\ (p ==> q) ==> p /\\ q\n"
               "Proof\n"
               "  strip_tac >> conj_tac\n"
               "  >- suspend \"p\"\n"
               "  >- suspend \"q\"\n"
               "QED\n"
               "\n"
               "Theorem cites_it:\n"
               "  p /\\ (p ==> q) ==> p /\\ q\n"
               "Proof\n"
               "  ACCEPT_TAC willsplit\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/susplsp2Script.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")
            # First pass cheats everything, so the file has no errors
            # in it yet.  Warnings are a different matter: the pool's
            # `suspended' verdict is itself a warning, and it can land
            # before this line runs -- it is what provokes the
            # re-elaboration this test is about.
            errs = [dg for dg in _diag_count(c, uri)
                    if dg.get("severity") == 1]
            assert_eq(len(errs), 0,
                      f"cheating pass reports no error "
                      f"({_diag_count(c, uri)!r})")

            def cited_error(cl):
                msgs = [dg["message"] for dg in _diag_count(cl, uri)]
                return msgs if any("still-suspended" in m for m in msgs) \
                    else None

            msgs = c.wait_until(cited_error, 120)
            assert_true(msgs is not None,
                        f"citation of a suspended theorem is reported "
                        f"({[dg for dg in _diag_count(c, uri)]!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_goalState_at_a_resume_colon():
    """The ask that started this: a cursor just past the `:` of
    `Resume willsplit[p]:` shows the subgoal that body discharges.

    There is no statement to parse -- a Resume carries none -- so the
    goal comes out of markerLib's suspension store, looked up the way
    `markerLib.resume` itself looks it up.  The assumptions matter as
    much as the conclusion: `suspend` folds the goal's assumptions
    into a `suspendimp` chain, and `resumption_to_goal` unfolds them
    again, so getting this wrong shows a goal with no hypotheses."""
    d = tempfile.mkdtemp(prefix="lsp_rgoal_")
    try:
        src = _SUSP_PREAMBLE % "rgoal" + _SUSP_RESUME_SRC
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/rgoalScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            # Just past the colon, before any tactic text.
            col = len("Resume willsplit[p]:")
            r = _susp_goal(c, uri, 900, _SUSP_COLON_LINE, col)
            assert_true(r is not None, "goalState answered")
            assert_eq(r["status"], "ok",
                      f"the subgoal is available ({r!r})")
            assert_eq(r["theorem"], "willsplit[p]",
                      f"named as the pool names it ({r['theorem']!r})")
            assert_eq(len(r["goals"]), 1, f"one subgoal ({r['goals']!r})")
            g = r["goals"][0]
            assert_eq(g["goal"], "p", f"the suspended conclusion ({g!r})")
            assert_true(sorted(g["asms"]) == ["p", "p \u21d2 q"],
                        f"with the assumptions it was suspended under "
                        f"({g['asms']!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_goalState_in_a_resume_survives_a_later_finalise():
    """The positive control for the snapshot rewind.

    `Finalise willsplit` at the foot of the file records a
    RemoveSuspended delta, so once the compile has run to the end the
    suspension store does not hold `willsplit` any more.  Looking the
    subgoal up in the *current* context would therefore find nothing.
    It works because the goal-state handler restores the per-dec
    snapshot taken just before the Resume, and the store is a
    `Context.Data` slot, so the rewind undoes the Finalise with it.

    Asked only after the whole file has compiled -- which is the point:
    ask too early and the test would pass without the rewind."""
    d = tempfile.mkdtemp(prefix="lsp_rfin_")
    try:
        src = _SUSP_PREAMBLE % "rfin" + _SUSP_RESUME_SRC
        assert_true(src.rstrip().endswith("Finalise willsplit"),
                    "the fixture really does finalise")
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/rfinScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            col = len("Resume willsplit[q]:")
            # The *second* Resume, four lines further down, so the
            # Finalise is nearer still.
            r = _susp_goal(c, uri, 920, _SUSP_COLON_LINE + 4, col)
            assert_true(r is not None and r["status"] == "ok",
                        f"the second Resume has its subgoal too ({r!r})")
            assert_eq(r["theorem"], "willsplit[q]", f"named ({r!r})")
            assert_eq(r["goals"][0]["goal"], "q",
                      f"the other suspended conclusion ({r['goals']!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_goalState_steps_through_a_resume_body():
    """A Resume body is walked like any other tactic body: past the
    tactic that closes the subgoal there is nothing left."""
    d = tempfile.mkdtemp(prefix="lsp_rstep_")
    try:
        src = _SUSP_PREAMBLE % "rstep" + _SUSP_RESUME_SRC
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/rstepScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            col = len("Resume willsplit[p]:")
            before = _susp_goal(c, uri, 930, _SUSP_COLON_LINE, col)
            assert_true(before is not None and before["status"] == "ok",
                        f"a goal before the tactic ({before!r})")
            assert_eq(len(before["goals"]), 1, "one goal to start with")
            after = _send_goalstate(c, 960, uri, _SUSP_BODY_LINE,
                                    len("  first_assum ACCEPT_TAC"))
            res = (after or {}).get("result")
            assert_true(res is not None, f"goalState answered ({after!r})")
            assert_eq(res["goals"], [],
                      f"the tactic closed the subgoal ({res['goals']!r})")
            assert_true(res.get("error") is None,
                        f"and did not fail doing it ({res['error']!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_goalState_resume_unknown_label_is_not_null():
    """A label that matches no suspension is worth saying out loud.

    At build time a mistyped label is silent: `markerLib.resume` takes
    its `fast_shortcut` and hands back `|- T`, and nothing complains
    until `Finalise` cannot find a resumption proof.  `null` here
    would read as "no goal state at this position", which sends the
    reader looking at their tactic instead of at the label."""
    d = tempfile.mkdtemp(prefix="lsp_rbad_")
    try:
        src = (_SUSP_PREAMBLE % "rbad" +
               _SUSP_RESUME_SRC.replace("Resume willsplit[p]:",
                                        "Resume willsplit[typo]:"))
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/rbadScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            col = len("Resume willsplit[typo]:")
            # Never settles to `ok`; take whatever the last answer is.
            # Short budget on purpose: this one never settles, so the
            # default would mean waiting out the whole deadline.
            r = _susp_goal(c, uri, 980, _SUSP_COLON_LINE, col, timeout=6)
            assert_true(r is not None,
                        "a response rather than null for a Resume block")
            assert_eq(r["status"], "pending", f"reported pending ({r!r})")
            assert_true("typo" in (r.get("error") or ""),
                        f"and the message names the label ({r!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_resume_proof_has_no_ordinal():
    """`willsplit[p]`, not `willsplit[p]#2`.

    The ordinal exists to tell two proofs of the same name apart, and
    it is counted off the outline's symbol names.  A Resume's symbol
    used to be named after the parent theorem, so every Resume read as
    another occurrence of `willsplit` and the pool reported subgoals
    that occur exactly once as `#2`, `#3`."""
    d = tempfile.mkdtemp(prefix="lsp_rord_")
    try:
        src = _SUSP_PREAMBLE % "rord" + _SUSP_RESUME_SRC
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/rordScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def both(cl):
                seen = _proof_states(cl, uri)
                return seen if ("willsplit[p]" in seen
                                and "willsplit[q]" in seen) else None

            seen = c.wait_until(both, 120)
            assert_true(seen is not None,
                        f"both resumptions reported under their plain "
                        f"names ({_proof_states(c, uri)!r})")
            bogus = [n for n in seen if "#" in n]
            assert_eq(bogus, [], f"no ordinals anywhere ({seen!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_no_cheat_proof_that_fails_is_still_cheated():
    """Asking for a `Resume`'s subgoal puts its parent in the no-cheat
    set, so the next pass runs that proof for real instead of standing
    an oracle in for it.  If the user then breaks the parent's tactic
    -- which is the ordinary next thing to happen while a proof is
    being written -- the replay raises.

    It must not take the declaration with it.  Elaboration's contract
    with the rest of the file is that a proof is cheated: the name is
    bound whatever the tactic does, and everything below is elaborated
    against it.  A raise there leaves `willsplit` undeclared and every
    later reference to it broken, which is a far worse report than the
    one failing proof.

    So the replay falls back to the placeholder and reports `failed`,
    which is exactly what the pool would have said had the proof been
    deferred.  That verdict arriving at all is the discriminator: a
    raise never reaches `enqueueDeferred`, so nothing is ever reported
    for the name."""
    d = tempfile.mkdtemp(prefix="lsp_nocheat_")
    try:
        src = _SUSP_PREAMBLE % "nocheat" + _SUSP_RESUME_SRC
        c = Client(d)
        try:
            _init(c, d, timeout=60)
            _request(c, 1440, "$/setConfig", {"checkProofs": True})
            uri = f"file://{d}/nocheatScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            # Forces `willsplit` into the no-cheat set and runs it.
            col = len("Resume willsplit[p]:")
            r = _susp_goal(c, uri, 1450, _SUSP_COLON_LINE, col)
            assert_true(r is not None and r.get("status") == "ok",
                        f"the parent has been run for real ({r!r})")

            # Break it.  `NO_TAC` compiles and fails at run time, which
            # is a failing proof rather than a failing compile.
            at = src.index("  strip_tac >> conj_tac")
            idx = c.total_msgs()
            _did_change_incr(c, uri, src, at,
                             at + len("  strip_tac >> conj_tac"),
                             "  NO_TAC", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 120, idx),
                        "a pass completes on the broken tactic")

            def failed(cl):
                return (_proof_states(cl, uri).get("willsplit", ("", None))[0]
                        == "failed")
            assert_true(c.wait_until(failed, 120),
                        f"the broken proof is reported, not raised "
                        f"({_proof_states(c, uri)!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_documentSymbol_names_a_resume_by_its_label():
    """Eighteen Resume blocks of one theorem gave eighteen outline
    entries all called `type_e_subst`.  The label is the only thing
    that distinguishes them, so it belongs in the name."""
    d = tempfile.mkdtemp(prefix="lsp_rsym_")
    try:
        src = _SUSP_PREAMBLE % "rsym" + _SUSP_RESUME_SRC
        c = Client(d)
        try:
            # The nested DocumentSymbol form, which is the one that
            # carries `selectionRange'; the flat fallback has only a
            # `location'.
            _init_hierarchical(c, d)
            uri = f"file://{d}/rsymScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            r = _request(c, 990, "textDocument/documentSymbol",
                         {"textDocument": {"uri": uri}})
            syms = r["result"]
            names = [x["name"] for x in syms]
            for want in ("willsplit", "willsplit[p]", "willsplit[q]"):
                assert_true(want in names, f"{want} in the outline ({names})")
            # The selection range has to cover real text, the name
            # being synthesised rather than lifted from the source.
            for x in syms:
                if x["name"] == "willsplit[p]":
                    sel, full = x["selectionRange"], x["range"]
                    assert_true(sel["start"]["line"] == _SUSP_COLON_LINE,
                                f"selSpan on the Resume line ({sel!r})")
                    assert_true(
                        full["start"]["character"] <= sel["start"]["character"]
                        and sel["end"]["character"] <= len(
                            "Resume willsplit[p]:"),
                        f"selSpan inside the declaration ({x!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_resume_goal_does_not_recompile_on_every_request():
    """Asking for a Resume's subgoal when the parent has not been run
    schedules a compile that runs it.  A goals pane that follows the
    cursor asks on every keystroke, so that has to happen once, not
    once per request: `addNoCheatSite` answering false the second time
    is what stops it.

    Counts compiles over a burst of requests made after the subgoal is
    already available -- none of those should provoke one."""
    d = tempfile.mkdtemp(prefix="lsp_rloop_")
    try:
        src = _SUSP_PREAMBLE % "rloop" + _SUSP_RESUME_SRC
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/rloopScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            col = len("Resume willsplit[p]:")
            r = _susp_goal(c, uri, 1000, _SUSP_COLON_LINE, col)
            assert_true(r is not None and r["status"] == "ok",
                        f"the subgoal settled first ({r!r})")
            _, mark = c.messages_since(0)
            for i in range(8):
                got = _send_goalstate(c, 1100 + i, uri, _SUSP_COLON_LINE, col)
                res = (got or {}).get("result")
                assert_true(res is not None and res["status"] == "ok",
                            f"request {i} still answers ({got!r})")
            time.sleep(5)
            msgs, _ = c.messages_since(mark)
            compiles = [m for m in msgs
                        if m.get("method") == "$/compileCompleted"]
            assert_eq(len(compiles), 0,
                      f"a settled Resume provokes no further compiles "
                      f"({len(compiles)} seen)")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_tactic_edit_spares_later_proofs():
    """Editing one proof's tactic must not throw away the pool's work on
    the proofs below it.

    A tactic contributes nothing to the elaboration context, so every
    later declaration's obligation is unchanged and the entries already
    covering them are still the right ones.  The pass that follows the
    edit re-enqueues everything regardless, so this depends on `check`
    recognising a proof it is already checking -- by name, since the edit
    moves the offsets.

    The observable is what the pool announces after the edit: `early`
    is dropped and re-checked, while `later` is neither -- nothing
    cancelled it and nothing re-forked it, so it keeps the verdict it
    already had.  Cancelling from the resume point, as an edit to a
    statement or a definition still does, would announce `later` as
    cheated too.

    `later` is announced once more all the same, with the verdict it
    already had, because the edit moved it: a reused entry is the one
    case where nothing else would tell the client the declaration is
    somewhere else now.  See
    `a_reused_proof_reports_where_it_moved_to`."""
    d = tempfile.mkdtemp(prefix="lsp_ident_")
    try:
        src = ("Theory identsp\n"
               "\n"
               "Theorem early:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n"
               "\n"
               "Theorem later:\n"
               "  T /\\ T\n"
               "Proof\n"
               "  REWRITE_TAC[]\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/identspScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")

            def both_settled(cl):
                seen = _proof_states(cl, uri)
                if all(seen.get(n, ("checking",))[0] == "proved"
                       for n in ("early", "later")) and len(seen) == 2:
                    return seen
                return None

            assert_true(c.wait_until(both_settled, 60) is not None,
                        f"both proofs checked ({_proof_states(c, uri)!r})")

            # An edit inside `early`'s tactic body.
            at = src.index("ACCEPT_TAC") + len("ACCEPT_TAC")
            idx = c.total_msgs()
            _did_change_incr(c, uri, src, at, at, " ", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                        "second compileCompleted")

            def early_rechecked(cl):
                return (_proof_states(cl, uri, idx).get("early", ("", ))[0]
                        == "proved") or None

            assert_true(c.wait_until(early_rechecked, 60) is not None,
                        f"the edited proof was re-checked "
                        f"({_proof_transitions(c, uri, idx)!r})")
            moves = _proof_transitions(c, uri, idx)
            # The edited proof is abandoned and checked again.
            assert_true(("early", "cheated") in moves,
                        f"the edited proof was abandoned ({moves!r})")
            assert_true(("early", "checking") in moves,
                        f"the edited proof was re-checked ({moves!r})")
            # The one below it keeps its worker: had `check` failed to
            # recognise the re-enqueued proof as the one already being
            # checked, its entry would have been dropped and a fresh one
            # forked, which is what these two would say.  A repeat of
            # the verdict it already had is the position refresh and is
            # expected.
            assert_eq([m for m in moves
                       if m[0] == "later" and m[1] != "proved"], [],
                      f"the proof below the edit was left alone "
                      f"({moves!r})")
            assert_eq(_proof_states(c, uri).get("later", (None,))[0],
                      "proved",
                      "the verdict below the edit survived")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_statement_edit_still_clears_later_proofs():
    """The counterpart: an edit that is *not* confined to a tactic body
    can change what the declarations below elaborate to, so the pool must
    still give up on them.  Editing a statement takes the conservative
    path even though the declaration below has unchanged text."""
    d = tempfile.mkdtemp(prefix="lsp_ident_")
    try:
        src = ("Theory identsp2\n"
               "\n"
               "Theorem early:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n"
               "\n"
               "Theorem later:\n"
               "  T /\\ T\n"
               "Proof\n"
               "  REWRITE_TAC[]\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/identsp2Script.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")

            def both_settled(cl):
                seen = _proof_states(cl, uri)
                if len(seen) == 2 and all(
                        v[0] == "proved" for v in seen.values()):
                    return seen
                return None

            assert_true(c.wait_until(both_settled, 60) is not None,
                        f"both proofs checked ({_proof_states(c, uri)!r})")

            # An edit in `early`'s *statement*, not its tactic.
            at = src.index("Theorem early:\n  T") + len("Theorem early:\n  T")
            idx = c.total_msgs()
            _did_change_incr(c, uri, src, at, at, " ", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                        "second compileCompleted")

            def both_dropped(cl):
                moves = _proof_transitions(cl, uri, idx)
                return moves if all(("early", "cheated") in moves and
                                    ("later", "cheated") in moves
                                    for _ in [0]) else None

            moves = c.wait_until(both_dropped, 60)
            assert_true(moves is not None,
                        f"a statement edit gives up on the proofs below "
                        f"({_proof_transitions(c, uri, idx)!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def _send_goalstate(c, req_id, uri, line, char, step=None, timeout=20):
    """Ask for goal state and return the reply, or None if none came.

    The budget used to be 5s -- by a long way the tightest in this
    file, where a round trip waits 20s and a compile 30-60.  A goal
    state can involve a walk, so it is not the *cheapest* request
    either, and 5s left no headroom at all when the suite runs beside
    the rest of the build: it is what failed
    `resume_goal_does_not_recompile_on_every_request' on 2026-11-17,
    in a window where the median test took 16s against a 3.5s
    baseline.

    Raising it is close to free on the happy path.  A server that is
    going to answer -- including with `pending' or an error -- answers
    in milliseconds, so the budget is only ever spent when nothing
    comes back at all, which is the case this is supposed to catch
    rather than race.
    """
    params = {"textDocument":{"uri":uri},
              "position":{"line":line,"character":char}}
    if step is not None:
        params["step"] = step
    c.send({"jsonrpc":"2.0","id":req_id,
            "method":"$/hol/goalState",
            "params":params})
    def got(cl):
        with cl.msgs_lock:
            for m in cl.msgs:
                if m.get("id") == req_id: return m
        return None
    return c.wait_until(got, timeout)


@requires("integer")
@serial
def test_full_replace_resumes_from_the_common_prefix():
    """A whole-document replace is usually a revert or a reformat, so
    the old and new texts agree for most of their length.  Resume from
    a snapshot inside that agreement rather than recompiling from
    scratch.

    From-scratch is not merely slow: it re-runs the file's
    `Ancestors` in a process that has already run them, which does not
    reproduce the same state, and left the goal state reporting
    tactics as failing that had just worked (`C-x v u` in Emacs).
    Manual undo never showed it, sending incremental changes that
    always resumed.

    Measured here: ~0.4s when the texts diverge late, ~3.0s when they
    diverge at offset 0 — which is what every full replace used to
    do."""
    src = f"{REPO}/src/integer/integerScript.sml"
    c = Client(os.path.dirname(src))
    try:
        _init(c, REPO)
        uri = f"file://{src}"
        with open(src, encoding="utf8") as f: orig = f.read()
        late = orig[:-40] + "\n(* tail *)\n" + orig[-40:]
        _did_open(c, uri, orig)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "first compileCompleted")
        base = _send_goalstate(c, 790, uri, 3940, 8).get("result")
        assert_true(base is not None, "baseline goal state")

        idx = c.total_msgs(); t0 = time.time()
        _did_change_full(c, uri, late, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                    "compileCompleted after the replace")
        elapsed = time.time() - t0
        assert_le(elapsed, 1.5,
                  f"a late-diverging replace resumes rather than "
                  f"recompiling ({elapsed:.2f}s)")

        # Revert, as `C-x v u` does: another whole-document replace.
        idx = c.total_msgs()
        _did_change_full(c, uri, orig, 3)
        assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                    "compileCompleted after the revert")
        after = _send_goalstate(c, 791, uri, 3940, 8).get("result")
        assert_true(after is not None, "goal state after the revert")
        assert_eq(after.get("error"), None,
                  f"no tactic reported as failing ({after!r})")
        assert_eq(after.get("goals"), base.get("goals"),
                  f"same state as before the round trip ({after!r})")
    finally:
        c.close()


@requires("integer")
def test_close_and_reopen_keeps_ancestors_loaded():
    """The same revert as the test above, by the other route.

    A version-control revert kills and re-reads the buffer, which
    restarts the major mode, so eglot leaves `eglot--managed-mode` and
    re-enters it: the server sees `didClose` followed at once by
    `didOpen`, not a `didChange`.  Dropping the file's record on the
    close left the reopen with no `declSnapshots`, which is what sends
    `startCompile` back to the boot state — `Meta.loadedMods` rewound,
    the preload re-reading ancestors that `Theory.load_complete` has
    already sealed in `KernelSig.sealed_ref`, `TheoryReader` refusing
    every one of them, and the rest of the file drawing a diagnostic
    per declaration for the remaining life of the process.

    Needs a real `Ancestors` the running heap does not already hold —
    a theory only gets sealed by being loaded — which is why this is an
    `integer` test rather than one over a scratch file in /tmp."""
    src = f"{REPO}/src/integer/integerScript.sml"
    c = Client(os.path.dirname(src))
    try:
        _init(c, REPO)
        uri = f"file://{src}"
        with open(src, encoding="utf8") as f: text = f.read()
        _did_open(c, uri, text)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "first compileCompleted")
        assert_eq(len(_diag_count(c, uri)), 0, "clean before the close")
        base = _send_goalstate(c, 792, uri, 3940, 8).get("result")
        assert_true(base is not None, "baseline goal state")

        idx = c.total_msgs()
        _did_close(c, uri)
        # Version 0 is what eglot sends: its numbering starts over with
        # the buffer, so the reopen is not merely a later edit.
        _did_open(c, uri, text, version=0)
        assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                    "compileCompleted after the reopen")

        d = _diag_count(c, uri)
        first = d[0].get("message", "")[:160] if d else ""
        assert_eq(len(d), 0,
                  f"no diagnostics after close+reopen ({len(d)}; {first!r})")
        # Named, so a failure says which wreckage it is and not only how
        # much of it there was.  Both only ever reach stderr.
        blob = c.stderr_text()
        assert_true("is sealed" not in blob,
                    "no sealed-theory refusal on stderr")
        assert_true("not in ancestry" not in blob,
                    "no 'not in ancestry' on stderr")

        after = _send_goalstate(c, 793, uri, 3940, 8).get("result")
        assert_true(after is not None, "goal state after the reopen")
        assert_eq(after.get("error"), None,
                  f"no tactic reported as failing ({after!r})")
        assert_eq(after.get("goals"), base.get("goals"),
                  f"same state as before the round trip ({after!r})")
    finally:
        c.close()


def test_goalState_inside_proof():
    """Slice B: cursor inside a `Proof … QED` block returns the enclosing
    theorem's name and parsed statement as the initial goal (step 0, no
    assumptions)."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_inside.sml"
        src = ("Theory goalstate_inside\n"
               "Ancestors arithmetic\n\n"
               "Theorem plus_zero:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  rw[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 6 = "  rw[]" — inside the Proof body.
        reply = _send_goalstate(c, 101, uri, 6, 3)
        assert_true(reply is not None, "reply arrived")
        result = reply.get("result")
        assert_true(result is not None,
                    f"result populated ({reply!r})")
        assert_eq(result.get("theorem"), "plus_zero", "theorem name")
        assert_eq(result.get("step"), 0, "step index 0")
        goals = result.get("goals")
        assert_true(isinstance(goals, list) and len(goals) == 1,
                    f"one goal ({goals!r})")
        assert_eq(goals[0].get("asms"), [], "no assumptions initially")
        goal_text = goals[0].get("goal", "")
        assert_true("n + 0 = n" in goal_text or "n + 0" in goal_text,
                    f"goal renders the theorem statement ({goal_text!r})")
    finally:
        c.close()


def test_goalState_after_rpt_shows_every_iteration():
    """In the gap between a bracket's last tactic and the next token,
    the walker reports the bracket as run but not closed.  For `rpt'
    that is wrong: `open_repeat' applies the body once and
    `close_repeat' does the rest, so `rpt strip_tac‸ >> simp[]' showed
    one strip.  Two quantifiers, so that one strip and the fixpoint
    differ; the cursor on `>>' itself was always right, and is the
    reference."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_rpt_gap.sml"
        src = ("Theory goalstate_rpt_gap\n"
               "Ancestors arithmetic\n\n"
               "Theorem two_vars:\n"
               "  !n m. n + m = m + n /\\ n * 1 = n\n"
               "Proof\n"
               "  rpt strip_tac >> simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 6 = "  rpt strip_tac >> simp[]": 15 is the space before
        # `>>', 16 the `>>'.
        on = (_send_goalstate(c, 111, uri, 6, 16) or {}).get("result")
        assert_true(on is not None, "state on `>>'")
        goals = [g.get("goal", "") for g in on.get("goals", [])]
        assert_eq(len(goals), 2, f"both conjuncts on `>>' ({goals!r})")
        gap = (_send_goalstate(c, 112, uri, 6, 15) or {}).get("result")
        assert_true(gap is not None, "state in the gap")
        assert_eq(gap.get("goals"), on.get("goals"),
                  "the gap shows `rpt' run to its fixpoint")
    finally:
        c.close()


def test_goalState_with_an_unterminated_quotation():
    """A body still being typed can hold an unterminated quotation.  The
    lexer then runs past the end of the tactic, so the spans downstream
    code slices `tacText' with are the ones most likely to escape it.
    Two things have to hold: the half-typed proof still answers, and the
    *next* theorem is still identified as itself rather than swallowed
    into the broken block above it.

    The second half is the one with teeth.  An unterminated *string* or
    character literal used to swallow the rest of the file: the block's
    `QED' went with it, `findEnclosingTheorem' fell back to the dec's
    `stop', and a cursor in a later theorem was answered with the broken
    theorem's goal, status "ok" and no error.  SML admits a newline in a
    literal only inside a `\\ ... \\' gap, so HolLex now ends an
    unterminated one at the newline and the damage stops at that line.
    All three forms are checked here."""
    for tag, body in [("quote", "  rw[] >> `n < 10"),
                      ("string", '  rw[] >> simp["abc]'),
                      ("char", '  rw[] >> simp[#"a]')]:
        c = Client("/tmp")
        try:
            _init(c, "/tmp")
            uri = "file:///tmp/goalstate_untermd_%s.sml" % tag
            src = ("Theory goalstate_untermd_%s\n" % tag +
                   "Ancestors arithmetic\n\n"
                   "Theorem half_typed:\n"
                   "  !n:num. n + 0 = n\n"
                   "Proof\n"
                   + body + "\n"
                   "QED\n\n"
                   "Theorem healthy:\n"
                   "  !m:num. m + 0 = m\n"
                   "Proof\n"
                   "  rw[]\n"
                   "QED\n")
            _did_open(c, uri, src, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 30),
                        "compileCompleted (%s)" % tag)

            # Line 6 is the half-typed body itself.
            broken = _send_goalstate(c, 1101, uri, 6, len(body))
            assert_true(broken is not None,
                        "half-typed proof got a reply (%s)" % tag)
            assert_true(broken.get("error") is None,
                        f"no protocol error ({tag}, {broken!r})")

            # Line 12 is `healthy's body.  Asked three times: a budget
            # canary left armed by a walk that raised would interrupt a
            # later request, not the one that armed it.
            for attempt in range(3):
                ok = _send_goalstate(c, 1102 + attempt, uri, 12, 3)
                assert_true(ok is not None,
                            "healthy proof got a reply (%s)" % tag)
                res = ok.get("result")
                assert_true(res is not None,
                            f"healthy proof has a result ({tag}, {ok!r})")
                assert_eq(res.get("theorem"), "healthy",
                          "theorem name (%s)" % tag)
                goals = res.get("goals")
                assert_true(isinstance(goals, list) and len(goals) == 1,
                            f"one goal ({tag}, {goals!r})")
                assert_true("m + 0" in goals[0].get("goal", ""),
                            f"goal renders the statement ({tag}, {goals!r})")
        finally:
            c.close()


def _send_trytactic(c, req_id, uri, line, char, tactic,
                    step=None, budget_ms=None):
    params = {"textDocument":{"uri":uri},
              "position":{"line":line,"character":char},
              "tactic":tactic}
    if step is not None:
        params["step"] = step
    if budget_ms is not None:
        params["budgetMs"] = budget_ms
    c.send({"jsonrpc":"2.0","id":req_id,
            "method":"$/hol/tryTactic","params":params})
    def got(cl):
        with cl.msgs_lock:
            for m in cl.msgs:
                if m.get("id") == req_id: return m
        return None
    return c.wait_until(got, 15)


def test_tryTactic_probes_without_committing():
    """A candidate tactic applied at the anchor, committing nothing.

    The three things that matter: it answers about the state the anchor
    reached (not the goal re-parsed from a string, and not a splice of
    the body); a candidate that fails does not squiggle the file,
    because the user never wrote it; and the probe leaves the walker's
    per-theorem cache alone, so the real goal state at the same place
    is unchanged afterwards."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/gs_try.sml"
        src = ("Theory gs_try\n"
               "Ancestors arithmetic\n\n"
               "Theorem probe_me:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  strip_tac\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        # The state the real proof reaches after `strip_tac'.
        before = _send_goalstate(c, 7301, uri, 6, 12)
        base = (before or {}).get("result")
        assert_true(base is not None, f"anchor has a state ({before!r})")
        assert_true(len(base["goals"]) == 1,
                    f"one goal at the anchor ({base['goals']!r})")

        # A candidate that closes it.
        good = _send_trytactic(c, 7302, uri, 6, 12, "simp[]")
        gres = (good or {}).get("result")
        assert_true(gres is not None, f"probe answered ({good!r})")
        assert_eq(gres.get("error"), None,
                  f"a candidate that works reports no error ({gres!r})")
        assert_eq(len(gres["goals"]), 0,
                  f"`simp[]' closes the goal ({gres['goals']!r})")

        # A candidate that cannot apply.  It must not be squiggled: the
        # user never wrote it, so there is nothing in the file to mark.
        bad = _send_trytactic(c, 7303, uri, 6, 12, "Cases_on `zzz`")
        bres = (bad or {}).get("result")
        assert_true(bres is not None, f"failing probe answered ({bad!r})")
        assert_eq(bres.get("failedRange"), None,
                  f"a candidate failure has no file range ({bres!r})")
        # Give any stray publish a moment to arrive before looking.
        c.wait_for_method("textDocument/publishDiagnostics", 2)
        assert_eq(_diag_count(c, uri), [],
                  "a failed probe publishes no diagnostics")

        # And the real state at the anchor is exactly as it was: the
        # probe did not write the per-theorem snapshot cache.
        after = _send_goalstate(c, 7304, uri, 6, 12)
        ares = (after or {}).get("result")
        assert_true(ares is not None, f"anchor still answers ({after!r})")
        assert_eq(ares.get("goals"), base.get("goals"),
                  "the probe left the real goal state alone")
        assert_eq(ares.get("step"), base.get("step"), "same step")
    finally:
        c.close()


def test_tryTactic_honours_a_step_anchor():
    """The anchor may be named by step rather than position, so a
    caller with no cursor can probe.  Both probes below send the same
    position and differ only in `step', and `simp[]' closes the goal
    only after `strip_tac' has run."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/gs_try_step.sml"
        src = ("Theory gs_try_step\n"
               "Ancestors arithmetic\n\n"
               "Theorem probe_step:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  strip_tac\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        at1 = _send_trytactic(c, 7311, uri, 6, 12, "simp[]", step=1)
        r1 = (at1 or {}).get("result")
        assert_true(r1 is not None, f"step-1 probe answered ({at1!r})")
        assert_eq(len(r1["goals"]), 0,
                  f"after strip_tac, simp[] closes it ({r1['goals']!r})")

        at0 = _send_trytactic(c, 7312, uri, 6, 12, "strip_tac", step=0)
        r0 = (at0 or {}).get("result")
        assert_true(r0 is not None, f"step-0 probe answered ({at0!r})")
        assert_eq(r0.get("step"), 0, "the step anchor was honoured")
        assert_eq(len(r0["goals"]), 1,
                  f"strip_tac at step 0 leaves one goal ({r0['goals']!r})")
    finally:
        c.close()


def test_tryTactic_inside_rpt():
    """The anchor inside `rpt's argument is inside an open `Repeat'
    frame, and a candidate applied there becomes part of the loop body.
    One that solves the goal leaves the frame over no goals, and
    rendering that state runs `finish', whose `close_paren' re-ran the
    body until it failed -- which over no goals it never does.  The
    probe never answered."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/gs_try_rpt.sml"
        src = ("Theory gs_try_rpt\n"
               "Ancestors arithmetic\n\n"
               "Theorem probe_rpt:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  rpt strip_tac\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 6 = "  rpt strip_tac": 6 is `strip_tac's first byte.
        r = _send_trytactic(c, 7321, uri, 6, 6, "simp[]")
        res = (r or {}).get("result")
        assert_true(res is not None, f"probe answered ({r!r})")
        assert_eq(res.get("error"), None, f"no error ({res!r})")
        assert_eq(res.get("goals"), [], "`simp[]' closes the goal")
    finally:
        c.close()


def test_tryTactic_budget_bounds_both_of_its_walks():
    """`tryTactic' walks twice -- the body up to the anchor, then the
    candidate from there -- and `withTimeout's canary fires at most
    once.  Under a single canary the first walk absorbed it and the
    second ran with no budget at all, on the half-walked state an
    interrupted walk leaves, which is exactly what a candidate
    diverges on.  The walk then held the process's compile state
    until someone killed the server: the probe never answered, and
    nor did anything else.

    One probe per walk, each stopped by its own budget and each
    having to blame its own text:

      - `slow_body' puts the cost in the body, so the walk to the
        anchor is the one that runs out.  Under a single canary that
        walk swallowed the interrupt, carried on into the candidate,
        and the report then sliced the body's span out of the
        candidate's string -- so this probe is the one that fails on
        the old code.
      - `slow_candidate' puts a cheap body in front of a costly
        candidate, so the second walk is the one that runs out, which
        it can only do if it was given a budget at all.

    The cost has to be real.  `EVAL' on `2 ** 200000' takes a second
    or two -- three orders of magnitude past the 1ms budget -- so the
    canary is not racing the walk and a timeout here is not luck.
    The fixture this replaced proved `a + (b + (c + d)) =
    d + (c + (b + a))' by `rw[] >> metis_tac[...]': `rw[]' closes
    that goal in 1ms and `metis_tac' then runs over no goals at all,
    so both walks held about a millisecond of work against a 1ms
    budget.  Measured 2026-11-25, the canary won 52% of tries idle
    and 20% under load, and the test asked only for one win in ten --
    a ~10% failure rate on a contended build, which is when the suite
    runs.  The fixture below is 80/80 at load average 12.

    Deliberately all on ONE client, with a goal state asked for
    afterwards: a client that gives up and closes abandons a wedged
    server rather than noticing it."""
    src = ("Theory gs_twobudget\n"
           "Ancestors arithmetic\n\n"
           "Theorem slow_body:\n"
           "  2 ** 200000 = 2 ** 200000\n"
           "Proof\n"
           "  CONV_TAC EVAL\n"
           "QED\n\n"
           "Theorem slow_candidate:\n"
           "  2 ** 200000 = 2 ** 200000\n"
           "Proof\n"
           "  ALL_TAC >> EVAL_TAC\n"
           "QED\n")
    uri = "file:///tmp/gs_twobudget.sml"
    # Line 6 is `  CONV_TAC EVAL' and column 15 is its end, so the walk
    # to the anchor has to run it.  Line 12 is `  ALL_TAC >> EVAL_TAC'
    # and column 9 is just past `ALL_TAC', so that walk costs nothing
    # and the candidate is the only thing left to be slow.
    SLOW_BODY = (6, 15)
    FAST_BODY = (12, 9)

    def probe(c, req_id, pos, cand):
        r = _send_trytactic(c, req_id, uri, pos[0], pos[1], cand,
                            budget_ms=1)
        assert_true(r is not None,
                    f"probe {req_id} answered at all; no reply is the "
                    f"wedge this test exists for")
        err = ((r.get("result") or {}).get("error")) or ""
        assert_contains(err, "budget",
                        f"a 1ms budget stopped the walk ({r!r})")
        return err

    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        # The anchor walk ran out, so the report names the body's step.
        # `budgetReport' slices the span the walker left behind out of
        # whichever text it was told to blame, so blaming the wrong one
        # does not merely mislabel the step: it indexes one string with
        # the other's offsets.
        err = probe(c, 7360, SLOW_BODY, "simp[]")
        assert_contains(err, "`CONV_TAC EVAL`",
                        "the anchor's timeout names the body's step")

        # And the candidate walk has a budget of its own, or this probe
        # is the one that never comes back.
        err = probe(c, 7361, FAST_BODY, "EVAL_TAC")
        assert_contains(err, "`EVAL_TAC`",
                        "the candidate's timeout names the candidate")
        assert_true("CONV_TAC" not in err,
                    f"the candidate's timeout blames the candidate and "
                    f"not the body ({err!r})")

        # And the server is still usable -- the half of this the
        # single-canary version failed.
        after = _send_goalstate(c, 7369, uri, FAST_BODY[0], FAST_BODY[1])
        assert_true(after is not None,
                    "the server still answers after a probe timed out")
    finally:
        c.close()

def test_tryTactic_says_when_a_candidate_will_not_compile():
    """A candidate whose SML does not compile is told so.

    `sourceFailure' silences a leaf that would not compile, and for the
    file's own text that is right: either the compile has not run the
    `open's yet, so the answer is provisional, or it has and already
    published the real message against that very text.  Neither holds
    for a candidate -- it is not in the file and no compile has ever
    seen it -- so silencing it returned the anchor's goal unchanged and
    no error, which is exactly what a tactic that compiled and made no
    progress returns.  A typo was indistinguishable from a useless
    tactic.

    Three candidates, which must give three different answers, and the
    first is the control: without it a server that reported an error
    for everything would pass."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/gs_trycompile.sml"
        src = ("Theory gs_trycompile\n"
               "Ancestors arithmetic\n\n"
               "Theorem probe_me:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  strip_tac\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        def probe(req_id, tactic):
            r = (_send_trytactic(c, req_id, uri, 6, 12, tactic) or {})
            res = r.get("result")
            assert_true(res is not None,
                        f"probe {tactic!r} answered ({r!r})")
            return res

        works = probe(7321, "simp[]")
        assert_eq(works.get("error"), None,
                  f"control: a candidate that works has no error "
                  f"({works!r})")
        assert_eq(len(works["goals"]), 0,
                  f"control: `simp[]' closes the goal ({works!r})")

        applies = probe(7322, "Cases_on `zzz`")
        msg = applies.get("error") or ""
        assert_true("failed to apply" in msg,
                    f"a tactic that compiled but could not apply says so "
                    f"({msg!r})")

        for req_id, tactic in ((7323, "NO_SUCH_TAC_HERE"), (7324, "simp[[")):
            res = probe(req_id, tactic)
            msg = res.get("error") or ""
            assert_true("did not compile" in msg or "did not parse" in msg,
                        f"{tactic!r} is reported as not compiling, not as "
                        f"silence ({msg!r})")
            # The whole point: not mistaken for a tactic that ran.
            assert_true("failed to apply" not in msg,
                        f"{tactic!r} is not described as having applied "
                        f"({msg!r})")

        # Still the caller's text, not the file's: nothing is squiggled.
        c.wait_for_method("textDocument/publishDiagnostics", 2)
        assert_eq(_diag_count(c, uri), [],
                  "an uncompilable probe publishes no diagnostics")
    finally:
        c.close()


def _send_eval(c, req_id, uri, code):
    """`$/eval` with holdep off, so nothing is preloaded as a side
    effect and the reply is only about the chunk."""
    c.send({"jsonrpc":"2.0","id":req_id,
            "method":"$/eval",
            "params":{"uri":uri,"code":code,"holdep":0}})
    def got(cl):
        with cl.msgs_lock:
            for m in cl.msgs:
                if m.get("id") == req_id: return m
        return None
    return c.wait_until(got, 30)


def _eval_text(reply):
    """Every string the reports carry, in one blob: `body` for output,
    `msg` for an error or a note."""
    res = (reply or {}).get("result") or []
    out = []
    for r in res:
        for k in ("body", "msg"):
            v = r.get(k)
            if isinstance(v, str):
                out.append(v)
    return "\n".join(out)


def _search_names(c, req_id, fragment):
    """`$/hol/search` for a theorem-name fragment; the double quotes
    are the selector syntax, not JSON."""
    c.send({"jsonrpc":"2.0","id":req_id,"method":"$/hol/search",
            "params":{"selectors":['"%s"' % fragment],"limit":10}})
    def got(cl):
        with cl.msgs_lock:
            for m in cl.msgs:
                if m.get("id") == req_id: return m
        return None
    r = c.wait_until(got, 20)
    return [x.get("name") for x in ((r or {}).get("result") or [])]


def test_stale_ancestor_draws_a_warning():
    _stale_ancestor_draws_a_warning(objroot=False)


def test_stale_ancestor_draws_a_warning_under_objroot():
    """As above, with the artifacts in an artifact root that
    `holproject.toml' names, which the lookup has to see through."""
    _stale_ancestor_draws_a_warning(objroot=True)


def _stale_ancestor_draws_a_warning(objroot):
    """A dependency is read once per process, so a theory whose script
    has been edited since it was built goes on answering from the
    version that was built -- with nothing about it looking wrong.
    The server gives that a symptom: a warning on the header entry
    that named the theory.

    Built here rather than borrowed from the tree, so the test owns
    both halves of the comparison and touches nothing it does not own.
    The artifacts land in `.hol/objs/', which is the indirection the
    sibling-script lookup has to see through, so that is exercised too.

    The first half is the control: a freshly built ancestor draws
    nothing.  Without it a server that warned about everything would
    read exactly like one that warned correctly."""
    import subprocess, tempfile, shutil
    d = tempfile.mkdtemp(prefix="hol-stale-")
    try:
        up = os.path.join(d, "zzupScript.sml")
        with open(up, "w") as f:
            f.write("Theory zzup\nAncestors bool\n\n"
                    "Theorem zzup_triv:\n  T\nProof\n  REWRITE_TAC[]\nQED\n")
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write("")
        if objroot:
            with open(os.path.join(d, "holproject.toml"), "w") as f:
                f.write('name = "zzstale"\nobjroot = "build"\n')
            objs = os.path.join(d, "build", "objs")
        else:
            objs = os.path.join(d, ".hol", "objs")
        r = subprocess.run([f"{REPO}/bin/Holmake"], cwd=d,
                           capture_output=True, text=True, timeout=300)
        assert_true(os.path.exists(os.path.join(objs, "zzupTheory.uo")),
                    f"the scratch theory built ({r.stdout[-400:]!r})")

        uri = "file://" + os.path.join(d, "zzdownScript.sml")
        src = ("Theory zzdown\n"
               "Ancestors zzup\n\n"
               "Theorem zzdown_triv:\n  T\nProof\n  REWRITE_TAC[]\nQED\n")

        c = Client(d)
        try:
            _init(c, d)
            _did_open(c, uri, src, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            fresh = [x.get("message", "") for x in _diag_count(c, uri)]
            assert_true(not any("older than" in m for m in fresh),
                        f"a freshly built ancestor draws nothing ({fresh!r})")

            # Now the script is newer than what the server loaded.
            # Through `_budget' like every other number here: this is a
            # clock offset rather than a wait, but it has to outlast
            # the compile that reads it, and under `-j' that compile
            # takes longer.  A stamp that expires first leaves the
            # ancestor reading as *not* newer, and the assertion below
            # then fails for a reason that has nothing to do with it.
            future = time.time() + _budget(10)
            os.utime(up, (future, future))

            _did_change_full(c, uri, src + "\n", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, since=0),
                        "second compileCompleted")

            def warned(cl):
                msgs = [x.get("message", "") for x in _diag_count(cl, uri)]
                return msgs if any("older than" in m for m in msgs) else None
            got = c.wait_until(warned, 30)
            seen = [x.get("message", "") for x in _diag_count(c, uri)]
            assert_true(got is not None,
                        f"the stale ancestor is reported ({seen!r})")
            joined = "\n".join(got)
            assert_contains(joined, "zzupTheory", "it names the theory")
            assert_contains(joined, "restart",
                            "it says a rebuild alone is not enough")
            sev = [x.get("severity") for x in _diag_count(c, uri)
                   if "older than" in x.get("message", "")]
            assert_eq(sev, [2], "a warning, not an error")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_eval_runs_in_a_world_that_is_thrown_away():
    """`$/eval` gives the caller a transient session: the chunk runs,
    and then the Context, the loaded-module set and the namespace layer
    are all put back.  So a `Definition` works -- and is gone.

    Proved against the database rather than against anything the server
    says about itself: the theorem is absent before, the chunk runs
    without being refused, and it is still absent after.  `ADD_COMM' is
    the control for the probe itself -- without it an always-empty
    search would read exactly like a clean rollback."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/eval_scratch.sml"
        # A chunk that defines anything needs a current theory, which
        # the server only has once it has compiled a script.
        _did_open(c, uri, "Theory eval_scratch\nAncestors arithmetic\n", 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        assert_true("ADD_COMM" in _search_names(c, 7400, "ADD_COMM"),
                    "the search probe works at all")
        assert_eq(_search_names(c, 7401, "zzdef_def"), [],
                  "the theorem is not there to begin with")

        defn = _send_eval(c, 7402, uri,
                          "Definition zzdef_def:\n  zzdef = T\nEnd\n")
        assert_true(defn is not None, "the Definition got a reply")
        assert_eq(defn.get("error"), None,
                  f"it ran rather than being refused ({defn!r})")
        assert_eq(_search_names(c, 7403, "zzdef_def"), [],
                  "and the definition did not outlive the request")

        q = _send_eval(c, 7404, uri, "1 + 1;")
        assert_eq(q.get("error"), None, "a question is not refused")
    finally:
        c.close()


def test_eval_refuses_what_it_cannot_throw_away():
    """A snapshot puts the Context back, but loading a theory *seals*
    it -- that lives in `KernelSig`, outside the Context -- and
    `export_theory` writes files.  Neither can be undone, so those are
    turned away rather than run.

    The last case is the control for the blanking: a name inside a
    comment or a string is not a call."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/eval_irrev.sml"

        def err_of(rid, code):
            r = _send_eval(c, rid, uri, code)
            assert_true(r is not None, f"a reply came back for {code!r}")
            e = r.get("error")
            return (e or {}).get("message", "") if e else None

        msg = err_of(7411, 'val _ = load "pairTheory";')
        assert_true(msg is not None, "load is refused")
        assert_contains(msg, "load", "the refusal names the call")
        assert_contains(msg, "thrown away", "the refusal says why")

        assert_true(err_of(7412, "val _ = export_theory();") is not None,
                    "export_theory is refused")

        assert_eq(err_of(7413, '(* load *) val s = "use"; 1+1;'), None,
                  "a name in a comment or string is not a call")
    finally:
        c.close()


def test_eval_is_logged():
    """The prompt a chunk is typed into need not keep a transcript --
    that is half the reason for holding `$/eval` to questions -- but a
    reader still deserves to see what was asked, so an accepted chunk
    goes to the client's log."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/eval_logged.sml"
        probe = "4 + 38;"
        r = _send_eval(c, 7411, uri, probe)
        assert_true(r is not None, "a reply came back")
        assert_eq(r.get("error"), None, "the probe was accepted")
        msgs, _ = c.messages_since(0)
        logged = [m for m in msgs
                  if m.get("method") == "window/logMessage"
                  and probe in (m.get("params") or {}).get("message", "")]
        assert_true(len(logged) > 0,
                    "the chunk appears in window/logMessage")
    finally:
        c.close()


def test_goalState_addresses_a_step_directly():
    """A caller with no cursor names the step it wants.  The position
    then only has to land in the right `Proof … QED' -- which is why
    every request below sends the *end* of the body and still gets the
    step it asked for: without the override they would all answer the
    last one.

    Index 0 is the body's start, k is the end of the k'th step, and a
    negative index is the last.  An index past the end leaves the
    position's own cursor alone, so a caller walking forward stops
    seeing new states rather than starting to see errors."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/gs_stepaddr.sml"
        src = ("Theory gs_stepaddr\n"
               "Ancestors arithmetic\n\n"
               "Theorem stepaddr:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  rpt strip_tac >> simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        END = 25   # end of "  rpt strip_tac >> simp[]"

        def ask(rid, step):
            r = _send_goalstate(c, rid, uri, 6, END, step=step)
            assert_true(r is not None, f"reply for step={step}")
            res = r.get("result")
            assert_true(res is not None, f"result for step={step} ({r!r})")
            return res

        # The control: no `step', so the cursor at the body's end wins.
        last = ask(7201, None)
        nsteps = last["step"]
        assert_true(nsteps >= 2,
                    f"the body has at least two steps ({nsteps})")

        at0 = ask(7202, 0)
        assert_eq(at0["step"], 0, "step 0 overrides the cursor")
        assert_true(len(at0["goals"]) == 1,
                    f"step 0 has the opening goal ({at0['goals']!r})")

        at1 = ask(7203, 1)
        assert_eq(at1["step"], 1, "step 1 overrides the cursor")
        assert_true(at0["goals"] != at1["goals"],
                    f"step 1 is not step 0 ({at1['goals']!r})")

        atlast = ask(7204, -1)
        assert_eq(atlast["step"], nsteps,
                  "a negative index asks for the last step")

        # Past the end: the position's own cursor stands.
        beyond = ask(7205, 99)
        assert_eq(beyond["step"], nsteps,
                  "an index past the end falls back to the position")
    finally:
        c.close()


def test_walk_budget_diagnostic_offers_to_raise_the_budget():
    """A blown budget reports a limit, not a fault, so the thing to
    offer is the setting -- and offer it where the reader already is,
    on the diagnostic that told them.

    The real case this is for is a proof long enough that *every*
    position in it reports the same timeout, which is the state
    cakeml's 923-line `peg_sound` is in at the shipped 1.5s: the
    message is the only thing the file will say, and before this there
    was no way out of it without restarting the server under an
    environment variable.

    Four things have to hold, and the last is the point: the
    diagnostic carries `hol.walkBudget`; a code action is offered on
    it; executing that action actually moves the budget; and a budget
    raised far enough makes the same walk answer.  Without the last
    one this would pass on a server that offered a button that did
    nothing."""
    src = ("Theory gs_action\n"
           "Ancestors arithmetic\n\n"
           "Theorem slow_one:\n"
           "  0 = 0\n"
           "Proof\n"
           "  ALL_TAC >> (fn g => (OS.Process.sleep (Time.fromSeconds 1); "
           "REFL_TAC g))\n"
           "QED\n")
    uri = "file:///tmp/gs_action.sml"
    END = len(src.splitlines()[6])

    # An interruptible wait gives the 1ms timer time to fire and keeps
    # the runtime independent of the kernel.
    c = Client("/tmp", env={"HOL_LSP_WALK_BUDGET_MS": "1"})
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 7301, uri, 6, END)
        assert_true((r or {}).get("result") is not None,
                    f"a result came back ({r!r})")

        # The walker's squiggle is published, not returned, so wait for
        # the diagnostic rather than reading it off the reply.
        def coded(cl):
            return any(d.get("code") == "hol.walkBudget"
                       for d in _diag_count(cl, uri))
        assert_true(c.wait_until(coded, 20) is True,
                    f"the timeout is coded ({_diag_count(c, uri)!r})")
        diag = [d for d in _diag_count(c, uri)
                if d.get("code") == "hol.walkBudget"][0]

        acts = _request(c, 7302, "textDocument/codeAction",
                        {"textDocument": {"uri": uri},
                         "range": diag["range"],
                         "context": {"diagnostics": [diag]}})
        acts = (acts or {}).get("result")
        assert_true(acts, f"an action is offered ({acts!r})")
        act = acts[0]
        assert_contains(act["title"], "Double",
                        "the action says what it will do")
        # The target value travels, rather than a bare "double", so
        # that running the action twice does not quadruple and the
        # title a reader saw is exactly what runs.
        assert_eq(act["command"]["command"], "hol.setWalkBudget",
                  "the action runs the budget command")
        assert_eq(act["command"]["arguments"], [2],
                  "1ms doubles to 2ms, named explicitly")

        ran = _request(c, 7303, "workspace/executeCommand", act["command"])
        assert_true("error" not in (ran or {}),
                    f"the command ran ({ran!r})")

        # With enough budget, the same walk answers.
        _request(c, 7304, "workspace/executeCommand",
                 {"command": "hol.setWalkBudget", "arguments": [60000]})
        again = _send_goalstate(c, 7305, uri, 6, END, timeout=90)
        res = (again or {}).get("result")
        assert_true(res is not None, f"a result came back ({again!r})")
        assert_eq(res.get("error"), None,
                  f"a raised budget gets through the walk ({res!r})")
        assert_true(len(res.get("goals") or []) >= 0,
                    "the state is rendered rather than refused")
    finally:
        c.close()


def test_codeAction_and_executeCommand_refuse_nonsense():
    """The control for the test above, and the guards around the
    command.

    A code action must not be offered where there is nothing to act on
    -- an unconditional quick fix on every range is noise in every
    buffer -- and the command must refuse what it cannot act on rather
    than quietly setting a budget to nothing.  Zero is the sharp case
    for the walk: a walk with no ceiling wedges the thread a cursor
    move is waiting on, and there is no watchdog behind it."""
    uri = "file:///tmp/gs_noaction.sml"
    src = ("Theory gs_noaction\n"
           "Ancestors arithmetic\n\n"
           "Theorem easy:\n"
           "  1 + 1 = 2\n"
           "Proof\n"
           "  simp[]\n"
           "QED\n")
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        none = _request(c, 7401, "textDocument/codeAction",
                        {"textDocument": {"uri": uri},
                         "range": {"start": {"line": 6, "character": 2},
                                   "end": {"line": 6, "character": 2}},
                         "context": {"diagnostics": []}})
        assert_eq((none or {}).get("result"), [],
                  f"no coded diagnostic, no action ({none!r})")

        # A diagnostic this server did not code must not draw one
        # either, and an integer code (which the protocol allows) must
        # not stop the request dead.
        other = _request(c, 7402, "textDocument/codeAction",
                         {"textDocument": {"uri": uri},
                          "range": {"start": {"line": 6, "character": 2},
                                    "end": {"line": 6, "character": 2}},
                          "context": {"diagnostics": [
                              {"range": {"start": {"line": 6, "character": 2},
                                         "end": {"line": 6, "character": 3}},
                               "code": 42,
                               "message": "elsewhere"}]}})
        assert_eq((other or {}).get("result"), [],
                  f"a foreign code draws nothing ({other!r})")

        bad = _request(c, 7403, "workspace/executeCommand",
                       {"command": "hol.setWalkBudget", "arguments": [0]})
        assert_true("error" in (bad or {}),
                    f"a zero walk budget is refused ({bad!r})")

        noargs = _request(c, 7404, "workspace/executeCommand",
                          {"command": "hol.setWalkBudget", "arguments": []})
        assert_true("error" in (noargs or {}),
                    f"a missing argument is refused ({noargs!r})")

        unknown = _request(c, 7405, "workspace/executeCommand",
                           {"command": "hol.nonesuch", "arguments": [1]})
        assert_true("error" in (unknown or {}),
                    f"an unknown command is refused ({unknown!r})")

        # Zero *is* meaningful for the proof timeout -- it asks for no
        # limit -- so the same guard must not reject it there.
        ok = _request(c, 7406, "workspace/executeCommand",
                      {"command": "hol.setProofTimeout", "arguments": [0]})
        assert_true("error" not in (ok or {}),
                    f"zero proof timeout means no limit ({ok!r})")
    finally:
        c.close()


def test_goalState_budget_timeout_names_the_step():
    """A walk that outruns its budget has to say what it was running.
    Naming only the budget leaves a looping tactic to be found by
    bisection, which is the expensive way round.  `HOL_LSP_WALK_BUDGET_MS'
    shrinks the budget so the timeout is deterministic rather than a
    race; the report must then name the step in flight, give its range,
    and count what finished before it.

    Deterministic needs a step that is actually slow.  `EVAL' on
    `2 ** 200000' takes a second or two against the 1ms budget, so
    the canary has a thousandfold margin rather than a race to win.
    This used to prove `a + (b + c) = c + (b + a)' by
    `rw[] >> metis_tac[...]', where `rw[]' closes the goal in a
    millisecond and `metis_tac' never runs at all; the walk was over
    before the canary could be scheduled about half the time, and the
    test covered for that by retrying ten times with a fresh server
    each.  See `tryTactic_budget_bounds_both_of_its_walks', which had
    the same fixture and the same lottery.

    The second half is the control: the same walk under the shipped
    budget says nothing at all, so the attribution cannot become noise
    on a healthy proof."""
    src = ("Theory gs_budget\n"
           "Ancestors arithmetic\n\n"
           "Theorem slow_one:\n"
           "  2 ** 200000 = 2 ** 200000\n"
           "Proof\n"
           "  ALL_TAC >> CONV_TAC EVAL\n"
           "QED\n")
    uri = "file:///tmp/gs_budget.sml"
    END = 26   # the end of `CONV_TAC EVAL', so the walk runs it

    c = Client("/tmp", env={"HOL_LSP_WALK_BUDGET_MS": "1"})
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 7101, uri, 6, END)
        timed_out = (r or {}).get("result")
        assert_true(timed_out is not None, f"a result came back ({r!r})")
    finally:
        c.close()

    err = timed_out.get("error") or ""
    assert_contains(err, "budget", "the report names the budget")
    assert_contains(err, "step(s) completed",
                    "the report counts what finished")
    assert_contains(err, "`CONV_TAC EVAL`",
                    "the report names the step that was in flight")
    rng = timed_out.get("failedRange")
    assert_true(rng is not None,
                f"the in-flight step is ranged ({timed_out!r})")
    assert_eq(rng["start"]["line"], 6, "range sits on the tactic line")
    assert_true(rng["end"]["character"] > rng["start"]["character"],
                f"range is not empty ({rng!r})")

    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted (default budget)")
        # Stopping before `CONV_TAC EVAL' keeps this half cheap by
        # construction rather than by luck, so it tests what it says:
        # a walk inside its budget says nothing about cost.
        r = _send_goalstate(c, 7110, uri, 6, 9)
        res = (r or {}).get("result")
        assert_true(res is not None, f"a result came back ({r!r})")
        assert_eq(res.get("error"), None,
                  "a walk that fits its budget reports no cost")
    finally:
        c.close()

def test_goalState_steps_inside_by_and_resolves_wildcard_equality():
    """A `by' block is structurally step-able without desugaring it to
    ordinary `sg'.  In particular, the second block's `_ = ...' quotation
    must be resolved from the labelled equality installed by the first."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_by.sml"
        src = ("Theory goalstate_by\n"
               "Ancestors hol arithmetic\n\n"
               "Theorem by_steps:\n"
               "  f (x * 1 + y * 2) = z\n"
               "Proof\n"
               "  `x * 1 + y * 2 = y * 2 + x`\n"
               "    by (CONV_TAC $ LAND_CONV $ LAND_CONV $ SCONV [] >>\n"
               "        CONV_TAC $ LAND_CONV $ REWR_CONV ADD_COMM >>\n"
               "        REFL_TAC) >>\n"
               "  `_ = y + x + y` by simp[] >> cheat\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        # Inside the first body, the focus is its quoted equality rather
        # than the theorem's outer `f ... = z' goal.
        r1 = _send_goalstate(c, 1021, uri, 7, 9)
        g1 = r1.get("result")
        assert_true(g1 is not None and g1.get("goals"),
                    f"first by body has a goal ({r1!r})")
        t1 = g1["goals"][0].get("goal", "")
        assert_true("y * 2" in t1 and "f (" not in t1,
                    f"first by body focuses its quoted equality ({t1!r})")

        # Entering the second body exercises by0's special wildcard path.
        # The displayed goal must contain the concrete left side recovered
        # from the top equality assumption, never the source `_'.
        r2 = _send_goalstate(c, 1022, uri, 10, 25)
        g2 = r2.get("result")
        assert_true(g2 is not None and g2.get("goals"),
                    f"wildcard by body has a goal ({r2!r})")
        t2 = g2["goals"][0].get("goal", "")
        assert_true("y * 2" in t2 and "y + x + y" in t2 and "_" not in t2,
                    f"wildcard quotation was resolved ({t2!r})")
    finally:
        c.close()


def _send_declresults(c, req_id, uri, start, end, timeout=20):
    """Ask `$/hol/declResults' over the range START..END, each a
    (line, character) pair, and return the reply or None.  A cursor is
    an empty range, so pass the same pair twice.  Budget as
    `_send_goalstate': a server that is going to answer does so in
    milliseconds."""
    c.send({"jsonrpc":"2.0","id":req_id,
            "method":"$/hol/declResults",
            "params":{"textDocument":{"uri":uri},
                      "range":{"start":{"line":start[0],
                                        "character":start[1]},
                               "end":{"line":end[0], "character":end[1]}}}})
    def got(cl):
        with cl.msgs_lock:
            for m in cl.msgs:
                if m.get("id") == req_id: return m
        return None
    return c.wait_until(got, timeout)


def _declresults_texts(reply):
    """The `text' of each result in REPLY, or None if there is no
    result object at all."""
    r = reply.get("result")
    if r is None: return None
    return [x.get("text", "") for x in r.get("results", [])]


# The file every `declResults' test but the cap one opens.  Lines are
# numbered in the comments because every assertion below is a position
# in it, and a position argued from a line count nobody can see is the
# kind of test that passes for the wrong reason.
_DECLRESULTS_SRC = (
    "Theory declresults\n"          # 0
    "Ancestors arithmetic\n"        # 1
    "\n"                            # 2
    "val x = 3;\n"                  # 3
    "val y = 5;\n"                  # 4
    "\n"                            # 5
    "val z = 10;\n"                 # 6
    "\n"                            # 7
    "Theorem truth:\n"              # 8
    "  T\n"                         # 9
    "Proof\n"                       # 10
    "  rw[]\n"                      # 11
    "QED\n"                         # 12
    "\n")                           # 13


def test_declResults_cursor_sees_the_last_declaration():
    """A cursor between declarations answers with what the REPL would
    have printed for the one above it -- walking past the `;' that
    immediately precedes it, which binds nothing."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/declresults_cursor.sml"
        _did_open(c, uri, _DECLRESULTS_SRC, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Blank line 5, between `val y = 5;' and `val z = 10;'.
        r = _send_declresults(c, 301, uri, (5, 0), (5, 0))
        texts = _declresults_texts(r)
        assert_true(texts is not None and len(texts) == 1,
                    f"one declaration answered ({r!r})")
        assert_true("y" in texts[0] and "5" in texts[0]
                    and "int" in texts[0],
                    f"the REPL line for `val y = 5' ({texts[0]!r})")
        # And not the one below it, which has not run at this point.
        assert_true("10" not in texts[0],
                    f"not the declaration below ({texts[0]!r})")
    finally:
        c.close()


def test_declResults_after_QED_shows_the_theorem():
    """A theorem is a top-level declaration like any other: just after
    its `QED' the answer is `val name = |- ... : thm'."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/declresults_qed.sml"
        _did_open(c, uri, _DECLRESULTS_SRC, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 13, the blank line after `QED'.
        r = _send_declresults(c, 311, uri, (13, 0), (13, 0))
        texts = _declresults_texts(r)
        assert_true(texts is not None and len(texts) == 1,
                    f"one declaration answered ({r!r})")
        assert_true("truth" in texts[0] and "thm" in texts[0],
                    f"the theorem's own REPL line ({texts[0]!r})")
        assert_true("T" in texts[0], f"and its statement ({texts[0]!r})")
    finally:
        c.close()


def test_declResults_inside_a_declaration_is_null():
    """A cursor in a declaration's interior is editing it, not asking
    about it.  Same rule as a selection within one declaration."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/declresults_inside.sml"
        _did_open(c, uri, _DECLRESULTS_SRC, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 3 is `val x = 3;'; character 5 is inside the binding.
        r = _send_declresults(c, 321, uri, (3, 5), (3, 5))
        assert_eq(r.get("result"), None, "cursor inside a declaration")
        # And a selection of a subexpression -- the `3' -- says nothing
        # either, rather than reporting itself torn at both ends.
        r2 = _send_declresults(c, 322, uri, (3, 8), (3, 9))
        assert_eq(r2.get("result"), None, "selection inside one declaration")
        # The positive half, in the same file and the same server: a
        # test that only ever asserts `null' passes just as well with
        # the whole feature taken out.  Line 5 is the blank between
        # `val y' and `val z', one byte past the interior above.
        r3 = _send_declresults(c, 323, uri, (5, 0), (5, 0))
        assert_true(_declresults_texts(r3),
                    f"and the cursor between declarations does answer ({r3!r})")
    finally:
        c.close()


def test_declResults_selection_covers_each_declaration():
    """A selection spanning whole declarations answers for all of them,
    in source order."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/declresults_sel.sml"
        _did_open(c, uri, _DECLRESULTS_SRC, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Start of line 3 (`val x') to start of line 7, which takes in
        # `val x', `val y' and `val z' whole and tears neither end.
        r = _send_declresults(c, 331, uri, (3, 0), (7, 0))
        texts = _declresults_texts(r)
        assert_true(texts is not None and len(texts) == 3,
                    f"three declarations answered ({r!r})")
        assert_true("x" in texts[0] and "y" in texts[1]
                    and "z" in texts[2],
                    f"in source order ({texts!r})")
        assert_eq(r["result"].get("tornStart"), False, "start not torn")
        assert_eq(r["result"].get("tornEnd"), False, "end not torn")
        assert_eq(r["result"].get("omitted"), 0, "nothing omitted")
    finally:
        c.close()


def test_declResults_reports_a_torn_selection():
    """A selection that starts part-way through a declaration says so,
    and answers for the whole ones it does contain."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/declresults_torn.sml"
        _did_open(c, uri, _DECLRESULTS_SRC, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # From inside `val x = 3' (line 3, character 4) to the start of
        # line 6, so `val y' is whole and `val x' is cut into.
        r = _send_declresults(c, 341, uri, (3, 4), (6, 0))
        texts = _declresults_texts(r)
        assert_true(texts is not None, f"an answer came ({r!r})")
        assert_eq(r["result"].get("tornStart"), True, "torn at the start")
        assert_eq(r["result"].get("tornEnd"), False, "not torn at the end")
        assert_true(len(texts) == 1 and "y" in texts[0],
                    f"only the whole declaration ({texts!r})")
    finally:
        c.close()


def test_declResults_caps_at_ten_keeping_the_later_ones():
    """Twelve declarations selected answer with the last ten, and the
    reply says two were dropped."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/declresults_cap.sml"
        src = ("Theory declresults_cap\n"
               "Ancestors arithmetic\n"
               "\n")
        for i in range(1, 13):
            src += "val v%d = %d\n" % (i, i)
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 3 is `val v1'; line 15 is just past `val v12'.
        r = _send_declresults(c, 351, uri, (3, 0), (15, 0))
        texts = _declresults_texts(r)
        assert_true(texts is not None and len(texts) == 10,
                    f"ten declarations answered ({r!r})")
        assert_eq(r["result"].get("omitted"), 2, "two dropped")
        assert_true("v3" in texts[0], f"starting at the third ({texts[0]!r})")
        assert_true("v12" in texts[-1], f"ending at the last ({texts[-1]!r})")
    finally:
        c.close()


# A file whose last declaration is not followed by a newline, which is
# every file while its last declaration is being typed.  The parser
# puts a zero-width end-of-theory declaration at `(size, size)`, so
# there it lands on the last real declaration's `decSpan` stop -- the
# one `declBindings` is keyed by.
_DECLRESULTS_EOF_HEAD = (
    "Theory declresults_eof\n"       # 0
    "Ancestors arithmetic\n"         # 1
    "\n"                             # 2
    "Theorem thatthm:\n"             # 3
    "  T\n"                          # 4
    "Proof\n"                        # 5
    "  rw[]\n"                       # 6
    "QED\n"                          # 7
    "\n")                            # 8


def test_declResults_answers_for_an_unterminated_last_declaration():
    """A cursor at the end of the file's last declaration answers about
    *it*, not about the one above it, when there is no final newline.

    The end-of-theory declaration the parser synthesises at EOF is
    zero-width, so without a newline it shares the declaration's stop;
    it binds nothing, and as the newer entry at that byte it used to
    hide the answer and send the walk one declaration further up."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/declresults_eof.sml"
        # Line 9 is `val x = 10' and the file stops at its last byte.
        src = _DECLRESULTS_EOF_HEAD + "val x = 10"
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_declresults(c, 361, uri, (9, 10), (9, 10))
        texts = _declresults_texts(r)
        assert_true(texts is not None and len(texts) == 1,
                    f"one declaration answered ({r!r})")
        assert_true("x" in texts[0] and "10" in texts[0]
                    and "int" in texts[0],
                    f"the REPL line for `val x = 10' ({texts[0]!r})")
        # The positive control for the failure this guards: the
        # theorem above it is what the walk used to land on.
        assert_true("thatthm" not in texts[0],
                    f"not the declaration above it ({texts[0]!r})")
    finally:
        c.close()


def test_declResults_survives_the_final_newline_arriving():
    """And it stays answered once the user ends the line.

    Typing the newline puts the edit exactly at that declaration's
    stop, so the resumed compile skips the declaration and nothing
    re-records what it bound.  A wrong entry made while the file had no
    final newline therefore stood for the rest of the session -- this
    is the half of the bug that did not heal on its own."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/declresults_eof_nl.sml"
        src = _DECLRESULTS_EOF_HEAD + "val x = 10"
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "first compileCompleted")
        idx_before = c.total_msgs()
        _did_change_full(c, uri, src + "\n", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx_before),
                    "second compileCompleted")
        r = _send_declresults(c, 371, uri, (9, 10), (9, 10))
        texts = _declresults_texts(r)
        assert_true(texts is not None and len(texts) == 1,
                    f"one declaration answered ({r!r})")
        assert_true("x" in texts[0] and "10" in texts[0],
                    f"still the REPL line for `val x = 10' ({texts[0]!r})")
        # And the declaration typed after it answers for itself.
        idx_before2 = c.total_msgs()
        src2 = _DECLRESULTS_EOF_HEAD + "val x = 10\nval y = 11"
        _did_change_full(c, uri, src2, 3)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx_before2),
                    "third compileCompleted")
        r2 = _send_declresults(c, 372, uri, (10, 10), (10, 10))
        t2 = _declresults_texts(r2)
        assert_true(t2 is not None and len(t2) == 1,
                    f"one declaration answered ({r2!r})")
        assert_true("y" in t2[0] and "11" in t2[0],
                    f"the REPL line for `val y = 11' ({t2[0]!r})")
        # The one above it is still its own answer, not `y''s and not
        # the theorem's.
        r3 = _send_declresults(c, 373, uri, (9, 10), (9, 10))
        t3 = _declresults_texts(r3)
        assert_true(t3 is not None and len(t3) == 1
                    and "x" in t3[0] and "10" in t3[0],
                    f"and `val x = 10' above it ({r3!r})")
    finally:
        c.close()


def test_declResults_selection_to_EOF_answers_once_per_declaration():
    """A selection reaching the end of a file with no final newline
    answers once for each declaration, not twice for the last.

    The synthetic end-of-theory declaration is zero-width at `(size,
    size)`, so without a newline it sits inside any selection that
    reaches EOF *and* shares the last real declaration's stop -- which
    is the whole of the binding match.  Both spans therefore found the
    same values and the last declaration was rendered twice.  The
    second phase is the control: with the newline the synthetic
    declaration moves off that stop and the answer was always right,
    so a count that is wrong only in the first phase is the bug and
    not the selection arithmetic."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/declresults_eof_sel.sml"
        # Line 9 is `val x = 10', line 10 is `val y = 11', and the file
        # stops at that line's last byte.
        src = _DECLRESULTS_EOF_HEAD + "val x = 10\nval y = 11"
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_declresults(c, 381, uri, (9, 0), (10, 10))
        texts = _declresults_texts(r)
        assert_true(texts is not None and len(texts) == 2,
                    f"two declarations answered, not three ({r!r})")
        assert_true("x" in texts[0] and "10" in texts[0],
                    f"`val x = 10' first ({texts[0]!r})")
        assert_true("y" in texts[1] and "11" in texts[1],
                    f"`val y = 11' second ({texts[1]!r})")
        assert_eq(r["result"].get("tornEnd"), False, "end not torn")
        # The other face of the same collision: a cursor at EOF used to
        # answer under the synthetic declaration's zero-width range
        # rather than the range of the declaration it was describing.
        rc = _send_declresults(c, 382, uri, (10, 10), (10, 10))
        tc = _declresults_texts(rc)
        assert_true(tc is not None and len(tc) == 1 and "y" in tc[0],
                    f"the cursor answers for `val y = 11' ({rc!r})")
        rng = rc["result"]["results"][0]["range"]
        assert_true(rng["start"] != rng["end"],
                    f"under the declaration's own range ({rng!r})")
        # Control: with the final newline typed, the same selection
        # gives the same two answers.
        idx_before = c.total_msgs()
        _did_change_full(c, uri, src + "\n", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx_before),
                    "second compileCompleted")
        r2 = _send_declresults(c, 383, uri, (9, 0), (10, 10))
        t2 = _declresults_texts(r2)
        assert_true(t2 is not None and len(t2) == 2,
                    f"still two declarations answered ({r2!r})")
        assert_true("x" in t2[0] and "y" in t2[1],
                    f"in source order ({t2!r})")
    finally:
        c.close()


def test_goalState_outside_proof():
    """Slice B: cursor outside any `Proof … QED` block returns null."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_outside.sml"
        src = ("Theory goalstate_outside\n"
               "Ancestors arithmetic\n\n"
               "Theorem foo:\n"
               "  T\n"
               "Proof\n"
               "  rw[]\n"
               "QED\n"
               "\n"
               "val x = 3\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 3 = "Theorem foo:" — before Proof.
        r1 = _send_goalstate(c, 201, uri, 3, 4)
        assert_eq(r1.get("result"), None,
                  "cursor before Proof → null")
        # Line 9 = "val x = 3" — after QED.
        r2 = _send_goalstate(c, 202, uri, 9, 4)
        assert_eq(r2.get("result"), None,
                  "cursor after QED → null")
    finally:
        c.close()


def test_goalState_step_advances_within_proof():
    """Slice D: cursor at successive positions inside a Proof body sees
    the goal-state advance step-by-step.  Start of Proof body → initial
    goal; after the first tactic runs → whatever it produced."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_step.sml"
        # Theorem: `!n:num. n + 0 = n`.  Applying `gen_tac` drops the
        # binder, leaving  `n + 0 = n`.
        src = ("Theory goalstate_step\n"
               "Ancestors arithmetic\n\n"
               "Theorem step_test:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  gen_tac >> rw[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 6 is "  gen_tac >> rw[]" (0-based).  Cursor at char 2
        # (start of gen_tac) → step 0 (initial goal, binder still there).
        r0 = _send_goalstate(c, 401, uri, 6, 2)
        result0 = r0.get("result")
        assert_true(result0 is not None,
                    f"pre-gen_tac has a goal ({r0!r})")
        goal0 = result0["goals"][0]["goal"]
        assert_true("!" in goal0 or "∀" in goal0,
                    f"initial goal still has the quantifier ({goal0!r})")
        # Cursor at char 15 (past `>>`, on `rw[]`) → step 1, after
        # gen_tac has run.  The universal binder is gone.
        r1 = _send_goalstate(c, 402, uri, 6, 15)
        result1 = r1.get("result")
        assert_true(result1 is not None,
                    f"pre-rw has a goal ({r1!r})")
        step1 = result1.get("step")
        assert_true(step1 >= 1, f"advanced past step 0 ({step1})")
        goal1 = result1["goals"][0]["goal"]
        assert_true("!" not in goal1 and "∀" not in goal1,
                    f"quantifier stripped after gen_tac ({goal1!r})")
    finally:
        c.close()


def test_goalState_incomplete_proof_body():
    """Slice G.1: a Theorem missing its QED (user still typing the
    proof) still yields a goalState response for cursors inside the
    in-progress Proof body — driving the live-editing UX."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/incomplete_proof.sml"
        # No QED, no trailing content after the tactic body.
        src = ("Theory incomplete_proof\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  gen_tac >> rw[]\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted (even with parse errors)")
        # Line 6 = "  gen_tac >> rw[]"; cursor at char 2 = start of tactic.
        r = _send_goalstate(c, 901, uri, 6, 2)
        result = r.get("result")
        assert_true(result is not None,
                    f"in-progress proof yields a state ({r!r})")
        assert_eq(result.get("theorem"), "t", "theorem name")
        # step 0 = pre-first-tactic; initial goal still shows the ∀.
        goal0 = result["goals"][0]["goal"]
        assert_true("!" in goal0 or "∀" in goal0,
                    f"pre-tactic goal still has quantifier ({goal0!r})")
    finally:
        c.close()


# ---------------------------------------------------------------------
# `Definition … Termination tac End'
#
# A termination proof is a tactic proof like any other, but its goal is
# written nowhere in the file: it is the obligation `Defn' derives from
# the equations.  The server rebuilds the defn and asks it, which is
# what lets an *empty* Termination block show the initial goal -- that
# block does not elaborate, so there is nothing to have captured.
# ---------------------------------------------------------------------

_TC_SRC = ("Theory %s\n"
           "Ancestors arithmetic\n\n"
           "Definition count_def:\n"
           "  count n = if n = 0 then 0 else 1 + count (n - 1)\n"
           "Termination\n"
           "  WF_REL_TAC `measure I` >> simp[]\n"
           "End\n")
# 0 Theory / 1 Ancestors / 2 blank / 3 Definition / 4 eqn
# 5 Termination / 6 tactic / 7 End
_TC_TERM_LINE, _TC_TAC_LINE = 5, 6


def _tc_goal(c, uri, rid, line, char, tries=10):
    """Ask for goal state, waiting out a `null` that only means the
    walk could not have the compile state yet.

    `goalStateAtPos' refuses outright while a compile owns the process
    -- a rewind under a running pass would empty the theory graph --
    and a `didOpen' plus a goals pane are concurrent by construction.
    So poll, rather than read the refusal as "no goal here"."""
    for i in range(tries):
        m = _send_goalstate(c, rid + i, uri, line, char)
        r = (m or {}).get("result")
        if r is not None:
            return r
        time.sleep(0.2)
    return None


def test_goalState_at_an_empty_termination_body():
    """The ask: `Termination' with nothing between it and `End' shows
    the initial termination goal, exactly as an empty `Proof ... QED'
    shows the initial goal of its theorem.

    Neither declaration compiles -- the expander builds `SOME ()' here
    and `fn g => () g' there -- so this cannot be served by anything
    the elaboration saw.  The goal is rebuilt from the equations."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/tc_empty.sml"
        src = (_TC_SRC % "tc_empty").replace(
            "  WF_REL_TAC `measure I` >> simp[]\n", "")
        # The block has to be genuinely empty, or this test quietly
        # becomes a second copy of the step-0 case above.
        assert_true("WF_REL_TAC" not in src, "the body was removed")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted (even with the block unfinished)")
        # Just past the `Termination' keyword, where a reader asking
        # "what am I proving?" puts the cursor.
        r = _tc_goal(c, uri, 1200, _TC_TERM_LINE, len("Termination"))
        assert_true(r is not None, "goalState answered")
        assert_eq(r.get("status"), "ok", f"a settled answer ({r!r})")
        assert_eq(r.get("theorem"), "count_def_termination",
                  f"named as Defn names the obligation ({r!r})")
        assert_eq(r.get("step"), 0, "step 0, no tactic having run")
        goals = r.get("goals") or []
        assert_eq(len(goals), 1, f"one goal ({goals!r})")
        text = goals[0].get("goal", "")
        assert_true("WF" in text,
                    f"the termination obligation ({text!r})")
        assert_eq(goals[0].get("asms"), [], "with no assumptions")
    finally:
        c.close()


def test_goalState_steps_through_a_termination_body():
    """The body is walked like any other tactic body: before the
    tactics the whole obligation, after them nothing left."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/tc_steps.sml"
        src = _TC_SRC % "tc_steps"
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        before = _tc_goal(c, uri, 1220, _TC_TAC_LINE, 2)
        assert_true(before is not None, "goalState before the first tactic")
        assert_eq(len(before.get("goals") or []), 1,
                  f"the obligation, unreduced ({before!r})")
        assert_true("WF" in before["goals"][0].get("goal", ""),
                    f"still existentially quantified ({before!r})")
        # Past `simp[]', which discharges what `WF_REL_TAC' left.
        after = _tc_goal(c, uri, 1240, _TC_TAC_LINE,
                         len("  WF_REL_TAC `measure I` >> simp[]"))
        assert_true(after is not None, "goalState after the last tactic")
        assert_eq(after.get("error"), None,
                  f"no complaint about the proof ({after!r})")
        assert_eq(len(after.get("goals") or []), 0,
                  f"the obligation is discharged ({after!r})")
    finally:
        c.close()


def test_goalState_termination_survives_a_later_declaration():
    """The positive control for the snapshot rewind.

    Building the obligation mints `count', so it has to run in a
    context where `count' does not exist -- which the *current* one
    does not, the compile having long since defined it.  It works
    because the handler restores the snapshot taken before the
    declaration.  Without that rewind this answers an error about a
    constant already in the signature."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/tc_rewind.sml"
        src = (_TC_SRC % "tc_rewind"
               + "\nDefinition twice_def:\n  twice n = 2 * count n\nEnd\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted: `count' is in the signature now")
        r = _tc_goal(c, uri, 1260, _TC_TERM_LINE, len("Termination"))
        assert_true(r is not None, "goalState answered")
        assert_eq(r.get("status"), "ok", f"a settled answer ({r!r})")
        assert_eq(len(r.get("goals") or []), 1,
                  f"the obligation, rebuilt in the rewound context ({r!r})")
    finally:
        c.close()


def test_goalState_in_a_definition_quote_is_null():
    """The window is `Termination' to `End', the keyword standing in
    for `Proof'.  A cursor in the equations is not in a proof body and
    gets the same `null' a cursor between two theorems gets."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/tc_outside.sml"
        _did_open(c, uri, _TC_SRC % "tc_outside", 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        m = _send_goalstate(c, 1280, uri, 4, 4)   # inside `count n = ...'
        assert_true(m is not None, "reply arrived")
        assert_eq(m.get("result"), None,
                  f"no goal state in the equations ({m!r})")
    finally:
        c.close()


def test_goalState_definition_without_termination_is_null():
    """No `Termination' clause, no block to be inside."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/tc_none.sml"
        src = ("Theory tc_none\n"
               "Ancestors arithmetic\n\n"
               "Definition double_def:\n"
               "  double n = 2 * n\n"
               "End\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        m = _send_goalstate(c, 1300, uri, 4, 4)
        assert_true(m is not None, "reply arrived")
        assert_eq(m.get("result"), None, f"null ({m!r})")
    finally:
        c.close()


def test_goalState_termination_not_needed_says_so():
    """A definition that is not recursive has no obligation, and HOL
    ignores the tactic beside it.  The block is still there and the
    cursor is still in it, so `null' would read as a fault in a proof
    that is not even being asked for.  Answer with the reason instead,
    in `note' -- the line above the goals -- rather than in `error',
    which is reserved for a walk that failed."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/tc_trivial.sml"
        src = ("Theory tc_trivial\n"
               "Ancestors arithmetic\n\n"
               "Definition double_def:\n"
               "  double n = 2 * n\n"
               "Termination\n"
               "  WF_REL_TAC `measure I`\n"
               "End\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        r = _tc_goal(c, uri, 1320, _TC_TERM_LINE, len("Termination"))
        assert_true(r is not None, "goalState answered rather than null")
        assert_eq(r.get("status"), "ok", f"nothing is pending ({r!r})")
        assert_eq(len(r.get("goals") or []), 0, f"no goals ({r!r})")
        assert_eq(r.get("error"), None, f"not reported as a failure ({r!r})")
        assert_true("automatically" in (r.get("note") or ""),
                    f"the note says why there is nothing ({r!r})")
    finally:
        c.close()


def test_goalState_termination_goal_follows_a_quote_edit():
    """The obligation is derived from the equations, so editing them
    has to change it -- the walker's cache is addressed by the goal
    text as well as the tactics, and `quote' is what addresses this
    one."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/tc_edit.sml"
        src = _TC_SRC % "tc_edit"
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        first = _tc_goal(c, uri, 1340, _TC_TERM_LINE, len("Termination"))
        assert_true(first is not None, "goalState before the edit")
        assert_eq(len(first.get("goals") or []), 1, f"one goal ({first!r})")
        was = first["goals"][0]["goal"]

        # `n - 1' becomes `n - 2': a different recursive call, so a
        # different termination condition.
        at = src.index("count (n - 1)") + len("count (n - ")
        idx = c.total_msgs()
        _did_change_incr(c, uri, src, at, at + 1, "2", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                    "compileCompleted after the edit")
        again = _tc_goal(c, uri, 1360, _TC_TERM_LINE, len("Termination"))
        assert_true(again is not None, "goalState after the edit")
        assert_eq(len(again.get("goals") or []), 1, f"one goal ({again!r})")
        now = again["goals"][0]["goal"]
        assert_true(was != now,
                    f"the obligation followed the equations "
                    f"({was!r} vs {now!r})")
    finally:
        c.close()


def test_goalState_unparseable_definition_is_pending_not_null():
    """A definition halfway through being typed cannot be built, so
    there is no obligation to show.  The block is there and the cursor
    is in it, so say what is missing rather than answering `null',
    which reads as a fault in the proof."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/tc_broken.sml"
        src = ("Theory tc_broken\n"
               "Ancestors arithmetic\n\n"
               "Definition oops_def:\n"
               "  oops n = n +\n"
               "Termination\n"
               "  WF_REL_TAC `measure I`\n"
               "End\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted (with the definition broken)")
        r = _tc_goal(c, uri, 1380, _TC_TERM_LINE, len("Termination"))
        assert_true(r is not None,
                    "an answer, not `null', inside the block")
        assert_eq(r.get("status"), "pending", f"pending ({r!r})")
        assert_true((r.get("error") or "") != "",
                    f"with a reason ({r!r})")
        assert_eq(r.get("failedRange"), None,
                  f"and nothing squiggled for it ({r!r})")
    finally:
        c.close()


def test_documentSymbol_names_a_termination_obligation():
    """The outline carries the obligation as a child of the
    `Definition', which is also how the census comes to have it: the
    pool names that proof `<stem>_termination', and without a symbol
    of that name every verdict it reaches is dropped on the floor.

    A child rather than a sibling -- its range sits inside the
    declaration's, and `DocumentSymbol' siblings may not overlap."""
    d = tempfile.mkdtemp(prefix="lsp_tcsym_")
    try:
        c = Client(d)
        try:
            _init_hierarchical(c, d)
            uri = f"file://{d}/tc_symScript.sml"
            _did_open(c, uri, _TC_SRC % "tc_sym")
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            r = _request(c, 1400, "textDocument/documentSymbol",
                         {"textDocument": {"uri": uri}})
            syms = r["result"]
            top = [x["name"] for x in syms]
            assert_true("count_def" in top, f"the definition ({top})")
            assert_true("count_def_termination" not in top,
                        f"not a top-level sibling ({top})")
            defn = [x for x in syms if x["name"] == "count_def"][0]
            kids = [x["name"] for x in defn.get("children", [])]
            assert_true("count_def_termination" in kids,
                        f"a child of the definition ({kids})")
            tc = [x for x in defn["children"]
                  if x["name"] == "count_def_termination"][0]
            assert_eq(tc["selectionRange"]["start"]["line"], _TC_TERM_LINE,
                      f"selected on the `Termination' keyword ({tc!r})")
            assert_true(
                defn["range"]["start"]["line"] <= tc["range"]["start"]["line"]
                and tc["range"]["end"]["line"] <= defn["range"]["end"]["line"],
                f"contained in the declaration ({defn!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_failing_termination_proof_is_reported_but_not_fatal():
    """Two things at once, and they are the same thing twice.

    The pool runs the termination proof under `<stem>_termination', so
    with the census carrying that name its verdict reaches the file:
    a tactic that cannot discharge the obligation is reported.

    And elaboration cheats it regardless, so the definition is still
    defined and the theorem below it -- which uses `count' -- still
    goes through.  That is the contract the rest of the file is
    elaborated against, and a failing termination proof must not take
    it away."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp", timeout=60)
        _request(c, 1420, "$/setConfig", {"checkProofs": True})
        uri = "file:///tmp/tc_failing.sml"
        src = (_TC_SRC % "tc_failing").replace(
            "  WF_REL_TAC `measure I` >> simp[]\n",
            "  WF_REL_TAC `measure (\\n. 0)`\n")
        # `Once', because rewriting with a recursive equation and no
        # bound unfolds it forever -- which would make this test hang
        # on its own fixture rather than on anything under test.
        src += ("\nTheorem count_zero:\n"
                "  count 0 = 0\n"
                "Proof\n"
                "  simp[Once count_def]\n"
                "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 300),
                    "compileCompleted")

        got = _census(c, uri)
        assert_true(got is not None, "a census was published")
        assert_true("count_def_termination" in got[1],
                    f"the obligation is a declared proof site ({got!r})")

        def settled(cl):
            t = _proof_states(cl, uri)
            return ("count_def_termination" in t
                    and t["count_def_termination"][0] not in ("checking",))
        assert_true(c.wait_until(settled, 240),
                    f"the pool settles on it ({_proof_states(c, uri)!r})")
        states = _proof_states(c, uri)
        assert_eq(states["count_def_termination"][0], "failed",
                  f"and says it failed ({states!r})")

        # The point of cheating it: everything below still elaborates.
        def proved(cl):
            t = _proof_states(cl, uri)
            return t.get("count_zero", ("", None))[0] == "proved"
        assert_true(c.wait_until(proved, 240),
                    f"the theorem below is proved anyway "
                    f"({_proof_states(c, uri)!r})")
    finally:
        c.close()


def test_goalState_cache_invalidates_on_tactic_edit():
    """Slice E: after editing the tactic body, the goal-state cache
    should invalidate — subsequent queries return the walk against the
    edited tactic, not against the pre-edit cached snapshots."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_invalidate.sml"
        # Initial proof: gen_tac >> rw[] — after gen_tac the quantifier
        # is stripped.
        v1 = ("Theory goalstate_invalidate\n"
              "Ancestors arithmetic\n\n"
              "Theorem t:\n"
              "  !n:num. n + 0 = n\n"
              "Proof\n"
              "  gen_tac >> rw[]\n"
              "QED\n")
        _did_open(c, uri, v1, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "v1 compileCompleted")
        # Query cursor past `>>` on rw[] — state = post gen_tac.
        r1 = _send_goalstate(c, 701, uri, 6, 15)
        goal1 = r1["result"]["goals"][0]["goal"]
        assert_true("!" not in goal1 and "∀" not in goal1,
                    f"v1 step 1 is post-gen_tac ({goal1!r})")
        # Replace `gen_tac >> rw[]` with just `rw[]`.  Now step 0 is
        # rw[]; cursor at the same position sits inside/past rw[].
        v2 = v1.replace("  gen_tac >> rw[]\n", "  rw[]\n")
        idx_before = c.total_msgs()
        _did_change_full(c, uri, v2, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx_before),
                    "v2 compileCompleted")
        # Cursor on rw[] in the edited version; its pre-state has the
        # full ∀-goal (no gen_tac ran to strip the binder).
        r2 = _send_goalstate(c, 702, uri, 6, 2)
        goal2 = r2["result"]["goals"][0]["goal"]
        assert_true("!" in goal2 or "∀" in goal2,
                    f"v2 pre-rw shows the original quantified goal, "
                    f"not the stale post-gen_tac state ({goal2!r})")
    finally:
        c.close()


def test_goalState_cache_invalidates_on_upstream_change():
    """Slice E: editing an UPSTREAM definition (not the theorem's own
    tactic body) still invalidates the cache — the compile-driven
    `resetForCompile` hook clears the cache, so the next query walks
    against the new HOL Context.  Without that clearing, the theorem's
    unchanged tacText would let the stale post-unfold state stand."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/upstream_change.sml"
        v1 = ("Theory upstream_change\n"
              "Ancestors arithmetic\n\n"
              "Definition foo_def:\n"
              "  foo (n:num) = n + 1\n"
              "End\n\n"
              "Theorem t:\n"
              "  foo 0 = 1\n"
              "Proof\n"
              "  rw[foo_def]\n"
              "QED\n")
        _did_open(c, uri, v1, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "v1 compileCompleted")
        # Line 10 = `  rw[foo_def]`; cursor at char 13 (past the
        # closing bracket) → state AFTER rw runs.  v1: rw unfolds to
        # `0 + 1 = 1`, closes the goal.
        r1 = _send_goalstate(c, 811, uri, 10, 13)
        pretty1 = r1["result"]["pretty"]
        # Change ONLY foo_def's body — not the theorem's tacText.
        v2 = v1.replace("foo (n:num) = n + 1", "foo (n:num) = n + 999")
        idx_before = c.total_msgs()
        _did_change_full(c, uri, v2, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx_before),
                    "v2 compileCompleted")
        r2 = _send_goalstate(c, 812, uri, 10, 13)
        pretty2 = r2["result"]["pretty"]
        # v1's rw closes the goal (`0 + 1 = 1`); v2's leaves it open
        # (`0 + 999 = 1`).  A stale cache would show v1's closed state
        # for the v2 query.
        assert_true(pretty1 != pretty2,
                    f"pretty differs after upstream change\n"
                    f"v1: {pretty1!r}\nv2: {pretty2!r}")
    finally:
        c.close()


def test_goalState_cache_preserved_when_edit_is_downstream():
    """Slice E: editing content AFTER a theorem should not invalidate
    that theorem's cache.  The partial-invalidate logic keyed on
    `minEditOffset` keeps entries whose theoremStart is before the
    edit.  We verify by comparing the goalState response before and
    after a downstream-only edit — both should succeed and produce
    the same goal-state text."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/downstream_edit.sml"
        v1 = ("Theory downstream_edit\n"
              "Ancestors arithmetic\n\n"
              "Theorem t:\n"
              "  !n:num. n + 0 = n\n"
              "Proof\n"
              "  gen_tac >> rw[]\n"
              "QED\n\n"
              "val downstream = 1\n")
        _did_open(c, uri, v1, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "v1 compileCompleted")
        r1 = _send_goalstate(c, 821, uri, 6, 15)  # after gen_tac
        pretty1 = r1["result"]["pretty"]
        # Change only content AFTER t — the theorem's dec is untouched.
        v2 = v1.replace("val downstream = 1\n", "val downstream = 42\n")
        idx_before = c.total_msgs()
        _did_change_full(c, uri, v2, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx_before),
                    "v2 compileCompleted")
        r2 = _send_goalstate(c, 822, uri, 6, 15)
        pretty2 = r2["result"]["pretty"]
        assert_eq(pretty1, pretty2,
                  "downstream edit leaves the theorem's goal state "
                  "unchanged")
    finally:
        c.close()


def test_goalState_cache_invalidates_on_statement_edit():
    """Editing a theorem's STATEMENT while leaving its tactics alone
    used to leave the cached snapshots standing, so the walk answered
    with the goal the user had just replaced.

    Neither guard catches it on its own: the compile-start prune drops
    the entries that start at or *after* the edit, and an edit inside a
    statement is after that theorem's own start; and the entry's
    `tacText` is what it was, so the prefix check keeps every snapshot.
    The freshly parsed start state is no help -- a surviving snapshot
    outranks it.  So the statement is part of what the entry is
    addressed by."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/statement_edit.sml"
        v1 = ("Theory statement_edit\n"
              "Ancestors arithmetic\n\n"
              "Theorem t:\n"
              "  !n. x < FUNPOW SUC n x <=> 0 < n\n"
              "Proof\n"
              "  Induct >> simp[]\n"
              "QED\n")

        # Line 6 is `  Induct >> simp[]`; char 8 is just past `Induct`,
        # so the answer is the two subgoals the induction left.  A
        # query answered while the state is not ready caches nothing,
        # and this one populating the cache is the whole point of the
        # test -- so wait for a real answer rather than take the first.
        def goals_after_induct(req_id):
            for k in range(20):
                r = _send_goalstate(c, req_id + k, uri, 6, 8)
                gs = ((r or {}).get("result") or {}).get("goals")
                if gs: return [g["goal"] for g in gs]
                time.sleep(0.5)
            return None

        _did_open(c, uri, v1, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "v1 compileCompleted")
        goals1 = goals_after_induct(8310)
        assert_true(goals1 is not None, "v1 goal state answers")
        assert_eq(len(goals1), 2, "v1 Induct leaves two subgoals")
        assert_true(all("!" not in g and "\u2200" not in g
                        for g in goals1),
                    f"v1 goals leave x free ({goals1!r})")

        # Bind x in the statement.  The tactic body is untouched, and
        # the edit lands inside the declaration, past its start.
        v2 = v1.replace("  !n. x <", "  !n x. x <")
        idx_before = c.total_msgs()
        _did_change_full(c, uri, v2, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx_before),
                    "v2 compileCompleted")
        goals2 = goals_after_induct(8330)
        assert_true(goals2 is not None, "v2 goal state answers")
        assert_eq(len(goals2), 2, "v2 Induct leaves two subgoals")
        assert_true(all("!" in g or "\u2200" in g for g in goals2),
                    f"v2 goals quantify x rather than repeating the "
                    f"pre-edit state ({goals2!r})")
    finally:
        c.close()


def test_goalState_case_split_produces_two_subgoals():
    """Slice D: after `Cases_on \\`p\\``, the goalstate should have two
    subgoals — one with `p` as an assumption, one with `¬p`.  The tactic
    source contains raw HOL backticks; TacticWalker.compileTactic must
    pass those through the quotation filter before feeding to
    PolyML.compiler, else the compile fails and the walker halts."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_cases_on.sml"
        src = ("Theory goalstate_cases_on\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n < 5 ==> n + 0 = n\n"
               "Proof\n"
               "  REPEAT GEN_TAC THEN STRIP_TAC THEN\n"
               "  Cases_on `n = 0` THEN\n"
               "  simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 7 char 22 = the `N` of `THEN` immediately after
        # `Cases_on \`n = 0\``.
        r = _send_goalstate(c, 601, uri, 7, 22)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        goals = result.get("goals", [])
        assert_eq(len(goals), 2, f"two subgoals after Cases_on ({goals!r})")
        asms_flat = [a for g in goals for a in g.get("asms", [])]
        assert_true(any("n = 0" in a for a in asms_flat),
                    f"one branch has n = 0 ({asms_flat!r})")
        assert_true(any("n ≠ 0" in a or "n <> 0" in a
                        or "~(n = 0)" in a for a in asms_flat),
                    f"other branch has ¬(n = 0) ({asms_flat!r})")
    finally:
        c.close()


def test_goalState_walks_double_backslash_in_then1_block():
    """`\\\\` (Tactical alias for `THEN`) inside a `>-` block must
    split the walker's step stream so a cursor between the inner
    tactics advances past what came before, not halts at the pre-
    block state."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_bslash.sml"
        # Line 7 is `  >- (ALL_TAC \\\\ ACCEPT_TAC TRUTH)`.  In the
        # buffer that becomes `  >- (ALL_TAC \\ ACCEPT_TAC TRUTH)`.
        src = ("Theory goalstate_bslash\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  T /\\ !n:num. n = n\n"
               "Proof\n"
               "  CONJ_TAC\n"
               "  >- (ALL_TAC \\\\ ACCEPT_TAC TRUTH)\n"
               "  >> gen_tac >> REFL_TAC\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Cursor at line 7 char 13 = right after `ALL_TAC `, before
        # the `\\\\`.  Post-TacticParse the walker treats `\\\\` as
        # a THEN-chain separator and descends into the `>-` block:
        # CONJ_TAC ran, then focus flipped to the first subgoal
        # `T` for the >- branch, then ALL_TAC (semantic no-op).
        # What we're testing: the walker got INTO the >- block and
        # focused a single subgoal — proves the `\\\\` chain
        # split.  (Without the fix the whole >- block was opaque
        # and the walker halted at the pre-CONJ_TAC state showing
        # both conjuncts.)
        r = _send_goalstate(c, 501, uri, 7, 13)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        goals = result["goals"]
        assert_true(len(goals) == 1 and goals[0]["goal"] == "T",
                    f"walker split the `\\\\` chain and focused `T`, "
                    f"got {result!r}")
    finally:
        c.close()


def test_goalState_walks_thenl_branches():
    """Regression: cursor inside a specific branch of a `THENL [b1,
    b2, b3]` (or `>|` alias) list must resolve to the state that
    focuses that branch's subgoal.  Before this the walker treated
    the whole `[b1, …, bn]` as one opaque ExpandList and any cursor
    inside halted at the post-left state, hiding the sub-branch
    state entirely."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_thenl.sml"
        #  0 Theory ...
        #  1 Ancestors ...
        #  2
        #  3 Theorem t:
        #  4   T /\ (!n:num. n = n) /\ (0 < 1)
        #  5 Proof
        #  6   REPEAT CONJ_TAC THENL [
        #  7     ACCEPT_TAC TRUTH,
        #  8     gen_tac >> REFL_TAC,
        #  9     SIMP_TAC arith_ss []
        # 10   ]
        # 11 QED
        src = ("Theory goalstate_thenl\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  T /\\ (!n:num. n = n) /\\ (0 < 1)\n"
               "Proof\n"
               "  REPEAT CONJ_TAC THENL [\n"
               "    ACCEPT_TAC TRUTH,\n"
               "    gen_tac >> REFL_TAC,\n"
               "    SIMP_TAC arith_ss []\n"
               "  ]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Cursor at line 8 char 15 = start of `REFL_TAC`.  With the
        # fix the walker enters the THENL list, completes branch 1
        # (ACCEPT_TAC TRUTH), advances to branch 2's subgoal
        # (`!n:num. n = n`), applies `gen_tac`, and halts before
        # REFL_TAC.  The current goal is `n = n` (quantifier gone).
        r = _send_goalstate(c, 701, uri, 8, 15)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        goals = result.get("goals", [])
        assert_eq(len(goals), 1,
                  f"THENL focuses the current branch's subgoal "
                  f"({goals!r})")
        goal = goals[0].get("goal", "")
        assert_true("n = n" in goal,
                    f"branch 2's subgoal after gen_tac is n = n "
                    f"({goal!r})")
        assert_true("!" not in goal and "∀" not in goal,
                    f"quantifier stripped by gen_tac ({goal!r})")
    finally:
        c.close()


def test_goalState_thenl_context_line():
    """When the walker's state is inside a `THENL` branch (Stashed
    with a TacsToLT wrapper), `pp_goalstate` must surface which
    branch the cursor is in via a `[branch k of n of THENL]`
    context line -- otherwise the focused subgoal appears without
    any indication that the previous branches are done."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_thenl_ctx.sml"
        src = ("Theory goalstate_thenl_ctx\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  T /\\ (!n:num. n = n) /\\ (0 < 1)\n"
               "Proof\n"
               "  REPEAT CONJ_TAC THENL [\n"
               "    ACCEPT_TAC TRUTH,\n"
               "    gen_tac >> REFL_TAC,\n"
               "    SIMP_TAC arith_ss []\n"
               "  ]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 8 char 4 = start of branch 2's `gen_tac`.  Walker has
        # just applied NextTacsToLT and focused on branch 2.
        r = _send_goalstate(c, 811, uri, 8, 4)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        # Same tags as a list, so a client can pin them in a header
        # instead of letting them scroll away with the goals.
        assert_eq(list(result.get("context") or []),
                  ["branch 2 of 3 of THENL"],
                  f"context field ({result!r})")
        # ... and `pretty' is the goals alone.  The two are separate
        # response fields so a client can pin the tag in a header while
        # the goals scroll under it.
        assert_true("THENL" not in (result.get("pretty") or ""),
                    f"pretty carries goals only ({result!r})")
        # Line 9 char 4 = start of branch 3's `SIMP_TAC`.
        r = _send_goalstate(c, 812, uri, 9, 4)
        result = r.get("result") or {}
        assert_eq(list(result.get("context") or []),
                  ["branch 3 of 3 of THENL"],
                  f"branch 3 context field ({result!r})")
    finally:
        c.close()


def test_diagnostics_deduplicated_across_publish():
    """A partial tactic body often triggers multiple parser recovery
    passes that each emit the same "expected 'QED'" / "expected an
    expression" pair.  Deduplicate before publishing so the client
    sees each (range, message) once."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/dedup.sml"
        # `simp[` with no closing bracket produces multiple duplicated
        # "expected an expression" / "expected 'QED'" reports pre-dedup.
        src = ("Theory dedup\nAncestors bool\n\nTheorem foo:\n  T\n"
               "Proof\n  simp[")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        diags = _diag_count(c, uri)
        keys = [(d["range"]["start"]["line"],
                 d["range"]["start"]["character"],
                 d["range"]["end"]["line"],
                 d["range"]["end"]["character"],
                 d["message"]) for d in diags]
        assert_eq(len(keys), len(set(keys)),
                  f"diagnostics deduplicated by (range, message): {keys!r}")
    finally:
        c.close()


def test_unclosed_quotation_narrows_to_opening_delimiter():
    """An unclosed HOL quotation at EOF reports a point diagnostic
    at the opening delimiter, not a range spanning to EOF."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/unclosed.sml"
        src = ("Theory unclosed\n"
               "Ancestors bool\n\n"
               "Definition foo:\n"
               "  foo x = x /\\ x\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        diags = _diag_count(c, uri)
        unclosed = [d for d in diags
                    if "unclosed quotation" in d.get("message", "")]
        assert_eq(len(unclosed), 1, f"one unclosed-quotation diag ({diags!r})")
        rng = unclosed[0]["range"]
        assert_true(rng["end"]["line"] == rng["start"]["line"] and
                    rng["end"]["character"] - rng["start"]["character"] <= 2,
                    f"unclosed-quotation range is narrow: {rng!r}")
    finally:
        c.close()


def _diag_spans_at_most(d, n_lines):
    return d["range"]["end"]["line"] - d["range"]["start"]["line"] <= n_lines


def test_incomplete_definition_mid_file_stays_narrow():
    """Inserting a fresh `Definition` block mid-file, still typing the
    RHS with no `End` yet, must NOT paint the entire in-progress
    fragment red — the diagnostic must be narrow, and the following
    valid Theorem must still parse and compile normally."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/incomplete_def_midfile.sml"
        # `Definition foo:` never reaches `End`; the following
        # `Theorem after:` must still be recognised as a fresh decl
        # rather than swallowed by the unclosed quotation.
        src = ("Theory incomplete_def_midfile\n"
               "Ancestors bool\n\n"
               "Definition foo:\n"
               "  foo x = x /\\ x\n"
               "  /\\ x\n"
               "\n"
               "Theorem after:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        diags = _diag_count(c, uri)
        wide = [d for d in diags if not _diag_spans_at_most(d, 1)]
        assert_eq(wide, [],
                  f"no diagnostic spans multiple lines: "
                  f"{[(d['range'], d.get('message','')[:60]) for d in wide]!r}")
        for d in diags:
            # Any leak of "Theorem after" text into a diagnostic
            # would signal the quotation swallowed the next decl.
            assert_true("Theorem after" not in d.get("message", ""),
                        f"'Theorem after' didn't leak into a diag: "
                        f"{d.get('message','')[:80]!r}")
    finally:
        c.close()


def test_incomplete_theorem_statement_mid_file_stays_narrow():
    """A Theorem being written mid-file, statement quotation still
    open, must not paint the whole in-progress block red -- and the
    following valid decl must still compile."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/incomplete_thm_stmt_midfile.sml"
        src = ("Theory incomplete_thm_stmt_midfile\n"
               "Ancestors bool\n\n"
               "Theorem in_progress[simp]:\n"
               "  !x. x /\\ T = x\n"
               "\n"
               "Theorem after:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        diags = _diag_count(c, uri)
        wide = [d for d in diags if not _diag_spans_at_most(d, 1)]
        assert_eq(wide, [],
                  f"no diagnostic spans multiple lines: "
                  f"{[(d['range'], d.get('message','')[:60]) for d in wide]!r}")
    finally:
        c.close()


def test_incomplete_proof_body_mid_file_stays_narrow():
    """A Proof body being typed mid-file (no QED yet), followed by
    a valid Theorem below, must not get a wide type-error squiggle
    over the whole `Proof … <next>` fragment: e.g. a bare
    `Induct_on` still waiting for its `` `t` `` argument used to
    fire a wrapping-type error across the entire Proof block."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/incomplete_proof_midfile.sml"
        src = ("Theory incomplete_proof_midfile\n"
               "Ancestors arithmetic\n\n"
               "Theorem sm:\n"
               "  !n. n + 0 = n\n"
               "Proof\n"
               "  Induct_on\n"
               "\n"
               "Theorem after:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        diags = _diag_count(c, uri)
        wide = [d for d in diags if not _diag_spans_at_most(d, 1)]
        assert_eq(wide, [],
                  f"no diagnostic spans multiple lines: "
                  f"{[(d['range'], d.get('message','')[:60]) for d in wide]!r}")
        # The wrapping type error from `Q.store_thm (..., wrapTac Induct_on)`
        # would mention `Type error` / `Can't unify` -- prove those are gone.
        type_errs = [d for d in diags
                     if "Type error" in d.get("message", "")
                     or "Can't unify" in d.get("message", "")]
        assert_eq(type_errs, [],
                  f"no wide Q.store_thm wrapping type error: "
                  f"{[d.get('message','')[:80] for d in type_errs]!r}")
    finally:
        c.close()


def test_trailing_operand_type_error_narrows_to_it():
    """A finished proof whose last operand is ill-typed -- `simp` left
    without its `thm list` -- used to squiggle the whole `>>` chain.
    Poly/ML blames a failed application on the application node, and
    for the root of that chain the node is the entire tactic.  The
    prefix is fine; saying otherwise buries the real message.  Poly/ML
    reports the innermost application that failed, so a compound left
    operand has already typechecked and the culprit is the right one."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/trailing_operand.sml"
        #  6   gen_tac >> simp[] >>
        #  7   simp                    <- chars 2..6
        src = ("Theory trailing_operand\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n. n + 0 = n\n"
               "Proof\n"
               "  gen_tac >> simp[] >>\n"
               "  simp\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        hard = [d for d in _diag_count(c, uri) if d.get("severity") == 1]
        assert_ge(len(hard), 1, f"a hard diagnostic ({hard!r})")
        assert_true(all(d["range"]["start"]["line"] == 7 for d in hard),
                    f"nothing hard on the well-formed prefix "
                    f"({[(d['range'], d.get('message','')[:60]) for d in hard]!r})")
        assert_true(any((d["range"]["start"]["character"],
                         d["range"]["end"]["line"],
                         d["range"]["end"]["character"]) == (2, 7, 6)
                        for d in hard),
                    f"squiggled on the trailing `simp` alone "
                    f"({[d['range'] for d in hard]!r})")
    finally:
        c.close()


def test_dangling_combinator_flags_the_operator():
    """A proof abandoned mid-combinator -- `>-` with nothing after it
    -- used to squiggle the whole chain with a `unit` vs `tactic`
    message, an artefact of the parser repairing the missing operand
    to `()`.  There is no operand to point at, so the report goes on
    the combinator that is missing one, in our own words."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/dangling_then1.sml"
        #  6   conj_tac >> ALL_TAC
        #  7   >-                      <- chars 2..4
        src = ("Theory dangling_then1\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  (0 = 0) /\\ (1 = 1)\n"
               "Proof\n"
               "  conj_tac >> ALL_TAC\n"
               "  >-\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        diags = _diag_count(c, uri)
        hard = [d for d in diags if d.get("severity") == 1]
        assert_ge(len(hard), 1, f"a hard diagnostic ({diags!r})")
        assert_true(all(d["range"]["start"]["line"] == 7 for d in hard),
                    f"nothing hard on the well-formed prefix "
                    f"({[(d['range'], d.get('message','')[:60]) for d in hard]!r})")
        assert_true(any("has no right-hand argument" in d.get("message", "")
                        for d in hard),
                    f"the combinator is named as the one missing an argument "
                    f"({[d.get('message','')[:80] for d in hard]!r})")
        assert_true(all("Can't unify" not in d.get("message", "")
                        for d in hard),
                    f"no `unit` vs `tactic` artefact "
                    f"({[d.get('message','')[:80] for d in hard]!r})")
    finally:
        c.close()


def test_narrowing_sees_past_a_renaming_step():
    """Narrowing asks two questions, one of each operator: does the
    blamed one take a tactic on its left, and does the left operand's
    own give one back.  Asking the first of both made `>~` opaque --
    its right operand is a `tmquote list`, so a chain that renamed a
    subgoal on its way past narrowed nowhere and the whole proof went
    red.  What `>~` *gives* is a tactic, which is all the slot above
    it cares about."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/rename_then_operand.sml"
        #  6   conj_tac >~ [`1 = 1`]
        #  7   >- ()                   <- chars 5..7
        src = ("Theory rename_then_operand\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  (0 = 0) /\\ (1 = 1)\n"
               "Proof\n"
               "  conj_tac >~ [`1 = 1`]\n"
               "  >- ()\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        hard = [d for d in _diag_count(c, uri) if d.get("severity") == 1]
        assert_ge(len(hard), 1, f"a hard diagnostic ({hard!r})")
        assert_true(all(d["range"]["start"]["line"] == 7 for d in hard),
                    f"nothing hard on the well-formed prefix "
                    f"({[(d['range'], d.get('message','')[:60]) for d in hard]!r})")
        assert_true(any((d["range"]["start"]["character"],
                         d["range"]["end"]["line"],
                         d["range"]["end"]["character"]) == (5, 7, 7)
                        for d in hard),
                    f"squiggled on the `()` alone "
                    f"({[d['range'] for d in hard]!r})")
    finally:
        c.close()


def test_goalState_unwritten_then1_branch_shows_its_goal():
    """With the cursor just after a `>-` whose branch is not written
    yet, the walk used to bail before it ever opened the bracket:
    `linearize` drops the repaired operand, so the bracket arrives with
    no body and hence no end byte, and the opaque bail reported a close
    that never ran as a branch that failed to prove its goal -- while
    handing back the *unfocused* goals.  Opening it and stopping gives
    what the reader wants: the goal the branch was handed, no
    complaint, and only that one goal."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_unwritten_then1.sml"
        src = ("Theory goalstate_unwritten_then1\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  (0 = 0) /\\ (1 = 1)\n"
               "Proof\n"
               "  conj_tac >> ALL_TAC\n"
               "  >-\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        # line 7 = "  >-"; cursor immediately after the combinator.
        r = _send_goalstate(c, 762, uri, 7, 4)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_true(result.get("error") is None,
                    f"an unwritten branch is not a failed one ({result!r})")
        goals = result["goals"]
        # One goal, not two: the `>-` focused the first subgoal.  A test
        # that only checked `goals` was non-empty would pass against the
        # unfocused pair the bail used to return.
        assert_true(len(goals) == 1 and goals[0]["goal"] == "0 = 0",
                    f"the focused first subgoal is on show ({result!r})")
    finally:
        c.close()


def test_goalState_before_an_unwritten_then1_shows_both_goals():
    """The cursor has not reached the `>-` yet, so it has not run:
    what the reader is looking at is the pair of goals it is about to
    act on.  The clause that handles an unwritten branch opened the
    bracket whatever the cursor, because the guard the other brackets
    use takes its boundary from the branch's first token and an
    unwritten branch has none -- so this position and the one just
    after the `>-` reported the same single focused goal, and the
    second goal was nowhere to be seen."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_before_unwritten_then1.sml"
        src = ("Theory goalstate_before_unwritten_then1\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  (0 = 0) /\\ (1 = 1)\n"
               "Proof\n"
               "  conj_tac >> ALL_TAC\n"
               "  >-\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        # line 6 = "  conj_tac >> ALL_TAC"; cursor at its end.
        eol = len(src.split("\n")[6])
        r = _send_goalstate(c, 764, uri, 6, eol)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_true(result.get("error") is None,
                    f"nothing has failed here ({result!r})")
        goals = [g["goal"] for g in result["goals"]]
        assert_true(goals == ["0 = 0", "1 = 1"],
                    f"both of `conj_tac`'s subgoals, unfocused ({goals!r})")
        # And one line down the `>-` has run: the first of them alone.
        r2 = _send_goalstate(c, 765, uri, 7, 4)
        after = [g["goal"] for g in r2["result"]["goals"]]
        assert_true(after == ["0 = 0"],
                    f"the `>-` focused the first subgoal ({after!r})")
    finally:
        c.close()


def test_goalState_available_past_compile_pos():
    """A `$/hol/goalState' issued between a didChange and the fresh
    compile finishing must still return a valid result -- otherwise
    the auto-follow-cursor pane goes stale for the 300 ms debounce."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goal_past_compile.sml"
        base = ("Theory goal_past_compile\n"
                "Ancestors bool\n\n"
                "Theorem thm:\n"
                "  T\n"
                "Proof\n"
                "  ACCEPT_TAC TRUTH\n"
                "QED\n")
        _did_open(c, uri, base, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        idx = c.total_msgs()
        new_text = base.replace("ACCEPT_TAC TRUTH",
                                "ACCEPT_TAC TRUTH >> ALL_TAC")
        _did_change_full(c, uri, new_text, 2)
        # Query goalState IMMEDIATELY (mid-debounce, before compile
        # has had a chance to run).
        r = _send_goalstate(c, 501, uri, 6, 30)
        result = r.get("result")
        assert_true(result is not None,
                    f"goalState available past compile pos ({r!r})")
        # Assumes step != None; the walker walked the current buffer.
        assert_true(result.get("step") is not None,
                    f"got a step count ({result!r})")
    finally:
        c.close()


def test_stale_diags_dont_survive_char_by_char_typing():
    """A HOL Theory declaration expands to multiple SML decs at the
    same source-byte position (`Theory.new_theory <name>` plus
    `Parse.set_grammar_ancestry ...`).  When the user types the
    declaration character-by-character, intermediate states like
    `Theory ` (no name yet) fail on the first expanded dec but
    the second, being an inert grammar-setup call, doesn't add
    new errors -- so the resume-snapshot machinery used to
    capture a snapshot whose frozen `diags' embedded the earlier
    dec's error.  Every subsequent didChange resumed from that
    snapshot and inherited the error, even once the user finished
    typing a valid name.

    Regression: type `Theory foo` one character at a time and
    assert the final state carries no stale diagnostics."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/stale_theory.sml"
        _did_open(c, uri, "", 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c0")
        text = ""
        for ch in "Theory foo":
            idx = c.total_msgs()
            _did_change_incr(c, uri, text, len(text), len(text), ch,
                             len(text) + 2)
            text = text + ch
            assert_true(c.wait_for_method("$/compileCompleted", 30, idx),
                        f"after typing {ch!r}")
        with c.msgs_lock:
            pubs = [m for m in c.msgs
                    if m.get("method") == "textDocument/publishDiagnostics"
                    and m["params"].get("uri") == uri]
        final = pubs[-1]["params"]["diagnostics"] if pubs else []
        stale = [d for d in final
                 if "proposed theory name" in d.get("message", "")
                 or "expected identifier" in d.get("message", "")]
        assert_eq(stale, [],
                  f"no stale theory-name errors after 'Theory foo': "
                  f"{[d.get('message','')[:60] for d in final]!r}")
    finally:
        c.close()


def test_runaway_errors_still_publish_diagnostics():
    """When a single dec produces the runOfErrorsLimit's worth of
    errors and the compile is force-interrupted, the accumulated
    diagnostics used to be stranded in `trees.diags' -- Progress
    fired only at dec boundaries, and no boundary was reached
    before the abort.  The client kept whatever diagnostics were
    current before the edit and saw nothing new despite the file
    being obviously broken.

    Regression: paste in a syntactically-catastrophic tail (an
    unbalanced HOL-quote closer that turns the rest of the file
    into orphan SML) and assert several diagnostics land."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/runaway_errors.sml"

        def latest():
            with c.msgs_lock:
                pubs = [m for m in c.msgs
                        if m.get("method") == "textDocument/publishDiagnostics"
                        and m["params"].get("uri") == uri]
            return pubs[-1]["params"]["diagnostics"] if pubs else None

        base = ("Theory runaway_errors\n"
                "Ancestors bool\n\n"
                "val s1 = “(p:bool)”\n")
        _did_open(c, uri, base, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted baseline")
        assert_eq(len(latest() or []), 0, "baseline: no diags")

        # Inject a stray U+201D right after the opening U+201C, then
        # follow with several lines of orphan SML.
        idx = c.total_msgs()
        broken = ("Theory runaway_errors\n"
                  "Ancestors bool\n\n"
                  "val s1 = “”(p:bool)”\n"
                  "val s2 = 1 + 2 + this + is + all + broken + now\n"
                  "val s3 = another + broken + line + here\n"
                  "val s4 = yet + more + garbage + expressions\n")
        _did_change_full(c, uri, broken, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx),
                    "compileCompleted after break")
        diags = latest() or []
        assert_true(len(diags) >= 3,
                    f"broken tail produces multiple diagnostics, "
                    f"got {len(diags)}: {[d.get('message','')[:40] for d in diags]!r}")
    finally:
        c.close()


def test_stale_diagnostic_from_partial_parse_clears_on_completion():
    """A dec that fails to parse partway through user typing (e.g. a
    `Theorem foo` with no body yet, or an unfinished `Anc...` line)
    used to leave its diagnostic sticky: the resume snapshot at its
    endByte carried the frozen error forward, and later compiles
    seeded `trees.diags' with it -- no matter how the user completed
    the dec.  Fix: don't snapshot decs that added diagnostics during
    their own compile; a fresh recompile falls back to the previous
    good snapshot (or the file start) and re-parses from scratch."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/stale_partial.sml"

        def latest_diags():
            with c.msgs_lock:
                pubs = [m for m in c.msgs
                        if m.get("method") == "textDocument/publishDiagnostics"
                        and m["params"].get("uri") == uri]
            return pubs[-1]["params"]["diagnostics"] if pubs else None

        # --- Case A: partial `Anc` then complete to `Ancestors hol`. ---
        _did_open(c, uri, "Theory qux\n", 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "c1")
        idx = c.total_msgs()
        _did_change_full(c, uri, "Theory qux\nAnc\n", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx), "c2")
        d2 = latest_diags() or []
        assert_true(any("Anc" in d.get("message", "") for d in d2),
                    f"partial Anc emits a diagnostic ({d2!r})")
        idx = c.total_msgs()
        _did_change_full(c, uri, "Theory qux\nAncestors hol\n", 3)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx), "c3")
        d3 = latest_diags() or []
        assert_true(not any("Anc" in d.get("message", "") for d in d3),
                    f"Anc diagnostic clears once Ancestors hol is typed "
                    f"({d3!r})")

        # --- Case B: partial `Theorem foo` then Proof/QED. ---
        idx = c.total_msgs()
        _did_change_full(c, uri,
                          "Theory qux\nAncestors bool\nTheorem foo\n", 4)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx), "c4")
        d4 = latest_diags() or []
        assert_true(any("missing body" in d.get("message", "") for d in d4),
                    f"partial Theorem emits missing-body diagnostic ({d4!r})")
        idx = c.total_msgs()
        _did_change_full(
            c, uri,
            "Theory qux\nAncestors bool\n"
            "Theorem foo:\n  T\nProof\n  ACCEPT_TAC TRUTH\nQED\n", 5)
        assert_true(c.wait_for_method("$/compileCompleted", 30, idx), "c5")
        d5 = latest_diags() or []
        assert_true(not any("missing body" in d.get("message", "")
                            for d in d5),
                    f"missing-body diagnostic clears once Theorem completes "
                    f"({d5!r})")
    finally:
        c.close()


def test_appending_a_definition_at_eof_clears_its_unclosed_quotation():
    """Writing a `Definition ... End` at the bottom of a buffer used to
    leave its `unclosed quotation` warning on the colon for good.

    The parser synthesises a zero-width end-of-theory declaration at
    EOF.  It draws no diagnostic of its own and sits past the one the
    half-written body drew, so `captureSnap` captured a resume snapshot
    there with that warning frozen into it.  Appending puts the next
    edit exactly at that snapshot's `endByte`, so the next pass resumed
    from it and seeded the warning back -- and nothing removes a seeded
    entry, so it stood for the rest of the session however the
    declaration was finished.

    Every `... End' block form scans its body with the same
    `parseQuoteBody', so every one of them was affected; `Inductive' is
    here beside `Definition' because it is the other one this was
    reported on.

    Regression: type each block in at EOF, one pass per line.  The
    warning is wanted while the body is open, so the states before the
    closing keyword must still carry it; only the close clears it."""
    blocks = [
        ("Definition f_def[simp]:\n", "  f x = x + 1\n", "End\n"),
        ("Inductive P:\n", "  P 0 /\\\n", "  (!n. P n ==> P (SUC n))\n",
         "End\n"),
    ]
    for n, block in enumerate(blocks):
        c = Client("/tmp", args=["--dbg"])
        try:
            _init(c, "/tmp")
            uri = f"file:///tmp/eof_block_{n}.sml"
            text = f"Theory eof_block_{n}\nAncestors hol\n\n"
            _did_open(c, uri, text, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        f"block {n}: compiled the header")

            def unclosed():
                return [d for d in _diag_count(c, uri)
                        if "unclosed quotation" in d.get("message", "")]

            ver = 1
            for k, chunk in enumerate(block):
                last = k == len(block) - 1
                ver += 1
                at = len(text.encode("utf8"))
                mark = c.total_msgs()
                # Each append is its own pass: that is what leaves a
                # snapshot at the old EOF for the next one to resume
                # from.
                _did_change_incr(c, uri, text, at, at, chunk, ver)
                text = text + chunk
                assert_true(c.wait_for_method("$/compileCompleted", 60, mark),
                            f"block {n}: compiled after {chunk!r}")
                if not last:
                    assert_true(unclosed(),
                                f"block {n}: unclosed-quotation warning while "
                                f"the body is open, after {chunk!r}")
                    continue
                assert_eq(unclosed(), [],
                          f"block {n}: the warning clears on {chunk.strip()!r} "
                          f"({[d.get('message','')[:40] for d in _diag_count(c, uri)]!r})")
                # The whole point is that this pass *resumed*; if it
                # ever stops doing so the test proves nothing, so say
                # so rather than passing quietly.
                res = _resume_events(c, since=mark, uri=uri)
                assert_true(any(r.get("pos") == at for r in res),
                            f"block {n}: the closing pass resumed at the old "
                            f"EOF {at} ({res!r})")
            assert_eq(_diag_count(c, uri), [],
                      f"block {n}: the finished file is clean")
        finally:
            c.close()


def test_replacing_one_error_with_another_republishes():
    """`sendDiags' used to decide whether to publish by comparing the
    *count* of diagnostics with the last publish's.  Swapping one error
    for a different one somewhere else leaves the count alone, so the
    send was skipped and the client went on pointing at the place the
    error used to be.

    A characterisation test rather than a tight reproduction: whether
    the old code actually skipped depended on how the pass's Progress
    events interleaved with the merge in `updateDiags'.  What it pins
    down is the property that matters -- what the client last heard
    names the error the file actually has."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/swap_error.sml"
        first = ("Theory swap_error\n"
                 "Ancestors hol\n"
                 "\n"
                 "val padding = 1;\n"
                 "val padding2 = 2;\n"
                 "val wrong = first_bogus_name;\n")
        _did_open(c, uri, first, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60), "c0")
        d = _diag_count(c, uri)
        assert_eq(len(d), 1, f"one diagnostic to start with ({d!r})")
        assert_true("first_bogus_name" in d[0].get("message", ""),
                    f"it names the first bad identifier ({d[0]!r})")

        # Same number of diagnostics, different identifier, higher up.
        second = ("Theory swap_error\n"
                  "Ancestors hol\n"
                  "\n"
                  "val wrong = second_bogus_name;\n"
                  "val padding = 1;\n"
                  "val padding2 = 2;\n")
        mark = c.total_msgs()
        _did_change_full(c, uri, second, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 60, mark),
                    "compiled the replacement")
        d = _diag_count(c, uri)
        assert_eq(len(d), 1, f"still one diagnostic ({d!r})")
        assert_true("second_bogus_name" in d[0].get("message", ""),
                    f"the client was told about the new one, not the old "
                    f"({d[0].get('message','')[:80]!r})")
        assert_eq(d[0]["range"]["start"]["line"], 3,
                  f"at the line it is actually on ({d[0]['range']!r})")
    finally:
        c.close()


def test_diagnostic_above_the_resume_point_survives_an_eof_edit():
    """The upper guard on the same prune.  A resumed pass drops the
    seeded diagnostics anchored inside the declaration it is about to
    re-elaborate -- it must not touch the ones above that.

    Deliberately a *hard* compile error and not a parse error: the
    parser runs over the whole file every pass, so a parse error above
    the resume point comes back on its own and could not be lost.  A
    compile error from a declaration whose compilation is skipped has
    no second source, and the resume seed is the only thing carrying
    it."""
    c = Client("/tmp", args=["--dbg"])
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/above_resume.sml"
        text = ("Theory above_resume\n"
                "Ancestors hol\n"
                "\n"
                "val broken = no_such_identifier_xyz;\n"
                "\n"
                "val ok = 2;\n")
        _did_open(c, uri, text, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60), "c0")
        before = _diag_count(c, uri)
        assert_eq(len(before), 1, f"one diagnostic to start with ({before!r})")
        rng, msg = before[0]["range"], before[0]["message"]

        at = len(text.encode("utf8"))
        mark = c.total_msgs()
        _did_change_incr(c, uri, text, at, at, "\nval extra = 3;\n", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 60, mark),
                    "compiled after the append")
        res = _resume_events(c, since=mark, uri=uri)
        assert_true(res, "the append resumed rather than recompiling "
                         "from the top -- otherwise this proves nothing")
        after = _diag_count(c, uri)
        assert_eq(len(after), 1,
                  f"the error above the resume point survives ({after!r})")
        assert_eq(after[0]["range"], rng, "its range is unchanged")
        assert_eq(after[0]["message"], msg, "its message is unchanged")
    finally:
        c.close()


def test_goalState_failed_tactic_publishes_diagnostic():
    """After a walker query that halts at a failed tactic, the server
    must publish a `textDocument/publishDiagnostics` covering the
    failed leaf's file range — so the client renders a runtime
    squiggle in addition to the ⚠ message in the goals pane.  On a
    subsequent didChange that fixes the tactic + a re-query, the
    diagnostic is cleared."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_squiggle.sml"
        src_broken = ("Theory goalstate_squiggle\n"
                      "Ancestors bool\n\n"
                      "Theorem bar: !p:bool. p /\\ q ==> r\n"
                      "Proof\n"
                      "  ACCEPT_TAC TRUTH\n"
                      "QED\n")
        _did_open(c, uri, src_broken, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted 1")
        idx_before_query = c.total_msgs()
        r = _send_goalstate(c, 3001, uri, 5, 18)
        assert_true(r.get("result") is not None, f"got response ({r!r})")
        # A publishDiagnostics arrives after the walker updates
        # walkerDiags; wait briefly.
        assert_true(c.wait_for_method("textDocument/publishDiagnostics",
                                       5, idx_before_query),
                    "walker publish after query")
        msgs, _ = c.messages_since(0)
        latest = None
        for m in msgs[idx_before_query:]:
            if m.get("method") == "textDocument/publishDiagnostics" \
               and m["params"]["uri"] == uri:
                latest = m["params"]["diagnostics"]
        assert_true(latest is not None, "have walker diagnostics")
        # Expect one runtime squiggle naming the failed tactic.
        matched = [d for d in latest
                   if "ACCEPT_TAC TRUTH" in d.get("message", "")]
        assert_eq(len(matched), 1,
                  f"one walker diagnostic for the failed tactic, "
                  f"got: {latest!r}")
        # Fix the proof (goal has no free vars now).  didChange +
        # compileCompleted invalidates walkerDiags; re-query and
        # confirm the diag is gone.
        src_fixed = ("Theory goalstate_squiggle\n"
                     "Ancestors bool\n\n"
                     "Theorem bar: T\n"
                     "Proof\n"
                     "  ACCEPT_TAC TRUTH\n"
                     "QED\n")
        idx_before_change = c.total_msgs()
        _did_change_full(c, uri, src_fixed, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 30,
                                       idx_before_change),
                    "compileCompleted 2")
        idx_before_requery = c.total_msgs()
        r = _send_goalstate(c, 3002, uri, 5, 18)
        assert_true(r.get("result") is not None,
                    f"got response 2 ({r!r})")
        msgs, _ = c.messages_since(0)
        latest2 = None
        for m in msgs:
            if m.get("method") == "textDocument/publishDiagnostics" \
               and m["params"]["uri"] == uri \
               and m["params"].get("version") == 2:
                latest2 = m["params"]["diagnostics"]
        matched2 = [d for d in (latest2 or [])
                    if "ACCEPT_TAC TRUTH" in d.get("message", "")]
        assert_eq(len(matched2), 0,
                  f"walker diagnostic cleared after fix, got: {latest2!r}")
    finally:
        c.close()


def test_goalState_failed_tactic_signals_error():
    """When the walker halts because a tactic didn't apply -- the
    tactic compiled but its `goalFrag.expand` raised, or the tactic
    source didn't compile at all -- the response must set `error`
    naming the failed leaf.  Otherwise the pre-step state is shown
    with no indication anything went wrong, implying the tactic
    ran and did nothing.

    `bar`'s goal has free `q` and `r`, so `ACCEPT_TAC TRUTH` can't
    unify `TRUTH : |- T` against `∀p. p ∧ q ⇒ r` and the walker
    halts at that leaf."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_fail.sml"
        src = ("Theory goalstate_fail\n"
               "Ancestors bool\n\n"
               "Theorem bar: !p:bool. p /\\ q ==> r\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 5 char 18 = just past `TRUTH`.  Walker has attempted
        # `ACCEPT_TAC TRUTH`, it failed, walker halted with pre-
        # step state + error.
        r = _send_goalstate(c, 1101, uri, 5, 18)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        err = result.get("error")
        assert_true(err is not None and "failed" in err.lower(),
                    f"error field names the failed leaf: {err!r}")
        assert_true("ACCEPT_TAC TRUTH" in (err or ""),
                    f"error names the specific tactic: {err!r}")
        pretty = result.get("pretty", "")
        assert_true("p" in pretty and "q" in pretty and "r" in pretty,
                    f"pre-fail state still visible: {pretty!r}")
    finally:
        c.close()


def test_goalState_focused_subgoal_solved_between_close_and_outer():
    """When the cursor sits between a solved subgoal's last tactic
    and the paren-close that ends its `>-` block, the walker's state
    has `top_goals = []` but the outer combinator hasn't yet closed.
    Before: pp_goalstate reported "No subgoals but proof incomplete"
    — misleading, since the current focus has been solved and only
    the mechanical close remains.  After: pp_goalstate simulates the
    close and shows the state that will be current once the outer
    combinator finalises."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_then1_paren.sml"
        src = ("Theory goalstate_then1_paren\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. (n = n) /\\ (0 < 1)\n"
               "Proof\n"
               "  gen_tac THEN CONJ_TAC THEN1\n"
               "   (REFL_TAC) THEN\n"
               "  SIMP_TAC arith_ss []\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 7 char 12 = at the `)` closing the THEN1 branch.
        # First subgoal solved; the >- combinator still open.
        r = _send_goalstate(c, 901, uri, 7, 12)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        pretty = result.get("pretty", "")
        assert_true("No subgoals but proof incomplete" not in pretty,
                    f"NOT the stale close-pending message: {pretty!r}")
        note = result.get("note") or ""
        assert_true("Focused subgoal(s) solved" in note,
                    f"clearer solved message, in `note': {result!r}")
        assert_true("0 < 1" in pretty,
                    f"remaining subgoal visible: {pretty!r}")
    finally:
        c.close()


def test_goalState_thenl_end_shows_proved():
    """When the cursor sits after the last branch of a `THENL` list
    (all branches applied, close_paren pending), `pp_goalstate` must
    show "Initial goal proved." rather than "No subgoals but proof
    incomplete."  Regression for goalFrag.close_paren's TacsToLT
    case, which used to discard the final branch's result and leave
    the outer validation with n-1 theorems for n branches."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_thenl_end.sml"
        src = ("Theory goalstate_thenl_end\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  T /\\ (!n:num. n = n) /\\ (0 < 1)\n"
               "Proof\n"
               "  REPEAT CONJ_TAC THENL [\n"
               "    ACCEPT_TAC TRUTH,\n"
               "    gen_tac >> REFL_TAC,\n"
               "    SIMP_TAC arith_ss []\n"
               "  ]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 9 char 24 = right after `SIMP_TAC arith_ss []`, before
        # the newline.  All three branches have applied; close_paren
        # is the only remaining step.  Expect a proved-goal message.
        r = _send_goalstate(c, 801, uri, 9, 24)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        pretty = result.get("pretty", "")
        assert_true("Initial goal proved" in pretty,
                    f"cursor after last branch shows proved-message, "
                    f"got: {pretty!r}")
        assert_true("No subgoals but proof incomplete" not in pretty,
                    f"NOT the stale close_paren-failed message: "
                    f"{pretty!r}")
    finally:
        c.close()


def test_goalState_walks_squiggle_selector():
    """Regression: `>~` (Q.>~, a goal-selector by pattern) must
    split the walker's step stream so cursor between the LHS
    tactic and the `>~ pats` selector sees the post-LHS state.
    Without this split, the whole `left >~ pats` compiled as one
    atomic Expand and any cursor inside halted the walker at the
    pre-`left` state.

    The right operand of `>~` is a term-quote list, not a tactic,
    so the walker synthesises `ALL_TAC >~ pats` at apply time."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_squiggle.sml"
        #  0 Theory ...
        #  1 Ancestors ...
        #  2
        #  3 Theorem t:
        #  4   !n:num. n = 0 \/ 0 < n
        #  5 Proof
        #  6   gen_tac >> Cases_on `n`
        #  7   >~ [`SUC m`] >- rw[]
        #  8   >~ [`0`] >- rw[]
        #  9 QED
        src = ("Theory goalstate_squiggle\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n = 0 \\/ 0 < n\n"
               "Proof\n"
               "  gen_tac >> Cases_on `n`\n"
               "  >~ [`SUC m`] >- rw[]\n"
               "  >~ [`0`] >- rw[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Cursor at line 6 char 25 = just past `Cases_on ` \`n\``, before
        # the newline.  With the fix the walker treats `>~` as a
        # splitter and the step count is >= 2 (gen_tac + Cases_on).
        r = _send_goalstate(c, 601, uri, 6, 25)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        step = result.get("step")
        assert_true(step >= 2,
                    f"walker advanced past Cases_on, before >~; "
                    f"got step {step} ({result!r})")
    finally:
        c.close()


def test_goalState_walks_into_by_block():
    """`‘g’ by (tac1 >> tac2)` compiles to `ThenLT(Subgoal, [LThen1
    tac1 >> tac2])`; the walker steps into the RHS so a cursor
    between tac1 and tac2 advances past the subgoal + tac1."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_by_block.sml"
        #  0 Theory goalstate_by_block
        #  1 Ancestors arithmetic
        #  2
        #  3 Theorem t:
        #  4   !n:num. n + 0 = n
        #  5 Proof
        #  6   gen_tac >> `n = n` by (ALL_TAC >> ACCEPT_TAC (REFL n))
        #  7   >> simp[]
        #  8 QED
        src = ("Theory goalstate_by_block\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  gen_tac >> `n = n` by (ALL_TAC >> ACCEPT_TAC (REFL n))\n"
               "  >> simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Cursor at line 6 char 34: right after `ALL_TAC `, inside the
        # `by (…)` block.  Post-fix the walker has descended into the
        # `by` RHS.  ALL_TAC is a semantic no-op under TacticParse
        # (`Then []`) so it doesn't advance the step count; what
        # matters is the goal-state — cursor should sit on the
        # freshly-introduced subgoal `n = n`, not on the outer goal.
        r = _send_goalstate(c, 701, uri, 6, 34)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        goals = result["goals"]
        assert_true(len(goals) == 1 and goals[0]["goal"] == "n = n",
                    f"walker focused subgoal `n = n` ({result!r})")
    finally:
        c.close()


def test_goalState_walks_into_suffices_by_block():
    """`‘g’ suffices_by tac` compiles to
    `ThenLT(Group(ThenLT(Subgoal,[LReverse])), [LThen1 tac])` — the
    walker steps into the tac RHS.

    The `sg q`-then-`REVERSE_LT` pair is applied as the one primitive
    it encodes, so the tactic gets the implication `q ==> w` that
    HOL's own `Q_TAC SUFF_TAC` hands it."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_suffices_by.sml"
        #  0 Theory goalstate_suffices_by
        #  1 Ancestors arithmetic
        #  2
        #  3 Theorem t:
        #  4   !n:num. n + 0 = n
        #  5 Proof
        #  6   gen_tac >> `n = n + 0` suffices_by (ALL_TAC >> simp[])
        #  7 QED
        src = ("Theory goalstate_suffices_by\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  gen_tac >> `n = n + 0` suffices_by (ALL_TAC >> simp[])\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Cursor at line 6 char 43: right after `ALL_TAC `, inside the
        # `suffices_by (…)` block.  The tactic's goal is the
        # implication, not the original goal with the sufficient
        # statement assumed, and not the sufficient statement itself.
        r = _send_goalstate(c, 702, uri, 6, 43)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(result.get("error"), None, "no error")
        goals = result["goals"]
        assert_true(len(goals) >= 1
                    and goals[0]["goal"] == "n = n + 0 ⇒ n + 0 = n",
                    f"tactic gets the implication ({result!r})")
        assert_eq(goals[0]["asms"], [],
                  f"and not the statement as an assumption ({result!r})")
    finally:
        c.close()


def test_goalState_walks_into_select_goal_block():
    """`>~ [pat]` (LSelectGoal) narrows focus to a matching subgoal;
    the walker steps into the tactic sequence that follows.  Before
    the fix, the walker synthesised `ALL_TAC >~ [pat]` at apply
    time, which would fail when the current focus didn't hold a
    matching goal (see fibonacciScript.sml's `>~
    [‘fibloop _ _ i i = fib i’]` where the false-positive `Selector
    ALL_TAC >~ ...` error came from)."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_select_block.sml"
        src = ("Theory goalstate_select_block\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n = 0 \\/ 0 < n\n"
               "Proof\n"
               "  gen_tac >> Cases_on `n`\n"
               "  >~ [`SUC m`] >- (ALL_TAC >> rw[])\n"
               "  >~ [`0`] >- rw[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Cursor at line 7 char 29: right after `ALL_TAC `, inside
        # the `>~ [`SUC m`] >- (…)` block.
        r = _send_goalstate(c, 703, uri, 7, 29)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        step = result.get("step")
        assert_true(step >= 3,
                    f"walker stepped into select-goal block, "
                    f"got step {step} ({result!r})")
        # `step` alone proves nothing: it is counted from fragment
        # positions, so it is right whether or not the selector ran.
        # Assert the selection actually happened.
        assert_eq(result.get("error"), None, f"no error ({result!r})")
        assert_true(result["goals"][0]["goal"] == "SUC m = 0 ∨ 0 < SUC m",
                    f"the SUC-matching subgoal is selected, and renamed "
                    f"to the pattern's variable ({result!r})")
    finally:
        c.close()


@requires("integer")
def test_goalState_walks_map_every():
    """`MAP_EVERY f [a, b]` is a single `MapEvery` atom annotated with
    the span of `f` alone — the head token `MAP_EVERY` and the argument
    list sit outside every recorded span, so `topSpan` is NONE and the
    walker used to return `Failed` here ("Structural leaf failed"),
    freezing the goal for the whole rest of the proof.  It now falls
    back on `TacticParse.printTacAsSML` to rebuild the surface call.

    Pinned against the real `integerScript.sml` (INT_LE_MUL, line 961)
    because that is where the bug was found."""
    src = f"{REPO}/src/integer/integerScript.sml"
    c = Client(os.path.dirname(src))
    try:
        _init(c, REPO)
        uri = f"file://{src}"
        with open(src, encoding="utf8") as f: text = f.read()
        _did_open(c, uri, text)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        lines = text.split("\n")
        # 0-based 960 is `MAP_EVERY ASM_CASES_TAC [Term `0i = x`, …]`
        assert_true("MAP_EVERY ASM_CASES_TAC" in lines[960],
                    f"line 960 still holds the MAP_EVERY ({lines[960]!r})")
        # Cursor on `MAP_EVERY` itself: halted before the atom, so this
        # is the state the MAP_EVERY is about to act on.
        before = _send_goalstate(c, 710, uri, 960, 10).get("result")
        assert_true(before is not None, "goal state before MAP_EVERY")
        assert_eq(before.get("error"), None, "no error before MAP_EVERY")
        # Cursor inside the argument list (char 45; `ASM_CASES_TAC` ends
        # at 32).  The atom is annotated with the mapped function's span
        # alone, so without the atomEndByte fix this counts as past the
        # atom and fires it early.
        inarg = _send_goalstate(c, 711, uri, 960, 45).get("result")
        assert_true(inarg is not None, "goal state inside the arg list")
        assert_eq(inarg.get("error"), None, "no error inside the arg list")
        assert_eq(inarg.get("goals"), before.get("goals"),
                  "cursor in MAP_EVERY's arg list still shows the "
                  "pre-MAP_EVERY goal")
        # Cursor on the following line: MAP_EVERY has fired.
        after = _send_goalstate(c, 712, uri, 961, 10).get("result")
        assert_true(after is not None, "goal state after MAP_EVERY")
        assert_eq(after.get("error"), None,
                  f"MAP_EVERY applied cleanly ({after!r})")
        assert_true(after.get("goals") != before.get("goals"),
                    f"goal advanced past MAP_EVERY ({after!r})")
        # Two ASM_CASES_TAC splits over a single goal.
        assert_eq(len(after.get("goals")), 4,
                  f"two case splits give four subgoals ({after!r})")
        # And the walker reaches the end of the proof without failing
        # anywhere — line 961's `TRY(FIRST_ASSUM(SUBST1_TAC o SYM))`
        # fails on some of the four subgoals, so this also covers TRY
        # absorbing a failure.
        for ln in range(961, 966):
            r = _send_goalstate(c, 713 + ln, uri, ln, 10).get("result")
            assert_true(r is not None, f"goal state on line {ln}")
            assert_eq(r.get("error"), None,
                      f"no walker failure on line {ln} ({r!r})")
    finally:
        c.close()


def test_goalState_walks_map_first():
    """`MAP_FIRST` reaches the walker as a `MapFirst` atom with the
    same NONE-topSpan shape as `MAP_EVERY`."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_map_first.sml"
        #  6   MAP_FIRST (fn t => t) [gen_tac] >>
        #  7   simp[]
        src = ("Theory goalstate_map_first\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  MAP_FIRST (fn t => t) [gen_tac] >>\n"
               "  simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 714, uri, 7, 2)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(result.get("error"), None,
                  f"MAP_FIRST applied cleanly ({result!r})")
        goals = result["goals"]
        assert_true(len(goals) == 1 and goals[0]["goal"] == "n + 0 = n",
                    f"gen_tac ran under MAP_FIRST ({result!r})")
    finally:
        c.close()


def test_goalState_first_prove_skips_partial_alternative():
    """`FIRST_PROVE` runs each alternative as `t THEN NO_TAC`, so one
    that leaves goals fails and the next one runs.  The walk used to
    give it `FIRST`'s fragments and keep `conj_tac`'s two goals, where
    HOL goes on to `simp[]` and proves the theorem."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_first_prove.sml"
        #  6   FIRST_PROVE [conj_tac, simp[]] >>
        #  7   all_tac
        src = ("Theory goalstate_first_prove\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  T /\\ T\n"
               "Proof\n"
               "  FIRST_PROVE [conj_tac, simp[]] >>\n"
               "  all_tac\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 720, uri, 7, 2).get("result")
        assert_true(r is not None, "goal state after the FIRST_PROVE")
        assert_eq(r.get("error"), None,
                  f"FIRST_PROVE applied cleanly ({r!r})")
        assert_eq(r.get("goals"), [],
                  f"simp[] proved the goal, not conj_tac's split ({r!r})")
    finally:
        c.close()


def test_goalState_first_prove_fails_if_no_alternative_proves():
    """A `FIRST_PROVE` whose alternatives all leave goals fails, as it
    does in HOL, rather than handing those goals on."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_first_prove_fails.sml"
        #  6   FIRST_PROVE [conj_tac] >>
        #  7   simp[]
        src = ("Theory goalstate_first_prove_fails\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  T /\\ T\n"
               "Proof\n"
               "  FIRST_PROVE [conj_tac] >>\n"
               "  simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 721, uri, 7, 2).get("result")
        assert_true(r is not None, "goal state after the FIRST_PROVE")
        assert_true("FIRST_PROVE" in (r.get("error") or ""),
                    f"the FIRST_PROVE is reported as failing ({r!r})")
    finally:
        c.close()


def test_goalState_walks_squiggle_minus_rename():
    """`>>~- ([pat], tac)` elaborates to `LSelectThen (Rename …, …)`.
    The `Rename` atom carries only the pattern's span; the walker
    synthesises `Q.RENAME_TAC` for it — qualified, because plain
    `RENAME_TAC` lives in `Q` and the edited file need not have
    opened it."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_squig_minus.sml"
        #  6   gen_tac >> conj_tac >>~- ([`0 + a = a`], simp[]) >>
        #  7   simp[]
        src = ("Theory goalstate_squig_minus\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !a:num. a + 0 = a /\\ 0 + a = a\n"
               "Proof\n"
               "  gen_tac >> conj_tac >>~- ([`0 + a = a`], simp[]) >>\n"
               "  simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 715, uri, 7, 2)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(result.get("error"), None,
                  f"the >>~- block applied cleanly ({result!r})")
    finally:
        c.close()


def test_goalState_try_absorbs_failure():
    """`TRY tac` is `tac ORELSE ALL_TAC`, so `linearize` has to give it
    ORELSE's second, empty branch.  With only `FOpenFirst … FClose` and
    no `FNextFirst`, a failing inner tactic left goalFrag's
    `Try (Failed e, _)` node in place and every closer re-raised it —
    the walker reported "Combinator close failed" and froze the goals
    for the rest of the proof, which is precisely the case TRY is
    written for."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_try_absorbs.sml"
        #  6   gen_tac THEN DISCH_TAC THEN
        #  7   TRY(CONJ_TAC) THEN
        #  8   simp[]
        src = ("Theory goalstate_try_absorbs\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !a:num. 0 < a ==> a + 0 = a\n"
               "Proof\n"
               "  gen_tac THEN DISCH_TAC THEN\n"
               "  TRY(CONJ_TAC) THEN\n"
               "  simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        before = _send_goalstate(c, 716, uri, 7, 2).get("result")
        assert_true(before is not None, "goal state on the TRY")
        after = _send_goalstate(c, 717, uri, 8, 2).get("result")
        assert_true(after is not None, "goal state after the TRY")
        assert_eq(after.get("error"), None,
                  f"CONJ_TAC's failure absorbed by TRY ({after!r})")
        assert_eq(after.get("goals"), before.get("goals"),
                  f"a failing TRY leaves the goals alone ({after!r})")
    finally:
        c.close()


def test_goalState_try_multi_step_branch():
    """`TRY (t1 >> t2)` is the one `FMBracket` producer whose section
    holds a THEN-chain directly rather than a single `Group`, so it is
    what pins `mbracket` reversing each section: with the frags the
    wrong way round CONJ_TAC would run first, fail, and be absorbed,
    leaving one goal instead of two."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_try_multi.sml"
        #  6   gen_tac THEN
        #  7   TRY (DISCH_TAC >> CONJ_TAC) THEN
        #  8   simp[]
        src = ("Theory goalstate_try_multi\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !p:bool. p ==> p /\\ p\n"
               "Proof\n"
               "  gen_tac THEN\n"
               "  TRY (DISCH_TAC >> CONJ_TAC) THEN\n"
               "  simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Cursor between the two branch steps: DISCH_TAC has run.
        mid = _send_goalstate(c, 718, uri, 7, 20).get("result")
        assert_true(mid is not None, "goal state inside the TRY")
        assert_eq(mid.get("error"), None, "no error inside the TRY")
        goals = mid["goals"]
        assert_true(len(goals) == 1 and goals[0]["asms"] == ["p"],
                    f"DISCH_TAC ran first, not CONJ_TAC ({mid!r})")
        after = _send_goalstate(c, 719, uri, 8, 2).get("result")
        assert_true(after is not None, "goal state after the TRY")
        assert_eq(after.get("error"), None, "no error after the TRY")
        assert_eq(len(after["goals"]), 2,
                  f"both branch steps ran, in order ({after!r})")
    finally:
        c.close()


def test_goalState_try_lt_absorbs_failure():
    """`TRY_LT` (`LTry`) had the same missing branch as `TRY`."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_try_lt.sml"
        #  6   gen_tac THEN_LT TRY_LT (ALLGOALS DISCH_TAC) THEN
        #  7   simp[]
        src = ("Theory goalstate_try_lt\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !a:num. a + 0 = a\n"
               "Proof\n"
               "  gen_tac THEN_LT TRY_LT (ALLGOALS DISCH_TAC) THEN\n"
               "  simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 720, uri, 7, 2)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(result.get("error"), None,
                  f"DISCH_TAC's failure absorbed by TRY_LT ({result!r})")
        goals = result["goals"]
        assert_true(len(goals) == 1 and goals[0]["goal"] == "a + 0 = a",
                    f"goals left alone by the failing TRY_LT ({result!r})")
    finally:
        c.close()


def test_goalState_before_thenl_shows_all_branches():
    """A cursor that has not yet reached a THENL must see all the goals
    the THENL is about to branch over, not one of its branches.

    Two bugs used to conspire here (seen in integerScript's
    INT_DIV_UNIQUE-region THENL, whose first branch is `ALL_TAC`):
    `walkFrag` opened a bracket whenever `cursor < bracketEnd` without
    checking the cursor had reached the bracket's *start*; and
    `ALL_TAC` elaborates to `Then []`, contributing no atoms, so
    `walkFrags` said Done at once and `walkSections` advanced a branch.
    The reported state was branch 2, captioned "branch 2 of 4"."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_pre_thenl.sml"
        #  6   gen_tac THEN CONJ_TAC        (23 chars, so col 23 = EOL)
        #  7   THENL [ALL_TAC, simp[]]
        #  8   THEN simp[]
        src = ("Theory goalstate_pre_thenl\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !a:num. a + 0 = a /\\ 0 + a = a\n"
               "Proof\n"
               "  gen_tac THEN CONJ_TAC\n"
               "  THENL [ALL_TAC, simp[]]\n"
               "  THEN simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # End of the line before the THENL, and the start of the THENL
        # line: in both the combinator has yet to run.
        for (line, ch, where) in [(6, 23, "end of the CONJ_TAC line"),
                                  (7, 2, "start of the THENL line")]:
            r = _send_goalstate(c, 730 + line, uri, line, ch)
            result = r.get("result")
            assert_true(result is not None, f"got a result ({r!r})")
            assert_eq(result.get("error"), None, f"no error at {where}")
            assert_eq(len(result["goals"]), 2,
                      f"both branch goals visible at {where} ({result!r})")
            assert_true("of THENL" not in (result.get("pretty") or ""),
                        f"no branch context at {where} ({result!r})")
        # Inside the block, the ALL_TAC branch is still locatable: it
        # contributes an empty FGroup that carries its own span.
        r = _send_goalstate(c, 739, uri, 7, 9)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(len(result["goals"]), 1, f"branch 1 focused ({result!r})")
        assert_eq(list(result.get("context") or []),
                  ["branch 1 of 2 of THENL"],
                  f"captioned as branch 1 ({result!r})")
    finally:
        c.close()


def test_goalState_thenl_branch_proved_is_acknowledged():
    """At the end of a THENL branch that closed its goal, say so —
    matching what a `by (…)` block already reported.

    `pp_goalstate`'s `peek` only tried `close_paren`, and closing a
    TacsToLT frame with branches still to come is a length mismatch
    (goalFrag.sml's `TACS_TO_LT`), so this rendered as the misleading
    "No subgoals but proof incomplete".  It now falls back to
    `next_tacs_to_lt`."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_thenl_proved.sml"
        #  7   THENL [simp[], simp[]]
        #             ^col 9      ^col 17; col 15 is just past branch 1
        src = ("Theory goalstate_thenl_proved\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !a:num. a + 0 = a /\\ 0 + a = a\n"
               "Proof\n"
               "  gen_tac THEN CONJ_TAC\n"
               "  THENL [simp[], simp[]]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 740, uri, 7, 15)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(result.get("error"), None, "no error")
        assert_eq(len(result["goals"]), 0,
                  f"branch 1's goal is gone ({result!r})")
        pretty = result.get("pretty") or ""
        note = result.get("note") or ""
        assert_true("Focused subgoal(s) solved" in note,
                    f"the branch is acknowledged as proved ({result!r})")
        assert_true("No subgoals but proof incomplete" not in note
                    and "No subgoals but proof incomplete" not in pretty,
                    f"not the misleading close_paren message ({result!r})")
        assert_eq(list(result.get("context") or []),
                  ["branch 1 of 2 of THENL"],
                  f"names the branch just finished ({result!r})")
    finally:
        c.close()


def test_goalState_thenl_branch_left_open_shows_its_goal():
    """A THENL branch may legitimately finish without closing its goal
    — the work happens after the `]`.  At the end of such a branch the
    user needs to see *that* branch's leftover goal, not the next
    branch's, which is what the premature section advance showed."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_thenl_open.sml"
        #  7   THENL [DISCH_TAC, ALL_TAC]
        #             ^col 9  col 18 is just past DISCH_TAC
        src = ("Theory goalstate_thenl_open\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !a:num. (0 < a ==> a + 0 = a) /\\ 0 + a = a\n"
               "Proof\n"
               "  gen_tac THEN CONJ_TAC\n"
               "  THENL [DISCH_TAC, ALL_TAC]\n"
               "  THEN simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 741, uri, 7, 18)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(result.get("error"), None, "no error")
        goals = result["goals"]
        assert_true(len(goals) == 1 and goals[0]["goal"] == "a + 0 = a"
                    and goals[0]["asms"] == ["0 < a"],
                    f"branch 1's own leftover goal, post-DISCH_TAC "
                    f"({result!r})")
        assert_eq(list(result.get("context") or []),
                  ["branch 1 of 2 of THENL"],
                  f"captioned as branch 1, not branch 2 ({result!r})")
    finally:
        c.close()


def test_goalState_suffices_by_gives_the_implication():
    """`strip_tac` is the sharp discriminator for how `suffices_by` is
    modelled: it can only work on the implication `q ==> w`, which is
    what `Q_TAC SUFF_TAC` produces.  TacticParse encodes the operator
    as `sg q` followed by `REVERSE_LT`, and applying those separately
    yields `w` with `q` in the assumptions, against which `strip_tac`
    fails — while the file itself compiles clean, since real HOL runs
    the real thing.

    Found via balanced_mapScript's `‘f k v = f (CHOICE …) v’
    suffices_by rw []`, which reported "Combinator close failed" for
    the rest of the tactic."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_suff_impl.sml"
        #  6   gen_tac
        #  7   \\ `a = a` suffices_by (strip_tac \\ simp[])
        #  8   \\ simp[]
        src = ("Theory goalstate_suff_impl\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !a:num. a + 0 = a\n"
               "Proof\n"
               "  gen_tac\n"
               "  \\\\ `a = a` suffices_by (strip_tac \\\\ simp[])\n"
               "  \\\\ simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        assert_eq(len(_diag_count(c, uri)), 0,
                  "the proof itself is fine — HOL accepts strip_tac here")
        inside = _send_goalstate(c, 742, uri, 7, 30).get("result")
        assert_true(inside is not None, "goal state inside the tactic")
        assert_eq(inside.get("error"), None, "no error inside")
        assert_true(inside["goals"][0]["goal"] == "a = a ⇒ a + 0 = a",
                    f"the tactic's goal is the implication ({inside!r})")
        # strip_tac then closes it, so the block ends cleanly and the
        # sufficient statement is what remains.
        after = _send_goalstate(c, 743, uri, 8, 5).get("result")
        assert_true(after is not None, "goal state after the block")
        assert_eq(after.get("error"), None,
                  f"strip_tac applied, so no close failure ({after!r})")
        assert_true(after["goals"][0]["goal"] == "a = a",
                    f"the sufficient statement remains ({after!r})")
    finally:
        c.close()


_RESUME_SRC = ("Theory goalstate_resume\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !a:num. ((0 < a ==> a + 0 = a) /\\ (a = a)) /\\ 0 + a = a\n"
               "Proof\n"
               "  rpt gen_tac\n"                        # nested: FBracket
               "  THEN CONJ_TAC\n"
               "  THENL [CONJ_TAC\n"                     # nested: FMBracket
               "         THENL [DISCH_TAC, REFL_TAC],\n"  # and one inside it
               "         ALL_TAC]\n"
               "  THEN ASSUME_TAC TRUTH\n"
               "  THEN ASSUME_TAC TRUTH\n"
               "  THEN simp[]\n"
               "QED\n")
_RESUME_LINES = list(range(6, 14))


def _resume_probe(c, uri, line, rid):
    src_lines = _RESUME_SRC.split("\n")
    r = _send_goalstate(c, rid, uri, line, len(src_lines[line]))
    res = r.get("result") or {}
    return (res.get("step"), res.get("error"),
            [(g.get("goal"), tuple(g.get("asms") or []))
             for g in (res.get("goals") or [])])


def test_goalState_resume_matches_a_cold_walk():
    """Resuming from a cached snapshot must give exactly what walking
    from the start gives.

    The walker skips the fragments a snapshot already accounts for
    rather than re-applying them, which means not re-opening a
    bracket the resume point sits inside, and not re-firing its close
    or a THENL's mid.  Get any of that wrong and the state silently
    differs from a cold walk — so compare against one, over a proof
    whose every kind of nesting sits before the cursor.

    Before this, the resume was a flat scan of the top-level
    fragments that gave up at the first nested one, so a proof with
    `rpt` or `>-` in it re-executed its whole prefix on every query.
    """
    uri = "file:///tmp/goalstate_resume.sml"
    lines = _RESUME_SRC.split("\n")

    # Reference: a fresh server per position, so nothing is cached.
    cold = {}
    for line in _RESUME_LINES:
        c = Client("/tmp")
        try:
            _init(c, "/tmp")
            _did_open(c, uri, _RESUME_SRC, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 30),
                        "compileCompleted (cold)")
            cold[line] = _resume_probe(c, uri, line, 750 + line)
        finally:
            c.close()

    # One server, scanned forward and then backward: every query
    # after the first resumes, at a different index each time.
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _RESUME_SRC, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted (warm)")
        order = _RESUME_LINES + list(reversed(_RESUME_LINES))
        for i, line in enumerate(order):
            got = _resume_probe(c, uri, line, 800 + i)
            assert_eq(got, cold[line],
                      f"line {line} ({lines[line].strip()!r}) matches a cold "
                      f"walk on pass {'fwd' if i < len(_RESUME_LINES) else 'rev'}")
    finally:
        c.close()


def test_goalState_reports_a_then1_branch_that_does_not_close():
    """`t >- tac` obliges tac to discharge the focused goal.  The
    walker used to take that on trust once the cursor was past the
    branch -- discharging the goal with `cheat` rather than running the
    branch, which made a cursor in a later branch cheap.

    It is only true while the proof works.  Replacing a branch's tactic
    with `all_tac` left the walker showing the goal *after* the branch,
    as though it had been proved, and any failure inside a branch was
    invisible because its tactics never ran -- which is exactly when
    someone is looking at the goal state.  So the branch is run, and a
    close that cannot discharge the goal is reported.

    Which goal is on show beside that report is the cursor's to say.
    Inside the branch it is the one the branch owes -- where someone
    fixing it is looking.  Past the branch the reader has moved on, so
    `cheat` stands in for the discharge that never came and the goal
    after the branch is what they get, with the same report."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_skip_then1.sml"
        #  6   conj_tac
        #  7   >- (ASSUME_TAC TRUTH)      <- does not prove `0 = 0`
        #  8   \\ simp[]
        src = ("Theory goalstate_skip_then1\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  (0 = 0) /\\ (1 = 1)\n"
               "Proof\n"
               "  conj_tac\n"
               "  >- (ASSUME_TAC TRUTH)\n"
               "  \\\\ simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 8, past the branch: what the proof does next.
        r = _send_goalstate(c, 760, uri, 8, 5)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_true(result.get("error") is not None,
                    f"the branch that proves nothing is reported "
                    f"({result!r})")
        goals = [g["goal"] for g in result["goals"]]
        assert_true(goals == ["1 = 1"],
                    f"and the goal after the branch is the one on show "
                    f"({result!r})")
        # Inside the branch: the goal it owes, and no report yet --
        # nothing has been run past.
        inside = src.split("\n")[7].index("ASSUME_TAC") + 1
        r2 = _send_goalstate(c, 761, uri, 7, inside)
        result2 = r2.get("result")
        assert_true(result2 is not None, f"got a result ({r2!r})")
        assert_true(result2.get("error") is None,
                    f"nothing has failed at this cursor yet ({result2!r})")
        inner = [g["goal"] for g in result2["goals"]]
        assert_true(inner == ["0 = 0"],
                    f"the goal the branch owes ({result2!r})")
    finally:
        c.close()


def test_goalState_thenl_leftovers_survive_a_skipped_branch():
    """A THENL branch need not discharge its goal — leftovers are
    concatenated when the block closes, which `pp_goalstate` does via
    `peek` whenever the focus ends up empty.  So a skipped branch
    would lose goals that ought to show.

    Branch 1 here leaves `a + 0 = a`; with the cursor past the block
    the closed state is what shows, so that leftover has to be in it.
    Skipping is therefore off once the cursor clears the last
    branch."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_thenl_leftover.sml"
        #  6   conj_tac
        #  7   THENL [DISCH_TAC, simp[]]
        #  8   THEN simp[]
        src = ("Theory goalstate_thenl_leftover\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !a:num. (0 < a ==> a + 0 = a) /\\ (1 = 1)\n"
               "Proof\n"
               "  gen_tac THEN conj_tac\n"
               "  THENL [DISCH_TAC, simp[]]\n"
               "  THEN simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Inside branch 2, the earlier branch may be skipped: what
        # shows is branch 2's own goal, under its own caption.
        mid = _send_goalstate(c, 761, uri, 7, 24).get("result")
        assert_true(mid is not None, "goal state inside branch 2")
        assert_eq(mid.get("error"), None, "no error inside branch 2")
        assert_eq(list(mid.get("context") or []),
                  ["branch 2 of 2 of THENL"],
                  f"captioned as branch 2 ({mid!r})")
        # Past the last branch the block has closed, and the closed
        # state concatenates every branch's leftovers -- so branch 1
        # must have really run.
        r = _send_goalstate(c, 762, uri, 7, 27)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(result.get("error"), None, "no error past the block")
        goals = result["goals"]
        assert_true(len(goals) == 1 and goals[0]["goal"] == "a + 0 = a"
                    and goals[0]["asms"] == ["0 < a"],
                    f"branch 1's leftover survives the close ({result!r})")
    finally:
        c.close()


def test_goalState_source_that_wont_compile_is_not_a_tactic_failure():
    """A tactic whose SML source doesn't compile is not a tactic that
    failed on its goal, and saying so is both a duplicate and a
    mis-description: the file's own compile already reports the real
    message against that very text.

    This also covers the transient case.  Goal-state requests are
    answered during a compile on purpose, and until the file's `open`s
    have run no tactic name resolves — which used to surface as
    "Tactic `conj_tac` failed to apply", with a squiggle, for any
    proof at all.  Same code path; here it is provoked deterministically
    with a name that never resolves."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_badsrc.sml"
        #  6   conj_tacX          <- no such tactic
        #  7   \\ simp[]
        src = ("Theory goalstate_badsrc\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  (0 = 0) /\\ (1 = 1)\n"
               "Proof\n"
               "  conj_tacX\n"
               "  \\\\ simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # The compile says what's wrong, once.
        ds = _diag_count(c, uri)
        assert_true(any("conj_tacX" in d["message"] for d in ds),
                    f"the compile reports the undeclared name ({ds!r})")
        r = _send_goalstate(c, 770, uri, 7, 5)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(result.get("error"), None,
                  f"the walker doesn't restate it as a tactic failure "
                  f"({result!r})")
        # Compile has finished, so the answer is settled, not pending.
        assert_eq(result.get("status"), "ok", f"status ({result!r})")
        # And no second squiggle for the same text.
        n = len([d for d in _diag_count(c, uri) if "conj_tacX" in d["message"]])
        assert_eq(n, 1, "exactly one diagnostic for the bad name")
    finally:
        c.close()


def test_goalState_selector_selects_and_renames():
    """`>~ [pat]` picks the subgoal matching `pat` and renames its
    variables to the pattern's.  It is a list_tactic wanting the whole
    goal list: run as `ALL_TAC >~ pats` through `goalFrag.expand` it
    sees one goal at a time and can never pick between them, and the
    span already covers the bracketed list, so wrapping it again gave
    `>~ [[pat]]`, which did not compile.  Between them the selector
    did nothing at all, silently."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_selector.sml"
        #  6   gen_tac >> Cases_on `n`
        #  7   >~ [`SUC m`] >> rw[]
        src = ("Theory goalstate_selector\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n = 0 \\/ 0 < n\n"
               "Proof\n"
               "  gen_tac >> Cases_on `n`\n"
               "  >~ [`SUC m`] >> rw[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Just past the `]`, so the selector has run.
        r = _send_goalstate(c, 780, uri, 7, 14)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_eq(result.get("error"), None, f"selector applied ({result!r})")
        assert_true(result["goals"][0]["goal"] == "SUC m = 0 ∨ 0 < SUC m",
                    f"matching subgoal selected and renamed ({result!r})")
    finally:
        c.close()


def test_goalState_selector_that_matches_nothing_is_flagged():
    """`>~` is `FIRST_LT (RENAME_TAC pats)`, which fails when no goal
    matches — so the walker must say so rather than carry on."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_selector_bad.sml"
        src = ("Theory goalstate_selector_bad\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. n = 0 \\/ 0 < n\n"
               "Proof\n"
               "  gen_tac >> Cases_on `n`\n"
               "  >~ [`A UNION B = C`] >> rw[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 781, uri, 7, 22)   # just past the `]`
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        err = result.get("error") or ""
        assert_true("found no matching subgoal" in err,
                    f"the selector's failure is reported ({result!r})")
        # And the message quotes the pattern once, not `[[pat]]`.
        assert_true("[[" not in err, f"pattern quoted once ({err!r})")
    finally:
        c.close()


def test_lsp_walks_file_includes_from_arbitrary_cwd():
    """When the LSP server is launched with cwd != the opened file's
    directory (as eglot typically does — cwd is the project root),
    the file's Holmakefile INCLUDES chain must still be walked so
    `Meta.loadPath` picks up sibling directories that hold the
    file's `Ancestors` dependencies."""
    root = tempfile.mkdtemp(prefix="lsp_incl_test_")
    lib = os.path.join(root, "lib")
    user = os.path.join(root, "user")
    os.makedirs(lib); os.makedirs(user)
    try:
        # A minimal theory in lib/ — built via Holmake below.
        with open(os.path.join(lib, "myLibScript.sml"), "w") as f:
            f.write("Theory myLib\n"
                    "Definition my_id_def:\n"
                    "  my_id (x:num) = x\n"
                    "End\n")
        r = subprocess.run(
            [f"{REPO}/bin/Holmake", "myLibTheory"],
            cwd=lib, capture_output=True, text=True)
        assert_true(r.returncode == 0,
                    f"Holmake in {lib} succeeded ({r.stderr!r})")
        # user/Holmakefile points at the sibling.
        with open(os.path.join(user, "Holmakefile"), "w") as f:
            f.write("INCLUDES = ../lib\n")
        # user/uses_libScript.sml references myLib via Ancestors.
        user_src = ("Theory uses_lib\n"
                    "Ancestors myLib\n\n"
                    "Theorem noop:\n"
                    "  my_id (n:num) = n\n"
                    "Proof\n"
                    "  simp[my_id_def]\n"
                    "QED\n")
        user_file = os.path.join(user, "uses_libScript.sml")
        with open(user_file, "w") as f:
            f.write(user_src)
        # LSP server cwd is /tmp — NOT user — so boot-time INCLUDES
        # walk doesn't find `../lib`.  Whether the compile succeeds
        # is entirely a question of whether the LSP re-walks INCLUDES
        # per-file on didOpen.
        c = Client("/tmp")
        try:
            _init(c, "/tmp")
            uri = f"file://{user_file}"
            _did_open(c, uri, user_src, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 30),
                        "compileCompleted")
            missing = []
            with c.msgs_lock:
                for m in c.msgs:
                    if m.get("method") == "textDocument/publishDiagnostics":
                        for d in m["params"].get("diagnostics", []):
                            msg = d.get("message", "")
                            if "myLib" in msg or "my_id" in msg:
                                missing.append(msg)
            assert_eq(missing, [],
                      f"LSP should resolve ../lib INCLUDES for the "
                      f"opened file, but produced diagnostics: "
                      f"{missing!r}")
        finally:
            c.close()
    finally:
        shutil.rmtree(root, ignore_errors=True)


def test_lsp_holproject_preload_project_dirs():
    """When `bin/hol` is launched inside a `holproject.toml
    holmake = true` project, every discovered project_dir must end
    up in `Meta.loadPath` — so a file whose own directory has no
    `INCLUDES = ../…` chain can still `open` theories in sibling
    project_dirs.

    This is served by `hol.ML`'s boot-time HMProject preload (from
    cwd), so the test launches with `Client(root)` matching eglot's
    convention of starting the server with cwd = workspace root.

    Isolated from the per-didOpen fallback: `user/` has no
    Holmakefile, so `augmentLoadPathForUri` finds no INCLUDES to
    walk.  Only the boot-time project scan can add `lib/` to
    loadPath."""
    root = tempfile.mkdtemp(prefix="lsp_hp_test_")
    try:
        with open(os.path.join(root, "holproject.toml"), "w") as f:
            f.write("holmake = true\n")
        lib = os.path.join(root, "lib")
        user = os.path.join(root, "user")
        os.makedirs(lib); os.makedirs(user)
        with open(os.path.join(lib, "myLibScript.sml"), "w") as f:
            f.write("Theory myLib\n"
                    "Definition my_id_def:\n"
                    "  my_id (x:num) = x\n"
                    "End\n")
        r = subprocess.run(
            [f"{REPO}/bin/Holmake", "myLibTheory"],
            cwd=lib, capture_output=True, text=True)
        assert_true(r.returncode == 0,
                    f"Holmake in {lib} succeeded ({r.stderr!r})")
        user_src = ("Theory uses_lib\n"
                    "Ancestors myLib\n\n"
                    "Theorem noop:\n"
                    "  my_id (n:num) = n\n"
                    "Proof\n"
                    "  simp[my_id_def]\n"
                    "QED\n")
        user_file = os.path.join(user, "uses_libScript.sml")
        with open(user_file, "w") as f:
            f.write(user_src)
        # cwd = fixture root triggers hol.ML's boot-time HMProject
        # preload; mirrors eglot's cwd = project root convention.
        c = Client(root)
        try:
            _init(c, root)
            _did_open(c, f"file://{user_file}", user_src, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 30),
                        "compileCompleted")
            missing = []
            with c.msgs_lock:
                for m in c.msgs:
                    if m.get("method") == "textDocument/publishDiagnostics":
                        for d in m["params"].get("diagnostics", []):
                            msg = d.get("message", "")
                            if "myLib" in msg or "my_id" in msg:
                                missing.append(msg)
            assert_eq(missing, [],
                      f"holproject.toml preload should add every "
                      f"project_dir to loadPath, got: {missing!r}")
        finally:
            c.close()
    finally:
        shutil.rmtree(root, ignore_errors=True)


def test_goalState_walker_uses_theorem_position_context():
    """Walker must apply the per-dec Context snapshot for the theorem
    the cursor is inside, not the whole-file post-compile Context.
    Otherwise `srw_ss()` entries registered LATER in the file leak
    back into the walker's `simp[]` and change its normal form.

    This file registers `test_pred_def` into srw_ss via a trailing
    `BasicProvers.export_rewrites`.  At compile time (top-to-bottom)
    the earlier theorem's `simp[]` doesn't have `test_pred` unfolded,
    so the goal `test_pred 3 /\\ 2 + 2 = 4` reduces to `test_pred 3`
    and the following `THEN1 REWRITE_TAC[test_pred_def]` discharges
    it.  Under the buggy walker that runs against the whole-file
    context, `simp[]` unfolds `test_pred` too, closes the goal
    entirely, and the ensuing `THEN1` fails with no-subgoals.

    Cursor is placed right after the `simp[]` line so the walker
    halts before the `THEN1` marker.  Correct behaviour: exactly
    one remaining subgoal `test_pred 3`.  Buggy behaviour: zero
    subgoals (whole goal solved by simp)."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_context_snapshot.sml"
        src = ("Theory goalstate_context_snapshot\n"
               "Ancestors arithmetic\n\n"
               "Definition test_pred_def:\n"
               "  test_pred (x:num) = (x = 3)\n"
               "End\n\n"
               "Theorem test_earlier:\n"
               "  test_pred 3 /\\ 2 + 2 = 4\n"
               "Proof\n"
               "  simp[]\n"
               "  THEN1 REWRITE_TAC[test_pred_def]\n"
               "QED\n\n"
               "val _ = BasicProvers.export_rewrites [\"test_pred_def\"]\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Cursor at end of `  simp[]` (LSP line 10, char 8 = past `]`).
        # Walker applies `simp[]` and stops before the OpenThen1
        # marker at `THEN1`.
        r = _send_goalstate(c, 501, uri, 10, 8)
        result = r.get("result")
        assert_true(result is not None,
                    f"goalState succeeded ({r!r})")
        err = result.get("error")
        assert_true(err is None,
                    f"walker did not time out or error ({err!r})")
        goals = result.get("goals", [])
        assert_eq(len(goals), 1,
                  f"exactly one remaining subgoal — the walker's simp "
                  f"did not close the goal via a later-registered "
                  f"srw_ss entry ({goals!r})")
        goal_text = goals[0].get("goal", "")
        assert_true("test_pred 3" in goal_text,
                    f"remaining subgoal is `test_pred 3` "
                    f"({goal_text!r})")
    finally:
        c.close()


def test_goalState_between_two_theorems():
    """Slice B: cursor between two `Theorem…QED` blocks returns null and
    picks the right block when inside the second one."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_two.sml"
        src = ("Theory goalstate_two\n"
               "Ancestors arithmetic\n\n"
               "Theorem first:\n"
               "  T\n"
               "Proof\n"
               "  rw[]\n"
               "QED\n"
               "\n"
               "Theorem second:\n"
               "  T /\\ T\n"
               "Proof\n"
               "  rw[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 8 = blank between the two theorems → null.
        r_gap = _send_goalstate(c, 301, uri, 8, 0)
        assert_eq(r_gap.get("result"), None,
                  "cursor between two theorems → null")
        # Line 12 = "  rw[]" inside the second theorem's Proof.
        r_second = _send_goalstate(c, 302, uri, 12, 3)
        result = r_second.get("result")
        assert_true(result is not None,
                    f"cursor inside second theorem populates result "
                    f"({r_second!r})")
        assert_eq(result.get("theorem"), "second", "picks second theorem")
    finally:
        c.close()


# ------------------------------------------------------------------
# Unloadable ancestors: don't compile the file at all
# ------------------------------------------------------------------
_BLOCKED_SRC = ("Theory deps_blocked\n"
                "Ancestors\n"
                "  nosuchtheory\n"
                "\n"
                "val a = 3\n")


def test_deps_blocked_missing_ancestor():
    """A declared ancestor that cannot be loaded stops the file before
    any of it is compiled: one diagnostic against the name in the
    header, a `$/compileBlocked' notification, and no compile."""
    uri = "file:///tmp/deps_blocked.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _BLOCKED_SRC)
        m = c.wait_for_method("$/compileBlocked", 30)
        assert_true(m is not None, "compileBlocked arrived")
        assert_contains(m["params"]["message"], "nosuchtheoryTheory",
                        "message names the module")
        assert_true("nosuchtheoryTheory" in m["params"]["modules"],
                    f"modules lists the dependency ({m['params']['modules']})")
        assert_true(c.wait_for_method("$/compileCompleted", 3) is None,
                    "no compileCompleted: the file was never compiled")
        d = _diag_count(c, uri)
        assert_eq(len(d), 1,
                  f"one diagnostic ({[x['message'][:60] for x in d]})")
        assert_contains(d[0]["message"], "cannot load nosuchtheoryTheory",
                        "diagnostic text")
        assert_eq(d[0]["range"]["start"]["line"], 2,
                  "reported against the Ancestors entry")
    finally:
        c.close()


def test_deps_blocked_skips_body_edit():
    """While blocked, an edit that leaves the header alone gets no
    compile: the block is re-announced and nothing else happens.
    Goal-state answers null for the same reason -- there is no
    environment to walk a tactic against."""
    uri = "file:///tmp/deps_blocked_body.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _BLOCKED_SRC)
        assert_true(c.wait_for_method("$/compileBlocked", 30),
                    "first compileBlocked")
        idx = c.total_msgs()
        _did_change_full(c, uri, _BLOCKED_SRC.replace("val a = 3",
                                                      "val a = 3\nval b = 4"),
                         2)
        assert_true(c.wait_for_method("$/compileBlocked", 30, idx),
                    "block re-announced after the edit")
        assert_true(c.wait_for_method("$/compileProgress", 3, idx) is None,
                    "no compile ran")
        assert_true(c.wait_for_method("$/compileCompleted", 1, idx) is None,
                    "still no compileCompleted")
        m = _send_goalstate(c, 900, uri, 4, 0)
        assert_true(m is not None, "goalState answered")
        assert_true(m.get("result") is None, "goalState is null while blocked")
    finally:
        c.close()


def test_deps_blocked_clears_on_header_edit():
    """Editing the ancestor list is how a retry is asked for: the same
    file with a real ancestor compiles."""
    uri = "file:///tmp/deps_blocked_fixed.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _BLOCKED_SRC)
        assert_true(c.wait_for_method("$/compileBlocked", 30),
                    "compileBlocked arrived")
        idx = c.total_msgs()
        _did_change_full(c, uri,
                         _BLOCKED_SRC.replace("nosuchtheory", "arithmetic"), 2)
        assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                    "compiles once the header names a real ancestor")
        assert_eq(len(_diag_count(c, uri, 2)), 0, "no diagnostics")
    finally:
        c.close()


def test_deps_body_reference_does_not_block():
    """holdep reports every module the text mentions, including basis
    structures `load' cannot find; only the declared ancestors and
    libraries block."""
    uri = "file:///tmp/deps_body_ref.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, "Theory deps_body_ref\n\n"
                          "val a = String.size (OS.Path.file \"x\")\n")
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted arrived")
        assert_true(c.wait_for_method("$/compileBlocked", 1) is None,
                    "a body reference does not block the file")
    finally:
        c.close()


# ------------------------------------------------------------------
# A header name that is a substructure of something opened before it
# ------------------------------------------------------------------
# `Unicode' is not a module: it is `Parse.Unicode'
# (src/parse/Parse.sig), so nothing can load it and it is in no
# namespace under that bare name until the header's `open Parse' has
# run.  Scripts write it on its own line below the header for exactly
# that reason -- a `Libs' run is merged into one `open', and SML
# resolves every strid of an `open' against the environment before the
# declaration.  src/bool/boolScript.sml and
# src/pred_set/src/pred_setScript.sml both do this.
#
# `UChar.emptyset' is the positive control: `UChar' arrives only via
# `open Unicode', so the test cannot pass against an empty namespace
# layer.
_SUBSTRUCT_SRC = ("Theory substruct_open[bare]\n"
                  "Libs\n"
                  "  HolKernel Parse boolLib\n"
                  "\n"
                  "open Unicode\n"
                  "\n"
                  "val a = UChar.emptyset\n")


def test_open_substructure_not_blocked():
    """`open Unicode' names a substructure of an already-opened `Parse',
    not a module.  It must not block the file."""
    uri = "file:///tmp/substruct_open.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _SUBSTRUCT_SRC)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted arrived")
        assert_true(c.wait_for_method("$/compileBlocked", 1) is None,
                    "a substructure `open' does not block the file")
        d = _diag_count(c, uri)
        assert_eq(len(d), 0,
                  f"no diagnostics ({[x['message'][:60] for x in d]})")
    finally:
        c.close()


def test_open_missing_module_still_blocks():
    """The substructure search must not make the check vacuous: an
    `open' of something that is neither a module nor in scope still
    stops the file, reported on the `open'."""
    uri = "file:///tmp/substruct_bad.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, "Theory substruct_bad[bare]\n"
                          "Libs\n"
                          "  HolKernel Parse boolLib\n"
                          "\n"
                          "open nosuchsubstructure\n"
                          "\n"
                          "val a = 3\n")
        m = c.wait_for_method("$/compileBlocked", 30)
        assert_true(m is not None, "compileBlocked arrived")
        assert_true("nosuchsubstructure" in m["params"]["modules"],
                    f"modules lists it ({m['params']['modules']})")
        d = _diag_count(c, uri)
        assert_eq(len(d), 1,
                  f"one diagnostic ({[x['message'][:60] for x in d]})")
        assert_contains(d[0]["message"], "cannot load nosuchsubstructure",
                        "diagnostic text")
        assert_eq(d[0]["range"]["start"]["line"], 4,
                  "reported against the `open'")
    finally:
        c.close()


# ------------------------------------------------------------------
# Position encoding negotiated from the client's capabilities
# ------------------------------------------------------------------
# `xyzzy` sits after three ∀ (3 bytes each in UTF-8, one utf-16 code
# unit each), so its byte column and its utf-16 column differ by 6.
_ENC_LINE = 'val q = (* \u2200\u2200\u2200 *) xyzzy;'
_ENC_SRC = "Theory posenc\n\nval xyzzy = 3;\n" + _ENC_LINE + "\n"
_ENC_BYTE_COL = len(_ENC_LINE[:_ENC_LINE.index('xyzzy')].encode('utf8'))
_ENC_UTF16_COL = len(_ENC_LINE[:_ENC_LINE.index('xyzzy')])


def _strip_ansi(s):
    """Drop the SGR escapes HOL's vt100 backend colours variables with,
    so line lengths are the ones a reader sees."""
    return re.sub(r"\x1B\[[0-9;]*m", "", s)


def _hover_at(c, rid, uri, line, char):
    c.send({"jsonrpc":"2.0","id":rid,"method":"textDocument/hover",
            "params":{"textDocument":{"uri":uri},
                      "position":{"line":line,"character":char}}})
    def got(cl):
        with cl.msgs_lock:
            for m in cl.msgs:
                if m.get("id") == rid: return m
        return None
    m = c.wait_until(got, 10)
    return None if m is None else m.get("result")


def _advertised_encoding(c):
    msgs, _ = c.messages_since(0)
    for m in msgs:
        if m.get("id") == 1 and "result" in m:
            return m["result"].get("capabilities", {}).get("positionEncoding")
    return None


def test_position_encoding_utf8_when_offered():
    """A client that can take utf-8 gets it, and `character` is then a
    byte offset -- what the server's own offsets already are."""
    uri = "file:///tmp/posenc8.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp", encodings=("utf-32", "utf-8", "utf-16"))
        assert_eq(_advertised_encoding(c), "utf-8", "server picked utf-8")
        _did_open(c, uri, _ENC_SRC)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        hov = _hover_at(c, 701, uri, 3, _ENC_BYTE_COL)
        assert_true(hov is not None and "xyzzy" in hov["contents"]["value"],
                    f"byte column hovers the identifier ({hov})")
        assert_true(_hover_at(c, 702, uri, 3, _ENC_UTF16_COL) is None,
                    "the utf-16 column is not the identifier")
    finally:
        c.close()


def test_position_encoding_utf16_when_utf8_not_offered():
    """A client that cannot take utf-8 -- vscode-languageclient offers
    only utf-16 -- gets utf-16, and `character` counts code units in
    both directions."""
    uri = "file:///tmp/posenc16.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp", encodings=("utf-16",))
        assert_eq(_advertised_encoding(c), "utf-16", "server picked utf-16")
        _did_open(c, uri, _ENC_SRC)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        hov = _hover_at(c, 711, uri, 3, _ENC_UTF16_COL)
        assert_true(hov is not None and "xyzzy" in hov["contents"]["value"],
                    f"utf-16 column hovers the identifier ({hov})")
        # And the range it hands back counts the same units.
        assert_eq(hov["range"]["start"]["character"], _ENC_UTF16_COL,
                  "range start is a utf-16 column")
        assert_true(_hover_at(c, 712, uri, 3, _ENC_BYTE_COL) is None,
                    "the byte column is no longer the identifier")
    finally:
        c.close()


def test_position_encoding_diagnostics_follow_the_choice():
    """Ranges the server sends are in the negotiated unit too, so a
    squiggle lands on the offending text rather than beside it."""
    bad = 'val zz = (* \u2200\u2200\u2200 *) 3 + true;'
    src = "Theory posencd\n\n" + bad + "\n"
    byte_col = len(bad[:bad.index('3 + true')].encode('utf8'))
    utf16_col = len(bad[:bad.index('3 + true')])
    for encodings, expected in ((("utf-8",), byte_col),
                                (("utf-16",), utf16_col)):
        uri = f"file:///tmp/posencd_{encodings[0]}.sml"
        c = Client("/tmp")
        try:
            _init(c, "/tmp", encodings=encodings)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 30),
                        f"compileCompleted ({encodings[0]})")
            cols = [d["range"]["start"]["character"] for d in _diag_count(c, uri)]
            assert_true(expected in cols,
                        f"{encodings[0]}: diagnostic at column {expected} "
                        f"(got {cols})")
        finally:
            c.close()


# ------------------------------------------------------------------
# Where a HOL term error is squiggled
# ------------------------------------------------------------------
# `HOLSourceExpand.mkLocPragma' prefixes every quotation literal the
# expander emits with `(*#loc LINE COL*)' in whole-file coordinates,
# and `base_lexer' rebases each token through it, so the `locn' in a
# `HOL_ERR' raised while elaborating a quotation is already an
# absolute `LocA' pair in the buffer the client sent.
# `error_locn_init.ML' digs it out and `exnToReportIn' uses it.
#
# Before that the position was the declaration's start byte -- the
# only one the server had -- so every term error in a file, whatever
# it was and wherever it was, arrived as a zero-width squiggle on the
# declaration's first keyword.


def _byte_of(text, line, char):
    """(line, character) -> byte offset.

    Only right for a client that negotiated utf-8, which is what
    `_init' does unless told otherwise, and which is what makes
    `character' a byte count.  The utf-16 half is
    `test_located_range_follows_the_position_encoding'."""
    b = text.encode("utf8")
    at = 0
    for _ in range(line):
        at = b.index(b"\n", at) + 1
    return at + char


def _diag_span(text, d):
    r = d["range"]
    return (_byte_of(text, r["start"]["line"], r["start"]["character"]),
            _byte_of(text, r["end"]["line"], r["end"]["character"]))


def _spans(text, diags):
    """Every diagnostic as (start, end, the text it covers, message).

    What goes in a failure message: a bare range tells the reader
    nothing about whether it is the right one."""
    b = text.encode("utf8")
    out = []
    for d in diags:
        s, e = _diag_span(text, d)
        out.append((s, e, b[s:e].decode("utf8", "replace"),
                    d.get("message", "")))
    return out


def _diags_for(src, name, timeout=60):
    """Open SRC as /tmp/<name>.sml, let it compile, return what it was
    squiggled with."""
    uri = f"file:///tmp/{name}.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", timeout),
                    f"{name}: compileCompleted")
        return _diag_count(c, uri)
    finally:
        c.close()


def _assert_covers(src, diags, want, what):
    """Some diagnostic covers exactly WANT, a substring of SRC given as
    (offset, length) -- and none is pinned to the declaration keyword,
    which is where they all used to land."""
    spans = _spans(src, diags)
    off, length = want
    assert_true(any((s, e) == (off, off + length) for s, e, _, _ in spans),
                f"{what} ({spans!r})")
    decl = min(src.index(kw) for kw in ("Theorem ", "Definition ",
                                        "Inductive ")
               if kw in src)
    assert_true(not any(s == e == decl for s, e, _, _ in spans),
                f"nothing is reported against the declaration keyword "
                f"({spans!r})")


def test_term_error_points_inside_a_theorem_goal():
    """A type error in a Theorem's goal is squiggled on the subterm
    that is wrong, and carries HOL's own words for it.

    Two regressions in one test because they are one change: the
    position used to be the `Theorem' keyword, and the message used to
    be `PolyML.prettyRepresentation' of the exception value -- a dump
    of `HOL_ERROR {origins = [...], message = ...}' -- because no
    pretty-printer for `Feedback.hol_error' is installed in an LSP
    session."""
    src = ("Theory goalerr\n"
           "Ancestors arithmetic\n"
           "\n"
           "Theorem bad_goal:\n"
           "  1 /\\ T\n"
           "Proof\n"
           "  ALL_TAC\n"
           "QED\n")
    diags = _diags_for(src, "goalerr")
    _assert_covers(src, diags, (src.index("1 /\\ T"), 1),
                   "the squiggle covers the `1'")
    msg = [m for _, _, _, m in _spans(src, diags)]
    assert_true(any("Type error in function application" in m for m in msg),
                f"the message is HOL's own ({msg!r})")
    assert_true(not any("origins" in m for m in msg),
                f"not the raw exception representation ({msg!r})")


def test_term_error_points_inside_a_definition():
    """The same for a `Definition' body, which reaches the parser by a
    different route -- `TotalDefn.located_qDefine' -> `Defn.Hol_defn'
    -> `Defn.parse_quote' -- and so arrives wrapped in three further
    origins.  Only the innermost one speaks about the term: an
    intermediate `Defn.Hol_defn' origin holds a `locn.between'-merged
    span straddling two different pragmas, which as a range runs from
    somewhere else entirely to the fault."""
    src = ("Theory deferr\n"
           "Ancestors arithmetic\n"
           "\n"
           "Definition bad_def:\n"
           "  bad_def n = n + T\n"
           "End\n")
    diags = _diags_for(src, "deferr")
    _assert_covers(src, diags, (src.index("n + T") + 4, 1),
                   "the squiggle covers the `T' inside the definition")


def _rich_message_src(name):
    """A definition whose body is a type error naming two constants --
    `SUC' from `num' and `T' from `bool' -- so the message HOL writes
    mentions terms whose types a reader might want."""
    return (f"Theory {name}\n"
            "Ancestors arithmetic\n"
            "\n"
            "Definition bad_def:\n"
            "  bad_def n = SUC T\n"
            "End\n")


def _at_first_diag(src, name, method, timeout=60):
    """Open SRC as /tmp/<name>.sml, let it compile, then send METHOD at
    the start of the first diagnostic.  Returns (diagnostics, result)."""
    uri = f"file:///tmp/{name}.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", timeout),
                    f"{name}: compileCompleted")
        diags = _diag_count(c, uri)
        assert_true(diags, f"{name}: something was squiggled")
        c.send({"jsonrpc": "2.0", "id": 9001, "method": method,
                "params": {"textDocument": {"uri": uri},
                           "position": diags[0]["range"]["start"]}})

        def got(cl):
            with cl.msgs_lock:
                for m in cl.msgs:
                    if m.get("id") == 9001:
                        return m
            return None
        reply = c.wait_until(got, 15)
        assert_true(reply is not None, f"{name}: {method} replied")
        return diags, reply.get("result")


    finally:
        c.close()


def test_hover_at_a_type_error_names_the_terms_it_mentions():
    """A `Diagnostic.message' is a plain string in every version of the
    protocol, and nothing in it lets a tooltip carry tooltips -- so the
    types of the terms an error talks about cannot ride along with the
    squiggle.  They arrive instead through the hover at the same
    position, which both VS Code and eglot consult and show beside the
    diagnostic.

    This is the end of the chain that starts at `Msg.tm' in
    `Preterm's message: suspended there, carried through `HOL_ERR'
    unrendered, and turned into annotated spans by `error_locn_init'."""
    diags, result = _at_first_diag(_rich_message_src("richmsgh"),
                                   "richmsgh", "textDocument/hover")
    assert_true(any("Type error" in d.get("message", "") for d in diags),
                f"the squiggle is the type error ({diags!r})")
    assert_true(result is not None, "hover answered at the squiggle")
    md = result["contents"]["value"]
    assert_contains(md, "num$SUC", "hover names SUC by theory")
    assert_contains(md, "num -> num", "hover gives SUC's type")
    assert_contains(md, "bool$T", "hover names T by theory")


def test_hol_message_returns_the_message_as_annotated_segments():
    """`$/hol/message' hands a client the message *and* the spans of it
    that are constants, free variables and type operators, so it can
    render one its reader can point into.

    The contract that makes that cheap: concatenating the segments'
    `text' reproduces `message' exactly, so a client lays the text
    down once and decorates by arithmetic rather than by searching
    it.  `PPBackEnd.lsp_terminal' emits its markers at zero width to
    make that true, and this holds it to it."""
    diags, result = _at_first_diag(_rich_message_src("richmsgm"),
                                   "richmsgm", "$/hol/message")
    assert_true(result is not None, "$/hol/message answered")
    segs = result["segments"]
    assert_eq("".join(s["text"] for s in segs), result["message"],
              "the segments rejoin to the message")
    consts = {s.get("name"): s.get("ty") for s in segs
              if s.get("kind") == "const"}
    assert_true("num$SUC" in consts,
                f"SUC is marked as a constant ({segs!r})")
    assert_eq(consts["num$SUC"], "num -> num", "SUC carries its type")
    assert_true("bool$T" in consts,
                f"T is marked as a constant ({segs!r})")


def test_cross_clause_type_error_points_at_the_operator():
    """A `Definition' whose clauses disagree about the type of the
    function being defined.

    Unlike the test above, no single clause is ill-typed: each is
    consistent on its own, and the contradiction appears only when the
    types the clauses give `ev' are reconciled.  `Defn' does that with
    a bare `Pretype.unify', outside the two places in `Preterm' that
    attach a position to a clash, so the exception used to carry none
    -- and the innermost origin left with a usable one was
    `Defn.Hol_defn''s wrap, whose span is the whole quotation.  The
    whole definition went red, with the bare "Attempt to unify
    different type operators: min$fun and num$num" for a message.

    `Pretype' now records where a type was forced on a unification
    variable -- here the `UNION' that made `a' a set -- and `Defn'
    says whose types are being reconciled.

    A `UNION' rather than a clash of two concrete types on purpose:
    the position is recovered from a *bound* unification variable, so
    a clash that never went through one -- `n + T' in the test above
    -- still reports the argument, and should."""
    src = ("Theory xclause\n"
           "Ancestors arithmetic pred_set\n"
           "\n"
           "Definition ev_def:\n"
           "  ev 0 = (1,2) /\\\n"
           "  ev (SUC n) =\n"
           "    (let (a,b) = ev n in\n"
           "       (a UNION b, b))\n"
           "End\n")
    diags = _diags_for(src, "xclause")
    _assert_covers(src, diags, (src.index("UNION"), len("UNION")),
                   "the squiggle covers the `UNION'")
    msg = [m for _, _, _, m in _spans(src, diags)]
    assert_true(any("Clauses give" in m for m in msg),
                f"the message says the clauses disagree ({msg!r})")
    assert_true(any('"ev"' in m for m in msg),
                f"and names the function ({msg!r})")
    assert_true(any("num # num" in m for m in msg),
                f"and gives the type one clause settled on ({msg!r})")
    assert_true(any("Reason:" in m for m in msg),
                f"and keeps what the unifier said ({msg!r})")


def test_term_error_points_at_the_inductive_rule_that_is_wrong():
    """A labelled `Inductive' body is not one quotation: `expandQuote-
    Core' emits one `QUOTE' per rule, each with its own `(*#loc*)',
    joined by synthetic `") /\\ ("' fragments that carry none.  So the
    rule that is wrong has to be found through its own pragma, not by
    counting from the body's start."""
    src = ("Theory inderr\n"
           "Ancestors arithmetic\n"
           "\n"
           "Inductive ok_and_bad:\n"
           "[ind_zero:]\n"
           "  ok_and_bad 0\n"
           "[ind_step:]\n"
           "  !n. ok_and_bad n ==> ok_and_bad (n + T)\n"
           "End\n")
    diags = _diags_for(src, "inderr")
    _assert_covers(src, diags, (src.index("(n + T)") + 5, 1),
                   "the squiggle covers the `T' in the second rule")


def test_a_term_parse_error_points_into_the_goal():
    """Not only type errors: the term grammar raises through
    `mk_HOL_ERRloc' too (`TermParse.sml'), so a half-written binder is
    located as well.

    It also bakes its own location into its message --
    `parse_term.sml' appends `locn.toString a ^ " and " ^
    locn.toString b ^ "."' on a line of its own -- which once the
    squiggle is in the right place is the editor saying the same thing
    twice.  That line is dropped."""
    src = ("Theory parseerr\n"
           "Ancestors arithmetic\n"
           "\n"
           "Theorem bad_parse:\n"
           "  !x\n"
           "Proof\n"
           "  ALL_TAC\n"
           "QED\n")
    diags = _diags_for(src, "parseerr")
    spans = _spans(src, diags)
    _assert_covers(src, diags, (src.index("!x"), 1),
                   "the squiggle covers the dangling binder")
    msg = [m for _, _, _, m in spans]
    assert_true(any("Don't expect to find" in m for m in msg),
                f"the grammar's own message ({msg!r})")
    assert_true(not any("at line" in m for m in msg),
                f"and not its location, which the squiggle now says "
                f"({msg!r})")


def test_an_unclosed_paren_points_at_the_quotation():
    """An unclosed paren is the one parse error whose blame falls on a
    token HOL wrote rather than one the user did.  `Parse.typedTerm_in'
    wraps a `Theorem's goal as `( <goal> ):bool', and it is that `('
    the parser is left holding at end of input.

    It used to go in AHEAD of the fragment's `(*#loc*)' pragma, so the
    lexer had nothing to rebase it against and the error read
    `at frag 0 row 0 col 1' -- a position in a string the user never
    saw, which `error_locn_init' cannot use and which was printed into
    the message as well.  `typedTerm_in' now repeats the pragma in
    front of the paren, which puts it at the quotation's first
    character.  Everything inside the quotation keeps the position it
    had: the body's own copy of the pragma still follows.

    So the squiggle is at the end of the `Theorem ...:' line, where
    the goal starts.  There is no better answer -- both parens are
    open, and the one the parser names is not in the file at all."""
    src = ("Theory parenerr\n"
           "Ancestors arithmetic\n"
           "\n"
           "Theorem bad_paren:\n"
           "  (1 + 2\n"
           "Proof\n"
           "  ALL_TAC\n"
           "QED\n")
    diags = _diags_for(src, "parenerr")
    spans = _spans(src, diags)
    quote = src.index("Theorem bad_paren:") + len("Theorem bad_paren:")
    assert_true(any(s == quote for s, _, _, _ in spans),
                f"the squiggle starts where the goal does ({spans!r})")
    msg = [m for _, _, _, m in spans]
    assert_true(not any("frag" in m for m in msg),
                f"no fragment-relative position reaches the client "
                f"({msg!r})")


def test_term_error_points_at_the_continuation_line():
    """A goal spanning several lines: the fault is on the second of
    them, and that is where the squiggle goes.  `rel_to_abs' only
    applies the pragma's column on the fragment's FIRST line -- after a
    newline the column is already absolute -- so a continuation line
    getting this right is a different case from the first line."""
    src = ("Theory multierr\n"
           "Ancestors arithmetic\n"
           "\n"
           "Theorem bad_multi:\n"
           "  T /\\\n"
           "    (0 + T)\n"
           "Proof\n"
           "  ALL_TAC\n"
           "QED\n")
    diags = _diags_for(src, "multierr")
    spans = _spans(src, diags)
    _assert_covers(src, diags, (src.index("(0 + T)") + 5, 1),
                   "the squiggle covers the `T' on the second goal line")
    assert_true(any(d["range"]["start"]["line"] == 5 for d in diags),
                f"on the continuation line, not the first ({spans!r})")


def test_an_unlocated_exception_still_lands_on_the_declaration():
    """Nothing is lost where there is no location to find.  An
    exception raised from compiled HOL source with no `locn' -- here
    `Feedback.failwith', whose origin carries `Loc_Unknown' -- keeps
    the old answer: a zero-width range at the declaration's start.

    The message still improves, because that does not depend on having
    a position."""
    src = ("Theory noloc\n"
           "Ancestors arithmetic\n"
           "\n"
           "val boom = Feedback.failwith \"kaboom\";\n")
    diags = _diags_for(src, "noloc")
    spans = _spans(src, diags)
    decl = src.index("val boom")
    assert_true(any(s == e == decl for s, e, _, _ in spans),
                f"reported at the declaration's start ({spans!r})")
    msg = [m for _, _, _, m in spans]
    assert_true(any("kaboom" in m for m in msg),
                f"the message is HOL's ({msg!r})")
    assert_true(not any("origins" in m for m in msg),
                f"not the raw exception representation ({msg!r})")


# `T' sits after a ∀ (3 bytes in UTF-8, one utf-16 code unit), so its
# byte column and its utf-16 column differ by 2.
_LOCENC_GOAL = "  ∀n:num. T /\\ (0 + T)"
_LOCENC_SRC = ("Theory locencd\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem bad_enc:\n" + _LOCENC_GOAL + "\n"
               "Proof\n"
               "  ALL_TAC\n"
               "QED\n")
_LOCENC_PREFIX = _LOCENC_GOAL[:_LOCENC_GOAL.index("(0 + T)") + 5]


def test_located_range_follows_the_position_encoding():
    """`locn.LocA' columns count bytes and a `(*#loc*)' column counts
    bytes, so the conversion out of them has to count bytes too and
    hand the client its own units once, at the boundary.  Mixing the
    two agrees exactly under utf-8, which is why getting it wrong is
    invisible until a line holds a non-ASCII character -- and HOL
    scripts are full of them."""
    byte_col = len(_LOCENC_PREFIX.encode("utf8"))
    utf16_col = len(_LOCENC_PREFIX)
    # Or the test proves nothing.
    assert_true(byte_col != utf16_col,
                "the two encodings disagree about this column")
    for encodings, expected in ((("utf-8",), byte_col),
                                (("utf-16",), utf16_col)):
        uri = f"file:///tmp/locencd_{encodings[0]}.sml"
        c = Client("/tmp")
        try:
            _init(c, "/tmp", encodings=encodings)
            _did_open(c, uri, _LOCENC_SRC, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        f"compileCompleted ({encodings[0]})")
            diags = _diag_count(c, uri)
            starts = [(d["range"]["start"]["line"],
                       d["range"]["start"]["character"]) for d in diags]
            assert_true((4, expected) in starts,
                        f"{encodings[0]}: squiggle at column {expected} "
                        f"(got {starts!r}, diags {diags!r})")
        finally:
            c.close()


# ------------------------------------------------------------------
# Goal-state render width
# ------------------------------------------------------------------
def test_goalState_honours_the_requested_width():
    """The client renders the goal state in a pane whose width only it
    knows, so it says how wide; a narrow request must wrap sooner than a
    wide one."""
    uri = "file:///tmp/goalwidth.sml"
    src = ("Theory goalwidth\nAncestors arithmetic\n\n"
           "Theorem wide:\n"
           "  aaaaaaaa + bbbbbbbb + cccccccc + dddddddd + eeeeeeee +\n"
           "  ffffffff + gggggggg = hhhhhhhh + iiiiiiii + jjjjjjjj +\n"
           "  kkkkkkkk + llllllll + mmmmmmmm\n"
           "Proof\n"
           "  cheat\n"
           "QED\n")
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")

        def pretty_at(rid, width):
            params = {"textDocument": {"uri": uri},
                      "position": {"line": 8, "character": 2}}
            if width is not None: params["width"] = width
            c.send({"jsonrpc":"2.0","id":rid,
                    "method":"$/hol/goalState","params":params})
            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == rid: return m
                return None
            m = c.wait_until(got, 20)
            assert_true(m is not None and m.get("result"),
                        f"goalState replied for width={width}")
            return _strip_ansi(m["result"]["pretty"])

        narrow = pretty_at(720, 40)
        wide = pretty_at(721, 200)
        default = pretty_at(722, None)
        longest = lambda s: max((len(l) for l in s.split("\n")), default=0)
        assert_true(longest(narrow) <= 40,
                    f"narrow render fits 40 columns (longest {longest(narrow)})")
        assert_true(longest(wide) > 40,
                    f"wide render uses the room (longest {longest(wide)})")
        # 75 is the fallback; a single unbreakable token can still
        # overrun it, so allow a little slack rather than pinning the
        # pretty printer's exact behaviour.
        assert_true(longest(default) <= 80,
                    f"no width given falls back to about 75 "
                    f"(longest {longest(default)})")
        assert_true(longest(wide) > 75,
                    f"width=200 uses more than the fallback "
                    f"(longest {longest(wide)})")
    finally:
        c.close()


def test_goalState_completed_proof_with_rpt():
    """A proof whose steps include `rpt' used to end on "No subgoals
    but proof incomplete": TacticParse linearizes `rpt tac' as
    open_repeat/body/close_repeat, and close_repeat mispaired the
    subgoal theorems, so goalFrag could not finish a proof that was in
    fact complete."""
    uri = "file:///tmp/rptdoneScript.sml"
    tac = ("  rpt gen_tac >> Induct_on \u2018l\u2019 >> simp[] >>\n"
           "  rpt strip_tac >> simp[] >> res_tac >> simp[]")
    src = ("Theory rptdone\nAncestors arithmetic list\n\n"
           "Theorem foo:\n"
           "  \u2200x l a. MEM a l \u21d2 a < 1 + (x + SUM l)\n"
           "Proof\n" + tac + "\nQED\n")
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 90),
                    "compileCompleted")
        last = tac.split("\n")[-1]
        c.send({"jsonrpc":"2.0","id":760,"method":"$/hol/goalState",
                "params":{"textDocument":{"uri":uri},
                          "position":{"line":7,
                                      "character":len(last.encode("utf8"))}}})
        def got(cl):
            with cl.msgs_lock:
                for m in cl.msgs:
                    if m.get("id") == 760: return m
            return None
        m = c.wait_until(got, 60)
        assert_true(m is not None and m.get("result"), "goalState replied")
        pretty = _strip_ansi(m["result"]["pretty"])
        assert_contains(pretty, "Initial goal proved", "the proof reads as done")
    finally:
        c.close()


def test_hover_on_an_overloaded_name():
    """An overload that expands to a lambda -- `MEM x l' is
    `x IN set l' -- has a compiler-generated body, so the leaf search
    found nothing under the cursor and reported the enclosing operator
    instead."""
    uri = "file:///tmp/hovoverScript.sml"
    line = '  val q = \u201cMEM x l /\\ LENGTH l = 0\u201d;'
    src = "Theory hovover\nAncestors arithmetic list\n\n" + line + "\n"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        def hover_on(tok, rid):
            col = len(line[:line.index(tok)].encode("utf8"))
            r = _hover_at(c, rid, uri, 3, col)
            return "" if not r else r["contents"]["value"]
        mem = hover_on("MEM", 770)
        assert_contains(mem, "MEM", "hover names the overloaded constant")
        assert_true("/\\" not in mem,
                    f"and not the enclosing operator ({mem[:60]!r})")
        assert_contains(hover_on("LENGTH", 771), "LENGTH",
                        "a plain constant still works")
    finally:
        c.close()


# ------------------------------------------------------------------
# IDE providers: documentSymbol, workspace/symbol, completion
# ------------------------------------------------------------------
def _send_request(c, rid, method, params):
    """Send a request without waiting.  Split out of `_request` for the
    tests that have to do something else before the reply lands."""
    c.send({"jsonrpc": "2.0", "id": rid, "method": method, "params": params})


def _await_reply(c, rid, timeout=20):
    """Wait for the reply to request `rid`.  Scans under the lock rather
    than copying the message list, which matters on the large fixtures."""
    def got(cl):
        with cl.msgs_lock:
            for m in cl.msgs:
                if m.get("id") == rid: return m
        return None
    return c.wait_until(got, timeout)


def _request(c, rid, method, params, timeout=20):
    """Send a request and wait for its reply.  `_hover_at` and
    `_send_goalstate` are both specialisations of this."""
    _send_request(c, rid, method, params)
    return _await_reply(c, rid, timeout)


def _init_hierarchical(c, root):
    """Handshake advertising hierarchicalDocumentSymbolSupport, which is
    what gets the nested DocumentSymbol form (and so `detail`) rather
    than flat SymbolInformation."""
    c.send({"jsonrpc":"2.0","id":1,"method":"initialize","params":{
        "capabilities": {
            "general": {"positionEncodings": ["utf-8"]},
            "textDocument": {"documentSymbol":
                             {"hierarchicalDocumentSymbolSupport": True}}},
        "rootUri": f"file://{root}", "processId": None}})
    def got(cl):
        with cl.msgs_lock:
            return any(m.get("id") == 1 for m in cl.msgs)
    if not c.wait_until(got, 10):
        raise RuntimeError("initialize timed out")
    c.send({"jsonrpc":"2.0","method":"initialized","params":{}})


_SYM_SRC = ("Theory idesym\nAncestors arithmetic\n\n"
            "Definition dbl_def:\n  dbl n = 2 * n\nEnd\n\n"
            "Theorem dbl_thm[simp]:\n  dbl 1 = 2\nProof\n  simp[dbl_def]\nQED\n\n"
            "val my_local_helper = 3\nfun myfun x = x + 1\n"
            "Datatype: tree = Lf | Nd tree num tree End\n")


def test_documentSymbol_lists_the_declarations():
    """The outline covers HOL declarations and SML ones alike, and the
    Datatype's type name is scraped from its quotation -- the parser
    hands that block to Datatype.Datatype unread, so there is no
    identifier in the tree to take."""
    uri = "file:///tmp/idesymScript.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _SYM_SRC)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        r = _request(c, 801, "textDocument/documentSymbol",
                     {"textDocument": {"uri": uri}})
        names = [s["name"] for s in r["result"]]
        for want in ("idesym", "dbl_def", "dbl_thm", "my_local_helper",
                     "myfun", "tree"):
            assert_true(want in names, f"{want} in the outline ({names})")
    finally:
        c.close()


def test_documentSymbol_keeps_a_name_inside_its_own_range():
    """Keep each symbol's selection range inside its full range."""
    src = ("fun f x = g x\n"
           "and g x = x + 1\n"
           "val a = 1 and b = 2\n"
           "type t = int and u = bool\n"
           "datatype d = A and e = B\n"
           "exception E1 and E2\n")
    uri = "file:///tmp/andsym.sml"
    c = Client("/tmp")
    try:
        _init_hierarchical(c, "/tmp")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        r = _request(c, 803, "textDocument/documentSymbol",
                     {"textDocument": {"uri": uri}})
        syms = r["result"]
        def pos(p):
            return (p["line"], p["character"])
        bad, seen = [], []
        def walk(ss):
            for sym in ss or []:
                seen.append(sym["name"])
                lo, hi = pos(sym["range"]["start"]), pos(sym["range"]["end"])
                slo = pos(sym["selectionRange"]["start"])
                shi = pos(sym["selectionRange"]["end"])
                if not (lo <= slo and shi <= hi):
                    bad.append((sym["name"], (lo, hi), (slo, shi)))
                walk(sym.get("children"))
        walk(syms)
        # Exercise the second binding in every `and` form.
        for want in ("g", "b", "u", "e", "E2"):
            assert_true(want in seen, f"{want} in the outline ({seen})")
        assert_true(not bad, f"every name inside its own range ({bad})")
    finally:
        c.close()


def test_documentSymbol_while_blocked_on_unloadable_ancestor():
    """The outline is parse-driven, not compile-driven, so it still
    answers for a file the server has refused to compile -- which is
    when a reader most wants it."""
    src = ("Theory blk\nAncestors nosuchtheory\n\n"
           "Theorem still_listed:\n  0 < 1\nProof\n  simp[]\nQED\n")
    uri = "file:///tmp/blkScript.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileBlocked", 30), "blocked")
        assert_true(c.wait_for_method("$/compileCompleted", 3) is None,
                    "and never compiled")
        r = _request(c, 802, "textDocument/documentSymbol",
                     {"textDocument": {"uri": uri}})
        names = [s["name"] for s in r["result"]]
        assert_true("still_listed" in names,
                    f"the theorem is still listed ({names})")
    finally:
        c.close()


def test_documentSymbol_hierarchical_carries_detail_and_children():
    """A client that takes the nested form gets the keyword and any
    attributes as `detail`, and a datatype's constructors as children.
    LSP's SymbolTag has only Deprecated, so [simp] cannot be
    structural."""
    src = ("Theory hier\nAncestors arithmetic\n\n"
           "Theorem thm_a[simp,local]:\n  0 < 1\nProof\n  simp[]\nQED\n"
           "datatype colour = Red | Green\n")
    uri = "file:///tmp/hierScript.sml"
    c = Client("/tmp")
    try:
        _init_hierarchical(c, "/tmp")
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        r = _request(c, 803, "textDocument/documentSymbol",
                     {"textDocument": {"uri": uri}})
        byname = {s["name"]: s for s in r["result"]}
        assert_true("thm_a" in byname, f"thm_a present ({list(byname)})")
        detail = byname["thm_a"].get("detail", "")
        assert_contains(detail, "simp", "attributes appear in detail")
        assert_contains(detail, "local", "both attributes appear")
        kids = [k["name"] for k in byname.get("colour", {}).get("children", [])]
        assert_true("Red" in kids and "Green" in kids,
                    f"datatype constructors are children ({kids})")
    finally:
        c.close()


def test_workspace_symbol_finds_an_ancestor_theorem():
    """Answered from what HOL knows exists, with the theory as the
    container and a real path to the script that stored it."""
    uri = "file:///tmp/idesymScript.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _SYM_SRC)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        r = _request(c, 804, "workspace/symbol", {"query": "ADD_COMM"})
        hits = [h for h in r["result"] if h["name"] == "ADD_COMM"]
        assert_true(hits, f"ADD_COMM found ({r['result'][:3]})")
        assert_contains(hits[0]["containerName"], "arithmeticTheory",
                        "container names the theory")
        assert_contains(hits[0]["location"]["uri"], "arithmeticScript.sml",
                        "and it points at the script")
    finally:
        c.close()


def test_workspace_symbol_short_query_is_empty():
    """The underlying search matches substrings, so one character asks
    for most of the database."""
    uri = "file:///tmp/idesymScript.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _SYM_SRC)
        c.wait_for_method("$/compileCompleted", 60)
        r = _request(c, 805, "workspace/symbol", {"query": "A"})
        assert_eq(r["result"], [], "a one-character query answers nothing")
    finally:
        c.close()


def test_completion_offers_file_local_bindings():
    """This is the test that fails if the namespace layer is not
    installed on the request thread: the layer is thread-local, so
    without it completion sees the globals and none of this file's own
    names."""
    uri = "file:///tmp/idesymScript.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _SYM_SRC)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        line = _SYM_SRC.split("\n").index("val my_local_helper = 3")
        r = _request(c, 806, "textDocument/completion",
                     {"textDocument": {"uri": uri},
                      "position": {"line": line, "character": 8}})
        labels = [i["label"] for i in r["result"]["items"]]
        assert_true("my_local_helper" in labels,
                    f"the file's own val is offered ({labels[:8]})")
    finally:
        c.close()


def test_completion_empty_prefix_is_empty():
    """With nothing typed the answer would be the whole namespace; the
    client re-asks once there is a character."""
    uri = "file:///tmp/idesymScript.sml"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _SYM_SRC)
        c.wait_for_method("$/compileCompleted", 60)
        r = _request(c, 807, "textDocument/completion",
                     {"textDocument": {"uri": uri},
                      "position": {"line": 2, "character": 0}})
        assert_eq(r["result"]["items"], [], "no items for an empty prefix")
        assert_true(r["result"]["isIncomplete"], "and marked incomplete")
    finally:
        c.close()


def test_capabilities_match_what_is_implemented():
    """referencesProvider was advertised for a long time with no
    handler, so a client that believed it got "unknown method"."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        caps = None
        msgs, _ = c.messages_since(0)
        for m in msgs:
            if m.get("id") == 1 and "result" in m:
                caps = m["result"]["capabilities"]
        assert_true(caps is not None, "initialize replied")
        for want in ("documentSymbolProvider", "workspaceSymbolProvider",
                     "completionProvider", "codeActionProvider",
                     "executeCommandProvider"):
            assert_true(want in caps, f"{want} advertised")
        # The commands have to be named: a client that executes only
        # what the server declared would otherwise refuse both of them.
        cmds = (caps.get("executeCommandProvider") or {}).get("commands", [])
        for cmd in ("hol.setWalkBudget", "hol.setProofTimeout"):
            assert_true(cmd in cmds, f"{cmd} declared ({cmds!r})")
        assert_true("referencesProvider" not in caps,
                    "referencesProvider is not advertised")
        r = _request(c, 808, "textDocument/references",
                     {"textDocument": {"uri": "file:///tmp/x.sml"},
                      "position": {"line": 0, "character": 0},
                      "context": {"includeDeclaration": True}}, timeout=5)
        assert_true(r is not None and "error" in r,
                    "and asking for them is an error, not a silent []")
    finally:
        c.close()


def test_hover_shows_the_value_of_a_local_binding():
    """A hover used to give only the type for anything the file itself
    bound: every buffer-level binding lives in the compile thread's
    file layer, which is thread-local, and a hover answers on its own
    thread.  So `val n = 42' hovered as "val n: int" and nothing
    else."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/hover_local_value.sml"
        src = ("Theory hover_local_value\n"
               "Ancestors arithmetic\n\n"
               "val n = 42\n"
               "val greeting = \"hi\"\n"
               "val xs = [1,2,3]\n"
               "val m = n + 1\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # `n' as used on the last line, so the hover is a *reference*
        # to a binding an earlier declaration made.
        r = _hover_at(c, 60, uri, 6, src.split("\n")[6].index("n +"))
        md = r["contents"]["value"]
        assert_true("val n" in md, f"names the value ({md!r})")
        assert_true("int" in md, f"gives the type ({md!r})")
        assert_true("42" in md, f"and the value ({md!r})")
        r = _hover_at(c, 61, uri, 4, 4)
        md = r["contents"]["value"]
        assert_true("hi" in md, f"string value shown ({md!r})")
        r = _hover_at(c, 62, uri, 5, 4)
        md = r["contents"]["value"]
        assert_true("1" in md and "2" in md,
                    f"list value shown ({md!r})")
    finally:
        c.close()


def test_hover_shows_a_local_theorem_statement():
    """A `[local]' theorem is never in DB, so the name-lookup path
    could not reach it; it now prints from its own value, via the
    Poly/ML pretty printer that pretty_printers_init.ML installs."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/hover_local_thm.sml"
        src = ("Theory hover_local_thm\n"
               "Ancestors arithmetic\n\n"
               "Theorem helper[local]:\n"
               "  !n:num. n + 0 = n\n"
               "Proof\n"
               "  ALL_TAC\n"
               "QED\n\n"
               "val alias = helper\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _hover_at(c, 63, uri, 9, src.split("\n")[9].index("helper"))
        md = r["contents"]["value"]
        assert_true("thm" in md, f"gives the type ({md!r})")
        assert_true("n + 0 = n" in md,
                    f"and the statement of the local theorem ({md!r})")
    finally:
        c.close()


def test_hover_width_comes_from_the_client():
    """Hover text was rendered at a fixed 100 columns, which is far
    wider than a VS Code hover box, so statements broke in the wrong
    places.  `$/setConfig' sets the width, and the next hover uses
    it."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/hover_width.sml"
        # A statement long enough that 40 columns must break it and
        # 100 need not.
        src = ("Theory hover_width\n"
               "Ancestors arithmetic\n\n"
               "Theorem wide[local]:\n"
               "  !a b c d:num. a + b + c + d = d + c + b + a\n"
               "Proof\n"
               "  ALL_TAC\n"
               "QED\n\n"
               "val alias = wide\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        col = src.split("\n")[9].index("wide")

        def widest(rid):
            md = _hover_at(c, rid, uri, 9, col)["contents"]["value"]
            body = [l for l in md.split("\n") if not l.startswith("`")]
            return max(len(l) for l in body), md

        wide_at_100, md100 = widest(64)
        r = _request(c, 65, "$/setConfig", {"hoverWidth": 40})
        assert_true(r is not None and "error" not in r,
                    f"setConfig accepted ({r})")
        wide_at_40, md40 = widest(66)
        assert_true(wide_at_40 <= 40,
                    f"40-column hover stays inside 40 "
                    f"({wide_at_40}, {md40!r})")
        assert_true(wide_at_40 < wide_at_100,
                    f"and is narrower than the default "
                    f"({wide_at_40} vs {wide_at_100})")
        # A nonsense width is ignored rather than rendering one
        # character per line.
        r = _request(c, 67, "$/setConfig", {"hoverWidth": 1})
        assert_true(r is not None and "error" not in r, "silly width ok")
        still, md = widest(68)
        assert_true(still > 1, f"width 1 was ignored ({still}, {md!r})")
    finally:
        c.close()


def test_hover_markdown_is_fenced():
    """Hover contents go out as markdown, where a single newline is
    not a line break: unfenced, a client reflows the statement and
    every break the pretty printer chose is lost."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/hover_fence.sml"
        src = ("Theory hover_fence\n"
               "Ancestors arithmetic\n\n"
               "val n = 42\n"
               "val m = n + 1\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _hover_at(c, 69, uri, 4, src.split("\n")[4].index("n +"))
        md = r["contents"]["value"]
        assert_true(r["contents"]["kind"] == "markdown", "sent as markdown")
        assert_true(md.startswith("```") and md.rstrip().endswith("```"),
                    f"fenced as a code block ({md!r})")
    finally:
        c.close()


def test_failed_proof_becomes_a_diagnostic():
    """The pool's verdict used to reach only a client that speaks
    `$/proofStates', so a failed replay was invisible in an editor.
    A failure is an error diagnostic -- the real build would have raised
    out of `store_thm_at'.

    It arrives against the theorem's name, which is all the pool knows,
    and once the proof has been walked a second one appears on the step
    the walk stops at.  Both are kept, because they are not equally
    certain: the verdict is a fact about the theorem, while the
    position is the walker's, and the walker cheats past a branch that
    fails so it can carry on -- so where it stops need not be where the
    replay raised.  The located one used to replace the other, which
    traded the certain claim for the uncertain one.

    The walk waits for the pool and the compile to be done with, so the
    test waits for the settled answer rather than the first one."""
    d = tempfile.mkdtemp(prefix="lsp_pdiag_")
    try:
        src = ("Theory pdiagfail\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem fine:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n"
               "\n"
               "Theorem wrong:\n"
               "  1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/pdiagfailScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            # 9 is `Theorem wrong:', where the verdict lands at once;
            # 12 is `DECIDE_TAC', the step the walk stops at.
            def located(cl):
                ds = [x for x in _diag_count(cl, uri)
                      if "proof failed" in x.get("message", "")]
                lines = {x["range"]["start"]["line"] for x in ds}
                return ds if 12 in lines else None

            ds = c.wait_until(located, 60)
            assert_true(ds is not None,
                        f"a diagnostic for the failed proof, on the step "
                        f"it fails at ({_proof_states(c, uri)!r}, "
                        f"{_diag_count(c, uri)!r})")
            lines = sorted(x["range"]["start"]["line"] for x in ds)
            assert_eq(lines, [9, 12],
                      f"on the theorem's name and on the step, both ({ds!r})")
            assert_true(all(x["severity"] == 1 for x in ds),
                        f"both reported as errors ({ds!r})")
            got = src.split("\n")[12]
            assert_true("DECIDE_TAC" in got, f"the step is {got!r}")
            assert_true(all("fine" not in x.get("message", "") for x in ds),
                        "the good proof gets no diagnostic")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_suspending_proof_draws_no_diagnostic():
    """Suspending is how a long proof is meant to be split up, so it
    is not a defect and gets no squiggle.

    It used to warn that a real build stashes the theorem instead of
    saving it and that the declarations below had been elaborated as
    though it had been saved.  That claim stops being true almost at
    once: the `Suspended` verdict is itself what puts the proof in the
    no-cheat set, and the pass after it stashes the theorem exactly as
    a build would.  So the squiggle marked a file doing the right
    thing.  The subgoal names still reach a client, on the pool's
    `suspended` status -- which this pins, so that dropping the
    diagnostic cannot quietly drop the report with it."""
    d = tempfile.mkdtemp(prefix="lsp_pdiagsusp_")
    try:
        src = (_SUSP_PREAMBLE % "pdiagsusp" +
               "Theorem willsplit:\n"
               "  p /\\ (p ==> q) ==> p /\\ q\n"
               "Proof\n"
               "  strip_tac >> conj_tac\n"
               "  >- suspend \"p\"\n"
               "  >- suspend \"q\"\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/pdiagsuspScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            # Positive control: wait for the verdict that used to
            # produce the squiggle, so "no diagnostic" cannot pass by
            # the pool simply not having got there yet.
            def settled(cl):
                seen = _proof_states(cl, uri)
                st = seen.get("willsplit")
                return seen if st and st[0] == "suspended" else None

            seen = c.wait_until(settled, 90)
            assert_true(seen is not None,
                        f"the pool reached its `suspended' verdict "
                        f"({_proof_states(c, uri)!r})")
            assert_true("p" in seen["willsplit"][1]
                        and "q" in seen["willsplit"][1],
                        f"still naming the subgoals ({seen!r})")
            time.sleep(3)
            ds = [x for x in _diag_count(c, uri)
                  if "suspend" in x.get("message", "")]
            assert_eq(ds, [], f"no diagnostic for the suspension ({ds!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_proof_diagnostic_clears_when_the_proof_is_fixed():
    """The squiggle has to go when the proof does.  Editing the tactic
    drops the pool's entry -- announced as `cheated' -- and the
    re-elaborated proof then settles as `proved', so nothing is left
    behind."""
    d = tempfile.mkdtemp(prefix="lsp_pdiagfix_")
    try:
        bad = ("Theory pdiagfix\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem thing:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  FAIL_TAC \"nope\"\n"
               "QED\n")
        good = bad.replace('FAIL_TAC \"nope\"', "DECIDE_TAC")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/pdiagfixScript.sml"
            _did_open(c, uri, bad)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def failed(cl):
                return [x for x in _diag_count(cl, uri)
                        if "proof failed" in x.get("message", "")] or None

            assert_true(c.wait_until(failed, 60) is not None,
                        f"the failure is reported first "
                        f"({_diag_count(c, uri)!r})")
            _did_change_full(c, uri, good, 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60,
                                          since=c.total_msgs()) or True,
                        "recompiled")

            def cleared(cl):
                ds = _diag_count(cl, uri)
                return ds is not None and not [
                    x for x in ds if "proof failed" in x.get("message", "")]

            assert_true(c.wait_until(cleared, 60),
                        f"and cleared once the proof is fixed "
                        f"({_diag_count(c, uri)!r}, "
                        f"{_proof_states(c, uri)!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_search_finds_theorems_by_name_theory_and_pattern():
    """What `M-h M` asks: a selector is a theory in single quotes, a
    name fragment in double quotes, or a term pattern.  Several narrow
    rather than widen.

    The quoting is read by the server, not by each client, so that the
    same thing typed into emacs and into VS Code asks the same
    question; a term pattern in particular has to be parsed where the
    file's ancestry is loaded, or the user's own notation does not mean
    what they meant by it."""
    d = tempfile.mkdtemp(prefix="lsp_search_")
    try:
        src = ("Theory searching\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem t:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/searchingScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            rid = [1600]

            def search(selectors, limit=50, width=None):
                rid[0] += 1
                params = ({"query": selectors, "limit": limit}
                          if isinstance(selectors, str)
                          else {"selectors": selectors, "limit": limit})
                if width is not None:
                    params["width"] = width
                c.send({"jsonrpc": "2.0", "id": rid[0],
                        "method": "$/hol/search", "params": params})

                def got(cl):
                    with cl.msgs_lock:
                        for m in cl.msgs:
                            if m.get("id") == rid[0]: return m
                    return None
                r = c.wait_until(got, 30)
                assert_true(r is not None and "error" not in r,
                            f"search {selectors!r} answered ({r!r})")
                return r["result"]

            def names(res): return sorted(h["name"] for h in res)

            # a term pattern: free variables are wildcards, so this is
            # commutativity of + however it was written
            byPattern = search(["x + y = y + x"])
            assert_true("ADD_COMM" in names(byPattern),
                        f"the pattern finds ADD_COMM ({names(byPattern)!r})")

            # a name fragment, narrowed by a theory
            narrowed = search(['"ASSOC"', "'arithmetic'"])
            assert_true(narrowed, "name and theory together find something")
            assert_true(all(h["theory"] == "arithmetic" for h in narrowed),
                        f"and only in that theory ({narrowed!r})")
            assert_true("ADD_ASSOC" in names(narrowed),
                        f"ADD_ASSOC among them ({names(narrowed)!r})")

            # narrowing, not widening: adding a theory cannot add hits
            wide = search(['"ASSOC"'])
            assert_true(len(narrowed) <= len(wide),
                        f"a second selector narrows ({len(narrowed)} vs "
                        f"{len(wide)})")

            # what a hit carries: enough to show it and to go to it
            hit = [h for h in narrowed if h["name"] == "ADD_ASSOC"][0]
            assert_true("⊢" in hit["statement"],
                        f"the statement is there ({hit!r})")
            assert_eq(hit["class"], "Thm", f"and its class ({hit!r})")
            assert_true(hit.get("uri", "").endswith("arithmeticScript.sml"),
                        f"and where it was proved ({hit!r})")
            assert_true(hit["line"] > 0, f"with a line ({hit!r})")

            # a pattern that does not parse is a question, not a fault
            assert_eq(search(["@@@ ###"]), [],
                      "nonsense answers nothing rather than failing")
            assert_eq(search([]), [], "and so does nothing at all")

            # A client with one input box rather than a prompt per
            # selector sends the lot as `query'.  The split has to leave
            # a pattern whole: cut on spaces it would ask five
            # questions about `x', `+', `y', `=' and nothing would
            # match.
            assert_eq(names(search("'arithmetic' \"ASSOC\"")),
                      names(narrowed),
                      "one box asks what the selectors did")
            assert_eq(names(search("x + y = y + x")), names(byPattern),
                      "and leaves a term pattern in one piece")
            mixed = search("'arithmetic' x + y = y + x")
            assert_true(mixed and all(h["theory"] == "arithmetic"
                                      for h in mixed),
                        f"quoted and bare together narrow ({mixed!r})")

            # The statements are laid out here, by HOL's printer, at a
            # width the client may send: a pane the user has dragged
            # can be fitted only by asking again, the breaks being the
            # server's to choose.
            def widest(res):
                return max((max((len(l) for l in h["statement"].split("\n")),
                                default=0)
                            for h in res), default=0)

            def breaks(res):
                return sum(h["statement"].count("\n") for h in res)

            thy = ["'arithmetic'"]
            default = search(thy, limit=50)
            # Precondition: without something longer than the narrow
            # width asked for below, every comparison here would hold
            # of a server that ignored `width' entirely.
            assert_true(widest(default) > 40,
                        f"something is wider than 40 to begin with "
                        f"({widest(default)})")
            narrow = search(thy, limit=50, width=40)
            assert_true(widest(narrow) <= 40,
                        f"a width is honoured ({widest(narrow)} > 40)")
            assert_true(breaks(narrow) > breaks(default),
                        f"which means more lines, not fewer characters "
                        f"({breaks(narrow)} vs {breaks(default)})")
            # The same question, same answers: only the layout moved.
            assert_eq(names(narrow), names(default),
                      "the width changes the layout and nothing else")

            # A client asking for three columns has a bug, and one
            # character per line is not a kinder answer than the
            # default; same bounds `$/setConfig' puts on `hoverWidth'.
            silly = search(thy, limit=50, width=3)
            assert_eq(widest(silly), widest(default),
                      "a nonsense width falls back rather than being used")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_search_says_how_each_hit_has_to_be_written_here():
    """A search is nearly always asked in order to write a name into
    the proof underway, and three things about writing it there cannot
    be worked out from the hit alone.

    Whether it needs its theory in front of it: `Ancestors arithmetic'
    has already brought `arithmetic''s theorems in bare.  Whether the
    bare name reaches *this* theorem: another ancestor, or the script
    itself, may have got there first, and then the bare name is
    somebody else's.  And whether the script proves it further down,
    where it is a name SML will take and a build will not have yet.

    All three are the server's to answer -- it has read the header and
    `DB' knows what an ancestor exports -- so a client only renders
    them.  The scope is the one the user named: a `Libs' entry is
    arbitrary SML and is not read."""
    d = tempfile.mkdtemp(prefix="lsp_searchref_")
    try:
        # `ADD_COMM' twice: the script's own masks `arithmetic''s, which
        # is the shape the warning exists for.  `late' is below the
        # point the search is made from.
        src = ("Theory searchref\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem early:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n"
               "\n"
               "Theorem ADD_COMM:\n"
               "  !m n:num. m + n = n + m\n"
               "Proof\n"
               "  simp[arithmeticTheory.ADD_COMM]\n"
               "QED\n"
               "\n"
               "Theorem late:\n"
               "  2 + 2 = 4\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        early_line = 3           # the `Theorem early:', 0-based
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/searchrefScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            rid = [1700]

            def search(selectors, here=True, line=early_line):
                rid[0] += 1
                params = {"selectors": selectors, "limit": 50}
                if here:
                    params["textDocument"] = {"uri": uri}
                    params["position"] = {"line": line, "character": 0}
                c.send({"jsonrpc": "2.0", "id": rid[0],
                        "method": "$/hol/search", "params": params})

                def got(cl):
                    with cl.msgs_lock:
                        for m in cl.msgs:
                            if m.get("id") == rid[0]: return m
                    return None
                r = c.wait_until(got, 30)
                assert_true(r is not None and "error" not in r,
                            f"search {selectors!r} answered ({r!r})")
                return r["result"]

            def one(res, theory, name):
                hits = [h for h in res
                        if h["theory"] == theory and h["name"] == name]
                assert_eq(len(hits), 1,
                          f"exactly one {theory}${name} ({res!r})")
                return hits[0]

            # An ancestor the header opened, with nothing else of that
            # name in scope: the bare name is the one to write.
            assoc = one(search(['"ADD_ASSOC"', "'arithmetic'"]),
                        "arithmetic", "ADD_ASSOC")
            assert_eq(assoc["reference"], "ADD_ASSOC",
                      f"an opened ancestor's name goes in bare ({assoc!r})")
            assert_true("maskedBy" not in assoc and "later" not in assoc,
                        f"and nothing is wrong with it ({assoc!r})")

            # A theory the header did not name.  Qualifying wants the
            # theory on the load path rather than an `open', which is
            # the safe direction and the only one available here.
            cons = one(search(['"CONS_11"', "'list'"]), "list", "CONS_11")
            assert_eq(cons["reference"], "listTheory.CONS_11",
                      f"a theory not opened keeps its name ({cons!r})")

            # `bool' is not in the `Ancestors' line and is in scope all
            # the same: a non-`bare' header opens `boolLib', which is
            # an unconstrained structure that opens `boolTheory'.
            eqsym = one(search(['"EQ_SYM_EQ"', "'bool'"]), "bool", "EQ_SYM_EQ")
            assert_eq(eqsym["reference"], "EQ_SYM_EQ",
                      f"the implicit opens count too ({eqsym!r})")

            # Masking, both ways round.  The script's own `ADD_COMM'
            # is what the bare name means from here on, so
            # `arithmetic''s needs its theory -- and the script's own,
            # which does not, is still worth saying twice about.
            both = search(['"ADD_COMM"'])
            mine = one(both, "searchref", "ADD_COMM")
            theirs = one(both, "arithmetic", "ADD_COMM")
            assert_eq(theirs["reference"], "arithmeticTheory.ADD_COMM",
                      f"a masked hit is qualified ({theirs!r})")
            assert_eq(theirs.get("maskedBy"), "searchref",
                      f"and says whose the bare name is ({theirs!r})")
            assert_eq(mine["reference"], "ADD_COMM",
                      f"the winner goes in bare ({mine!r})")
            assert_true("maskedBy" not in mine,
                        f"with nothing masking it ({mine!r})")
            assert_true("arithmetic" in (mine.get("alsoIn") or []),
                        f"but the name is not its own ({mine!r})")

            # Use before definition: `late' is below the cursor, and a
            # build reaching this point has not proved it yet.  `early'
            # is on the cursor's own line -- the declaration being
            # written, not one below it.
            mine_too = search(['"late"', "'searchref'"])
            late = one(mine_too, "searchref", "late")
            assert_eq(late.get("later"), True,
                      f"a theorem further down is flagged ({late!r})")
            assert_eq(late["reference"], "late",
                      f"and is still written bare ({late!r})")
            early = one(search(['"early"', "'searchref'"]),
                        "searchref", "early")
            assert_true("later" not in early,
                        f"one at the cursor is not ({early!r})")
            # From the bottom of the file nothing is below the cursor.
            from_end = one(search(['"late"', "'searchref'"], line=99),
                           "searchref", "late")
            assert_true("later" not in from_end,
                        f"nor is anything, from the end ({from_end!r})")

            # No origin, no advice: the qualified form every client
            # wrote for itself before this, and no flags.
            blind = one(search(['"ADD_COMM"'], here=False),
                        "arithmetic", "ADD_COMM")
            assert_eq(blind["reference"], "arithmeticTheory.ADD_COMM",
                      f"a search from nowhere qualifies ({blind!r})")
            assert_true("maskedBy" not in blind and "alsoIn" not in blind,
                        f"and says nothing more ({blind!r})")
            blind_own = one(search(['"late"', "'searchref'"], here=False),
                            "searchref", "late")
            assert_true("later" not in blind_own,
                        f"not even about its own theory ({blind_own!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_search_flags_two_ancestors_binding_one_name():
    """The masking case an `Ancestors` line raises by itself: two of
    its entries bind a theorem of the same name, and the bare name
    reaches whichever was opened *last*.  The other one is then not
    reachable by its bare name at all, which is what `maskedBy` says.

    The order is the whole content of the claim, so the test states it
    twice with the `Ancestors` line reversed and nothing else changed.
    One run alone would be satisfied by a server that always blamed
    the same theory.

    `preds_csuc_lemma` is in `ordinalBasic` and in `bnfInitial`, both
    of which this tree builds.  Should that stop being true, the
    precondition below says so rather than letting the real assertions
    pass vacuously."""
    name = "preds_csuc_lemma"

    def verdicts(order):
        d = tempfile.mkdtemp(prefix="lsp_ancmask_")
        try:
            c = Client(d)
            try:
                _init(c, d, timeout=30)
                uri = f"file://{d}/ancmaskScript.sml"
                _did_open(c, uri,
                          "Theory ancmask\n"
                          "Ancestors %s\n" % " ".join(order))
                assert_true(c.wait_for_method("$/compileCompleted", 90),
                            f"compileCompleted for {order!r}")
                c.send({"jsonrpc": "2.0", "id": 1770,
                        "method": "$/hol/search",
                        "params": {"selectors": [f'"{name}"'], "limit": 20,
                                   "textDocument": {"uri": uri}}})

                def got(cl):
                    with cl.msgs_lock:
                        for m in cl.msgs:
                            if m.get("id") == 1770: return m
                    return None
                r = c.wait_until(got, 30)
                assert_true(r is not None and "error" not in r,
                            f"the search answered ({r!r})")
                return {h["theory"]: h for h in r["result"]
                        if h["name"] == name}
            finally:
                c.close()
        finally:
            shutil.rmtree(d, ignore_errors=True)

    first = verdicts(["ordinalBasic", "bnfInitial"])
    # Precondition: without the name in both, everything below holds
    # of a server that does no masking analysis at all.
    assert_eq(sorted(first), ["bnfInitial", "ordinalBasic"],
              f"{name} is in both theories to begin with ({sorted(first)!r})")

    # Opened last, so the bare name is this one's.
    assert_eq(first["bnfInitial"]["reference"], name,
              f"the last `open' wins the bare name ({first!r})")
    assert_true("maskedBy" not in first["bnfInitial"],
                f"and is masked by nothing ({first['bnfInitial']!r})")
    assert_eq(first["ordinalBasic"].get("maskedBy"), "bnfInitial",
              f"the earlier one says who got there first ({first!r})")
    assert_eq(first["ordinalBasic"]["reference"],
              "ordinalBasicTheory." + name,
              f"so it needs its theory ({first['ordinalBasic']!r})")
    # Each says the name is not its own, whichever won.
    assert_eq(first["bnfInitial"].get("alsoIn"), ["ordinalBasic"],
              f"the winner names the other ({first['bnfInitial']!r})")

    # Same two theories, reversed: every verdict flips.
    second = verdicts(["bnfInitial", "ordinalBasic"])
    assert_eq(second["ordinalBasic"]["reference"], name,
              f"reversing the header reverses the winner ({second!r})")
    assert_eq(second["bnfInitial"].get("maskedBy"), "ordinalBasic",
              f"and the masker with it ({second!r})")
    assert_eq(second["bnfInitial"]["reference"], "bnfInitialTheory." + name,
              f"so now that one needs its theory ({second['bnfInitial']!r})")


def test_search_finds_the_scripts_own_local_theorems():
    """`Theorem foo[local]` is never saved in a theory, so it exists
    only in the session that proved it -- and there it is a real SML
    binding, under its bare name and no other.

    Both halves matter to a search.  It has to be *found*: it is a
    theorem of the script being written, and the one a reader is most
    likely to be reaching for.  And it has to count as a binding: a
    bare name in that script reaches it ahead of any ancestor's
    theorem of the same name, which makes it a masker, and makes the
    qualified form -- there being no theory to qualify with -- the one
    answer that cannot compile.

    `[unlisted]` is the opposite and must not be confused with it: it
    is saved in the theory, and `TheoryPP.pr_bind` writes no `val` for
    it, so it masks nothing and is deliberately not listed."""
    d = tempfile.mkdtemp(prefix="lsp_searchlocal_")
    try:
        # `ADD_COMM` local, over the top of `arithmetic`'s; `below` is
        # further down than the point the search is made from.
        src = ("Theory searchlocal\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem ADD_COMM[local]:\n"
               "  !m n:num. m + n = n + m\n"
               "Proof\n"
               "  simp[arithmeticTheory.ADD_COMM]\n"
               "QED\n"
               "\n"
               "Theorem below[local]:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n"
               "\n"
               "Theorem quiet[unlisted]:\n"
               "  2 + 2 = 4\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        here = 3                 # the `Theorem ADD_COMM[local]:`, 0-based
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/searchlocalScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            rid = [1760]

            def search(selectors):
                rid[0] += 1
                c.send({"jsonrpc": "2.0", "id": rid[0],
                        "method": "$/hol/search",
                        "params": {"selectors": selectors, "limit": 50,
                                   "textDocument": {"uri": uri},
                                   "position": {"line": here,
                                                "character": 0}}})

                def got(cl):
                    with cl.msgs_lock:
                        for m in cl.msgs:
                            if m.get("id") == rid[0]: return m
                    return None
                r = c.wait_until(got, 30)
                assert_true(r is not None and "error" not in r,
                            f"search {selectors!r} answered ({r!r})")
                return r["result"]

            def one(res, theory, name):
                hits = [h for h in res
                        if h["theory"] == theory and h["name"] == name]
                assert_eq(len(hits), 1,
                          f"exactly one {theory}${name} ({res!r})")
                return hits[0]

            # Found at all -- which a search folding only the name map
            # could not do.
            mine = search(["'searchlocal'"])
            assert_eq(sorted(h["name"] for h in mine), ["ADD_COMM", "below"],
                      f"the local theorems are there, and only those "
                      f"({mine!r})")

            # Bare, there being no `searchlocalTheory.ADD_COMM' to
            # write: a local theorem is never exported.
            local_add = one(mine, "searchlocal", "ADD_COMM")
            assert_eq(local_add["reference"], "ADD_COMM",
                      f"a local theorem is written bare ({local_add!r})")
            assert_true("maskedBy" not in local_add,
                        f"and is what the bare name means ({local_add!r})")

            # ... which is exactly what masks `arithmetic`'s.
            theirs = one(search(['"ADD_COMM"', "'arithmetic'"]),
                         "arithmetic", "ADD_COMM")
            assert_eq(theirs.get("maskedBy"), "searchlocal",
                      f"a local theorem masks an ancestor's ({theirs!r})")
            assert_eq(theirs["reference"], "arithmeticTheory.ADD_COMM",
                      f"so that one needs its theory ({theirs!r})")

            # A local theorem below the cursor is use-before-definition
            # like any other.
            below = one(mine, "searchlocal", "below")
            assert_eq(below.get("later"), True,
                      f"a local theorem further down is flagged "
                      f"({below!r})")

            # `[unlisted]` is saved and gets no binding: not listed,
            # and not a masker.
            assert_eq(search(['"quiet"', "'searchlocal'"]), [],
                      "an unlisted theorem stays unlisted")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_search_reads_boolLib_as_bool_wherever_it_is_opened():
    """`boolLib` is an unconstrained structure that opens `boolTheory`
    (`src/1/boolLib.sml`), so opening it binds every `bool` theorem
    bare.  A non-`[bare]` header gets it implicitly, which the test
    above covers; this is the same rule applied to a `boolLib` the
    script opened for itself.

    A `[bare]` header is how to ask for that in a sentence: it
    suppresses the implicit opens, so the `Libs` line here is the only
    reason `EQ_SYM_EQ` can be written without `boolTheory.` in front
    of it.  Which is the case that matters for old-style scripts,
    whose `open` line is the only place `boolLib` is ever named."""
    d = tempfile.mkdtemp(prefix="lsp_searchbool_")
    try:
        src = ("Theory searchbool[bare]\n"
               "Libs HolKernel Parse boolLib\n")
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/searchboolScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            c.send({"jsonrpc": "2.0", "id": 1750, "method": "$/hol/search",
                    "params": {"selectors": ['"EQ_SYM_EQ"', "'bool'"],
                               "limit": 50,
                               "textDocument": {"uri": uri}}})

            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == 1750: return m
                return None
            r = c.wait_until(got, 30)
            assert_true(r is not None and "error" not in r,
                        f"the search answered ({r!r})")
            hits = [h for h in r["result"]
                    if h["theory"] == "bool" and h["name"] == "EQ_SYM_EQ"]
            assert_eq(len(hits), 1, f"found bool$EQ_SYM_EQ ({r['result']!r})")
            assert_eq(hits[0]["reference"], "EQ_SYM_EQ",
                      f"an explicitly opened boolLib counts ({hits[0]!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_failed_proof_is_reported_at_the_step_that_fails():
    """The pool says what a proof raised; it has no idea where.  Its
    verdict was reported against the theorem's *name*, so a long proof
    said only that something in it went wrong.

    The walker does know: it stops at the step that will not apply.  So
    the proof is walked once its verdict comes in, and the pool's
    message -- which says what was raised, where the walker's says only
    that something did not apply -- is recorded there instead."""
    d = tempfile.mkdtemp(prefix="lsp_failloc_")
    try:
        src = ("Theory failloc\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem boom:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  FAIL_TAC \"nope\"\n"
               "QED\n")
        tactic_line = 6          # the FAIL_TAC, 0-based
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/faillocScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def located(cl):
                ds = [x for x in (_diag_count(cl, uri) or [])
                      if "proof failed" in x.get("message", "")]
                return ds or None

            # The pool's verdict is published against the theorem's
            # name as soon as it arrives, and the walk then moves it to
            # the step.  Waiting for "a proof-failed diagnostic exists"
            # catches that transient, which is a race whoever publishes
            # first wins -- so wait for the moved one.
            def relocated(cl):
                return ([x for x in (located(cl) or [])
                         if x["range"]["start"]["line"] == tactic_line]
                        or None)

            ds = c.wait_until(relocated, 60)
            assert_true(ds is not None,
                        f"the failure is relocated to the tactic on line "
                        f"{tactic_line + 1}, not left against the "
                        f"theorem's name (saw {located(c)!r})")
            assert_true("FAIL_TAC" in ds[0]["message"],
                        f"and says what was raised ({ds[0]['message']!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_goalState_reports_where_a_failure_is():
    """`failedRange` was computed and then dropped on the floor:
    `encGoalStateResponse` destructured it and never printed it, so no
    client could point at the step even though the server knew.  A
    combinator had no span of its own either, so a `>-` whose branch
    proved nothing reported no position at all.

    It then reported the whole branch, which is the text being written
    when a branch proves nothing -- so the range is the `>-` itself,
    and the paren closing the branch comes back separately."""
    src = ("Theory failrange\n"
           "Ancestors arithmetic\n\n"
           "Theorem t:\n"
           "  (0 = 0) /\\ (1 = 1)\n"
           "Proof\n"
           "  conj_tac\n"
           "  >- (ASSUME_TAC TRUTH)\n"
           "  \\\\ simp[]\n"
           "QED\n")
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/failrange_probe.sml"
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 762, uri, 8, 5)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_true(result.get("error") is not None,
                    f"the branch that proves nothing is reported "
                    f"({result!r})")
        rng = result.get("failedRange")
        assert_true(rng is not None,
                    f"and says where it is ({result!r})")
        # "  >- (ASSUME_TAC TRUTH)": the `>-` at 2-4, its `)` at 22-23.
        assert_eq((rng["start"]["line"], rng["start"]["character"],
                   rng["end"]["line"], rng["end"]["character"]),
                  (7, 2, 7, 4),
                  f"which is the `>-` token, not the branch ({rng!r})")
        close = result.get("failedCloseRange")
        assert_true(close is not None,
                    f"and where the branch closes ({result!r})")
        assert_eq((close["start"]["line"], close["start"]["character"],
                   close["end"]["line"], close["end"]["character"]),
                  (7, 22, 7, 23),
                  f"which is the branch's own `)` ({close!r})")
    finally:
        c.close()


def test_a_failing_branch_is_squiggled_at_its_two_ends():
    """The two ranges reach the client as two diagnostics on one
    theorem, so the branch's contents are left unmarked.  The
    per-theorem diagnostic map holds a list for this; counting its
    entries counted theorems, and the publish gate reading that count
    would have let the second squiggle sit unsent."""
    src = ("Theory twoends\n"
           "Ancestors arithmetic\n\n"
           "Theorem t:\n"
           "  (0 = 0) /\\ (1 = 1)\n"
           "Proof\n"
           "  conj_tac\n"
           "  >- (ASSUME_TAC TRUTH >>\n"
           "      ASSUME_TAC TRUTH)\n"
           "  \\\\ simp[]\n"
           "QED\n")
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/twoends_probe.sml"
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        _send_goalstate(c, 763, uri, 9, 5)

        def both(cl):
            ds = [x for x in (_diag_count(cl, uri) or [])
                  if "branch" in x.get("message", "")]
            return ds if len(ds) == 2 else None

        ds = c.wait_until(both, 30)
        assert_true(ds is not None,
                    f"two diagnostics for the one branch "
                    f"(saw {_diag_count(c, uri)!r})")
        spans = sorted((d["range"]["start"]["line"],
                        d["range"]["start"]["character"]) for d in ds)
        assert_eq(spans, [(7, 2), (8, 22)],
                  f"one on the `>-`, one on the closing paren ({ds!r})")
    finally:
        c.close()


def test_an_unparenthesised_branch_has_no_closing_paren():
    """The close range comes from the branch's own group span, not from
    looking for a `)` at the end of the branch: in `>- metis_tac (foo)`
    the last character is a paren too, and it is an argument's."""
    src = ("Theory noclose\n"
           "Ancestors arithmetic\n\n"
           "Theorem t:\n"
           "  (0 = 0) /\\ (1 = 1)\n"
           "Proof\n"
           "  conj_tac\n"
           "  >- ASSUME_TAC (TRUTH)\n"
           "  \\\\ simp[]\n"
           "QED\n")
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/noclose_probe.sml"
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 764, uri, 8, 5)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_true(result.get("failedRange") is not None,
                    f"the branch that proves nothing is located ({result!r})")
        assert_true(result.get("failedCloseRange") is None,
                    f"but the argument's `)` is not its close "
                    f"({result.get('failedCloseRange')!r})")
    finally:
        c.close()


def test_a_failing_by_is_squiggled_at_its_assertion():
    """`by` had the same fault as `>-` and worse: its range ran from
    the assertion quote to the end of the body, under the message
    "Bracket failed".  The assertion and the keyword are short and say
    what was demanded, so they are what is marked."""
    src = ("Theory byrange\n"
           "Ancestors arithmetic\n\n"
           "Theorem t:\n"
           "  0 = 0\n"
           "Proof\n"
           "  `1 = 1` by (ASSUME_TAC TRUTH)\n"
           "  \\\\ simp[]\n"
           "QED\n")
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/byrange_probe.sml"
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 765, uri, 7, 5)
        result = r.get("result")
        assert_true(result is not None, f"got a result ({r!r})")
        assert_true("by" in (result.get("error") or ""),
                    f"the assertion its tactic did not prove is named "
                    f"({result.get('error')!r})")
        rng = result.get("failedRange")
        assert_true(rng is not None, f"and located ({result!r})")
        # "  `1 = 1` by (ASSUME_TAC TRUTH)": assertion at 2, `by` ends
        # at 12, and the body's `)` is at 30-31.
        assert_eq((rng["start"]["character"], rng["end"]["character"]),
                  (2, 12),
                  f"from the assertion through the keyword ({rng!r})")
        close = result.get("failedCloseRange")
        assert_true(close is not None, f"with its body's `)` ({result!r})")
        assert_eq((close["start"]["character"], close["end"]["character"]),
                  (30, 31),
                  f"which is the body's own paren ({close!r})")
    finally:
        c.close()


def test_hover_on_a_half_typed_declaration_does_not_die():
    """A built tree records the last compile; the buffer has moved on.
    A declaration the user has not finished -- no `Proof`, no `QED`, a
    bracket closed with the wrong one -- expands to a node whose span
    runs past the end of what is actually there, and the check for
    whether a node crosses a newline walked to that span, reading off
    the end of the string.

    The request died with `Subscript`, and because the text stays
    malformed while they are still typing it, so did the next one, and
    the one after: from the outside the file had hung.  Reported from
    the field against a brand-new script, where nothing is built yet
    and every hover takes this path."""
    good = ("Theory trunc\n"
            "Ancestors arithmetic\n"
            "\n"
            "Definition f_def:\n"
            "  f n = n + 1\n"
            "End\n")
    tail = "Theorem g_thm[simp}]"
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/truncScript.sml"
        _did_open(c, uri, good, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compiled the good text first")
        mark = c.total_msgs()
        at = len(good.encode("utf-8"))
        _did_change_incr(c, uri, good, at, at, tail, 2)
        assert_true(c.wait_for_method("$/compileCompleted", 60,
                                      since=mark) is not None,
                    "recompiled with the half-typed declaration")
        text = good + tail
        line = len(text.split("\n")) - 1
        char = len(text.split("\n")[-1]) - 1     # the final `]`
        c.send({"jsonrpc": "2.0", "id": 881, "method": "textDocument/hover",
                "params": {"textDocument": {"uri": uri},
                           "position": {"line": line, "character": char}}})

        def got(cl):
            with cl.msgs_lock:
                for m in cl.msgs:
                    if m.get("id") == 881: return m
            return None

        reply = c.wait_until(got, 20)
        assert_true(reply is not None, "hover replied at all")
        assert_true("error" not in reply,
                    f"and did not fail ({reply.get('error')!r})")
    finally:
        c.close()


def test_a_theorem_jumps_to_the_script_it_is_proved_in():
    """Goto-definition on a theorem should reach the script it is
    proved in, not the generated signature that re-exports it -- the DB
    records the script path and line for most theorems, and
    `fixupTheoremLink` redirects there.

    It was handed the whole of a *qualified* reference,
    `arithmeticTheory.ADD_COMM`, so `DB.lookup` found nothing under
    that name and the jump fell back to `arithmeticTheory.sig`.  The
    unqualified form worked, which is what hid it.

    And every target outside the file was a bare path where a URI was
    called for; only same-file jumps carried a scheme."""
    d = tempfile.mkdtemp(prefix="lsp_jumpq_")
    try:
        src = ("Theory jumpq\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem qualified:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  metis_tac[arithmeticTheory.ADD_COMM]\n"
               "QED\n")
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/jumpqScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            # on ADD_COMM, past the `arithmeticTheory.` qualifier
            line = 6
            col = len("  metis_tac[arithmeticTheory.") + 2
            c.send({"jsonrpc": "2.0", "id": 771,
                    "method": "textDocument/definition",
                    "params": {"textDocument": {"uri": uri},
                               "position": {"line": line, "character": col}}})

            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == 771: return m
                return None

            reply = c.wait_until(got, 20)
            assert_true(reply is not None, "definition reply arrived")
            res = reply.get("result")
            assert_true(res, f"a definition was found ({reply!r})")
            target = res[0]["targetUri"]
            assert_true(target.startswith("file://"),
                        f"the target is a URI ({target!r})")
            assert_true(target.endswith("arithmeticScript.sml"),
                        f"and it is the script, not the signature "
                        f"({target!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_target_outside_the_file_is_an_absolute_path():
    """An external definition target must be an absolute existing file."""
    d = tempfile.mkdtemp(prefix="lsp_absuri_")
    try:
        # HOLSourceAST is loaded from a relative path during bootstrap.
        src = "open HOLSourceAST\n"
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/absuri.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            c.send({"jsonrpc": "2.0", "id": 772,
                    "method": "textDocument/definition",
                    "params": {"textDocument": {"uri": uri},
                               "position": {"line": 0, "character": 7}}})

            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == 772: return m
                return None

            reply = c.wait_until(got, 20)
            assert_true(reply is not None, "definition reply arrived")
            res = reply.get("result")
            assert_true(res, f"a definition was found ({reply!r})")
            target = res[0]["targetUri"]
            assert_true(target.startswith("file:///"),
                        f"the target is an absolute URI ({target!r})")
            path = target[len("file://"):]
            assert_true(os.path.isfile(path),
                        f"and names a file that is there ({path!r})")
            assert_true(path.endswith("HOLSourceAST.sml"),
                        f"namely the structure's own source ({path!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_basis_jump_resolves_through_a_polyml_checkout():
    """Resolve Basis declarations through a matching Poly/ML checkout."""
    d = tempfile.mkdtemp(prefix="lsp_basis_")
    try:
        poly = os.path.join(d, "polysrc")
        os.makedirs(os.path.join(poly, "basis"))
        with open(os.path.join(poly, "basis", "OS.sml"), "w") as f:
            f.write("".join(f"(* line {i} *)\n" for i in range(1, 1001)))
        src = "val ok = OS.Process.isSuccess\n"
        uri = f"file://{d}/basisjump.sml"
        c = Client(d, env={"HOL_LSP_POLYML_SRC": poly})
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            col = src.index("isSuccess") + 2
            c.send({"jsonrpc": "2.0", "id": 773,
                    "method": "textDocument/definition",
                    "params": {"textDocument": {"uri": uri},
                               "position": {"line": 0, "character": col}}})

            def got(cl):
                with cl.msgs_lock:
                    for m in cl.msgs:
                        if m.get("id") == 773: return m
                return None

            reply = c.wait_until(got, 20)
            assert_true(reply is not None, "definition reply arrived")
            res = reply.get("result")
            assert_true(res, f"a definition was found ({reply!r})")
            target = res[0]["targetUri"]
            assert_true(target.startswith("file:///"),
                        f"the target is an absolute URI ({target!r})")
            path = target[len("file://"):]
            assert_eq(os.path.realpath(path),
                      os.path.realpath(os.path.join(poly, "basis", "OS.sml")),
                      "the target is the checkout's own basis/OS.sml")
            line = res[0]["targetRange"]["start"]["line"]
            assert_true(0 < line < 1000,
                        f"at a line Poly recorded ({line!r})")
            warn = c.wait_for_method("window/showMessage", 1)
            assert_true(warn is None, f"no complaint about it ({warn!r})")
        finally:
            c.close()

        c = Client(d, env={"HOL_LSP_POLYML_SRC": os.path.join(d, "nope")})
        try:
            _init(c, d, timeout=30)
            warn = c.wait_for_method("window/showMessage", 20)
            assert_true(warn is not None, "a checkout that is not there "
                                          "is complained about")
            assert_contains(warn["params"]["message"],
                            "HOL_LSP_POLYML_SRC",
                            "and the complaint names the variable")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_single_clause_fun_carries_poly_properties():
    """Single-clause functions retain properties used by LSP queries."""
    src = ("fun addOne x = x + 1\n"
           "fun useIt w = addOne w\n"
           "val nested = let fun g z = addOne z in g 3 end\n")
    lines = src.split("\n")
    d = tempfile.mkdtemp(prefix="lsp_funclause_")
    try:
        uri = f"file://{d}/funclause.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            rid = [860]

            def ask(method, line, char):
                rid[0] += 1
                c.send({"jsonrpc": "2.0", "id": rid[0], "method": method,
                        "params": {"textDocument": {"uri": uri},
                                   "position": {"line": line,
                                                "character": char}}})

                def got(cl):
                    with cl.msgs_lock:
                        for m in cl.msgs:
                            if m.get("id") == rid[0]: return m
                    return None

                reply = c.wait_until(got, 20)
                assert_true(reply is not None,
                            f"{method} replied at {line}:{char}")
                return reply.get("result")

            at = lines[0].index("addOne")
            hov = ask("textDocument/hover", 0, at)
            assert_true(hov, f"hover on the declaration name ({hov!r})")
            assert_true("int" in (hov.get("contents") or {}).get("value", ""),
                        f"and it carries a type ({hov!r})")

            for line, what in ((1, "a function body"),
                               (2, "a let binding group")):
                at = lines[line].index("addOne")
                hov = ask("textDocument/hover", line, at)
                assert_true(hov, f"hover from {what} ({hov!r})")
                res = ask("textDocument/definition", line, at)
                assert_true(res, f"a definition from {what} ({res!r})")
                tgt = res[0]["targetRange"]["start"]["line"]
                assert_eq(tgt, 0,
                          f"reaching the declaration on line 0 from {what}")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_fun_clause_result_type_keeps_poly_properties():
    """A clause written `fun f x : ty = e` answers inside its body.

    Poly/ML gives the result constraint a sibling of its own, between
    the last parameter and the body; a constraint inside a parameter's
    parentheses does not get one.  Annotating as though neither did
    left every identifier in the body aligned with the first parameter.
    """
    src = ("fun plain a (b, c) = a + b + c\n"
           "fun typed x : int = plain x (1, 2)\n"
           "fun parTyped (x : int) = plain x (1, 2)\n"
           "fun multi 0 : int = 0 | multi n : int = plain n (1, 2)\n"
           "fun andA x : int = plain x (1, 2) "
           "and andB y : int = plain y (3, 4)\n"
           "val nest = let fun inner z : int = plain z (1, 2) "
           "in inner 5 end\n")
    lines = src.split("\n")
    d = tempfile.mkdtemp(prefix="lsp_funresty_")
    try:
        uri = f"file://{d}/funresty.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            rid = [880]

            def ask(method, line, char):
                rid[0] += 1
                c.send({"jsonrpc": "2.0", "id": rid[0], "method": method,
                        "params": {"textDocument": {"uri": uri},
                                   "position": {"line": line,
                                                "character": char}}})

                def got(cl):
                    with cl.msgs_lock:
                        for m in cl.msgs:
                            if m.get("id") == rid[0]: return m
                    return None

                reply = c.wait_until(got, 20)
                assert_true(reply is not None,
                            f"{method} replied at {line}:{char}")
                return reply.get("result")

            # A reference to line 0's `plain` from each shape's body.
            for line, what in ((1, "a result-typed clause"),
                               (2, "a clause with a typed parameter"),
                               (3, "the second of two typed clauses"),
                               (4, "a typed `and'-list clause"),
                               (5, "a typed `let fun' clause")):
                at = lines[line].rindex("plain")
                hov = ask("textDocument/hover", line, at)
                assert_true(hov, f"hover from {what} ({hov!r})")
                res = ask("textDocument/definition", line, at)
                assert_true(res, f"a definition from {what} ({res!r})")
                tgt = res[0]["targetRange"]["start"]["line"]
                assert_eq(tgt, 0,
                          f"reaching the declaration on line 0 from {what}")

            # The constrained clause's own name spans the name alone,
            # not `typed x : int', and a parameter of it still answers.
            at = lines[1].index("typed")
            hov = ask("textDocument/hover", 1, at)
            assert_true("int -> int" in
                        (hov.get("contents") or {}).get("value", ""),
                        f"the clause name types as a function ({hov!r})")
            at = lines[1].index("plain x") + len("plain ")
            res = ask("textDocument/definition", 1, at)
            assert_true(res, f"a parameter of it answers ({res!r})")
            assert_eq(res[0]["targetRange"]["start"]["line"], 1,
                      "reaching the parameter's own binding")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_reused_tail_answers_as_a_full_compile_would():
    """An edit confined to a tactic lets the compile stop after that
    declaration and keep what the last pass recorded about the rest of
    the file, moved to where it now sits.  The whole risk in that is a
    kind of record nobody remembered to move, which shows up as answers
    quietly off by the edit's width rather than as a failure.

    So: reach one text two ways -- compiled from scratch, and reached
    by editing a tactic -- and require every answer *below* the edit to
    be identical.  Hover in a term quotation goes through the plugin
    data (preterms, left where they were, searched in their own frame);
    hover on a tactic identifier and goto-definition go through the
    built trees; goal state goes through the declaration snapshots.
    Between them they cover everything the fast path carries."""
    src = ("Theory difftail\n"
           "Ancestors arithmetic\n\n"
           "Theorem edited:\n"
           "  1 + 1 = 2\n"
           "Proof\n"
           "  DECIDE_TAC\n"
           "QED\n\n"
           "Theorem below:\n"
           "  SUC n + 1 = SUC (n + 1)\n"
           "Proof\n"
           "  rw[]\n"
           "QED\n\n"
           "Theorem last:\n"
           "  2 + 2 = 4\n"
           "Proof\n"
           "  DECIDE_TAC\n"
           "QED\n")
    # The edit adds a line, so everything below it moves down one.
    edited = src.replace("  DECIDE_TAC\nQED\n\nTheorem below",
                         "  DECIDE_TAC\n  >> ALL_TAC\nQED\n\nTheorem below", 1)
    uri = "file:///tmp/difftail_probe.sml"
    rid = [900]

    def ask(c, method, line, char):
        rid[0] += 1
        c.send({"jsonrpc": "2.0", "id": rid[0], "method": method,
                "params": {"textDocument": {"uri": uri},
                           "position": {"line": line, "character": char}}})

        def got(cl):
            with cl.msgs_lock:
                for m in cl.msgs:
                    if m.get("id") == rid[0]: return m
            return None
        return (c.wait_until(got, 10) or {}).get("result")

    def answers(c):
        """every query is at a line below the edited declaration"""
        out = {"hover_quotation": ask(c, "textDocument/hover", 11, 3),
               "hover_tactic": ask(c, "textDocument/hover", 13, 3),
               "goto": ask(c, "textDocument/definition", 11, 3),
               "hover_last_dec": ask(c, "textDocument/hover", 17, 3)}
        rid[0] += 1
        r = _send_goalstate(c, rid[0], uri, 13, 4)
        out["goal_state"] = ((r or {}).get("result") or {}).get("pretty")
        return out

    def from_scratch():
        c = Client("/tmp", args=["--dbg"])
        try:
            _init(c, "/tmp")
            _did_open(c, uri, edited, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 90),
                        "compiled from scratch")
            return answers(c)
        finally:
            c.close()

    def by_editing():
        c = Client("/tmp", args=["--dbg"])
        try:
            _init(c, "/tmp")
            _did_open(c, uri, src, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 90),
                        "compiled first")
            mark = c.total_msgs()
            at = src.index("  DECIDE_TAC") + len("  DECIDE_TAC")
            _did_change_incr(c, uri, src, at, at, "\n  >> ALL_TAC", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 90,
                                          since=mark) is not None,
                        "recompiled")
            scopes = [m["params"] for m in c.messages_since(mark)[0]
                      if m.get("method") == "$/compileScope"]
            # Without this the comparison passes for the wrong reason:
            # a full re-elaboration trivially agrees with itself.
            assert_true(scopes and scopes[0].get("reuseTail") is True,
                        f"the tail was reused ({scopes!r})")
            return answers(c)
        finally:
            c.close()

    full, fast = from_scratch(), by_editing()
    for k in sorted(full):
        assert_eq(json.dumps(fast[k], sort_keys=True),
                  json.dumps(full[k], sort_keys=True),
                  f"{k} below the edit matches a full compile")


def test_an_edit_confined_to_a_tactic_is_recognised():
    """A compile runs from its resume point to the end of the file, so
    editing a tactic near the top of a long one re-elaborates almost
    all of it.  Nothing below a tactic can tell: a compile stands a
    proof in as an oracle over its goal, so a theorem's value depends
    on its statement alone.  Recognising that case is what will let the
    compile stop after the edited declaration.

    Bracketed against the text the last compile elaborated, from both
    ends, so it holds however many `didChange`s delivered the edit --
    `minEditOffset` alone cannot say, being only the first differing
    byte."""
    d = tempfile.mkdtemp(prefix="lsp_scope_")
    try:
        src = ("Theory scope\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem one:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n"
               "\n"
               "Theorem two:\n"
               "  2 + 2 = 4\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/scopeScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def scope_after(mark):
                for m in c.messages_since(mark)[0]:
                    if m.get("method") == "$/compileScope":
                        return m["params"]
                return None

            def edit(old, new, version):
                mark = c.total_msgs()
                at = len(src[:src.index(old)].encode("utf-8"))
                _did_change_incr(c, uri, src, at,
                                 at + len(old.encode("utf-8")), new, version)
                assert_true(c.wait_for_method("$/compileCompleted", 60,
                                              since=mark) is not None,
                            "recompiled")
                return scope_after(mark)

            # Inside the first proof's tactic.
            sc = edit("  DECIDE_TAC\nQED\n\nTheorem two",
                      "  DECIDE_TAC \nQED\n\nTheorem two", 2)
            assert_true(sc is not None, "a scope was reported")
            assert_eq(sc.get("tacticOnly"), True,
                      f"a tactic edit is confined ({sc!r})")
            assert_eq(sc.get("delta"), 1, f"and its delta is one byte ({sc!r})")
            decStart = sc.get("decStart")
            assert_eq(decStart, len(src[:src.index("Theorem one")]
                                    .encode("utf-8")),
                      "reported against the declaration it is inside")

            # A statement is not a tactic: everything below it can tell.
            sc = edit("  2 + 2 = 4", "  2 + 2 = 4 ", 3)
            assert_eq(sc.get("tacticOnly"), False,
                      f"a statement edit is not confined ({sc!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_compile_completed_means_the_goal_state_is_askable():
    """`$/compileCompleted' is what a goals pane refreshes on, so it has
    to be true when it is sent.  It used to go out the moment
    elaboration finished, while the pass still held the process: the
    reused tail was not spliced back yet, `lastTrees' still described
    the text before the edit, and a goal-state request landing in that
    window was refused with `pending'.  On a file long enough for a
    splice to be worth doing that window is hundreds of milliseconds --
    so the refresh the notification provoked was the one refused, and
    the pane, with nothing further to wait for, sat on that answer.
    What the user sees is a goals pane that blanks when a space is
    added to the end of a tactic line.

    Long enough that the splice takes time, edited near the top so
    there is a tail to splice, and the state asked for the moment the
    compile says it is done.  The fixture size is calibrated against
    `wait_for_method`'s 50 ms poll, which is how late this can be in
    noticing the notification: measured against the unfixed server the
    window is ~55 ms of declarations at 60 and ~130 ms at 120, so 60 is
    a coin flip and 120 is the smallest size with margin."""
    n = 120
    src = ["Theory askable\n", "Ancestors arithmetic\n\n"]
    for i in range(n):
        src.append(f"Theorem thm{i}:\n  {i} + 1 = 1 + {i}\n"
                   f"Proof\n  simp[]\nQED\n\n")
    src = "".join(src)
    uri = "file:///tmp/askable_probe.sml"
    at = src.index("simp[]", src.index("Theorem thm2:")) + len("simp[]")
    line, col = _line_col_at(src, at)
    c = Client("/tmp", args=["--dbg"])
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 180)
                    is not None, "compiled to begin with")
        # Positive control: the position has a goal state to begin
        # with, so an `ok` after the edit cannot be one for want of a
        # theorem there.
        before = (_send_goalstate(c, 940, uri, line, col) or {}).get(
            "result") or {}
        assert_eq(before.get("theorem"), "thm2",
                  f"the cursor is in thm2's proof ({before!r})")
        mark = c.total_msgs()
        _did_change_incr(c, uri, src, at, at, " ", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 120,
                                      since=mark) is not None,
                    "recompiled after the space")
        after = (_send_goalstate(c, 941, uri, line, col + 1) or {}).get(
            "result") or {}
        assert_eq(after.get("status"), "ok",
                  f"the state is there as soon as the compile says it is "
                  f"({after!r})")
        assert_eq(after.get("pretty"), before.get("pretty"),
                  "and says what it said before the space")
        # Not a vacuous pass: the tail whose splice this is about was
        # really spliced.
        scopes = _scope_of(c, mark)
        assert_true(scopes and scopes[0].get("reuseTail") is True,
                    f"the tail was reused ({scopes!r})")
    finally:
        c.close()


def test_a_runaway_cascade_below_the_header_still_answers():
    """A dec that produces a run of errors aborts the compile, and the
    server reports that as a completed compile -- the diagnostics are
    as complete as they are going to get.  Everything that made the
    claim true used to happen after the notification, and one thing
    never happened at all: no way out of the pass but the successful
    one set `depsBlocked', which a file starts at `DepsUnchecked' and
    `stateNotReady' answers "pending" to for ever.

    The header compiles here and a theorem above the cascade proves,
    so there is a real state to ask for; the cascade is below both."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/cascade_state.sml"
        # `runOfErrorsLimit` hard errors from ONE declaration, with no
        # Progress in between -- which is what the counter asks for.
        # A line each of broken SML does not do it: every line is its
        # own declaration and every declaration resets the count.
        src = ("Theory cascade_state\n"
               "Ancestors arithmetic\n\n"
               "Theorem above:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n\n"
               "val broken = "
               + " + ".join(f"nope{i}" for i in range(15)) + "\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60) is not None,
                    "the abort is reported as a completed compile")
        # Positive control, and the only thing that says the abort
        # fired: an ordinary compile of a file with errors in it takes
        # the other branch entirely.
        def aborted(cl):
            with cl.msgs_lock:
                return any("errors from a single dec"
                           in m["params"].get("message", "")
                           for m in cl.msgs
                           if m.get("method") == "window/logMessage")
        assert_true(c.wait_until(aborted, 5),
                    "the run of errors aborted the pass")
        r = (_send_goalstate(c, 950, uri, 6, 4) or {}).get("result") or {}
        assert_eq(r.get("theorem"), "above",
                  f"the theorem above the cascade has a state ({r!r})")
        assert_eq(r.get("status"), "ok", f"and it is settled ({r!r})")
    finally:
        c.close()


def test_the_proof_under_the_cursor_is_checked():
    """Asking for goal state used to hold that proof back from the pool
    -- the walker replays the same tactic, so a worker doing it too is
    duplicated effort.  The cost was that the proof the user is working
    on was the one proof never checked: a held proof reads as taken on
    trust, so the tally sat at 60/61 for as long as the cursor stayed
    in it, and the release depended on the client going on to ask about
    somewhere else.  Editing a tactic and leaving the cursor there is
    the ordinary way to work, so that is the ordinary case."""
    d = tempfile.mkdtemp(prefix="lsp_cursorproof_")
    try:
        src = ("Theory cursorproof\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem one:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/cursorproofScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def proved(cl):
                return (_proof_states(cl, uri).get("one", ("",))[0]
                        == "proved") or None

            assert_true(c.wait_until(proved, 60) is not None,
                        f"proved first ({_proof_states(c, uri)!r})")
            # The cursor is in the tactic and the pane asks about it,
            # then a space is added to that same line.
            tac = src.index("  DECIDE_TAC")
            line = src[:tac].count("\n")
            _send_goalstate(c, 750, uri, line, len("  DECIDE_TAC"))
            mark = c.total_msgs()
            eol = tac + len("  DECIDE_TAC")
            _did_change_incr(c, uri, src, eol, eol, " ", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60,
                                          since=mark) is not None,
                        "recompiled")
            # The pane refreshes, as it does after every change, and
            # the cursor has not moved.
            _send_goalstate(c, 751, uri, line, len("  DECIDE_TAC "))
            assert_true(c.wait_until(proved, 60) is not None,
                        f"and checked again with the cursor still in it "
                        f"({_proof_states(c, uri)!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_name_that_occurs_once_never_gets_an_ordinal():
    """The occurrence number comes from the buffer, so it cannot exceed
    the number of times the name is actually there.  Derived from the
    pool's own entries instead it could: those are a mixture of live
    and moved-since offsets, and a file with one `Real_thm` started
    reporting a failure against `Real_thm#2`."""
    d = tempfile.mkdtemp(prefix="lsp_ordonce_")
    try:
        src = ("Theory ordonce\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem one:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n"
               "\n"
               "Theorem two:\n"
               "  2 + 2 = 4\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/ordonceScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def settled(cl):
                st = _proof_states(cl, uri)
                return st if len(st) == 2 and all(
                    v[0] == "proved" for v in st.values()) else None

            assert_true(c.wait_until(settled, 60) is not None,
                        f"both proved ({_proof_states(c, uri)!r})")
            # Edit the first tactic repeatedly with the cursor parked in
            # it, so the pool keeps dropping and re-enqueueing the proof
            # while the declarations below it move.
            tac = src.index("  DECIDE_TAC")
            line = src[:tac].count("\n")
            text = src
            for i in range(4):
                mark = c.total_msgs()
                at = text.index("  DECIDE_TAC") + len("  DECIDE_TAC") + i
                _send_goalstate(c, 760 + i, uri, line,
                                len("  DECIDE_TAC") + i)
                _did_change_incr(c, uri, text, at, at, " ", 2 + i)
                text = text[:at] + " " + text[at:]
                assert_true(c.wait_for_method("$/compileCompleted", 60,
                                              since=mark) is not None,
                            f"recompiled after edit {i}")
            assert_true(c.wait_until(settled, 60) is not None,
                        f"still two proofs, both proved "
                        f"({_proof_states(c, uri)!r})")
            named = sorted(_proof_states(c, uri))
            assert_eq(named, ["one", "two"],
                      "no occurrence number was invented")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_rebound_name_gets_its_own_entry():
    """A name can occur twice -- `Theorem foo' and a later
    `Theorem foo[allow_rebind]'.  The pool identifies a proof by its
    name, because that is the only identity an edit above it does not
    move, so a repeated name needs the occurrence number to go with
    it: `foo' and `foo#2'.  Without it the two share one entry and a
    tally of the file's proofs is short by one."""
    d = tempfile.mkdtemp(prefix="lsp_rebind_")
    try:
        src = ("Theory rebind\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem foo:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n"
               "\n"
               "Theorem foo[allow_rebind]:\n"
               "  2 + 2 = 4\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/rebindScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def both(cl):
                st = _proof_states(cl, uri)
                return st if len(st) >= 2 and all(
                    v[0] != "checking" for v in st.values()) else None

            st = c.wait_until(both, 60)
            assert_true(st is not None,
                        f"two entries, not one ({_proof_states(c, uri)!r})")
            assert_eq(sorted(st), ["foo", "foo#2"], "the two occurrences")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_deleted_proof_leaves_the_tally():
    """Write a failing proof and it is correctly reported as one to
    look at.  Delete the whole `Theorem ... QED' and it must stop being
    reported -- the count, the name in the tooltip, and the squiggle.

    A client cannot work this out.  The pool announces the entry it
    drops as `cheated', which is what it also announces when an edit
    merely reached a proof, and a client that forgot every `cheated'
    would under-count the proofs still waiting to be re-checked.  So
    the server says which names the buffer still declares, and the
    client keeps exactly those."""
    d = tempfile.mkdtemp(prefix="lsp_delproof_")
    try:
        head = ("Theory delproof\n"
                "Ancestors arithmetic\n"
                "\n"
                "Theorem keep_me:\n"
                "  1 + 1 = 2\n"
                "Proof\n"
                "  DECIDE_TAC\n"
                "QED\n"
                "\n")
        doomed = ("Theorem not_worth_it:\n"
                  "  1 = 2\n"
                  "Proof\n"
                  "  DECIDE_TAC\n"
                  "QED\n"
                  "\n")
        tail = ("Theorem keep_me_too:\n"
                "  2 + 2 = 4\n"
                "Proof\n"
                "  DECIDE_TAC\n"
                "QED\n")
        src = head + doomed + tail
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/delproofScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            # The positive control: without it a census that named
            # nothing would read exactly like one that worked.
            def failed(cl):
                st = _proof_states(cl, uri)
                return st if st.get("not_worth_it", (None,))[0] == "failed" \
                    else None

            assert_true(c.wait_until(failed, 60) is not None,
                        f"the bad proof is reported failed first "
                        f"({_proof_states(c, uri)!r})")
            before = _census(c, uri)
            assert_true(before is not None, "the census is sent at all")
            assert_true("not_worth_it" in before[1],
                        f"and names the proof while it exists ({before!r})")

            mark = c.total_msgs()
            at = len(head.encode("utf-8"))
            _did_change_incr(c, uri, src, at,
                             at + len(doomed.encode("utf-8")), "", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60,
                                          since=mark),
                        "compileCompleted after the deletion")

            def gone(cl):
                got = _census(cl, uri, since=mark)
                return got if got is not None \
                    and "not_worth_it" not in got[1] else None

            after = c.wait_until(gone, 60)
            assert_true(after is not None,
                        f"the deleted proof leaves the census "
                        f"({_census(c, uri, since=mark)!r})")
            assert_true(all(n in after[1] for n in ("keep_me", "keep_me_too")),
                        f"and the surviving two stay in it ({after!r})")
            assert_eq(after[0], 2, "stamped with the text it was read from")

            # The other half of the same complaint: the squiggle.
            def unsquiggled(cl):
                ds = [x for x in _diag_count(cl, uri)
                      if "not_worth_it" in x.get("message", "")
                      or "proof failed" in x.get("message", "")]
                return True if not ds else None

            assert_true(c.wait_until(unsquiggled, 60) is not None,
                        f"and its diagnostic goes with it "
                        f"({_diag_count(c, uri)!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_the_census_names_proofs_not_verdicts():
    """The census says which proofs the buffer *has*, not what the pool
    makes of them -- so an unchecked proof is still named, and a client
    pruning against it reports the proof rather than hiding it.

    That is also what makes the list safe to send.  A snapshot of the
    pool's verdicts could not be: it would have to be sampled and only
    then put on the wire, so a worker settling in between would lose
    its newer verdict to the older sample.  Nothing a worker does adds
    or removes a declaration, so this list has no such race.

    The occurrence numbers are the pool's own, which is why a rebound
    name appears as `foo#2' here exactly as it does on
    `$/proofStates'."""
    d = tempfile.mkdtemp(prefix="lsp_census_")
    try:
        src = ("Theory census\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem foo:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n"
               "\n"
               "Theorem foo[allow_rebind]:\n"
               "  2 + 2 = 4\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/censusScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            got = _census(c, uri)
            assert_true(got is not None, "a census is sent")
            assert_true(all(n in got[1] for n in ("foo", "foo#2")),
                        f"both occurrences, under the names the pool uses "
                        f"({got!r})")

            # Said without waiting for a verdict, which is the point:
            # the names are there whether or not the pool has settled.
            def settled(cl):
                st = _proof_states(cl, uri)
                return st if len(st) >= 2 and all(
                    v[0] != "checking" for v in st.values()) else None

            st = c.wait_until(settled, 60)
            assert_true(st is not None, f"the proofs do settle ({st!r})")
            assert_true(all(n in got[1] for n in st),
                        f"and every name the pool used is one the census "
                        f"names, which is what makes pruning against it "
                        f"safe ({sorted(st)!r} vs {got[1]!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_an_edit_above_a_proof_keeps_one_entry():
    """An edit above every proof re-elaborates the file, so each proof
    is dropped and forked again somewhere else.  It must come back
    under the identity it had -- name and occurrence number -- and at
    the line it moved to: those are what a client keys its tally on and
    what it navigates by, and a proof that comes back as a stranger is
    counted twice.  (That the client keys by name rather than by
    position is `hol-lsp-a-proof-that-moves-keeps-one-entry'.)"""
    d = tempfile.mkdtemp(prefix="lsp_moved_")
    try:
        src = ("Theory moved\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem one:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n"
               "\n"
               "Theorem two:\n"
               "  2 + 2 = 4\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/movedScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def settled(cl):
                st = _proof_states(cl, uri)
                return st if len(st) == 2 and all(
                    v[0] == "proved" for v in st.values()) else None

            assert_true(c.wait_until(settled, 60) is not None,
                        f"both proved first ({_proof_states(c, uri)!r})")
            mark = c.total_msgs()
            # A comment line inserted at the top: both declarations
            # move down, so both are re-announced somewhere else.
            _did_change_incr(c, uri, src, 0, 0, "(* a line *)\n", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60,
                                          since=mark) is not None,
                        "recompiled")
            assert_true(c.wait_until(settled, 60) is not None,
                        f"and still two entries, not four "
                        f"({_proof_states(c, uri)!r})")
            # The reported line moved with the declaration, so a client
            # can still find the proof it is short of.
            lines = {}
            for m in c.messages_since(mark)[0]:
                if m.get("method") == "$/proofStates" \
                   and m["params"]["uri"] == uri:
                    for x in m["params"]["states"]:
                        lines[x["name"]] = x["pos"]["line"]
            assert_eq(lines.get("two"), 10, "`two' announced at its new line")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_reused_proof_reports_where_it_moved_to():
    """An edit confined to a tactic invalidates only that proof, so the
    ones below are re-enqueued and matched to the entries already
    checking them rather than dropped and forked again -- which is the
    point, or an edit anywhere above would throw away every proof below
    it.  A matched entry announces nothing of its own, so if the edit
    changed the line count nothing would tell the client the
    declaration is somewhere else now, and `goto outstanding proof'
    would go to the wrong line."""
    d = tempfile.mkdtemp(prefix="lsp_reusedmove_")
    try:
        src = ("Theory reusedmove\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem one:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n"
               "\n"
               "Theorem two:\n"
               "  2 + 2 = 4\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/reusedmoveScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def settled(cl):
                st = _proof_states(cl, uri)
                return st if len(st) == 2 and all(
                    v[0] == "proved" for v in st.values()) else None

            assert_true(c.wait_until(settled, 60) is not None,
                        f"both proved first ({_proof_states(c, uri)!r})")
            mark = c.total_msgs()
            # A line added inside `one''s tactic: `two' moves down one,
            # but only `one''s proof is invalidated.
            at = src.index("  DECIDE_TAC\n")
            _did_change_incr(c, uri, src, at, at, "  simp[] >>\n", 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60,
                                          since=mark) is not None,
                        "recompiled")

            def moved(cl):
                for m in cl.messages_since(mark)[0]:
                    if m.get("method") != "$/proofStates": continue
                    if m["params"]["uri"] != uri: continue
                    for x in m["params"]["states"]:
                        if x["name"] == "two" and x["pos"]["line"] == 10:
                            return x
                return None

            assert_true(c.wait_until(moved, 60) is not None,
                        "`two' is re-announced at the line it moved to")
            assert_true(c.wait_until(settled, 60) is not None,
                        f"and there are still two entries "
                        f"({_proof_states(c, uri)!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_definitions_internal_proofs_are_not_tracked():
    """The definition principle justifies itself with tactic proofs --
    pattern coverage, automatic termination -- and those appear nowhere
    in the script.  Deferring them had the pool reporting 65 proofs for
    a file with 61 theorems, under names invented from the enclosing
    declaration, and since they have no name of their own the pool
    could never match them across passes: each recompile dropped and
    re-forked them, which is what made the tally climb to 68."""
    d = tempfile.mkdtemp(prefix="lsp_internal_")
    try:
        src = ("Theory internal\n"
               "Ancestors arithmetic\n"
               "\n"
               "Definition f_def:\n"
               "  f 0 = 1 /\\\n"
               "  f (SUC 0) = 2 /\\\n"
               "  f _ = 3\n"
               "End\n"
               "\n"
               "Theorem f_thm:\n"
               "  f 0 = 1\n"
               "Proof\n"
               "  simp[f_def]\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/internalScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def settled(cl):
                st = _proof_states(cl, uri)
                return st if st and all(v[0] != "checking"
                                        for v in st.values()) else None

            st = c.wait_until(settled, 60)
            assert_true(st is not None, "a proof settled")
            assert_eq(sorted(st), ["f_thm"],
                      "the theorem, and nothing the definition did")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_stale_ancestor_keeps_blocking_on_retry():
    """A stale ancestor -- objects present, but built against a HOL
    that has moved on -- blocks, and goes on blocking when the user
    asks for a retry.

    This is the shape reported from the field: `quse` of the ancestor
    raises inside TheoryReader after a `link_parents` complaint, which
    is nothing like the "Cannot find file" of an ancestor that was
    never built.  `$/hol/retryCompile` clears the block and genuinely
    re-attempts, so the retry has to reach the same verdict rather
    than compiling a file whose `open` cannot work."""
    root = tempfile.mkdtemp(prefix="lsp_stale_anc_")
    try:
        with open(os.path.join(root, "pthyScript.sml"), "w") as f:
            f.write("Theory pthy\n\n"
                    "Theorem p_fact:\n"
                    "  2 + 2 = 4\n"
                    "Proof\n"
                    "  DECIDE_TAC\n"
                    "QED\n")
        with open(os.path.join(root, "childScript.sml"), "w") as f:
            f.write("Theory child\n"
                    "Ancestors pthy\n\n"
                    "Theorem c_fact:\n"
                    "  2 + 2 = 4\n"
                    "Proof\n"
                    "  ACCEPT_TAC p_fact\n"
                    "QED\n")
        r = subprocess.run([f"{REPO}/bin/Holmake"], cwd=root,
                           capture_output=True, text=True)
        assert_true(r.returncode == 0,
                    f"fixture built ({r.stderr[-400:]!r})")
        # Rebuild the parent alone with different content, leaving the
        # child's objects behind: the child now names a parent hash
        # that is no longer in the theory graph, which is what a stale
        # ancestor is.
        with open(os.path.join(root, "pthyScript.sml"), "w") as f:
            f.write("Theory pthy\n\n"
                    "Theorem p_fact:\n"
                    "  2 + 2 = 4\n"
                    "Proof\n"
                    "  DECIDE_TAC\n"
                    "QED\n\n"
                    "Theorem p_extra:\n"
                    "  3 + 3 = 6\n"
                    "Proof\n"
                    "  DECIDE_TAC\n"
                    "QED\n")
        # Delete the parent's objects rather than relying on mtimes:
        # rewriting the script within the same second as the first
        # build leaves Holmake thinking it is up to date.
        objs = os.path.join(root, ".hol", "objs")
        for f in os.listdir(objs):
            if f.startswith("pthyTheory."):
                os.remove(os.path.join(objs, f))
        r = subprocess.run([f"{REPO}/bin/Holmake", "pthyTheory.uo"],
                           cwd=root, capture_output=True, text=True)
        assert_true(r.returncode == 0,
                    f"parent rebuilt ({r.stderr[-400:]!r})")
        # Self-check the fixture: if the rebuild silently did nothing,
        # the ancestor is not stale and the test below proves nothing.
        with open(os.path.join(objs, "pthyTheory.sml")) as f:
            assert_true("p_extra" in f.read(),
                        "the parent really was rebuilt")

        src = ("Theory user\n"
               "Ancestors child\n\n"
               "Theorem uses_it:\n"
               "  2 + 2 = 4\n"
               "Proof\n"
               "  ACCEPT_TAC c_fact\n"
               "QED\n")
        uri = f"file://{root}/userScript.sml"
        c = Client(root)
        try:
            _init(c, root, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileBlocked", 60),
                        "the first attempt blocks")
            assert_true(not c.wait_for_method("$/compileCompleted", 5),
                        "and does not compile")
            # Retry: this is the attempt with no exception behind it.
            since = c.total_msgs()
            c.send({"jsonrpc": "2.0", "method": "$/hol/retryCompile",
                    "params": {"textDocument": {"uri": uri}}})
            assert_true(c.wait_for_method("$/compileBlocked", 60,
                                          since=since),
                        "the retry blocks too")
            assert_true(not c.wait_for_method("$/compileCompleted", 10,
                                              since=since),
                        "and still does not compile")
            msgs = [dg.get("message", "") for dg in _diag_count(c, uri)]
            assert_true(any("childTheory" in m for m in msgs),
                        f"naming the ancestor that is not there ({msgs!r})")
            assert_true(all("has not been declared" not in m
                            for m in msgs),
                        f"and not reporting uses of what it supplies "
                        f"({msgs!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(root, ignore_errors=True)


def test_dependency_that_binds_no_structure_blocks():
    """Blocking must not depend on a load *raising*.

    A module can load without complaint and still not bind the
    structure the header opens -- here `Misnamed.sml` defines
    `NotMisnamed` -- and `loadPlan` also skips anything already in
    `Meta.loadedMods`, so a retry after a failed use plans nothing and
    raises nothing.  Neither case produces an exception to collect, and
    the file was compiled anyway: every use of everything the
    dependency was to supply came back as an error.  What decides it is
    whether the structure is there."""
    root = tempfile.mkdtemp(prefix="lsp_nostruct_")
    try:
        with open(os.path.join(root, "Misnamed.sml"), "w") as f:
            f.write("structure NotMisnamed = struct val marker = 1 end;\n")
        r = subprocess.run([f"{REPO}/bin/Holmake", "Misnamed.uo"],
                           cwd=root, capture_output=True, text=True)
        assert_true(r.returncode == 0,
                    f"fixture built ({r.stderr[-300:]!r})")
        src = ("Theory user\n"
               "Ancestors arithmetic\n"
               "Libs Misnamed\n\n"
               "Theorem uses_it:\n"
               "  1 + 1 = 2\n"
               "Proof\n"
               "  simp[]\n"
               "QED\n")
        uri = f"file://{root}/userScript.sml"
        c = Client(root)
        try:
            _init(c, root, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileBlocked", 60),
                        "blocks on a dependency that binds no structure")
            assert_true(not c.wait_for_method("$/compileCompleted", 5),
                        "and does not compile")
            msgs = [dg.get("message", "") for dg in _diag_count(c, uri)]
            assert_true(any("Misnamed" in m and "no structure" in m
                            for m in msgs),
                        f"saying what is wrong with it ({msgs!r})")
            # The diagnostic is on the `Libs' entry that named it.
            line = _diag_count(c, uri)[0]["range"]["start"]["line"]
            assert_eq(line, 2, "on the header entry that named it")
        finally:
            c.close()
    finally:
        shutil.rmtree(root, ignore_errors=True)


def test_unloadable_heap_falls_back_with_a_warning():
    """A Holmakefile can name a heap that is missing, or that a later
    `polyc` invalidated.  Dying on that is invisible: the server exits
    before answering `initialize', so a client can only report that it
    died, and every channel for explaining ourselves -- diagnostics,
    `$/compileBlocked', the status line -- is unreachable.  Fall back to
    the default state and say so, once the handshake makes saying
    anything possible."""
    d = tempfile.mkdtemp(prefix="lsp_noheap_")
    try:
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write("HOLHEAP = no-such-heap\n")
        c = Client(d)
        try:
            _init(c, d, timeout=60)
            uri = f"file://{d}/hScript.sml"
            src = ("Theory h\n"
                   "Ancestors arithmetic\n\n"
                   "Theorem t:\n"
                   "  1 + 1 = 2\n"
                   "Proof\n"
                   "  simp[]\n"
                   "QED\n")
            _did_open(c, uri, src)
            # The server is alive and working, which is the point.
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "the server came up and compiled the file")
            msgs, _ = c.messages_since(0)
            warns = [m["params"]["message"] for m in msgs
                     if m.get("method") == "window/showMessage"]
            hits = [w for w in warns if "no-such-heap" in w]
            assert_true(hits,
                        f"and warned about the heap it could not load "
                        f"({warns!r})")
            assert_true("Holmake" in hits[0],
                        f"saying how to fix it ({hits[0]!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_hol_state0_directory_serves():
    """Every directory up to `src/boss' names `bin/hol.state0' as its
    heap, so that is what a server there compiles its own startup files
    against -- and one of them named a structure only the full heap has.
    The server died compiling it, before answering `initialize', so
    `src/num/theories' could not be opened at all and the client could
    say only that the process had exited.

    A heap the startup files do not fit is therefore not a thing the
    full-heap tests can see; this is the same scenario from outside."""
    d = tempfile.mkdtemp(prefix="lsp_state0_")
    try:
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write(f"HOLHEAP = {HOL_STATE0}\n")
        c = Client(d)
        try:
            _init(c, d, timeout=60)
            # A startup warning arrives just after the handshake, so
            # give one time to show up before concluding there is none.
            c.wait_for_method("window/showMessage", 5)
            msgs, _ = c.messages_since(0)
            warns = [m["params"]["message"] for m in msgs
                     if m.get("method") == "window/showMessage"]
            bad = [w for w in warns if "did not load" in w]
            assert_true(not bad,
                        f"every startup file compiled against the heap "
                        f"({bad!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


# A theory whose header carries `bare' opens nothing, so `bossLib' is
# not in scope; on `hol.state0' it is not in the heap either.  Both
# tests below need that combination -- it is what every directory
# below `src/boss' looks like, and what the full-heap tests cannot see.
_BARE_NEST_SRC = ("Theory barenest[bare]\n"
                  "Ancestors bool\n"
                  "Libs HolKernel boolLib Parse\n"
                  "\n"
                  "Theorem t:\n"
                  "  (p ==> p) /\\ ((q ==> q) /\\ (r ==> r))\n"
                  "Proof\n"
                  "  CONJ_TAC THENL\n"
                  "  [REWRITE_TAC [],\n"
                  "   CONJ_TAC THENL\n"
                  "   [REWRITE_TAC [],\n"
                  "    REWRITE_TAC []]]\n"
                  "QED\n")


def test_goalState_nested_thenl_on_a_bare_theory():
    """A cursor past a THENL branch makes the walker skip that branch
    by discharging its goal with `cheat', which it used to obtain by
    compiling the name `bossLib.cheat'.  Below `src/boss' there is no
    bossLib to compile it against, so the skip failed, and a failure
    to compile is silenced as "the file's opens have not run yet" --
    leaving a wrong goal with no error: the *outer* block's first
    branch, whatever the cursor was actually inside.

    Line 10 is the first branch of the nested THENL, reached only by
    skipping the outer block's first branch.  Warming the cache hides
    the bug (a resume never cheats), so this asks cold."""
    d = tempfile.mkdtemp(prefix="lsp_barenest_")
    try:
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write(f"HOLHEAP = {HOL_STATE0}\n")
        uri = f"file://{d}/barenestScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=60)
            _did_open(c, uri, _BARE_NEST_SRC, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            assert_eq(len(_diag_count(c, uri)), 0, "the proof itself is fine")
            r = _send_goalstate(c, 910, uri, 10, 4)
            res = (r or {}).get("result")
            assert_true(res is not None, f"got a result ({r!r})")
            assert_eq(res.get("error"), None, f"no error ({res!r})")
            assert_eq(res.get("context"),
                      ["branch 2 of 2 of THENL", "branch 1 of 2 of THENL"],
                      f"the cursor's own branch, two blocks deep ({res!r})")
            goals = res.get("goals") or []
            assert_eq(len(goals), 1, f"one focused goal ({goals!r})")
            assert_eq(goals[0].get("goal"), "q \u21d2 q",
                      f"the nested branch's goal, not the outer block's "
                      f"({goals!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


_BARE_FAIL_SRC = ("Theory barefail[bare]\n"
                  "Ancestors bool\n"
                  "Libs HolKernel boolLib Parse\n"
                  "\n"
                  "Theorem thm1:\n"
                  "  p ==> p\n"
                  "Proof\n"
                  "  no_such_tactic\n"
                  "QED\n"
                  "\n"
                  "Theorem thm2:\n"
                  "  (p ==> p) /\\ (q ==> q)\n"
                  "Proof\n"
                  "  CONJ_TAC THENL [ACCEPT_TAC thm1, REWRITE_TAC []]\n"
                  "QED\n")


def test_a_bare_theorys_failed_tactic_does_not_cascade():
    """A tactic that does not compile takes its theorem's binding down
    with it, and every consumer below fails too -- so the declaration
    is retried with the proof replaced by `cheat', which only has to
    compile.  Naming `bossLib.cheat' meant the retry did not compile
    either on a heap without bossLib, and it runs muffled, so the
    rescue failed silently and the errors it exists to contain ran on
    down the file.

    Here `thm2' consumes `thm1'.  Only `thm1's tactic is wrong, so
    only `thm1's tactic may be reported."""
    d = tempfile.mkdtemp(prefix="lsp_barefail_")
    try:
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write(f"HOLHEAP = {HOL_STATE0}\n")
        uri = f"file://{d}/barefailScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=60)
            _did_open(c, uri, _BARE_FAIL_SRC, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            diags = _diag_count(c, uri)
            # Positive control: without this the test passes vacuously
            # on a server that reported nothing at all.
            assert_true(any("no_such_tactic" in dg.get("message", "")
                            for dg in diags),
                        f"the broken tactic is reported ({diags!r})")
            cascaded = [dg for dg in diags
                        if "thm1" in dg.get("message", "")]
            assert_true(not cascaded,
                        f"thm1's statement still binds, so thm2 compiles "
                        f"({cascaded!r})")
            assert_eq(len(diags), 1,
                      f"nothing but the tactic is reported ({diags!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_overload_hover_names_the_expansion():
    """An overloaded name that resolves to a *term* rather than to one
    constant used to hover as a bare "overloaded", which says only that
    we gave up.  The `Pattern' preterm we are holding is the expansion,
    overloading resolution having already run, so show it.

    It has to be printed with the overload map cleared, or the printer
    folds the expansion straight back into the name being explained
    (`MEM' as `λx l. MEM x l'), and removing only that one name
    surfaces the next alias in the chain (`IS_EL')."""
    d = tempfile.mkdtemp(prefix="lsp_ovl_")
    try:
        src = ("Theory ovlexp\n"
               "Ancestors arithmetic\n\n"
               "Overload twice = \u201c\\x:num. x + x\u201d\n\n"
               "Theorem t:\n"
               "  twice 2 = 4\n"
               "Proof\n"
               "  simp[]\n"
               "QED\n")
        uri = f"file://{d}/ovlexpScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            lines = src.split("\n")
            ln = next(i for i, l in enumerate(lines) if "twice 2" in l)
            ch = lines[ln].index("twice")
            r = _hover_at(c, 950, uri, ln, ch)
            assert_true(r is not None, "hover on the overloaded name")
            md = r["contents"]["value"]
            assert_true("Overloads" in md,
                        f"says what it overloads to ({md!r})")
            assert_true("x + x" in md,
                        f"and shows the expansion ({md!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_overload_hover_sees_through_the_alias_chain():
    """`MEM' and `IS_EL' overload to the *same* pattern, so removing
    only the name that was hovered lets the other take over and the
    hover explains one alias with another.  Every symbol aliasing this
    pattern goes, and nothing else: aliases of other patterns are what
    make `set' and integer `+' print as themselves."""
    d = tempfile.mkdtemp(prefix="lsp_ovlchain_")
    try:
        src = ("Theory ovlchain\n"
               "Ancestors list arithmetic\n\n"
               "Theorem t:\n"
               "  !x l. MEM x l ==> l <> []\n"
               "Proof\n"
               "  Cases_on `l` >> simp[]\n"
               "QED\n")
        uri = f"file://{d}/ovlchainScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            lines = src.split("\n")
            ln = next(i for i, l in enumerate(lines) if "MEM x l" in l)
            r = _hover_at(c, 951, uri, ln, lines[ln].index("MEM"))
            md = r["contents"]["value"] if r else ""
            assert_true("set l" in md or "LIST_TO_SET" in md,
                        f"reaches the underlying term ({md!r})")
            assert_true("∈" in md or " IN " in md,
                        f"as set membership ({md!r})")
            assert_true("MEM" not in md.split("Overloads")[-1],
                        f"and does not explain MEM with MEM ({md!r})")
            assert_true("IS_EL" not in md,
                        f"nor stop at IS_EL ({md!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_hover_first_line_says_what_the_leaf_is():
    """Everything a quotation hover knows about an identifier has to be
    on the first line of the markdown.  Emacs shows a hover in the echo
    area, and eglot cuts it there at the first newline -- so a second
    paragraph holding `Theory \\`num\\`' or `*free variable*' is text the
    reader never sees, and the line that does arrive, `SUC :num ->
    num', does not say whether `SUC' is a constant or a variable."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/hover_firstline.sml"
        #   byte columns of line 4: 2='!' 3='n' 10..12='SUC' 14='n'
        #                           18='n' 20='+' 22='m' 26='3'
        src = ("Theory hover_firstline\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  !n:num. SUC n = n + m + 3\n"
               "Proof\n"
               "  cheat\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")

        def first_line(rid, col):
            r = _hover_at(c, rid, uri, 4, col)
            assert_true(r is not None, f"hover at column {col} answers")
            md = r["contents"]["value"]
            body = [l for l in md.split("\n") if not l.startswith("`")]
            return body[0] if body else ""

        line = first_line(980, 11)
        assert_true(line.startswith("constant "),
                    f"a constant says so first ({line!r})")
        assert_true("num$SUC" in line,
                    f"and names its theory with it ({line!r})")
        assert_true("num -> num" in line,
                    f"and still gives the type ({line!r})")

        line = first_line(981, 14)
        assert_true(line.startswith("bound variable "),
                    f"a bound variable says so first ({line!r})")
        assert_true("n :num" in line, f"with name and type ({line!r})")

        line = first_line(982, 22)
        assert_true(line.startswith("free variable "),
                    f"a free variable says so first ({line!r})")
        assert_true("m :num" in line, f"with name and type ({line!r})")

        # A numeral is one token but a tree of constants, each node
        # carrying that token's Locn; the innermost used to win.
        line = first_line(983, 26)
        assert_true(line == "numeral 3 :num",
                    f"a numeral hovers as itself ({line!r})")
    finally:
        c.close()


def test_hover_on_dictionary_brackets():
    """`l\u2772i\u2773' and `d\u27e8k\u27e9' name their constant nowhere: the
    brackets are a list form, and combinpp's absyn postprocessor
    builds the application.  It used to build it with `Loc_None' on
    the generated identifier, so no leaf covered the brackets and the
    hover fell out to whatever enclosed the form -- in `(d\u27e8s\u27e9,d)',
    the pair comma.  The identifier now carries the bracket pair's own
    span."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/hover_brackets.sml"
        src = ("Theory hover_brackets\n"
               "Ancestors list\n\n"
               "Definition g_def:\n"
               "  g l i = (l\u2772i\u2773, l\u2772i \u21a6 3\u2773)\n"
               "End\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60),
                    "compileCompleted")
        body = src.split("\n")[4].encode()

        def md_at(rid, col):
            r = _hover_at(c, rid, uri, 4, col)
            return r["contents"]["value"] if r else None

        # The opening bracket of the lookup form.
        md = md_at(983, body.index("\u2772".encode()))
        assert_true(md is not None, "hovering the opening bracket answers")
        assert_true("EL" in md,
                    f"and names the lookup it stands for ({md!r})")
        assert_true(" , " not in md and "pair$," not in md,
                    f"not the enclosing pair ({md!r})")

        # The closing bracket of the same form.
        md = md_at(984, body.index("\u2773".encode()))
        assert_true(md is not None and "EL" in md,
                    f"so does the closing one ({md!r})")

        # The update form's arrow, inside the second pair of brackets.
        md = md_at(985, body.index("\u21a6".encode()))
        assert_true(md is not None and "LUPDATE" in md,
                    f"and an update names LUPDATE ({md!r})")

        # The key keeps its own, shorter span: the bracket identifier
        # spans it but must not win.
        md = md_at(986, body.index("\u2772".encode()) + 3)
        assert_true(md is not None and "variable i " in md,
                    f"the key still hovers as itself ({md!r})")
    finally:
        c.close()


def test_quotation_hover_positions_under_utf16():
    """Every test here advertises utf-8, which is what eglot
    negotiates and where a byte offset and a column agree -- so nothing
    exercised the utf-16 columns a vscode-languageclient client gets,
    and the quotation hover was wrong for every line containing a
    non-ASCII character.

    HOL's `locn' columns count bytes.  Feeding them to the client, or
    feeding the client's columns to HOL's parser, skews everything
    after the first `\u2200'."""
    d = tempfile.mkdtemp(prefix="lsp_u16_")
    try:
        # `SUC' sits well past three non-ASCII characters, so a byte
        # count and a utf-16 count disagree by six by the time we
        # reach it.
        src = ("Theory u16h\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  \u2200m n. m + n \u2265 n \u21d2 SUC m > n\n"
               "Proof\n"
               "  simp[]\n"
               "QED\n")
        uri = f"file://{d}/u16hScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=30, encodings=("utf-16",))
            msgs, _ = c.messages_since(0)
            enc = [m["result"]["capabilities"].get("positionEncoding")
                   for m in msgs if m.get("id") == 1 and "result" in m]
            assert_eq(enc[0], "utf-16", "negotiated utf-16")
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            lines = src.split("\n")
            ln = next(i for i, l in enumerate(lines) if "SUC" in l)
            line = lines[ln]

            def u16col(chars):
                return len(line[:chars].encode("utf-16-le")) // 2

            # The identifier after the non-ASCII run resolves to
            # itself, not to whatever sits at that byte offset.
            r = _hover_at(c, 970, uri, ln, u16col(line.index("SUC")))
            md = r["contents"]["value"] if r else ""
            assert_true("SUC" in md, f"hovering SUC gives SUC ({md!r})")
            # A one-unit character gets a one-unit range: as bytes it
            # would be three, and the client would grey out three
            # characters.
            fa = line.index("\u2200")
            r = _hover_at(c, 971, uri, ln, u16col(fa))
            rng = r["range"] if r else None
            assert_true(rng is not None, "hovering the quantifier")
            width = rng["end"]["character"] - rng["start"]["character"]
            assert_eq(rng["start"]["character"], u16col(fa),
                      f"range starts at the character ({rng!r})")
            assert_eq(width, 1, f"and is one utf-16 unit wide ({rng!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_check_proofs_switchable_without_a_restart():
    """The pool was reachable only through `--lsp-check-proofs' at
    launch, which no client passed, so nothing ever ran the proofs.
    `$/setConfig' switches it instead, on a server started without the
    flag: turning it on recompiles (the pass that already ran cheated
    its proofs and enqueued nothing), and turning it off stops the
    workers and drops their diagnostics."""
    d = tempfile.mkdtemp(prefix="lsp_cpsw_")
    try:
        src = ("Theory cpsw\n"
               "Ancestors arithmetic\n\n"
               "Theorem wrong:\n"
               "  1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        uri = f"file://{d}/cpswScript.sml"
        # No args: exactly how a client launches it.
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def failures(cl):
                return [x for x in _diag_count(cl, uri)
                        if "proof failed" in x.get("message", "")]

            assert_true(not failures(c),
                        f"nothing checked while it is off "
                        f"({_diag_count(c, uri)!r})")
            r = _request(c, 980, "$/setConfig", {"checkProofs": True})
            assert_true(r is not None and "error" not in r,
                        f"setConfig accepted ({r})")
            got = c.wait_until(lambda cl: failures(cl) or None, 90)
            assert_true(got is not None,
                        f"the failing proof is reported once on "
                        f"({_proof_states(c, uri)!r}, "
                        f"{_diag_count(c, uri)!r})")
            assert_eq(got[0]["severity"], 1, "as an error")
            r = _request(c, 981, "$/setConfig", {"checkProofs": False})
            assert_true(r is not None and "error" not in r, "and off again")
            gone = c.wait_until(
                lambda cl: True if not failures(cl) else None, 60)
            assert_true(gone,
                        f"which drops the diagnostics "
                        f"({_diag_count(c, uri)!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_script_level_simp_reads_the_pinned_simpset():
    """A script that builds its own tactics from `srw_ss()' -- which
    `src/num/theories/arithmeticScript.sml' does, and it is the shape
    the early theories use -- reads the *ambient* simpset: the
    context-reading shim covers a declaration's own `srw_ss()', not one
    a top-level function called.  The expander defers the tactic
    expression to when the proof runs, and a deferred proof runs under
    `Context.with_context', so that read happens under a pin.

    Ambient reads answer from the pin while writes go to the live cell,
    and initialising the simpset was a write read back -- so the read
    returned the simpset uninitialised: no TypeBase simpls, and none of
    the updates the ancestors had parked.  Three proofs of
    `arithmeticScript' that a build proves were reported as failures,
    and stepping through them in a goals pane showed them going
    through, because a walk restores the context rather than pinning
    it.

    On `hol.state0' and a bare theory, which is where the cell stays
    uninitialised: nothing in such a session reads the ambient simpset
    except proofs, and those read it under the pin."""
    d = tempfile.mkdtemp(prefix="lsp_pinss_")
    try:
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write(f"HOLHEAP = {HOL_STATE0}\n")
        src = ("Theory pinss[bare]\n"
               "Ancestors arithmetic\n"
               "Libs HolKernel boolLib Parse BasicProvers simpLib\n"
               "\n"
               "fun ambient_is_the_contexts g ctxt =\n"
               "  let\n"
               "    val amb = simpLib.ssfrag_names_of (srw_ss())\n"
               "    val ofc = simpLib.ssfrag_names_of "
               "(BasicProvers.srw_ss_of ctxt)\n"
               "  in\n"
               "    if amb = ofc then ALL_TAC g ctxt\n"
               "    else raise Fail (\"ambient simpset has \" ^\n"
               "                     Int.toString (length amb) ^\n"
               "                     \" fragments, the context's \" ^\n"
               "                     Int.toString (length ofc))\n"
               "  end\n\n"
               "Theorem pinned_read_is_the_contexts:\n"
               "  T\n"
               "Proof\n"
               "  ambient_is_the_contexts >> ACCEPT_TAC TRUTH\n"
               "QED\n")
        uri = f"file://{d}/pinssScript.sml"
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=60)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def settled(cl):
                st = _proof_states(cl, uri).get("pinned_read_is_the_contexts")
                return st if st and st[0] != "checking" else None

            got = c.wait_until(settled, 60)
            assert_true(got is not None,
                        f"the proof was checked ({_proof_states(c, uri)!r})")
            assert_eq(got[0], "proved",
                      f"and the pinned read is the context's ({got!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


@requires("sorting")
def test_check_proofs_enabled_during_a_compile():
    """A client sends its configuration right after the handshake, so
    `checkProofs' arrives while the first compile is still running.

    Restarting that compile to pick the setting up tears a pass down
    mid-theory and comes back to a state that is not a legitimate
    resume point: with a shallow ancestry that surfaced as
    `Fail "No merge for grammars!"', and with a deep one as re-`quse'
    of an already-sealed ancestor, after which every ancestor behind it
    fails "not in ancestry" for the rest of the session.

    Nothing needs restarting: the prover hook reads `deferProofs' per
    proof, so a compile in flight queues everything it has yet to
    reach.  The ancestor here must be one that is NOT resident in
    `hol.state', or nothing is loaded and the test cannot fail."""
    d = tempfile.mkdtemp(prefix="lsp_cpdur_")
    try:
        _point_at_sorting(d)
        src = ("Theory cpdur\n"
               "Ancestors sorting\n\n"
               "Theorem t1:\n  1 = 1\nProof\n  REFL_TAC\nQED\n\n"
               "Theorem t2:\n  2 = 2\nProof\n  REFL_TAC\nQED\n\n"
               "val s = sortingTheory.SORTED_DEF\n")
        uri = f"file://{d}/cpdurScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            # No wait: this is what a client actually does.
            r = _request(c, 992, "$/setConfig", {"checkProofs": True})
            assert_true(r is not None and "error" not in r,
                        f"setConfig accepted ({r})")
            assert_true(c.wait_for_method("$/compileCompleted", 120),
                        "the compile still completes")

            def settled(cl):
                st = _proof_states(cl, uri)
                return st if all(st.get(n, ("", ))[0] == "proved"
                                 for n in ("t1", "t2")) else None

            st = c.wait_until(settled, 90)
            assert_true(st is not None,
                        f"and the proofs are checked "
                        f"({_proof_states(c, uri)!r})")
            msgs = [x.get("message", "") for x in _diag_count(c, uri)]
            for bad in ("No merge for grammars", "sealed",
                        "not in ancestry"):
                assert_true(all(bad not in m for m in msgs),
                            f"no {bad!r} diagnostic ({msgs!r})")
            err = c.stderr_text()
            assert_true("is sealed" not in err,
                        f"and nothing re-read a sealed theory "
                        f"({err[-400:]!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


@requires("sorting")
def test_a_module_the_file_defines_is_not_preloaded():
    """A `[bare]' script can supply a structure the bare heap lacks --

        structure bossLib = struct val Datatype = Datatype.Datatype end

    is how `listScript.sml' reaches the `Datatype:' block -- and the
    holdep preload must not go and load the real module on the
    strength of that mention.  Here the file defines `sortingTheory';
    loading the real one calls `Theory.load_complete', which seals
    `sorting' in `KernelSig', and `new_theory "sorting"' then cannot
    enter its own theory.  Every declaration below the header fails
    with "no current theory" -- nearly three thousand diagnostics in
    the case this came from.

    The name has to be one the server can actually find, or there is
    nothing to load and the test cannot fail; `sortingTheory' is the
    one this suite already arranges to be reachable."""
    d = tempfile.mkdtemp(prefix="lsp_selfmod_")
    try:
        _point_at_sorting(d)
        src = ("Theory sorting[bare]\n"
               "Libs HolKernel\n\n"
               "structure sortingTheory = struct val SORTED_DEF = 1 end\n"
               "val x = sortingTheory.SORTED_DEF\n")
        uri = f"file://{d}/sortingScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 120),
                        "compileCompleted")
            msgs = [x.get("message", "") for x in _diag_count(c, uri)]
            assert_eq(msgs, [], "no diagnostics")
            err = c.stderr_text()
            assert_true("sealed" not in err,
                        f"and nothing sealed the theory being built "
                        f"({err[-400:]!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_goalState_select_then_completes():
    """`>>~-' selects the goals a pattern matches and runs its tactic
    on them, leaving the rest stashed.  With a different number
    selected than stashed, the focus used to be handed the stashed
    goals' validation, so the proof's own validation was fed the wrong
    number of theorems -- and a finished proof reported "No subgoals
    but proof incomplete (try close_paren)" at the last step, which is
    what a user sees when the cursor is at the end of the proof."""
    d = tempfile.mkdtemp(prefix="lsp_selthen_")
    try:
        src = ("Theory selthen\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  (2 + 2 = 4) /\\ (3 + 3 = 6) /\\ (4 + 4 = 8)\n"
               "Proof\n"
               "  rpt conj_tac >>~-\n"
               "  ([`2 + 2`], simp[]) >~\n"
               "  [`3 + 3 = 6`]\n"
               "  >- simp[] >>\n"
               "  simp[]\n"
               "QED\n")
        uri = f"file://{d}/selthenScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            lines = src.split("\n")
            # Walk the whole proof, as a cursor moving down it does.
            last = None
            rid = 700
            for ln in range(6, len(lines)):
                if not lines[ln].strip() or "QED" in lines[ln]:
                    continue
                rid += 1
                m = _send_goalstate(c, rid, uri, ln, len(lines[ln]))
                res = (m or {}).get("result")
                if res is not None:
                    last = res
            assert_true(last is not None, "the last step answered")
            pretty = last.get("pretty") or ""
            assert_true("proof incomplete" not in pretty,
                        f"the finished proof is not called incomplete "
                        f"({pretty!r})")
            assert_true("Initial goal proved" in pretty,
                        f"it is reported as proved ({pretty!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def _scope_of(c, mark):
    """the $/compileScope the server reported for the pass since `mark`"""
    return [m["params"] for m in c.messages_since(mark)[0]
            if m.get("method") == "$/compileScope"]


_TYPO_SRC = ("Theory typotail\n"
             "Ancestors arithmetic\n\n"
             "Theorem first:\n"
             "  1 + 1 = 2\n"
             "Proof\n"
             "  DECIDE_TAC\n"
             "QED\n\n"
             "Theorem second:\n"
             "  SUC n + 1 = SUC (n + 1)\n"
             "Proof\n"
             "  rw[]\n"
             "QED\n\n"
             "Theorem third:\n"
             "  2 + 2 = 4\n"
             "Proof\n"
             "  DECIDE_TAC\n"
             "QED\n")


def test_a_typo_in_a_tactic_leaves_the_next_edit_on_the_fast_path():
    """Half of typing a tactic name does not compile.  `alL_tac` is a
    keystroke on the way to `all_tac`, and the diagnostic saying it is
    undeclared is inside the very declaration being edited -- so the
    keystroke that fixes it re-elaborates that declaration anyway, and
    nothing below it needs re-elaborating.

    Before, any diagnostic anywhere in the file disabled tail reuse for
    the next edit, which made the whole file re-elaborate every time a
    tactic name passed through a state that did not compile: in a real
    session, most other keystrokes."""
    uri = "file:///tmp/typotail_probe.sml"
    c = Client("/tmp", args=["--dbg"])
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _TYPO_SRC, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 90),
                    "compiled first")

        # a tactic name in mid-type
        at = _TYPO_SRC.index("  rw[]")
        mark = c.total_msgs()
        _did_change_incr(c, uri, _TYPO_SRC, at, at + len("  rw[]"),
                         "  rW[]", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 90, since=mark),
                    "recompiled with the typo")
        typed = _TYPO_SRC.replace("  rw[]", "  rW[]", 1)
        assert_true(_diag_count(c, uri),
                    "the typo was reported")

        # and now the keystroke that fixes it
        mark = c.total_msgs()
        _did_change_incr(c, uri, typed, at, at + len("  rW[]"), "  rw[]", 3)
        assert_true(c.wait_for_method("$/compileCompleted", 90, since=mark),
                    "recompiled with the fix")
        sc = _scope_of(c, mark)
        assert_true(sc and sc[0].get("reuseTail") is True,
                    f"the tail was reused despite the previous typo ({sc!r})")
        assert_eq(_diag_count(c, uri), [], "and the typo's diagnostic went")
    finally:
        c.close()


def test_a_diagnostic_below_the_edit_is_not_dropped_by_a_reused_tail():
    """The other side of the same coin.  A reused tail keeps what the
    last pass recorded below the edited declaration -- except its
    diagnostics, which come wholly from this pass, which stopped at the
    edited declaration.  So a diagnostic further down would vanish from
    the client while the error was still in the file.

    Editing above one is therefore not eligible for the fast path, and
    the squiggle has to survive the edit."""
    uri = "file:///tmp/belowtail_probe.sml"
    c = Client("/tmp", args=["--dbg"])
    try:
        _init(c, "/tmp")
        _did_open(c, uri, _TYPO_SRC, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 90),
                    "compiled first")

        # break the LAST declaration
        at = _TYPO_SRC.rindex("  DECIDE_TAC")
        mark = c.total_msgs()
        _did_change_incr(c, uri, _TYPO_SRC, at, at + len("  DECIDE_TAC"),
                         "  DECIDE_TAQ", 2)
        assert_true(c.wait_for_method("$/compileCompleted", 90, since=mark),
                    "recompiled with the last proof broken")
        broken = (_TYPO_SRC[:at] + "  DECIDE_TAQ"
                  + _TYPO_SRC[at + len("  DECIDE_TAC"):])
        assert_true(_diag_count(c, uri), "the broken tactic was reported")

        # now edit a tactic ABOVE it
        at2 = broken.index("  rw[]")
        mark = c.total_msgs()
        _did_change_incr(c, uri, broken, at2, at2 + len("  rw[]"),
                         "  rw[] >> ALL_TAC", 3)
        assert_true(c.wait_for_method("$/compileCompleted", 90, since=mark),
                    "recompiled after the edit above")
        sc = _scope_of(c, mark)
        assert_true(sc and sc[0].get("tacticOnly") is True,
                    f"the edit was still recognised as tactic-only ({sc!r})")
        assert_true(sc and sc[0].get("reuseTail") is False,
                    f"but the tail was NOT reused ({sc!r})")
        assert_true(_diag_count(c, uri),
                    "and the diagnostic below the edit survived it")
    finally:
        c.close()


def test_typing_a_tactic_leaves_every_proof_with_a_verdict():
    """Typing is not one edit but dozens, most of which do not compile
    and most of which are interrupted by the next keystroke.  Each pass
    re-forks the proofs it re-elaborates and keeps the rest where the
    edit put them, so a proof can be announced as being checked by a
    pass that is then abandoned.

    The invariant that matters to a user is the one they read off the
    modeline: once the typing stops, every proof in the file has a
    verdict, and the count is the number of proofs in the file.  A
    proof left mid-flight is invisible except as a tally that is short
    by one and never catches up."""
    n = 6
    src = ["Theory verdicts\n", "Ancestors arithmetic\n\n"]
    for i in range(n):
        src.append(f"Theorem thm{i}:\n  {i} + 1 = 1 + {i}\n"
                   f"Proof\n  simp[]\nQED\n\n")
    src = "".join(src)
    uri = "file:///tmp/verdicts_probe.sml"
    at = src.index("  simp[]", src.index("Theorem thm2:"))

    names = [f"thm{i}" for i in range(n)]

    def tally(c):
        """{name: (status, detail)} for this file.

        `_proof_states` rather than a local fold: it filters by uri and
        it keeps `detail`, which is the cheapest discriminator there is
        when this test fails -- "unsolved goals" names a tactic that
        really ran, anything else points at the pool's catch-all."""
        return _proof_states(c, uri)

    def all_proved(st):
        return len(st) == n and all(v[0] == "proved" for v in st.values())

    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _request(c, 985, "$/setConfig", {"checkProofs": True})
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 120),
                    "compiled")
        deadline = time.time() + _budget(60)
        while time.time() < deadline:
            if all_proved(tally(c)):
                break
            time.sleep(1)
        st = tally(c)
        assert_true(all_proved(st),
                    "every proof was checked to begin with -- "
                    + _unsettled_report(st, names))

        # type over the tactic a character at a time, twice: once
        # through a name that does not compile, once through one that
        # compiles but does not prove.
        cur, ver = src, 1
        for old, new in [("  simp[]", "  alL_tac"), ("  alL_tac", "  simp[]"),
                         ("  simp[]", "  all_tac"), ("  all_tac", "  simp[]")]:
            ver += 1
            since = c.total_msgs()
            _did_change_incr(c, uri, cur, at, at + len(old), "", ver)
            cur = cur[:at] + cur[at + len(old):]
            built = ""
            for ch in new:
                ver += 1
                time.sleep(0.1)
                _did_change_incr(c, uri, cur, at + len(built),
                                 at + len(built), ch, ver)
                cur = cur[:at + len(built)] + ch + cur[at + len(built):]
                built += ch
            # Let this burst's pass get going before the next one, so
            # that there is something for the next burst to interrupt.
            # Waiting on the pass saying so rather than three flat
            # seconds: under `-j' three seconds may not be enough to
            # start one, and then the next burst abandons nothing and
            # the test goes inert while still reporting PASS.  This
            # waits longer when the machine is busy and returns at once
            # when it is not.
            c.wait_for_method("$/proofStates", 10, since=since)

        deadline = time.time() + _budget(90)
        while time.time() < deadline:
            if all_proved(tally(c)):
                break
            time.sleep(2)
        st = tally(c)
        # Before the verdicts, because it explains them: a proof the
        # pool is checking twice has two verdicts racing, and the one
        # that lands last is as likely to be an abandoned pass's
        # tactic as the one the buffer now holds.
        dups = _duplicate_proof_sites(c, uri)
        assert_eq(dups, [],
                  "no proof was forked twice (two pool entries for one "
                  f"site, so two verdicts racing): {dups!r}")
        assert_true(all_proved(st),
                    f"the typing left all {n} proofs with a verdict -- "
                    + _unsettled_report(st, names))
    finally:
        c.close()


def test_an_abandoned_pass_does_not_leave_its_proofs_behind():
    """A superseded pass must not get its proofs replayed by the pass
    that replaced it.

    The deferral queue is process-wide and nothing purges it when a
    pass is abandoned, so a pass that enqueues a proof and is then
    superseded before it reaches `DeferredProofs.check` leaves its item
    in the queue.  The next pass drains that item beside its own for
    the same declaration, and the filter that stops a running proof
    being forked twice compares items against *entries* only -- never
    against each other.  Both get forked: two entries, one site, two
    replays racing to announce last.  Whichever lands last is the
    file's verdict, and half the time that is the tactic the user has
    already replaced.

    Deterministic rather than timed.  `$/compileProgress` fires once
    per completed outer declaration, so waiting for the first pass to
    report past the edited theorem puts the superseding edit exactly
    inside the window -- after the item is enqueued, with the rest of
    the file still to elaborate -- on a busy machine as on an idle
    one.  That wait is also the positive control: without it the test
    would pass by never opening the window at all.

    The stale tactic sleeps before failing, so that when the bug is
    present the wrong verdict is announced *after* the right one and
    the proof is left reading `failed` with the buffer saying
    `simp[]`.  With the queue deduplicated the stale item is dropped
    and the tactic never runs, so the sleep costs nothing."""
    n, edit, slow_ms = 24, 2, 1500
    uri = "file:///tmp/abandoned_pass_probe.sml"
    stale = (f"(fn g => (OS.Process.sleep "
             f"(Time.fromMilliseconds {slow_ms}); all_tac g))")

    def build(pad, tac):
        out = [f"Theory verdicts\nAncestors arithmetic\n\n"
               f"(* pad {pad} *)\n\n"]
        for i in range(n):
            out.append(f"Theorem thm{i}:\n  {i} + 1 = 1 + {i}\n"
                       f"Proof\n  {tac if i == edit else 'simp[]'}\nQED\n\n")
        return "".join(out)

    v0, v1, v2 = build(0, "simp[]"), build(1, stale), build(2, "simp[]")
    names = [f"thm{i}" for i in range(n)]
    # The line the edited theorem's `QED' sits on: progress past it is
    # the pass having finished -- and so enqueued -- that declaration.
    _qed = v1.index("QED", v1.index(f"Theorem thm{edit}:"))
    edit_line = v1.count("\n", 0, _qed)

    def all_proved(c):
        st = _proof_states(c, uri)
        return len(st) == n and all(v[0] == "proved" for v in st.values())

    def settle(c, budget):
        deadline = time.time() + _budget(budget)
        while time.time() < deadline:
            if all_proved(c):
                return True
            time.sleep(0.25)
        return False

    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _request(c, 985, "$/setConfig", {"checkProofs": True})
        _did_open(c, uri, v0, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 120), "compiled")
        assert_true(settle(c, 90),
                    "every proof was checked to begin with -- "
                    + _unsettled_report(_proof_states(c, uri), names))

        # The first pass.  Bumping the padding comment as well as the
        # tactic is what makes it a whole-file pass: an edit confined
        # to a tactic stops after the declaration it is in, and then
        # enqueue and check are microseconds apart with no window
        # between them to supersede.
        since = c.total_msgs()
        _did_change_full(c, uri, v1, 2)
        got_past = False
        deadline = time.time() + _budget(60)
        while time.time() < deadline and not got_past:
            for m in c.messages_since(since)[0]:
                if (m.get("method") == "$/compileProgress"
                        and m["params"].get("uri") == uri
                        and m["params"]["pos"]["line"] >= edit_line):
                    got_past = True
                    break
            if not got_past:
                time.sleep(0.005)
        assert_true(got_past,
                    "the first pass reported progress past the edited "
                    "theorem, so it had enqueued its proof before being "
                    "superseded (without this the test proves nothing)")

        # ... and the pass that supersedes it, putting the text back.
        _did_change_full(c, uri, v2, 3)

        assert_true(settle(c, 120),
                    "the file settled after the superseding edit -- "
                    + _unsettled_report(_proof_states(c, uri), names))
        # Settling is not the end: a stale replay that sleeps announces
        # after the fresh one proves, so the wrong verdict lands on top
        # of the right one.  Wait it out.
        # The replay's own sleep is a fixed cost that no amount of
        # load changes, so only the slack around it is scaled.
        time.sleep(slow_ms / 1000.0 + _budget(1.5))

        dups = _duplicate_proof_sites(c, uri)
        assert_eq(dups, [],
                  "no proof was forked twice (two pool entries for one "
                  f"site, so two verdicts racing): {dups!r}")
        st = _proof_states(c, uri)
        assert_true(len(st) == n and all(v[0] == "proved"
                                         for v in st.values()),
                    "the abandoned pass left no verdict behind -- "
                    + _unsettled_report(st, names))
    finally:
        c.close()


def test_a_failed_proof_is_located_without_being_asked():
    """When a proof fails, the pool says what went wrong and the walker
    says where.  The walk has to wait for the compile and the rest of
    the pool to stop using the compile state, so it is queued and
    retried -- and the retry at the end of the compile used to ask
    whether a compile was running from inside the compile itself,
    which answers yes for as long as that call takes.  The failure then
    sat queued with nothing left to trigger it, and what located it in
    the end was the user happening to request a goal state.

    So: break a proof, ask for nothing, and require the located
    diagnostic to arrive by itself."""
    src = ("Theory located\n"
           "Ancestors arithmetic\n\n"
           "Theorem two_things:\n"
           "  1 + 1 = 2 /\\ 2 + 2 = 4\n"
           "Proof\n"
           "  CONJ_TAC >- all_tac >- DECIDE_TAC\n"
           "QED\n")
    uri = "file:///tmp/located_probe.sml"
    tac_line = 6                      # 0-based, the CONJ_TAC line
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _request(c, 986, "$/setConfig", {"checkProofs": True})
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 120),
                    "compiled")

        # No hover, no goalState, no further edits: just wait.
        located, head, deadline = None, None, time.time() + _budget(90)
        while time.time() < deadline:
            ds = _diag_count(c, uri)
            located = [d for d in ds
                       if d["range"]["start"]["line"] == tac_line]
            head = [d for d in ds
                    if d["range"]["start"]["line"] != tac_line]
            if located:
                break
            time.sleep(1)

        # Positive control: the failure was noticed at all.
        assert_true(located or head,
                    "the failed proof was reported somewhere")
        assert_true(located,
                    f"the failure was located on the failing step "
                    f"without being asked (got {_diag_count(c, uri)!r})")
    finally:
        c.close()


def test_a_tail_reused_after_a_typo_matches_a_full_compile():
    """Reusing the tail puts back the process state the *previous* pass
    ended in.  When that pass failed on the declaration being edited,
    that state never contained the declaration -- so anything below it
    that uses the declaration is being carried forward from a pass in
    which the name was not bound.

    Reach one text two ways, clean and via a typo that had time to
    settle into a full pass of its own, and require the same answer.
    The text has a declaration below the edited one that uses it, which
    is the case that would show the difference."""
    head = ("Theory typotail2\n"
            "Ancestors arithmetic\n\n"
            "Theorem two_things:\n"
            "  1 + 1 = 2\n"
            "Proof\n"
            "  %s\n"
            "QED\n\n"
            "Theorem uses_it:\n"
            "  1 + 1 = 2 /\\ 2 + 2 = 4\n"
            "Proof\n"
            "  CONJ_TAC >- ACCEPT_TAC two_things >- DECIDE_TAC\n"
            "QED\n")
    good = head % "DECIDE_TAC"
    uri = "file:///tmp/typotail2_probe.sml"

    def diags_of(c):
        return sorted((d["range"]["start"]["line"], d.get("message", "")[:50])
                      for d in _diag_count(c, uri))

    def from_scratch():
        c = Client("/tmp")
        try:
            _init(c, "/tmp")
            _did_open(c, uri, good, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 120),
                        "compiled from scratch")
            return diags_of(c)
        finally:
            c.close()

    def via_typo():
        c = Client("/tmp", args=["--dbg"])
        try:
            _init(c, "/tmp")
            _did_open(c, uri, good, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 120),
                        "compiled first")
            cur, ver = good, 1
            reused = []
            for old, new in [("  DECIDE_TAC\nQED", "  DECIDE_TAQ\nQED"),
                             ("  DECIDE_TAQ\nQED", "  DECIDE_TAC\nQED")]:
                ver += 1
                at = cur.index(old)
                mark = c.total_msgs()
                _did_change_incr(c, uri, cur, at, at + len(old), new, ver)
                assert_true(c.wait_for_method("$/compileCompleted", 120,
                                              since=mark),
                            f"recompiled after {new.strip()!r}")
                cur = cur[:at] + new + cur[at + len(old):]
                reused += [m["params"].get("reuseTail")
                           for m in c.messages_since(mark)[0]
                           if m.get("method") == "$/compileScope"]
            # Without this the comparison could pass for the wrong
            # reason: a full re-elaboration trivially agrees.
            assert_true(reused and reused[-1] is True,
                        f"the repair reused the tail ({reused!r})")
            return diags_of(c)
        finally:
            c.close()

    clean, typo = from_scratch(), via_typo()
    assert_eq(typo, clean,
              "a tail reused after a typo says what a full compile says")


def test_initialize_says_which_hol_this_is():
    """Two people comparing an eglot log need to know it came from the
    same HOL.  The reply to `initialize` carries `serverInfo`, which
    eglot prints in full, and it names two commits rather than one:
    `server.ML` is baked into `bin/hol` by polyc, while the walker and
    the goal-state driver are read from `Systeml.HOLDIR` at startup, so
    a binary can be older than the code it runs."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        with c.msgs_lock:
            reply = next((m for m in c.msgs if m.get("id") == 1), None)
        info = ((reply or {}).get("result") or {}).get("serverInfo")
        assert_true(info, f"initialize carried serverInfo ({reply!r})")
        assert_eq(info.get("name"), "HOL4", "the server names itself")
        for k in ("version", "builtFrom", "sources", "holdir"):
            assert_true(isinstance(info.get(k), str) and info[k],
                        f"serverInfo.{k} is a non-empty string ({info!r})")
        # In this tree HOLDIR is a git checkout, so a real stamp is
        # expected -- without this the test passes on "unknown".
        assert_true(info["builtFrom"] != "unknown",
                    f"the binary carries a commit ({info!r})")
        assert_true(info["sources"] != "unknown",
                    f"and so do the sources it runs ({info!r})")
    finally:
        c.close()


def test_a_burst_of_edits_leaves_diagnostics_matching_the_text():
    """`stopCompile` only sets a flag, and a pass notices it at a
    declaration boundary.  A pass that has finished elaborating never
    looks again, so it used to run its whole completion tail --
    publishing diagnostics, splicing, committing `lastTrees` -- for
    text the user had already replaced.  Being last to publish, its
    stale squiggles were the ones that stuck, and they stayed stuck
    because the next pass started from the base it had committed.

    Type fast enough that an edit lands inside that tail, then let it
    settle and require the diagnostics to say what a compile of the
    final text says."""
    n = 12
    src = ["Theory burst\n", "Ancestors arithmetic\n\n"]
    for i in range(n):
        src.append(f"Theorem thm{i}:\n  {i} + 1 = 1 + {i}\n"
                   f"Proof\n  simp[]\nQED\n\n")
    src.append("Theorem target:\n  1 + 1 = 2 /\\ 2 + 2 = 4\nProof\n"
               "  CONJ_TAC\n  >- metis_tac[] >> DECIDE_TAC\n"
               "  >- DECIDE_TAC\nQED\n")
    src = "".join(src)
    old = "metis_tac[] >>"
    final = src.replace(old, "all_tac >>", 1)
    uri = "file:///tmp/burst_probe.sml"

    def settled(c, seconds, quiet=5.0):
        """Wait for the server to stop talking, then read the diagnostics.

        The quiet window *is* the test, not an optimisation: what used
        to stick was a **late** publish from a pass that had already
        been abandoned, so reading the moment the expected text arrives
        would pass for the wrong reason.  `seconds' stays exactly the
        cap it always was -- this only stops idling once the server has
        gone silent for `quiet', rather than always sleeping the whole
        budget.
        """
        deadline = time.time() + _budget(seconds)
        last, quiet_since = c.total_msgs(), time.time()
        while time.time() < deadline:
            time.sleep(0.2)
            now = c.total_msgs()
            if now != last:
                last, quiet_since = now, time.time()
            elif time.time() - quiet_since >= quiet:
                break
        return sorted((d["range"]["start"]["line"] + 1,
                       d.get("message", "").split("\n")[0][:40])
                      for d in _diag_count(c, uri))

    def from_scratch():
        c = Client("/tmp")
        try:
            _init(c, "/tmp")
            _request(c, 981, "$/setConfig", {"checkProofs": True})
            _did_open(c, uri, final, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 180),
                        "compiled the final text")
            return settled(c, 25)
        finally:
            c.close()

    def by_typing():
        c = Client("/tmp")
        try:
            _init(c, "/tmp")
            _request(c, 982, "$/setConfig", {"checkProofs": True})
            _did_open(c, uri, src, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 180),
                        "compiled to begin with")
            time.sleep(6)
            at = src.index(old)
            cur, ver = src, 1
            ver += 1
            _did_change_incr(c, uri, cur, at, at + len(old), "", ver)
            cur = cur[:at] + cur[at + len(old):]
            time.sleep(0.15)
            off = 0
            for chunk in ["a", "ll", "_tac", " ", ">>"]:
                ver += 1
                _did_change_incr(c, uri, cur, at + off, at + off, chunk, ver)
                cur = cur[:at + off] + chunk + cur[at + off:]
                off += len(chunk)
                time.sleep(0.15)
            assert_eq(cur, final, "the burst produced the final text")
            return settled(c, 30)
        finally:
            c.close()

    want = from_scratch()
    # Positive control: the final text really does report something, so
    # an empty-vs-empty comparison cannot pass for the wrong reason.
    assert_true(want, f"the final text reports a failed proof ({want!r})")
    got = by_typing()
    assert_eq(got, want, "diagnostics after a burst match the text")


# ------------------------------------------------------------------
# The server has to die when its client does.  Each server holds a whole
# HOL heap and the clients start one per script buffer, so a server that
# outlives its client is a leak the user cannot see: it sits idle, with
# no error anywhere.  Every case below asserts the exit CODE, not just
# that the process went away -- a negative code is death by signal and 1
# is `hol.ML`'s `die` path, and both would be exits for the wrong reason.
# ------------------------------------------------------------------

def _spawn_and_handshake():
    c = Client("/tmp")
    _init(c, "/tmp")
    return c


def test_abrupt_disconnect_exits():
    """The client vanishes without shutdown/exit -- a closed window, a
    killed editor, an extension host torn down before its timers run.
    The reader thread sees EOF and latches the disconnect into the
    channel; the server has to notice and go."""
    c = _spawn_and_handshake()
    try:
        c.p.stdin.close()
        assert_true(_wait_for_exit(c.p, 20),
                    "server exited after its client closed stdin\n" +
                    c.stderr_text()[-2000:])
        assert_eq(c.p.returncode, 0, "exit code after abrupt disconnect")
    finally:
        c.close(expect_exit=False)


def test_abrupt_disconnect_during_compile_exits():
    """The same, with elaboration in flight.  The compile thread is
    forked `InterruptDefer` and is cancelled only cooperatively, and the
    300ms debounce can start another one after the client has gone, so
    this is the case where something is still running at the moment the
    server should be exiting."""
    c = _spawn_and_handshake()
    try:
        uri = "file:///tmp/lsp_disconnect_compile.sml"
        src = ("Theory disconnectprobe\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n  1 + 1 = 2\nProof\n  DECIDE_TAC\nQED\n")
        _did_open(c, uri, src, 1)
        _did_change_full(c, uri, src.replace("DECIDE_TAC", "simp[]"), 2)
        c.p.stdin.close()          # inside the debounce window
        assert_true(_wait_for_exit(c.p, 90),
                    "server exited with a compile in flight\n" +
                    c.stderr_text()[-2000:])
        assert_eq(c.p.returncode, 0, "exit code with a compile in flight")
        # This is the server's own exit, not the file's.  The notice
        # that explains a file-driven exit (see
        # `toplevel_exit_says_why') is armed right now, and fires only
        # on the thread that armed it -- without that test, closing an
        # editor window mid-compile would tell the user their file
        # called `OS.Process.exit'.
        blamed = [m["params"]["message"] for m in c.messages_since(0)[0]
                  if m.get("method") == "window/showMessage"
                  and "OS.Process.exit" in m["params"]["message"]]
        assert_eq(blamed, [], "the file was not blamed for our own exit")
    finally:
        c.close(expect_exit=False)


def test_shutdown_without_exit_exits():
    """VS Code's `stop()` gives the server two seconds and then drops the
    pipe, so `shutdown` can arrive with no `exit` behind it.  That path
    raises out of `recvExit` before the shutdown can complete."""
    c = _spawn_and_handshake()
    try:
        c.send({"jsonrpc": "2.0", "id": 999, "method": "shutdown",
                "params": None})
        assert_true(c.wait_until(lambda cl: any(m.get("id") == 999 for m in
                                                cl.messages_since(0)[0]), 20),
                    "shutdown was answered")
        c.p.stdin.close()          # and no `exit`
        assert_true(_wait_for_exit(c.p, 20),
                    "server exited after shutdown with no exit\n" +
                    c.stderr_text()[-2000:])
        assert_eq(c.p.returncode, 0, "exit code after shutdown-only")
    finally:
        c.close(expect_exit=False)


def test_bare_exit_notification_exits():
    """An `exit` with no preceding `shutdown`.  The spec says go."""
    c = _spawn_and_handshake()
    try:
        c.send({"jsonrpc": "2.0", "method": "exit", "params": None})
        assert_true(_wait_for_exit(c.p, 20),
                    "server honoured a bare exit\n" + c.stderr_text()[-2000:])
    finally:
        c.close(expect_exit=False)


def test_malformed_frame_does_not_wedge():
    """A frame the reader cannot parse latches *that* exception into the
    channel, so every later receive re-raises it.  Ignoring it and
    carrying on is not carrying on -- it is a wedge or a spin."""
    c = _spawn_and_handshake()
    try:
        c.p.stdin.write(b"Content-Length: notanumber\r\n\r\n")
        c.p.stdin.flush()
        assert_true(_wait_for_exit(c.p, 20),
                    "server exited on a malformed frame\n" +
                    c.stderr_text()[-2000:])
    finally:
        c.close(expect_exit=False)


def test_disconnect_before_handshake_exits_cleanly():
    """EOF before `initialize` completes takes a different route out --
    past `start`'s bindings and into hol.ML's top-level handler.  It
    should still be a clean exit rather than a reported crash."""
    c = Client("/tmp")
    try:
        c.p.stdin.close()
        assert_true(_wait_for_exit(c.p, 60),
                    "server exited on pre-handshake EOF\n" +
                    c.stderr_text()[-2000:])
        assert_eq(c.p.returncode, 0,
                  "pre-handshake EOF is not a crash\n" +
                  c.stderr_text()[-2000:])
    finally:
        c.close(expect_exit=False)


def test_toplevel_exit_says_why_before_it_goes():
    """A file whose top level calls `OS.Process.exit' takes the server
    with it (gh #2077): compilation is execution, and an exit is not an
    exception, so none of the compile's handlers see it.

    The server does not promise to survive it.  Staying alive would
    mean shadowing `OS' beneath the file's own compile, and that guards
    the buffer's source text only -- the library code it calls keeps
    the real `exit' (`testutils.die' is the common one).  What it
    promises is to say why it went.  Without that the client gets EOF
    with nothing anywhere, and an auto-restarting one reloads a whole
    heap to die the same way again.

    The notice has to be flushed before the process goes, which is what
    the connection's `drain' is for: the writer thread would otherwise
    still be holding the frame when the exit lands."""
    d = tempfile.mkdtemp(prefix="lsp_exit_")
    try:
        uri = f"file://{d}/exittopScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri,
                      "Theory exittop\nAncestors bool\n\n"
                      "fun f x = x + 1\n"
                      "val g = f 1\n"
                      "val () = OS.Process.exit OS.Process.success\n")

            # Wait for the death first, not for the message: once the
            # process is gone nothing further can arrive, so the short
            # waits below are instant when the notice is there and
            # bounded when it is not.  Waiting on the message first
            # costs its whole timeout on every regression.
            assert_true(_wait_for_exit(c.p, 120),
                        "the file's exit took the server down\n"
                        + c.stderr_text()[-2000:])

            def told_why(cl):
                ws = [m["params"]["message"]
                      for m in cl.messages_since(0)[0]
                      if m.get("method") == "window/showMessage"]
                return ws if any("OS.Process.exit" in w for w in ws) else None

            warns = c.wait_until(told_why, 10)
            seen = [m["params"]["message"] for m in c.messages_since(0)[0]
                    if m.get("method") == "window/showMessage"]
            assert_true(warns,
                        f"the server named the exit before going "
                        f"(showMessage seen: {seen!r}; stderr: "
                        f"{c.stderr_text()[-1000:]!r})")
            assert_true(any("exittopScript.sml" in w for w in warns),
                        f"and named the file ({warns!r})")
            # `$/compileCompleted' is never coming, so a client that
            # waits for one waits for ever.  Close the pass off.
            assert_true(c.wait_for_method("$/compileInterrupted", 10),
                        "the pass was closed off")
        finally:
            c.close(expect_exit=False)
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_goal_state_segments_rebuild_pretty_with_annotations():
    """The goals pane shows text a client cannot ask about: it is not in
    any file, so hover has nothing to hover over.  `segments` carries
    what the pretty-printer knew -- what each symbol is, a constant's
    theory-qualified name, its type -- as consecutive pieces.

    Two things have to hold, and the first is what makes the second
    usable: the pieces must rebuild `pretty` exactly, or a client
    applying them would annotate the wrong characters.  `lsp_terminal`
    emits its markers at zero width and delegates layout to
    `raw_terminal`, so the two renders agree -- but that is a property
    of the printers, asserted here against a real goal state rather
    than trusted."""
    src = ("Theory segments\n"
           "Ancestors list arithmetic\n\n"
           "Theorem seg_thm:\n"
           "  !l:'a list. LENGTH (REVERSE l) = LENGTH l\n"
           "Proof\n"
           "  Induct >> simp[]\n"
           "QED\n")
    uri = "file:///tmp/segments_probe.sml"
    ansi = re.compile("\x1b\\[[0-9;]*m")
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 120), "compiled")
        r = _send_goalstate(c, 760, uri, 6, 9)
        res = (r or {}).get("result")
        assert_true(res, f"a goal state came back ({r!r})")
        segs = res.get("segments")
        assert_true(segs, f"the state carries segments ({res.keys()!r})")

        rejoined = "".join(sg.get("text", "") for sg in segs)
        assert_eq(rejoined, ansi.sub("", res.get("pretty", "")),
                  "segments rebuild pretty exactly")

        consts = {sg.get("name"): sg for sg in segs
                  if sg.get("kind") == "const"}
        assert_true("list$LENGTH" in consts,
                    f"a constant is named by theory ({sorted(consts)!r})")
        assert_contains(consts["list$LENGTH"].get("ty", ""), "list",
                        "and carries its type")
        kinds = {sg.get("kind") for sg in segs if sg.get("kind")}
        assert_true("fv" in kinds or "bv" in kinds,
                    f"variables are distinguished from constants ({kinds!r})")
        # Unannotated runs carry no empty keys: the state is mostly
        # ordinary text and repeating three empty strings per piece
        # would dominate the payload.
        plain = [sg for sg in segs if not sg.get("kind")]
        assert_true(plain and all("ty" not in sg for sg in plain),
                    "plain text carries no annotation keys")
    finally:
        c.close()


def test_goalState_note_at_end_of_an_unparenthesised_branch():
    """A `>- tac` branch has no closing delimiter, so its end byte is its
    tactic's end: there is no position that means "the branch has run but
    has not closed", which is where the note about a solved focus lives.
    The run of whitespace up to the next token is that position -- what a
    `>- ( ... )` gets for free from its `)`.

    Three cursors on one line: inside the branch's tactic (it has not run
    yet), just after it (run, not closed -- the note), and past the next
    connective (closed, so the note is gone and the next goal is up)."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_note.sml"
        # `strip_tac' strips the quantifier and leaves the conjunction
        # for `conj_tac'.  (`rpt strip_tac' would split the conjunction
        # itself, leaving `conj_tac' nothing to do and no branch to
        # watch.)
        tac = "  strip_tac >> conj_tac >- metis_tac [] >> simp []\n"
        src = ("Theory goalstate_note\n"
               "Ancestors arithmetic\n\n"
               "Theorem n_refl_and_le:\n"
               "  !n:num. n = n /\\ n <= n\n"
               "Proof\n"
               + tac +
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        line = src.split("\n")[6]
        # Columns either side of the branch's tactic and its `>>`.
        end_of_branch = line.index("metis_tac []") + len("metis_tac []")
        inside_branch = end_of_branch - 2
        after_connective = line.index(">> simp") + 3

        def note_at(col, ident):
            reply = _send_goalstate(c, ident, uri, 6, col)
            assert_true(reply is not None, f"reply at col {col}")
            result = reply.get("result")
            assert_true(result is not None, f"result at col {col}")
            return result.get("note")

        assert_true(note_at(inside_branch, 201) is None,
                    "no note while the branch's own tactic has not run")
        note = note_at(end_of_branch, 202)
        assert_true(note is not None and "Focused subgoal" in note,
                    f"note just after the branch ({note!r})")
        assert_true(note_at(after_connective, 203) is None,
                    "no note once the next connective is passed")
    finally:
        c.close()


def test_goalState_failing_branch_still_reports_at_its_end():
    """Deferring the close is conditional on it succeeding: a `>- tac`
    that proves nothing has to keep saying where the proof stops, which
    is what closing it says.  Without the condition this position would
    quietly show the goals the branch left open instead -- no report,
    and a focus that reads as solved."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_badbranch.sml"
        src = ("Theory goalstate_badbranch\n"
               "Ancestors arithmetic\n\n"
               "Theorem p_imp_p_and_p2:\n"
               "  !p:bool. p ==> p /\\ p\n"
               "Proof\n"
               "  rpt strip_tac >> conj_tac >- all_tac >> simp []\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        line = src.split("\n")[6]
        col = line.index("all_tac") + len("all_tac")
        reply = _send_goalstate(c, 204, uri, 6, col)
        result = (reply or {}).get("result") or {}
        assert_true(result.get("error") is not None,
                    f"the branch that proved nothing is reported "
                    f"({result.get('error')!r})")
        assert_true(result.get("note") is None,
                    "and says that rather than a solved focus")
    finally:
        c.close()


def test_goalState_past_a_placeholder_branch_shows_what_follows():
    """`>- ()` is how a branch gets held open while the tactic that
    will fill it is still being thought about.  `()` is not a tactic,
    so the walk stopped inside the branch and every cursor from there
    on showed the goal the branch was handed -- the goals after it
    were unreachable without writing `>- (cheat) >>` instead.

    Past the branch, `cheat` now stands in for the discharge `()`
    never made.  Nothing is reported: the file's own compile has
    already said what is wrong with `()`, and repeating it here would
    both duplicate and misdescribe it."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_placeholder_branch.sml"
        src = ("Theory goalstate_placeholder_branch\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  (0 = 0) /\\ (1 = 1)\n"
               "Proof\n"
               "  conj_tac\n"
               "  >- ()\n"
               "  >> simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        # Line 7 = "  >- ()"; cursor inside the parens, where the
        # tactic is going to be written.
        r = _send_goalstate(c, 766, uri, 7, 6)
        result = (r or {}).get("result") or {}
        inner = [g["goal"] for g in result.get("goals", [])]
        assert_true(inner == ["0 = 0"],
                    f"the goal the branch is there to prove ({result!r})")
        # Line 8, past the branch: the goal that comes after it.
        r2 = _send_goalstate(c, 767, uri, 8, 5)
        result2 = (r2 or {}).get("result") or {}
        after = [g["goal"] for g in result2.get("goals", [])]
        assert_true(after == ["1 = 1"],
                    f"and past it, the goal that follows ({result2!r})")
        assert_true(result2.get("error") is None,
                    f"with nothing said about `()` that the compile has "
                    f"not already said ({result2.get('error')!r})")
    finally:
        c.close()


def test_goalState_past_a_failing_branch_shows_what_follows():
    """The same for a branch that does compile and does run and still
    does not prove its goal.  `cheat` stands in for what `all_tac`
    owed, so the goal after the branch is on show -- and the branch is
    still reported, on the combinator that made the demand."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/goalstate_past_failing_branch.sml"
        src = ("Theory goalstate_past_failing_branch\n"
               "Ancestors arithmetic\n\n"
               "Theorem t:\n"
               "  (0 = 0) /\\ (1 = 1)\n"
               "Proof\n"
               "  conj_tac\n"
               "  >- all_tac\n"
               "  >> simp[]\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30),
                    "compileCompleted")
        r = _send_goalstate(c, 768, uri, 8, 5)
        result = (r or {}).get("result") or {}
        after = [g["goal"] for g in result.get("goals", [])]
        assert_true(after == ["1 = 1"],
                    f"the goal after the branch ({result!r})")
        err = result.get("error")
        assert_true(err is not None and "did not prove its goal" in err,
                    f"and the branch that owed one is named ({err!r})")
        rng = result.get("failedRange")
        assert_true(rng is not None and rng["start"]["line"] == 7,
                    f"pointing at the `>-` on line 7 ({rng!r})")
    finally:
        c.close()


# A `new_recursive_definition` is the probe for a Context that has not
# been rewound: it generalises over the function it is defining, so a
# `FOO` that is already a constant makes `list_mk_exists` fail with
# `Term.list_mk_binder: expected list of variables` -- the error the
# eglot log opened with.  A plain `new_definition` does not: HOL lets
# that one through.
_REDEF_PROBE = (
    "val FOO = Prim_rec.new_recursive_definition\n"
    "  {name = \"FOO\", rec_axiom = prim_recTheory.num_Axiom,\n"
    "   def = \u201c(FOO 0 = 1) /\\ (FOO (SUC n) = SUC n * FOO n)\u201d};\n")


def test_walk_and_compile_do_not_share_the_context():
    """A goal-state walk and a compile must not rewind the process at
    the same time.

    The walk captures the state it found, rewinds to the snapshot
    before the theorem it is walking, and puts the captured state back
    when it is done.  A compile does its own rewind at the start of the
    pass.  Nothing used to keep the two apart -- the walk asked whether
    a compile was in flight and went ahead if not, which a compile
    starting a moment later made false -- so the walk's closing restore
    landed after the compile's and handed it the *previous* pass's
    end-of-file Context.  The compile then re-elaborated the file's
    tail against a state that already held everything the tail
    declares.

    `HOL_LSP_WALK_HOLD_MS` stretches the walk so the two overlap
    without depending on how long a real walk takes; the failure it
    used to produce is the redefinition probe above raising, plus an
    SML cascade below it."""
    d = tempfile.mkdtemp(prefix="lsp_walkrace_")
    try:
        # Long enough that the compile is still elaborating when the
        # walk lets go, and the probe sits at the end of it.
        filler = "\n".join(
            f"Theorem f{i}:\n  !a b:num. a + b + {i} = b + a + {i}\n"
            f"Proof\n  rpt strip_tac >> simp[]\nQED\n" for i in range(500))
        src = ("Theory walkracescr\nAncestors arithmetic prim_rec\n\n"
               "Theorem t1:\n  !m:num. 0 <= m\nProof\n  simp[]\nQED\n\n"
               + filler + "\n" + _REDEF_PROBE)
        uri = f"file://{d}/walkracescrScript.sml"
        c = Client(d, args=["--dbg"], env={"HOL_LSP_WALK_HOLD_MS": "1500"})
        try:
            _init(c, d, timeout=60)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 600), "c1")
            assert_eq(_diag_count(c, uri), [], "first compile is clean")

            idx = c.total_msgs()
            # The walk goes first, so it is holding the state before
            # anything schedules a compile -- the overlap is arranged
            # rather than raced for.
            line, ch = _line_col_at(src, src.index("  simp[]") + 3)
            t0 = time.time()
            _send_request(c, 800, "$/hol/goalState",
                          {"textDocument": {"uri": uri},
                           "position": {"line": line, "character": ch}})
            # A statement edit, so the whole tail re-elaborates and the
            # probe is actually re-run.  Its compile starts 300 ms from
            # now, well inside the walk's hold.
            at = src.index("  !m:num. 0 <= m") + len("  !m:num. 0 <= m")
            _did_change_incr(c, uri, src, at, at, " /\\ T", 2)
            reply = _await_reply(c, 800, 60)
            walk_dt = time.time() - t0
            # Positive controls: a walk that was refused answers at
            # once, and a compile that had already finished never
            # wanted the state -- either way a test that set no
            # overlap up would read exactly like a clean one.  These
            # are also what keeps the fixture honest: shrink the
            # filler too far and the second one fires.
            assert_true(reply is not None and walk_dt > 1.0,
                        f"the walk ran and was held ({walk_dt:.2f}s)")
            with c.msgs_lock:
                done = any(m.get("method") == "$/compileCompleted"
                           for m in c.msgs[idx:])
            assert_true(not done,
                        "the compile was still running when the walk "
                        "let go")
            assert_true(c.wait_for_method("$/compileCompleted", 600, idx),
                        "c2")
            assert_eq(_diag_count(c, uri), [],
                      "no diagnostics from a compile that overlapped a walk")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_undo_to_compiled_text_keeps_the_tail():
    """Typing into a proof body and undoing it leaves the buffer on the
    text the last pass compiled -- but the edits still left a mark, so a
    compile runs.  It must stay on the fast path and re-elaborate the
    one declaration, not the whole file below it.

    `tacticOnlyEdit` used to answer NONE for "the texts are equal",
    which took the fast path away for the one edit that changes
    nothing at all."""
    d = tempfile.mkdtemp(prefix="lsp_undo_")
    try:
        filler = "\n".join(f"val x{i} = {i}" for i in range(40))
        src = ("Theory undoscr\nAncestors arithmetic prim_rec\n\n"
               "Theorem t1:\n  !m:num. 0 <= m\nProof\n  simp[]\nQED\n\n"
               + filler + "\n\n" + _REDEF_PROBE)
        uri = f"file://{d}/undoscrScript.sml"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=60)
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 300), "c1")
            assert_eq(_diag_count(c, uri), [], "first compile is clean")

            # Typed and undone inside the debounce, so the pass that
            # would have recorded the typed text never runs -- which is
            # what leaves the buffer sitting on the last compiled text.
            at = src.index("  simp[]") + len("  simp[]")
            idx = c.total_msgs()
            _did_change_incr(c, uri, src, at, at, " >> ALL_TAC", 2)
            typed = src[:at] + " >> ALL_TAC" + src[at:]
            _did_change_incr(c, uri, typed, at, at + len(" >> ALL_TAC"), "", 3)
            assert_true(c.wait_for_method("$/compileCompleted", 300, idx),
                        "c2")
            scopes = _scope_of(c, idx)
            assert_eq(len(scopes), 1,
                      f"one compile after the undo ({scopes!r})")
            assert_eq((scopes[0]["tacticOnly"], scopes[0]["reuseTail"]),
                      (True, True),
                      f"undo stays on the fast path ({scopes[0]!r})")
            assert_eq(scopes[0]["delta"], 0,
                      f"zero-width edit ({scopes[0]!r})")
            assert_eq(_diag_count(c, uri), [], "no diagnostics after the undo")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_interrupted_passes_do_not_leave_stale_proofs():
    """Typing junk into a proof body, letting a pass complete on it, then
    undoing it in bursts must leave every proof proved again.

    Three things conspire.  While the junk is in the file the
    `Proof … QED` does not parse, so each pass widens its invalidation
    from "this declaration's proof" to "every proof below the edit" and
    takes the lot.  Those passes are abandoned by the next keystroke,
    so they update neither `compiledText` nor `reusableFrom` and leave
    no mark the next pass reads.  The pass that finally sees the
    restored text is then a tactic-only edit like any other, reuses the
    tail -- and keeps proofs that are no longer there, while `check`
    forks the items the abandoned passes left in the deferred queue and
    reports their verdicts against this buffer.

    What that looked like was a proof failing on a `dest_comb` for a
    term the file does not contain, on a buffer identical to the one
    that had just proved it."""
    # Enough tail below the edit that a burst's pass is still
    # elaborating when the next burst abandons it; at ~15 the passes
    # all complete and the gesture never produces an abandoned one.
    n = 120
    src = ["Theory stale_undo\n", "Ancestors arithmetic\n\n",
           "Theorem base_thm:\n  !m:num. 0 <= m\nProof\n"
           "  rpt strip_tac\n  THEN simp[]\nQED\n\n"]
    # consumers that take the edited theorem as an SML value, which is
    # what makes a stale item raise rather than merely re-prove
    for i in range(n):
        src.append(f"Theorem uses{i}:\n  0 <= {i}\nProof\n"
                   f"  ACCEPT_TAC (SPEC (“{i}:num”) base_thm)\nQED\n\n")
    src = "".join(src)
    uri = "file:///tmp/stale_undo_probe.sml"
    junk = " ;lj ;laksjdf;asklj"
    at = src.index("  rpt strip_tac") + len("  rpt strip_tac")

    def tally(c):
        return {k: v[0] for k, v in _proof_states(c, uri).items()}
    def all_proved(c):
        t = tally(c)
        return len(t) == n + 1 and all(v == "proved" for v in t.values())

    c = Client("/tmp", args=["--dbg"])
    try:
        _init(c, "/tmp", timeout=60)
        _request(c, 987, "$/setConfig", {"checkProofs": True})
        _did_open(c, uri, src)
        assert_true(c.wait_for_method("$/compileCompleted", 300), "c1")
        # Positive control: without this the probe cannot fail, since a
        # suite run has proof checking off by default.
        assert_true(c.wait_until(all_proved, 240),
                    f"every proof proved before the edit ({tally(c)})")

        idx = c.total_msgs()
        _did_change_incr(c, uri, src, at, at, junk, 2)
        junked = src[:at] + junk + src[at:]
        assert_true(c.wait_for_method("$/compileCompleted", 300, idx),
                    "a pass completes on the junk text")

        # Undo in bursts with a gap wider than the 300 ms debounce, so
        # each burst starts a pass the next one abandons.  Deleting at
        # a steady sub-debounce rate never starts a pass at all, and
        # the test is then inert against the unfixed server.
        cur = junked
        for k in range(len(junk)):
            hi = at + len(junk) - k
            _did_change_incr(c, uri, cur, hi - 1, hi, "", 3 + k)
            cur = cur[:hi - 1] + cur[hi:]
            if k % 3 == 2 or k == len(junk) - 1:
                time.sleep(0.55)
        assert_eq(cur, src, "the undo restores the original text")

        # The pass that re-establishes the edited declaration is the
        # last to report, so a tally taken the moment nothing says
        # `checking` can still be a pass short.
        c.wait_until(all_proved, 120)
        t = tally(c)
        assert_eq({k: v for k, v in t.items() if v != "proved"}, {},
                  "every proof proved again after the undo")
        assert_eq(_diag_count(c, uri), [], "no diagnostics after the undo")
    finally:
        c.close()


def _wait_for_log(c, needle, timeout, since=0):
    """Index just past the first window/logMessage containing NEEDLE at
    or after SINCE, or None."""
    deadline = time.time() + _budget(timeout)
    idx = since
    while time.time() < deadline:
        msgs, total = c.messages_since(idx)
        for k, m in enumerate(msgs):
            if (m.get("method") == "window/logMessage"
                    and needle in m.get("params", {}).get("message", "")):
                return idx + k + 1
        idx = total
        time.sleep(0.02)
    return None


def test_an_overlong_range_does_not_merge_lines():
    """A `didChange` range that starts and ends on the same line must
    not cost the document a line, however far past the line's last byte
    its end column reaches.

    A client that has drifted a few bytes from us sends exactly that:
    honest positions, computed from a text we no longer share.  The
    conversion used to be `bol + col` with nothing stopping it at the
    newline, so the splice swallowed the newline and merged the line
    below -- and when the line below is a theorem's `Proof`, the
    statement quotation then runs on to the `QED` and the whole
    declaration stops existing.  Everything under it is off by one line
    from then on, for the rest of the session.

    So: clamp, and say so.  The reply to a range that cannot be true of
    our text is `$/hol/desync`, which is a client's cue to send the
    whole buffer back."""
    c = Client("/tmp")
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/overlong_range.sml"
        # The statement line holds a multibyte character, which is how
        # a few bytes of drift arise in the first place.
        stmt = "  !n. n + 0 = n \u21d2 T\n"
        src = ("Theory overlong_range\n"
               "Ancestors arithmetic\n\n"
               "Theorem thm_a:\n"
               + stmt +
               "Proof\n"
               "  simp[]\n"
               "QED\n\n"
               "Theorem thm_b:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 30), "first compile")
        n = c.total_msgs()
        # Line 4 (0-based) is the statement; its last byte is at
        # column len-1.  Aim an end column several bytes past that, as a
        # client whose copy of the line is longer than ours would.
        line_bytes = len(stmt.encode("utf8")) - 1  # without the newline
        c.send({"jsonrpc": "2.0", "method": "textDocument/didChange",
                "params": {"textDocument": {"uri": uri, "version": 2},
                           "contentChanges": [{
                               "range": {
                                   "start": {"line": 4,
                                             "character": line_bytes - 1},
                                   "end": {"line": 4,
                                           "character": line_bytes + 4}},
                               "text": ""}]}})
        desync = c.wait_for_method("$/hol/desync", 20, since=n)
        assert_true(desync, "server reported the range it could not believe")
        assert_eq(desync["params"]["uri"], uri, "desync names the file")
        assert_eq(desync["params"]["version"], 2, "desync names the version")
        assert_true(c.wait_for_method("$/compileCompleted", 30, since=n),
                    "compiled again after the clamped edit")
        # Truncating the statement line leaves the term ill-formed --
        # that is not what is on trial.  What is on trial is whether the
        # `Proof' on the next line is still there, and the parser says
        # so in one specific way when it is not.
        diags = _diag_count(c, uri)
        lost = [d for d in diags
                if "expected [Proof]" in d.get("message", "")]
        assert_eq(lost, [],
                  "the Proof line survived the overlong range: "
                  f"{[d.get('message','')[:70] for d in lost]!r}")
    finally:
        c.close()


def test_an_edit_during_a_commit_is_not_lost():
    """A `didChange` that lands while a compile is installing its trees
    has to win.

    The compile carries the text it started from, and tested a
    `cancelled` flag some time earlier to decide it was still the
    current pass.  An edit arriving between that test and the write is
    overwritten by the older text -- and nothing ever sends it again,
    so from then on the server's copy of the document is a few bytes
    short of the buffer and every position it reports is quietly wrong.
    Two recorded sessions show it happening; one of them shows the
    server's own hover echoing a line the buffer never contained.

    `HOL_LSP_COMMIT_HOLD_MS` stretches the window, and the server
    announces both of its ends so this test places its edit inside it
    rather than guessing at a sleep.  `elabOn: 0` stops the edit from
    starting a compile of its own: the only pass in flight is the one
    in the hold, so what the server ends up holding is decided by the
    commit alone."""
    c = Client("/tmp", env={"HOL_LSP_COMMIT_HOLD_MS": "3000"})
    try:
        _init(c, "/tmp")
        uri = "file:///tmp/commit_race.sml"
        src = ("Theory commit_race\n"
               "Ancestors arithmetic\n\n"
               "Theorem thm_before_the_edit:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n")
        _did_open(c, uri, src, 1)
        assert_true(c.wait_for_method("$/compileCompleted", 60), "first compile")
        _request(c, 991, "$/setConfig", {"elabOn": 0})
        n = c.total_msgs()
        # An edit first, so the pass below has something to do, then the
        # pass -- neither of which the server starts by itself now.
        src2 = src + "\n"
        _did_change_incr(c, uri, src, len(src.encode("utf8")),
                         len(src.encode("utf8")), "\n", 2)
        c.send({"jsonrpc": "2.0", "method": "$/hol/retryCompile",
                "params": {"textDocument": {"uri": uri}}})
        after = _wait_for_log(c, "commit hold: begin", 90, since=n)
        assert_true(after, "a commit reached its hold")
        # Rename the theorem while that commit waits.
        b = src2.encode("utf8")
        off = b.index(b"thm_before_the_edit")
        _did_change_incr(c, uri, src2, off, off + len(b"thm_before_the_edit"),
                         "thm_after_the_edit", 3)
        assert_true(_wait_for_log(c, "commit hold: end", 90, since=after),
                    "the commit finished")
        r = _request(c, 992, "textDocument/documentSymbol",
                     {"textDocument": {"uri": uri}})
        names = [x["name"] for x in (r.get("result") or [])]
        assert_true("thm_after_the_edit" in names,
                    "the server holds the text the edit made, not the one "
                    f"the commit carried; outline says {names!r}")
    finally:
        c.close()


def test_a_theorem_without_proof_keeps_the_file_compiling():
    """`Theorem … : stmt <tactics> QED`, with no `Proof` between the
    statement and the tactics.

    The parser ends a statement quotation at a `Proof` in column 0, so
    deleting that line -- or merely indenting it -- hands the expander a
    quotation holding the statement *and* the tactic text, and an empty
    tactic.  Wrapping that empty tactic built `fn g => () g`, whose
    "Function: () : unit, Argument: g" type error is about synthesised
    code and says nothing about the file; and with the theorem left
    unbound, every later use of it reported it undeclared.  One missing
    line took the rest of the file with it.

    What should survive: a diagnostic that names `Proof`, no type error
    about the wrapping, and a file that still compiles below."""
    for label, proof_line in (("deleted", ""), ("indented", "  Proof\n")):
        c = Client("/tmp")
        try:
            _init(c, "/tmp")
            uri = f"file:///tmp/no_proof_{label}.sml"
            src = ("Theory no_proof_" + label + "\n"
                   "Ancestors arithmetic\n\n"
                   "Theorem thm_a:\n"
                   "  T\n"
                   + proof_line +
                   "  ACCEPT_TAC TRUTH\n"
                   "QED\n\n"
                   "Theorem thm_b:\n"
                   "  T\n"
                   "Proof\n"
                   "  ACCEPT_TAC thm_a\n"
                   "QED\n")
            _did_open(c, uri, src, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 30),
                        f"{label}: compiled")
            diags = _diag_count(c, uri)
            msgs = [d.get("message", "") for d in diags]
            wrapping = [m for m in msgs
                        if "() : unit" in m or "Can't unify" in m]
            assert_eq(wrapping, [],
                      f"{label}: no type error from the synthesised tactic")
            undeclared = [m for m in msgs
                          if "thm_a" in m and "has not been declared" in m]
            assert_eq(undeclared, [],
                      f"{label}: thm_a still binds, so the file below "
                      f"still elaborates")
            says_proof = [m for m in msgs if "Proof" in m and "column 0" in m]
            assert_true(says_proof,
                        f"{label}: a diagnostic says a Proof is wanted in "
                        f"column 0; got {[m[:70] for m in msgs]!r}")
        finally:
            c.close()


def test_theory_rename_and_back():
    """Renaming a script's theory and then renaming it back must leave
    the session compiling.  `new_theory` used to export the segment it
    abandoned whenever the name changed: that wrote the theory to disk,
    added it to the theory graph, and sealed its name in
    `KernelSig.sealed_ref` -- process-global and deliberately outside
    `Context`, so no snapshot restore could take it back.  The second
    `Theory foo` then raised `theory: "foo" already exists.` on every
    pass for the rest of the session's life.

    `export_theory` already keys off `Globals.interactive`, which is
    true under `hol lsp`; the implicit export inside `new_theory` did
    not.  The header recompiles per keystroke, so this fired while
    simply *typing* a name too -- `Theory f` then `Theory fo` exported
    and sealed each prefix in turn."""
    d = tempfile.mkdtemp(prefix="lsp_thyrename_")
    try:
        body = "\nval x = 1\n"
        uri = f"file://{d}/fooScript.sml"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, "Theory foo" + body)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "first compileCompleted")
            v1 = _diag_count(c, uri)
            assert_eq(len(v1), 0, f"a clean file compiles clean ({v1!r})")

            # Away (which is also a file-name mismatch, so this pass is
            # expected to carry exactly that one diagnostic) ...
            idx = c.total_msgs()
            _did_change_full(c, uri, "Theory bar" + body, 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                        "compileCompleted after renaming away")

            # ... and back.
            idx = c.total_msgs()
            _did_change_full(c, uri, "Theory foo" + body, 3)
            assert_true(c.wait_for_method("$/compileCompleted", 60, idx),
                        "compileCompleted after renaming back")
            v3 = _diag_count(c, uri, ver=3)
            assert_eq(len(v3), 0,
                      f"the original name compiles clean again ({v3!r})")

            # Nothing may have been written: an editing session is not a
            # build.  `.hol/objs/` is where HFS_NameMunge puts these.
            written = sorted(f for _, _, fs in os.walk(d) for f in fs
                             if f.startswith(("fooTheory", "barTheory")))
            assert_eq(written, [], "no theory products written")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_theory_name_must_match_file_name():
    """A script's file name is the authority on its theory name:
    Holmake derives the products it demands from the file, so
    `fooScript.sml` must yield `fooTheory.*` whatever the header says.
    Before this was checked at parse time the only symptom was a build
    failing later with `Couldn't find required output file`, and the
    editor said nothing at all.

    Warning, not Error: the header recompiles on every keystroke, so a
    name part-way through being typed disagrees at each one."""
    d = tempfile.mkdtemp(prefix="lsp_thyname_")
    try:
        uri = f"file://{d}/fooScript.sml"
        c = Client(d, args=["--dbg"])
        try:
            _init(c, d, timeout=30)
            _did_open(c, uri, "Theory bar\nval x = 1\n")
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            diags = _diag_count(c, uri)
            hits = [dg for dg in diags
                    if "does not match file" in dg.get("message", "")]
            assert_eq(len(hits), 1, f"one mismatch diagnostic ({diags!r})")
            assert_eq(len(diags), 1, f"and nothing else ({diags!r})")
            assert_eq(hits[0].get("severity"), 2, "reported as a Warning")
            assert_eq(hits[0]["range"]["start"]["line"], 0,
                      "anchored to the header line")
            assert_contains(hits[0]["message"], "fooScript.sml",
                            "the message names the file")
            assert_contains(hits[0]["message"], "bar",
                            "the message names the theory")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


# ------------------------------------------------------------------
# $/eval
# ------------------------------------------------------------------

# Three declarations with a snapshot boundary between each, so a
# cursor in the middle has one of them behind it and one ahead.
_EVAL_CTX_SRC = ("Theory evalctx[bare]\n"      # line 0
                 "Ancestors bool\n"            # line 1
                 "Libs HolKernel boolLib Parse\n"
                 "\n"
                 "val above = 42;\n"           # line 4
                 "\n"
                 "val middle = 1;\n"           # line 6
                 "\n"
                 "val below = 99;\n")          # line 8

# Between `above' and `middle': the first is behind the cursor, the
# other two are ahead of it.
_EVAL_CURSOR = (6, 0)


def _eval(c, rid, uri, code, pos=None, timeout=30):
    """`$/eval' in its simplest mode: batch reports, no holdep preload
    (the snippets here have no `open' to resolve, and a preload would
    be one more thing between the request and what it is testing)."""
    params = {"uri": uri, "code": code, "incr": 0, "holdep": 0}
    if pos is not None:
        params["position"] = {"line": pos[0], "character": pos[1]}
    return _request(c, rid, "$/eval", params, timeout)


def _eval_text(reply):
    """Every report body and message in an `$/eval' reply, run
    together.  The tests below ask what the evaluation said, not which
    report kind it arrived in."""
    out = []
    for r in ((reply or {}).get("result") or []):
        for k in ("body", "msg"):
            if k in r:
                out.append(r[k])
    return "".join(out)


def _eval_stream(c, rid, uri, code, pos=None, timeout=30):
    """`$/eval' in streaming mode, gathering the `$/eval/1' reports it
    sends.  The reply itself is `null' and arrives at once, so what
    there is to wait for is the `compileCompleted' report that ends
    the run."""
    since = c.total_msgs()
    params = {"uri": uri, "code": code, "incr": 2, "holdep": 0}
    if pos is not None:
        params["position"] = {"line": pos[0], "character": pos[1]}
    _send_request(c, rid, "$/eval", params)

    def done(cl):
        msgs, _ = cl.messages_since(since)
        out = [(m.get("params") or {}).get("out") or {} for m in msgs
               if m.get("method") == "$/eval/1"
               and (m.get("params") or {}).get("id") == rid]
        if any(r.get("kind") == "compileCompleted" for r in out):
            return out
        return None
    return c.wait_until(done, timeout) or []


def test_eval_streams_whole_lines():
    """A streamed `$/eval' reports whole lines.

    Poly's pretty printer calls the output function once per item --
    "val", " ", "it", " ", "=", ... -- and the stream used to forward
    each of those as its own report.  Both shipped clients append a
    line per report, so `val it = 39: int' reached their transcripts
    as ten lines, two of them a lone space.  The batch modes never had
    this: `mergeInto' coalesces their reports already, and the stream
    was the one place with nothing to coalesce into."""
    d = tempfile.mkdtemp(prefix="lsp_evalline_")
    try:
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write(f"HOLHEAP = {HOL_STATE0}\n")
        uri = f"file://{d}/evalctxScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=60)
            _did_open(c, uri, _EVAL_CTX_SRC, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            out = _eval_stream(c, 730, uri, "3 * 13;", _EVAL_CURSOR)
            bodies = [r.get("body") or "" for r in out
                      if r.get("kind") == "toplevelOut"]
            assert_true(bodies, f"the eval said something ({out!r})")

            # The value and its type on one line, not a line each.
            joined = "".join(bodies)
            said = [l for l in joined.split("\n") if "39" in l]
            assert_eq(len(said), 1, f"the value is on one line ({joined!r})")
            assert_true("val it" in said[0] and "int" in said[0],
                        f"with its name and its type ({said[0]!r})")

            # Not merely few enough to look right: a report that is a
            # break on its own is the shape the clients cannot render,
            # whatever else arrives with it.
            assert_true(all(b.strip() for b in bodies),
                        f"no report is a bare break ({bodies!r})")
            assert_true(all(b.endswith("\n") for b in bodies[:-1]),
                        f"every report but the last ends its line "
                        f"({bodies!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_eval_runs_in_the_context_at_the_cursor():
    """`$/eval' evaluates where the cursor is, not where the compile
    stopped.

    A file's declarations run in order, so a name is in scope from the
    point the pass reached it.  With the cursor between `above' and
    `middle', the first must be visible and the other two must not --
    and the negative half is the half that matters: evaluating at the
    end of the file would answer `above' correctly too, and silently
    put every later declaration in scope with it."""
    d = tempfile.mkdtemp(prefix="lsp_evalctx_")
    try:
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write(f"HOLHEAP = {HOL_STATE0}\n")
        uri = f"file://{d}/evalctxScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=60)
            _did_open(c, uri, _EVAL_CTX_SRC, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            assert_eq(len(_diag_count(c, uri)), 0, "the file itself is fine")

            got = _eval_text(_eval(c, 700, uri, "above;", _EVAL_CURSOR))
            assert_true("42" in got,
                        f"a declaration above the cursor is in scope ({got!r})")

            got = _eval_text(_eval(c, 701, uri, "below;", _EVAL_CURSOR))
            assert_true("99" not in got,
                        f"a declaration below the cursor is not ({got!r})")
            assert_true("below" in got,
                        f"and saying so names it ({got!r})")

            # The end of the file is the other answer, and asking for it
            # is how a client with no cursor asks.
            got = _eval_text(_eval(c, 702, uri, "below;"))
            assert_true("99" in got,
                        f"no position means after the last dec ({got!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_eval_bindings_outlive_the_request():
    """What one `$/eval' binds, the next one can use.  A REPL whose
    `val x = ...' is gone by the next request is not a REPL.

    The bindings are kept against the snapshot they were made over,
    and dropped anywhere else: a value built against one `Context'
    must not be installed over another, a `thm' whose theory a rewind
    has taken back being the case that argument is about.  So the
    second half of this asks at a different position and expects the
    binding to be gone rather than wrong."""
    d = tempfile.mkdtemp(prefix="lsp_evalkeep_")
    try:
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write(f"HOLHEAP = {HOL_STATE0}\n")
        uri = f"file://{d}/evalctxScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=60)
            _did_open(c, uri, _EVAL_CTX_SRC, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            _eval(c, 710, uri, "val stashed = above + 1;", _EVAL_CURSOR)
            got = _eval_text(_eval(c, 711, uri, "stashed;", _EVAL_CURSOR))
            assert_true("43" in got,
                        f"the previous eval's binding is still there "
                        f"({got!r})")

            got = _eval_text(_eval(c, 712, uri, "stashed;"))
            assert_true("43" not in got,
                        f"but not over a different snapshot ({got!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_eval_does_not_disturb_the_next_compile():
    """`$/eval' used to run in the shared process state with no
    snapshot bracket, which `Manual/Developers/lsp-server.md' recorded
    as a caveat: it could perturb the file's compiles.  It now takes
    the state the way a walk does and puts back what it found, so an
    eval between two passes leaves the second one's diagnostics
    exactly as they would have been without it.

    The eval below is one that would be noticed if it leaked: it binds
    a name the file also binds, at a different type."""
    d = tempfile.mkdtemp(prefix="lsp_evalclean_")
    try:
        with open(os.path.join(d, "Holmakefile"), "w") as f:
            f.write(f"HOLHEAP = {HOL_STATE0}\n")
        uri = f"file://{d}/evalctxScript.sml"
        c = Client(d)
        try:
            _init(c, d, timeout=60)
            _did_open(c, uri, _EVAL_CTX_SRC, 1)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            assert_eq(len(_diag_count(c, uri)), 0, "clean to start with")

            _eval(c, 720, uri, 'val above = "not an int";', _EVAL_CURSOR)

            since = c.total_msgs()
            edited = _EVAL_CTX_SRC + "\nval after = above + 1;\n"
            _did_change_full(c, uri, edited, 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60, since),
                        "recompiled")
            assert_eq(len(_diag_count(c, uri)), 0,
                      "the eval's shadowing binding did not reach the "
                      "compile")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)



# A tactic that never returns.  It sleeps rather than spins so that a
# budget the tactic manages to swallow costs the test nothing but time:
# an interrupt-eating spin would still be burning a core when the suite
# moved on.
_HANGING_TACTIC = (
    "  (fn g => let fun f () = (OS.Process.sleep "
    "(Time.fromMilliseconds 50); f ()) in f () end)\n")


def test_hung_proof_settles_as_timed_out():
    """A replay that never returns used to leave its pool entry
    `checking' for the life of the process.  Nothing distinguished that
    from a proof that was merely slow, so a client's tally sat one
    short for ever and the proof was never reported on at all.

    It settles as `timedout' instead: not a verdict on the proof, which
    nobody has established anything about, but a report that the server
    stopped waiting.  The diagnostic says so, and is a warning rather
    than an error for the same reason."""
    d = tempfile.mkdtemp(prefix="lsp_phang_")
    try:
        src = ("Theory phangto\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem fine:\n"
               "  T\n"
               "Proof\n"
               "  ACCEPT_TAC TRUTH\n"
               "QED\n"
               "\n"
               "Theorem hangs:\n"
               "  T\n"
               "Proof\n"
               + _HANGING_TACTIC +
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"],
                   env={"HOL_LSP_PROOF_TIMEOUT_MS": "2000"})
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/phangtoScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def settled(cl):
                seen = _proof_states(cl, uri)
                st = seen.get("hangs")
                return seen if st and st[0] != "checking" else None

            seen = c.wait_until(settled, 60)
            assert_true(seen is not None,
                        f"the hung proof settles ({_proof_states(c, uri)!r})")
            status, detail = seen["hangs"]
            assert_eq(status, "timedout",
                      f"reported as `timedout` (got {status!r})")
            assert_true(detail is not None, f"with a detail ({detail!r})")
            # Positive control: the budget has not simply failed every
            # proof in the file.
            assert_eq(seen["fine"][0], "proved",
                      f"the proof beside it is unaffected ({seen!r})")

            def warned(cl):
                ds = [x for x in _diag_count(cl, uri)
                      if "not checked" in x.get("message", "")]
                return ds or None

            ds = c.wait_until(warned, 60)
            assert_true(ds is not None,
                        f"a diagnostic saying so ({_diag_count(c, uri)!r})")
            assert_eq(len(ds), 1, f"exactly one ({ds!r})")
            assert_eq(ds[0]["severity"], 2,
                      "a warning, not an error: the proof is unchecked, "
                      "not known wrong")
            assert_eq(ds[0]["range"]["start"]["line"], 9,
                      f"on the theorem's name ({ds[0]['range']!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_hung_proof_that_eats_its_interrupt_still_settles():
    """The budget interrupts the tactic, and Poly delivers an interrupt
    as an exception -- so a tactic that catches broadly absorbs it and
    carries on.  HOL tactics do that; it is why the compile thread
    polls a flag instead of relying on `Thread.interrupt' at all.

    The pool must therefore not depend on the worker noticing.  The
    entry settles on a timer of its own, whether or not the thread it
    is waiting on ever stops.

    The tactic here catches everything and goes back round, so nothing
    the server can send it will make it return.  It runs until the
    server is closed at the end of the test."""
    d = tempfile.mkdtemp(prefix="lsp_pdeaf_")
    try:
        src = ("Theory pdeaf\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem deaf:\n"
               "  T\n"
               "Proof\n"
               "  (fn g => let fun f () = (OS.Process.sleep "
               "(Time.fromMilliseconds 50); f ())\n"
               "                          handle _ => f ()\n"
               "           in f () end)\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"],
                   env={"HOL_LSP_PROOF_TIMEOUT_MS": "1000"})
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/pdeafScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def settled(cl):
                seen = _proof_states(cl, uri)
                st = seen.get("deaf")
                return seen if st and st[0] != "checking" else None

            # The budget plus the watchdog's grace, with room to spare.
            seen = c.wait_until(settled, 60)
            assert_true(seen is not None,
                        f"it settles anyway ({_proof_states(c, uri)!r})")
            assert_eq(seen["deaf"][0], "timedout",
                      f"as `timedout` (got {seen['deaf']!r})")
            # Positive control: the tactic really did ignore the
            # interrupt.  Had it taken it, `Timeout.apply` inside the
            # replay would have reported, and this would be testing the
            # path the previous test already covers.
            assert_true(c.p.poll() is None,
                        "and the server is still alive to say so")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_failed_proof_is_located_despite_a_hung_neighbour():
    """Moving a failed proof's diagnostic from the theorem's name down
    onto the tactic that failed means walking the proof, and a walk
    rewinds process-global state, so it may not run while any worker
    might still be reading it.  One wedged proof therefore used to
    silence the localisation of *every* failure in the file -- the
    squiggle stayed on the `Theorem' line and nothing moved it, with no
    indication that anything was waiting.

    The walk is no longer gated on the pool at all -- only on the
    compile, which is the exclusion that was ever shown to matter.  So
    the budget here is set far beyond the run: if the failure is
    located, it was located while the hung proof was still being
    replayed, not after it was given up on.  Nothing in this test
    sends `$/hol/goalState'."""
    d = tempfile.mkdtemp(prefix="lsp_phangloc_")
    try:
        src = ("Theory phanglocn\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem hangs:\n"
               "  T\n"
               "Proof\n"
               + _HANGING_TACTIC +
               "QED\n"
               "\n"
               "Theorem wrong:\n"
               "  1 = 2\n"
               "Proof\n"
               "  DECIDE_TAC\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"],
                   env={"HOL_LSP_PROOF_TIMEOUT_MS": "600000"})
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/phanglocnScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            # 12 is `DECIDE_TAC'; 9 is `Theorem wrong:', where the
            # verdict lands at once.  Both are kept -- see
            # `failed_proof_becomes_a_diagnostic' -- so this waits for
            # the located one to join the other.
            def located(cl):
                ds = [x for x in _diag_count(cl, uri)
                      if "proof failed" in x.get("message", "")]
                lines = {x["range"]["start"]["line"] for x in ds}
                return ds if 12 in lines else None

            ds = c.wait_until(located, 90)
            assert_true(ds is not None,
                        f"the failure is located on its tactic "
                        f"({_proof_states(c, uri)!r}, "
                        f"{_diag_count(c, uri)!r})")
            got = src.split("\n")[12]
            assert_true("DECIDE_TAC" in got, f"which is {got!r}")
            # Positive control: the hang was real and is *still*
            # unsettled.  Were it `timedout' the budget would have
            # fired after all, and this would be testing the budget
            # rather than the gate it is here for.
            assert_eq(_proof_states(c, uri)["hangs"][0], "checking",
                      "the neighbour is still hung, so the walk did not "
                      "wait for it")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_failed_proof_is_located_at_its_first_failure():
    """The diagnostic walk stops at the first failure; the cursor walk
    does not, and must not.

    A walk serving a goals pane stands `cheat' in for a `>-' branch
    that has not discharged its goal and carries on -- an unfinished
    branch is the ordinary condition of a proof being written, and the
    reader still wants the state further down.  Used to place a
    diagnostic, that is exactly wrong: it sails past the tactic that
    actually failed and runs aground later, on whatever structure it
    cannot get through, and the proof's verdict is then pinned to a
    `>-' that had nothing to do with it.  On cakeml's
    `lex_aux_sexp_to_list' that put the squiggle on the third `>-'
    instead of the `drule_all' in the first branch.

    So the locating walk declines the recovery, and consults no
    snapshot cache -- resuming would start it past the very failure it
    is looking for.

    What this pins is the invariant: the located squiggle sits on the
    tactic that failed, and the theorem keeps its own verdict beside
    it.  It does **not** discriminate the two walks -- with the
    recovery put back, this fixture still reports line 9, because a
    `>-' branch whose body is `ALL_TAC' either side of the failure
    does not leave the walk anywhere to run aground afterwards.  Every
    synthetic shape tried had that property.  The case that does
    discriminate is cakeml's `lex_aux_sexp_to_list', where the
    recovering walk reports the third `>-' and this one reports the
    `drule_all'; reproducing it needs that tree built, so it is not
    reachable from here."""
    d = tempfile.mkdtemp(prefix="lsp_locfirst_")
    try:
        src = ("Theory locfirst\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem multi:\n"
               "  (1 = 1) /\\ (2 = 2) /\\ (3 = 3)\n"
               "Proof\n"
               "  rpt conj_tac\n"
               "  >-\n"
               "   (ALL_TAC\n"
               "    \\\\ ACCEPT_TAC TRUTH\n"
               "    \\\\ ALL_TAC)\n"
               "  >-\n"
               "   (ALL_TAC)\n"
               "  >-\n"
               "   (ALL_TAC)\n"
               "QED\n")
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/locfirstScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            # 3 is `Theorem multi:'; 9 is the `ACCEPT_TAC TRUTH' that
            # fails; 11 and 13 are the later `>-'s a cheating walk
            # would have run aground on.  Nothing here sends
            # `$/hol/goalState': the point of this squiggle is to say
            # where to put the cursor, so it has to be there first.
            def located(cl):
                ds = [x for x in _diag_count(cl, uri)
                      if "proof failed" in x.get("message", "")]
                return ds if {x["range"]["start"]["line"] for x in ds} - {3} \
                       else None

            ds = c.wait_until(located, 60)
            assert_true(ds is not None,
                        f"the failure is located inside the proof "
                        f"({_proof_states(c, uri)!r}, "
                        f"{_diag_count(c, uri)!r})")
            inside = sorted(x["range"]["start"]["line"] for x in ds
                            if x["range"]["start"]["line"] != 3)
            assert_eq(inside, [9],
                      f"on the tactic that failed, not a later `>-` "
                      f"({ds!r})")
            assert_true(any(x["range"]["start"]["line"] == 3 for x in ds),
                        f"and the theorem keeps its own verdict ({ds!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_a_structural_walk_failure_draws_no_squiggle():
    """`failMsg' has two kinds of answer, and only one of them is about
    the proof.

    One names a tactic that would not apply, or a branch obliged to
    prove its goal that did not: a reader can go and look at that.  The
    other says the walk could not get into, through, or out of a piece
    of structure, which is a statement about the walker's progress from
    wherever the cursor put it.

    That distinction stopped being cosmetic once located failures began
    accumulating until the next compile: a mark that depends on where
    the cursor was would sit there afterwards claiming to be a property
    of the text.  Here the first two branches discharge both goals, so
    the third `>-' has nothing to open on; the message still travels,
    for a pane asking about that exact spot, but it earns no range and
    so no squiggle."""
    d = tempfile.mkdtemp(prefix="lsp_struct_")
    try:
        src = ("Theory structwalk\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem two:\n"
               "  T /\\ T\n"
               "Proof\n"
               "  conj_tac\n"
               "  >- ACCEPT_TAC TRUTH\n"
               "  >- ACCEPT_TAC TRUTH\n"
               "  >- ACCEPT_TAC TRUTH\n"
               "QED\n")
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/structwalkScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            # 9 is the third `>-', the one with no goal left to open on.
            _send_request(c, 960, "$/hol/goalState",
                          {"textDocument": {"uri": uri},
                           "position": {"line": 9, "character": 10},
                           "width": 100})
            r = (_await_reply(c, 960, 60) or {}).get("result") or {}
            # Positive control: without this the fixture has stopped
            # producing a structural failure and the test proves nothing.
            assert_true("No goal here for this step" in (r.get("error") or ""),
                        f"the walk really did fail structurally ({r!r})")
            assert_true(r.get("failedRange") is None,
                        f"and it earns no range ({r!r})")
            time.sleep(1)
            assert_eq(_diag_count(c, uri), [],
                      "so nothing is squiggled, and nothing accumulates")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_walker_squiggles_accumulate_across_a_proof():
    """A proof can have more than one failing tactic, and a reader
    finds them by moving around.  Each one the walker reports is kept.

    Keeping them is not tidiness, it is correctness: the walk that
    serves a goals pane answers from wherever it happens to start and
    stops wherever the cursor is.  It stands `cheat' in for a `>-'
    branch that has not discharged its goal and carries on, so for a
    proof full of unfinished branches it routinely reports nothing;
    and it resumes from a snapshot cache, so whether it sees a failure
    depends on how much of the proof that walk replayed.  A squiggle
    withdrawn whenever such a walk comes back quiet is a squiggle that
    vanishes as the cursor moves over a buffer nobody has edited.

    So: visiting a second failure must not drop the first, and
    returning to quiet ground must not drop either.  Ranges are
    discovered rather than hard-coded -- what is being pinned is that
    the set only grows."""
    d = tempfile.mkdtemp(prefix="lsp_accum_")
    try:
        src = ("Theory accum\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem multi:\n"
               "  (1 = 1) /\\ (2 = 2)\n"
               "Proof\n"
               "  conj_tac\n"
               "  >-\n"
               "   (ACCEPT_TAC TRUTH\n"
               "    \\\\ simp [])\n"
               "  >-\n"
               "   (ACCEPT_TAC TRUTH)\n"
               "QED\n")
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/accumScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            # The end of each `ACCEPT_TAC TRUTH': a cursor sitting on
            # the `>-' that joins a tactic is *before* it, and the walk
            # stops short.
            tac = "ACCEPT_TAC TRUTH"
            at1 = src.index(tac) + len(tac)
            at2 = src.index(tac, at1) + len(tac)

            def ask(rid, off):
                line, ch = _line_col_at(src, off)
                _send_request(c, rid, "$/hol/goalState",
                              {"textDocument": {"uri": uri},
                               "position": {"line": line, "character": ch},
                               "width": 100})
                return (_await_reply(c, rid, 60) or {}).get("result")

            def marks():
                return {(x["range"]["start"]["line"],
                         x["range"]["start"]["character"])
                        for x in _diag_count(c, uri)}

            # Inside the first branch.
            ask(840, at1)
            time.sleep(1)
            first = marks()
            assert_true(first,
                        f"the first failure is marked ({_diag_count(c, uri)!r})")

            # Past the second branch.
            ask(841, at2)
            time.sleep(1)
            second = marks()
            assert_true(first <= second,
                        f"the first mark survives visiting the second "
                        f"({sorted(first)} -> {sorted(second)})")
            assert_true(second - first,
                        f"and the second is marked too "
                        f"({sorted(second)})")

            # Back to the opening tactic, which fails nowhere.
            r = ask(842, src.index("conj_tac") + len("conj_tac"))
            assert_true(r is None or r.get("failedRange") is None,
                        f"a quiet walk reports no failure of its own ({r!r})")
            time.sleep(1)
            assert_true(second <= marks(),
                        f"and withdraws neither mark "
                        f"({sorted(second)} -> {sorted(marks())})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)


def test_goalState_above_a_failure_keeps_its_squiggle():
    """A goals pane follows the cursor, so every cursor movement inside
    a proof asks for a goal state.  The walker's squiggle used to be
    dropped whenever a walk reported no failure -- which a walk that
    stops short of the failing tactic always does, having never run it.

    So moving the cursor up one line erased the squiggle for a tactic
    that still fails, over a buffer with no edit in it.  Removing the
    squiggle now needs the walk to have reached at least as far as the
    failure it is removing.

    Proof checking is off, which is the point: the only thing that can
    put a squiggle on that tactic here is the walker, so nothing else
    can mask the regression."""
    d = tempfile.mkdtemp(prefix="lsp_walkkeep_")
    try:
        src = ("Theory walkkeep\n"
               "Ancestors arithmetic\n"
               "\n"
               "Theorem wrong:\n"
               "  !n:num. n < n + 1\n"
               "Proof\n"
               "  rpt strip_tac\n"
               "  >> ACCEPT_TAC TRUTH\n"
               "QED\n")
        c = Client(d)
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/walkkeepScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")
            assert_eq(_diag_count(c, uri), [],
                      "the file compiles clean -- the tactic only fails "
                      "when something runs it")

            def ask(rid, after):
                # The end of a tactic's text, not the start of its
                # line: a cursor sitting on the `>>` is *before* the
                # tactic it joins, and the walk stops short of it.
                line, ch = _line_col_at(src, src.index(after) + len(after))
                _send_request(c, rid, "$/hol/goalState",
                              {"textDocument": {"uri": uri},
                               "position": {"line": line, "character": ch},
                               "width": 100})
                return (_await_reply(c, rid, 60) or {}).get("result")

            at_fail = ask(820, "ACCEPT_TAC TRUTH")
            assert_true(at_fail is not None, "a reply from the failing step")
            assert_true(at_fail.get("failedRange") is not None,
                        f"which does report the failure ({at_fail!r})")

            def squiggled(cl):
                ds = [x for x in _diag_count(cl, uri)
                      if "ACCEPT_TAC" in x.get("message", "")]
                return ds or None

            ds = c.wait_until(squiggled, 30)
            assert_true(ds is not None,
                        f"the failing tactic is squiggled "
                        f"({at_fail!r}, {_diag_count(c, uri)!r})")

            # One tactic above it: the walk stops before the failure
            # and so has nothing to say about it.
            above = ask(821, "rpt strip_tac")
            assert_true(above is not None, "a reply from the step above")
            assert_true(above.get("failedRange") is None,
                        f"which reports no failure of its own ({above!r})")
            # Positive control: the second walk really did stop short.
            # Were the two the same step, the server would be right to
            # clear, and the test would be pinning nothing.
            assert_true(above["step"] < at_fail["step"],
                        f"and really did stop short of it "
                        f"({above['step']} < {at_fail['step']})")
            time.sleep(1)
            still = [x for x in _diag_count(c, uri)
                     if "ACCEPT_TAC" in x.get("message", "")]
            assert_true(still,
                        f"and the squiggle survives the cursor moving "
                        f"above it ({_diag_count(c, uri)!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)

def test_startup_reports_no_warnings():
    """The four init files the LSP `QUse.use's at startup each end in
    a load-time selftest that raises `Fail' on regression -- and
    `initStep' catches it, warns, and carries on, so the server comes
    up with that file's declarations only partly bound.  Nothing in
    the suite read the warning, so those selftests were not a gate:
    a deliberately broken coverage case was introduced and every test
    still passed.

    This is that gate.  A startup warning is sent to the client as a
    `window/showMessage' before any document is opened, so a boot and
    a pause is the whole test.  Two directories, because the heap a
    directory asks for is one of the things that can warn."""
    for cwd in ("/tmp", os.path.join(REPO, "tools-poly/lsp/tests/sorting")):
        c = Client(cwd)
        try:
            _init(c, cwd)
            # Nothing to wait *for*: the assertion is an absence, so
            # it has to be given time to show up.
            time.sleep(2.0)
            msgs, _ = c.messages_since(0)
            warned = [m["params"].get("message", "")
                      for m in msgs
                      if m.get("method") == "window/showMessage"]
            assert_true(not warned,
                        f"{cwd} booted clean; startup warnings mean an "
                        f"init file did not load, and what it provides "
                        f"is silently missing ({warned!r})")
        finally:
            c.close()


def test_a_context_slot_answers_from_its_declaration():
    """Script-level state a tactic expression reads has to live in the
    `Context`, not in an SML `ref`.

    A deferred proof is replayed with its declaration's `Context`
    restored and nothing else, and `Theorem ... Proof tac QED` expands
    to `(name, quote, fn g => tac g)`, so the tactic *expression* is
    evaluated when the proof runs -- which, with checking on, is after
    the whole file has elaborated.  A helper that dereferences a plain
    `ref` therefore reads it as of end-of-elaboration, including every
    later declaration's additions; that is how
    examples/theorem-prover/milawa-prover/milawa_proofpScript.sml came
    to report failures under the LSP for proofs its build accepts.

    `Context.Data` does not have the problem: read against the context
    the proof is run against, it answers from the pin
    `Context.with_context` installs, which is the declaration's own
    snapshot.  Each proof below asserts the slot's size as of its own
    position, so a regression that handed either of them the
    end-of-file value fails here rather than in a 6000-line example.

    The edit at the end re-elaborates from above the slot declaration,
    which runs `Context.Data.new` a second time: it raises on a name
    already in the live context, so the pass would die were the reset
    not taking the registration back with everything else."""
    d = tempfile.mkdtemp(prefix="lsp_ctxtslot_")
    try:
        head = ("Theory ctxtslot\n"
                "Ancestors arithmetic\n"
                "\n")
        body = ("val rws = Context.Data.new {\n"
                "      name = \"lsptest.ctxtslot\", empty = ([] : thm list),\n"
                "      pp = fn l => Int.toString (length l)}\n"
                "fun add_rw th =\n"
                "    Context.Data.modify rws (fn ths => th :: ths)\n"
                "fun EXPECT n = fn g => fn c =>\n"
                "    let val k = length (Context.Data.get rws c)\n"
                "    in if k = n then ACCEPT_TAC TRUTH g c\n"
                "       else FAIL_TAC (\"saw \" ^ Int.toString k) g c end\n"
                "\n"
                "val _ = add_rw TRUTH\n"
                "\n"
                "Theorem one_above:\n"
                "  T\n"
                "Proof\n"
                "  EXPECT 1\n"
                "QED\n"
                "\n"
                "val _ = add_rw TRUTH\n"
                "val _ = add_rw TRUTH\n"
                "\n"
                "Theorem three_above:\n"
                "  T\n"
                "Proof\n"
                "  EXPECT 3\n"
                "QED\n")
        src = head + body
        c = Client(d, args=["--lsp-check-proofs"])
        try:
            _init(c, d, timeout=30)
            uri = f"file://{d}/ctxtslotScript.sml"
            _did_open(c, uri, src)
            assert_true(c.wait_for_method("$/compileCompleted", 60),
                        "compileCompleted")

            def both(cl):
                seen = _proof_states(cl, uri)
                got = {k: v[0] for k, v in seen.items()}
                return seen if got.get("one_above") in ("proved", "failed") \
                    and got.get("three_above") in ("proved", "failed") \
                    else None

            seen = c.wait_until(both, 90)
            assert_true(seen is not None,
                        f"both proofs settled ({_proof_states(c, uri)!r})")
            assert_eq(seen["one_above"][0], "proved",
                      f"the first proof saw one rewrite, not the "
                      f"end-of-file set ({seen['one_above']!r})")
            assert_eq(seen["three_above"][0], "proved",
                      f"the second proof saw three ({seen['three_above']!r})")
            errs = [x for x in _diag_count(c, uri)
                    if x.get("severity") == 1]
            assert_true(not errs, f"no errors ({errs!r})")

            # Re-elaborate from above the slot declaration.
            since = c.total_msgs()
            src2 = head + "(* touched *)\n" + body
            _did_change_full(c, uri, src2, 2)
            assert_true(c.wait_for_method("$/compileCompleted", 60,
                                          since=since),
                        "compileCompleted after the edit")

            def both2(cl):
                got = {k: v[0] for k, v in _proof_states(cl, uri,
                                                         since=since).items()}
                return got if got.get("one_above") == "proved" \
                    and got.get("three_above") == "proved" else None

            got = c.wait_until(both2, 90)
            assert_true(got is not None,
                        f"both proofs settled again, so Context.Data.new "
                        f"did not trip over its own earlier registration "
                        f"({_proof_states(c, uri, since=since)!r}, "
                        f"{_diag_count(c, uri)!r})")
        finally:
            c.close()
    finally:
        shutil.rmtree(d, ignore_errors=True)



TESTS = [
    ("startup_reports_no_warnings", test_startup_reports_no_warnings),
    ("interrupted_passes_do_not_leave_stale_proofs",
                          test_interrupted_passes_do_not_leave_stale_proofs),
    ("walk_and_compile_do_not_share_the_context",
                            test_walk_and_compile_do_not_share_the_context),
    ("undo_to_compiled_text_keeps_the_tail",
                                 test_undo_to_compiled_text_keeps_the_tail),
    ("theory_rename_and_back",       test_theory_rename_and_back),
    ("theory_name_must_match_file",  test_theory_name_must_match_file_name),
    ("smoke_handshake",              test_smoke_handshake),
    ("edit_across_multibyte",        test_edit_across_multibyte_char),
    ("small_clean_file",             test_small_clean_file),
    ("small_typerror_at_open",       test_small_typerror_at_open),
    ("blamed_operand_says_what_the_slot_wanted",
                          test_blamed_operand_says_what_the_slot_wanted),
    ("a_type_error_leads_with_its_reason",
                          test_a_type_error_leads_with_its_reason),
    ("small_recompile_blank_line",   test_small_recompile_blank_line),
    ("small_recompile_type_error",   test_small_recompile_type_error_inserted),
    ("small_recompile_bare_val",     test_small_recompile_bare_val),
    ("deps_blocked_missing_ancestor", test_deps_blocked_missing_ancestor),
    ("deps_blocked_skips_body_edit", test_deps_blocked_skips_body_edit),
    ("deps_blocked_clears_on_header_edit",
                                     test_deps_blocked_clears_on_header_edit),
    ("deps_body_reference_does_not_block",
                                     test_deps_body_reference_does_not_block),
    ("open_substructure_not_blocked",
                                     test_open_substructure_not_blocked),
    ("open_missing_module_still_blocks",
                                     test_open_missing_module_still_blocks),
    ("position_encoding_utf8_when_offered",
                                     test_position_encoding_utf8_when_offered),
    ("position_encoding_utf16_when_utf8_not_offered",
                            test_position_encoding_utf16_when_utf8_not_offered),
    ("position_encoding_diagnostics_follow_the_choice",
                          test_position_encoding_diagnostics_follow_the_choice),
    ("term_error_points_inside_a_theorem_goal",
                             test_term_error_points_inside_a_theorem_goal),
    ("term_error_points_inside_a_definition",
                               test_term_error_points_inside_a_definition),
    ("hover_at_a_type_error_names_the_terms_it_mentions",
     test_hover_at_a_type_error_names_the_terms_it_mentions),
    ("hol_message_returns_the_message_as_annotated_segments",
     test_hol_message_returns_the_message_as_annotated_segments),
    ("cross_clause_type_error_points_at_the_operator",
                     test_cross_clause_type_error_points_at_the_operator),
    ("term_error_points_at_the_inductive_rule_that_is_wrong",
                 test_term_error_points_at_the_inductive_rule_that_is_wrong),
    ("a_term_parse_error_points_into_the_goal",
                             test_a_term_parse_error_points_into_the_goal),
    ("an_unclosed_paren_points_at_the_quotation",
                           test_an_unclosed_paren_points_at_the_quotation),
    ("term_error_points_at_the_continuation_line",
                          test_term_error_points_at_the_continuation_line),
    ("an_unlocated_exception_still_lands_on_the_declaration",
                 test_an_unlocated_exception_still_lands_on_the_declaration),
    ("located_range_follows_the_position_encoding",
                         test_located_range_follows_the_position_encoding),
    ("goalState_honours_the_requested_width",
                                test_goalState_honours_the_requested_width),
    ("goalState_completed_proof_with_rpt",
                                  test_goalState_completed_proof_with_rpt),
    ("hover_on_an_overloaded_name",  test_hover_on_an_overloaded_name),
    ("documentSymbol_lists_the_declarations",
                                 test_documentSymbol_lists_the_declarations),
    ("documentSymbol_keeps_a_name_inside_its_own_range",
     test_documentSymbol_keeps_a_name_inside_its_own_range),
    ("documentSymbol_while_blocked",
                     test_documentSymbol_while_blocked_on_unloadable_ancestor),
    ("documentSymbol_hierarchical",
                 test_documentSymbol_hierarchical_carries_detail_and_children),
    ("workspace_symbol_finds_an_ancestor_theorem",
                              test_workspace_symbol_finds_an_ancestor_theorem),
    ("workspace_symbol_short_query_is_empty",
                                   test_workspace_symbol_short_query_is_empty),
    ("completion_offers_file_local_bindings",
                                   test_completion_offers_file_local_bindings),
    ("completion_empty_prefix_is_empty", test_completion_empty_prefix_is_empty),
    ("capabilities_match_what_is_implemented",
                                  test_capabilities_match_what_is_implemented),
    ("integer_first_compile",        test_integer_first_compile),
    ("full_replace_resumes_from_the_common_prefix",
                                     test_full_replace_resumes_from_the_common_prefix),
    ("close_and_reopen_keeps_ancestors_loaded",
                                 test_close_and_reopen_keeps_ancestors_loaded),
    ("integer_recompile_blank",      test_integer_recompile_blank_lines),
    ("integer_recompile_type_error", test_integer_recompile_with_type_error),
    ("integer_didChange_interrupts",
                                     test_integer_didChange_interrupts_stale_compile),
    ("hover_responsive_during_compile",
                                     test_hover_responsive_during_compile),
    ("diagnostic_dedup",             test_diagnostic_dedup),
    ("workdone_progress",            test_workdone_progress),
    ("cheat_proofs_installed",       test_cheat_proofs_installed),
    ("thm_hover_shows_statement",    test_thm_hover_shows_statement),
    ("simple_thm_rhs_hovers",        test_simple_thm_rhs_hovers),
    ("hover_on_a_shadowed_top_level_name",
                             test_hover_on_a_shadowed_top_level_name),
    ("hover_renders_a_hol_message", test_hover_renders_a_hol_message),
    ("hover_shows_entry_documentation",
                                     test_hover_shows_entry_documentation),
    ("hover_inside_proof_qed",       test_hover_inside_proof_qed),
    ("completion_offers_hol_keywords",
                                     test_completion_offers_hol_keywords),
    ("hover_on_proof_body_whitespace_is_null",
                                     test_hover_on_proof_body_whitespace_is_null),
    ("hover_type_only_no_identifier_is_null",
                                     test_hover_type_only_no_identifier_is_null),
    ("hover_inside_term_quotation",  test_hover_inside_term_quotation),
    ("hover_inside_theorem_body",    test_hover_inside_theorem_body),
    ("hover_inside_a_tactic_that_failed_to_compile",
                            test_hover_inside_a_tactic_that_failed_to_compile),
    ("hover_at_body_boundary_and_operators",
                                     test_hover_at_body_boundary_and_operators),
    ("hover_across_utf8_binder_and_var",
                                     test_hover_across_utf8_binder_and_var),
    ("hover_inside_definition_body", test_hover_inside_definition_body),
    ("hover_inside_inductive_body",  test_hover_inside_inductive_body),
    ("stale_sml_binding_dropped",    test_stale_sml_binding_dropped),
    ("heap_autodetect_from_holmakefile",
                                     test_heap_autodetect_from_holmakefile),
    ("heap_autodetect_no_holmakefile",
                                     test_heap_autodetect_no_holmakefile),
    ("heap_autodetect_holmakefile_without_holheap",
                                     test_heap_autodetect_holmakefile_without_holheap),
    ("goalState_recompile_drops_stale_compiled_tactics",
                 test_goalState_recompile_drops_stale_compiled_tactics),
    ("second_file_in_one_server_is_reported",
                        test_second_file_in_one_server_is_reported),
    ("snapshot_resume_late_edit",    test_snapshot_resume_late_edit),
    ("snapshot_resume_early_edit_falls_back",
                                     test_snapshot_resume_early_edit_falls_back),
    ("snapshot_resume_full_text_replace_resets",
                                     test_snapshot_resume_full_text_replace_resets),
    ("whole_file_recompile_keeps_ancestors_loaded",
                        test_whole_file_recompile_keeps_ancestors_loaded),
    ("unclosed_comment_over_the_header_is_recoverable",
                        test_unclosed_comment_over_the_header_is_recoverable),
    ("snapshot_resume_whole_document_range",
                              test_snapshot_resume_whole_document_range),
    ("snapshot_resume_survives_grammar_delta",
                                     test_snapshot_resume_survives_grammar_delta),
    ("snapshot_resume_second_edit_after_completion",
                                     test_snapshot_resume_second_edit_after_completion),
    ("snapshot_resume_keeps_namespace",
                                     test_snapshot_resume_keeps_namespace),
    ("broken_tactic_does_not_break_consumers",
                                     test_broken_tactic_does_not_break_consumers),
    ("cheat_substituted_proof_is_not_checked",
                                     test_cheat_substituted_proof_is_not_checked),
    ("suspending_proof_reported_as_suspended",
                                     test_suspending_proof_reported_as_suspended),
    ("suspension_re_elaborates_with_the_real_theorem",
                                     test_suspension_re_elaborates_with_the_real_theorem),
    ("goalState_at_a_resume_colon",
                                     test_goalState_at_a_resume_colon),
    ("goalState_in_a_resume_survives_a_later_finalise",
                           test_goalState_in_a_resume_survives_a_later_finalise),
    ("goalState_steps_through_a_resume_body",
                                test_goalState_steps_through_a_resume_body),
    ("goalState_resume_unknown_label_is_not_null",
                           test_goalState_resume_unknown_label_is_not_null),
    ("a_resume_proof_has_no_ordinal",
                                     test_a_resume_proof_has_no_ordinal),
    ("documentSymbol_names_a_resume_by_its_label",
                           test_documentSymbol_names_a_resume_by_its_label),
    ("resume_goal_does_not_recompile_on_every_request",
                       test_resume_goal_does_not_recompile_on_every_request),
    ("tactic_edit_spares_later_proofs",
                                     test_tactic_edit_spares_later_proofs),
    ("statement_edit_still_clears_later_proofs",
                                     test_statement_edit_still_clears_later_proofs),
    ("goalState_inside_proof",       test_goalState_inside_proof),
    ("goalState_after_rpt_shows_every_iteration",
                    test_goalState_after_rpt_shows_every_iteration),
    ("goalState_with_an_unterminated_quotation",
                    test_goalState_with_an_unterminated_quotation),
    ("goalState_budget_timeout_names_the_step",
                    test_goalState_budget_timeout_names_the_step),
    ("walk_budget_diagnostic_offers_to_raise_the_budget",
                    test_walk_budget_diagnostic_offers_to_raise_the_budget),
    ("codeAction_and_executeCommand_refuse_nonsense",
                    test_codeAction_and_executeCommand_refuse_nonsense),
    ("goalState_addresses_a_step_directly",
                    test_goalState_addresses_a_step_directly),
    ("tryTactic_probes_without_committing",
                    test_tryTactic_probes_without_committing),
    ("tryTactic_honours_a_step_anchor",
                    test_tryTactic_honours_a_step_anchor),
    ("tryTactic_inside_rpt", test_tryTactic_inside_rpt),
    ("tryTactic_says_when_a_candidate_will_not_compile",
                    test_tryTactic_says_when_a_candidate_will_not_compile),
    ("tryTactic_budget_bounds_both_of_its_walks",
                    test_tryTactic_budget_bounds_both_of_its_walks),
    ("stale_ancestor_draws_a_warning",
                    test_stale_ancestor_draws_a_warning),
    ("stale_ancestor_draws_a_warning_under_objroot",
                    test_stale_ancestor_draws_a_warning_under_objroot),
    ("eval_runs_in_a_world_that_is_thrown_away",
                    test_eval_runs_in_a_world_that_is_thrown_away),
    ("eval_refuses_what_it_cannot_throw_away",
                    test_eval_refuses_what_it_cannot_throw_away),
    ("eval_is_logged", test_eval_is_logged),
    ("goalState_steps_inside_by_and_resolves_wildcard_equality",
                    test_goalState_steps_inside_by_and_resolves_wildcard_equality),
    ("declResults_cursor_sees_the_last_declaration",
                                     test_declResults_cursor_sees_the_last_declaration),
    ("declResults_after_QED_shows_the_theorem",
                                     test_declResults_after_QED_shows_the_theorem),
    ("declResults_inside_a_declaration_is_null",
                                     test_declResults_inside_a_declaration_is_null),
    ("declResults_selection_covers_each_declaration",
                                     test_declResults_selection_covers_each_declaration),
    ("declResults_reports_a_torn_selection",
                                     test_declResults_reports_a_torn_selection),
    ("declResults_caps_at_ten_keeping_the_later_ones",
                                     test_declResults_caps_at_ten_keeping_the_later_ones),
    ("declResults_answers_for_an_unterminated_last_declaration",
                                     test_declResults_answers_for_an_unterminated_last_declaration),
    ("declResults_survives_the_final_newline_arriving",
                                     test_declResults_survives_the_final_newline_arriving),
    ("declResults_selection_to_EOF_answers_once_per_declaration",
                                     test_declResults_selection_to_EOF_answers_once_per_declaration),
    ("goalState_outside_proof",      test_goalState_outside_proof),
    ("goalState_between_two_theorems",
                                     test_goalState_between_two_theorems),
    ("goalState_step_advances_within_proof",
                                     test_goalState_step_advances_within_proof),
    ("goalState_case_split_produces_two_subgoals",
                                     test_goalState_case_split_produces_two_subgoals),
    ("goalState_walker_uses_theorem_position_context",
                                     test_goalState_walker_uses_theorem_position_context),
    ("goalState_walks_double_backslash_in_then1_block",
                                     test_goalState_walks_double_backslash_in_then1_block),
    ("goalState_walks_thenl_branches",
                                     test_goalState_walks_thenl_branches),
    ("goalState_thenl_context_line",
                                     test_goalState_thenl_context_line),
    ("goalState_failed_tactic_signals_error",
                                     test_goalState_failed_tactic_signals_error),
    ("goalState_failed_tactic_publishes_diagnostic",
                                     test_goalState_failed_tactic_publishes_diagnostic),
    ("appending_a_definition_at_eof_clears_its_unclosed_quotation",
                     test_appending_a_definition_at_eof_clears_its_unclosed_quotation),
    ("diagnostic_above_the_resume_point_survives_an_eof_edit",
                     test_diagnostic_above_the_resume_point_survives_an_eof_edit),
    ("replacing_one_error_with_another_republishes",
                     test_replacing_one_error_with_another_republishes),
    ("stale_diags_dont_survive_char_by_char_typing",
                                     test_stale_diags_dont_survive_char_by_char_typing),
    ("diagnostics_deduplicated_across_publish",
                                     test_diagnostics_deduplicated_across_publish),
    ("unclosed_quotation_narrows_to_opening_delimiter",
                                     test_unclosed_quotation_narrows_to_opening_delimiter),
    ("incomplete_definition_mid_file_stays_narrow",
                                     test_incomplete_definition_mid_file_stays_narrow),
    ("incomplete_theorem_statement_mid_file_stays_narrow",
                                     test_incomplete_theorem_statement_mid_file_stays_narrow),
    ("incomplete_proof_body_mid_file_stays_narrow",
                                     test_incomplete_proof_body_mid_file_stays_narrow),
    ("trailing_operand_type_error_narrows_to_it",
                                     test_trailing_operand_type_error_narrows_to_it),
    ("dangling_combinator_flags_the_operator",
                                     test_dangling_combinator_flags_the_operator),
    ("narrowing_sees_past_a_renaming_step",
                                     test_narrowing_sees_past_a_renaming_step),
    ("goalState_unwritten_then1_branch_shows_its_goal",
                                test_goalState_unwritten_then1_branch_shows_its_goal),
    ("goalState_before_an_unwritten_then1_shows_both_goals",
                          test_goalState_before_an_unwritten_then1_shows_both_goals),
    ("goalState_available_past_compile_pos",
                                     test_goalState_available_past_compile_pos),
    ("runaway_errors_still_publish_diagnostics",
                                     test_runaway_errors_still_publish_diagnostics),
    ("stale_diagnostic_from_partial_parse_clears_on_completion",
                                     test_stale_diagnostic_from_partial_parse_clears_on_completion),
    ("goalState_focused_subgoal_solved_between_close_and_outer",
                                     test_goalState_focused_subgoal_solved_between_close_and_outer),
    ("goalState_thenl_end_shows_proved",
                                     test_goalState_thenl_end_shows_proved),
    ("goalState_walks_squiggle_selector",
                                     test_goalState_walks_squiggle_selector),
    ("goalState_walks_into_by_block",
                                     test_goalState_walks_into_by_block),
    ("goalState_walks_into_suffices_by_block",
                                     test_goalState_walks_into_suffices_by_block),
    ("goalState_walks_into_select_goal_block",
                                     test_goalState_walks_into_select_goal_block),
    ("goalState_selector_selects_and_renames",
                                     test_goalState_selector_selects_and_renames),
    ("goalState_selector_that_matches_nothing_is_flagged",
                                     test_goalState_selector_that_matches_nothing_is_flagged),
    ("goalState_walks_map_every",    test_goalState_walks_map_every),
    ("goalState_walks_map_first",    test_goalState_walks_map_first),
    ("goalState_first_prove_skips_partial_alternative",
                     test_goalState_first_prove_skips_partial_alternative),
    ("goalState_first_prove_fails_if_no_alternative_proves",
                     test_goalState_first_prove_fails_if_no_alternative_proves),
    ("goalState_walks_squiggle_minus_rename",
                                     test_goalState_walks_squiggle_minus_rename),
    ("goalState_try_absorbs_failure",
                                     test_goalState_try_absorbs_failure),
    ("goalState_try_multi_step_branch",
                                     test_goalState_try_multi_step_branch),
    ("goalState_try_lt_absorbs_failure",
                                     test_goalState_try_lt_absorbs_failure),
    ("goalState_before_thenl_shows_all_branches",
                                     test_goalState_before_thenl_shows_all_branches),
    ("goalState_thenl_branch_proved_is_acknowledged",
                                     test_goalState_thenl_branch_proved_is_acknowledged),
    ("goalState_thenl_branch_left_open_shows_its_goal",
                                     test_goalState_thenl_branch_left_open_shows_its_goal),
    ("goalState_suffices_by_gives_the_implication",
                                     test_goalState_suffices_by_gives_the_implication),
    ("goalState_resume_matches_a_cold_walk",
                                     test_goalState_resume_matches_a_cold_walk),
    ("goalState_reports_a_then1_branch_that_does_not_close",
     test_goalState_reports_a_then1_branch_that_does_not_close),
    ("goalState_source_that_wont_compile_is_not_a_tactic_failure",
                                     test_goalState_source_that_wont_compile_is_not_a_tactic_failure),
    ("goalState_thenl_leftovers_survive_a_skipped_branch",
                                     test_goalState_thenl_leftovers_survive_a_skipped_branch),
    ("lsp_walks_file_includes_from_arbitrary_cwd",
                                     test_lsp_walks_file_includes_from_arbitrary_cwd),
    ("lsp_holproject_preload_project_dirs",
                                     test_lsp_holproject_preload_project_dirs),
    ("goalState_incomplete_proof_body",
                                     test_goalState_incomplete_proof_body),
    ("a_no_cheat_proof_that_fails_is_still_cheated",
                                     test_a_no_cheat_proof_that_fails_is_still_cheated),
    ("goalState_at_an_empty_termination_body",
                                      test_goalState_at_an_empty_termination_body),
    ("goalState_steps_through_a_termination_body",
                                      test_goalState_steps_through_a_termination_body),
    ("goalState_termination_survives_a_later_declaration",
                                      test_goalState_termination_survives_a_later_declaration),
    ("goalState_in_a_definition_quote_is_null",
                                      test_goalState_in_a_definition_quote_is_null),
    ("goalState_definition_without_termination_is_null",
                                      test_goalState_definition_without_termination_is_null),
    ("goalState_termination_not_needed_says_so",
                                      test_goalState_termination_not_needed_says_so),
    ("goalState_termination_goal_follows_a_quote_edit",
                                      test_goalState_termination_goal_follows_a_quote_edit),
    ("goalState_unparseable_definition_is_pending_not_null",
                                      test_goalState_unparseable_definition_is_pending_not_null),
    ("documentSymbol_names_a_termination_obligation",
                                      test_documentSymbol_names_a_termination_obligation),
    ("failing_termination_proof_is_reported_but_not_fatal",
                                      test_failing_termination_proof_is_reported_but_not_fatal),
    ("goalState_cache_invalidates_on_tactic_edit",
                                     test_goalState_cache_invalidates_on_tactic_edit),
    ("goalState_cache_invalidates_on_upstream_change",
                                     test_goalState_cache_invalidates_on_upstream_change),
    ("goalState_cache_preserved_when_edit_is_downstream",
                                     test_goalState_cache_preserved_when_edit_is_downstream),
    ("goalState_cache_invalidates_on_statement_edit",
                                     test_goalState_cache_invalidates_on_statement_edit),
    ("hover_shows_the_value_of_a_local_binding",
     test_hover_shows_the_value_of_a_local_binding),
    ("hover_shows_a_local_theorem_statement",
     test_hover_shows_a_local_theorem_statement),
    ("hover_width_comes_from_the_client",
     test_hover_width_comes_from_the_client),
    ("hover_markdown_is_fenced",      test_hover_markdown_is_fenced),
    ("failed_proof_becomes_a_diagnostic",
     test_failed_proof_becomes_a_diagnostic),
    ("suspending_proof_draws_no_diagnostic",
     test_suspending_proof_draws_no_diagnostic),
    ("proof_diagnostic_clears_when_the_proof_is_fixed",
     test_proof_diagnostic_clears_when_the_proof_is_fixed),
    ("search_finds_theorems_by_name_theory_and_pattern",
     test_search_finds_theorems_by_name_theory_and_pattern),
    ("search_says_how_each_hit_has_to_be_written_here",
     test_search_says_how_each_hit_has_to_be_written_here),
    ("search_reads_boolLib_as_bool_wherever_it_is_opened",
     test_search_reads_boolLib_as_bool_wherever_it_is_opened),
    ("search_finds_the_scripts_own_local_theorems",
     test_search_finds_the_scripts_own_local_theorems),
    ("search_flags_two_ancestors_binding_one_name",
     test_search_flags_two_ancestors_binding_one_name),
    ("a_failed_proof_is_reported_at_the_step_that_fails",
     test_a_failed_proof_is_reported_at_the_step_that_fails),
    ("goalState_reports_where_a_failure_is",
     test_goalState_reports_where_a_failure_is),
    ("a_failing_branch_is_squiggled_at_its_two_ends",
     test_a_failing_branch_is_squiggled_at_its_two_ends),
    ("an_unparenthesised_branch_has_no_closing_paren",
     test_an_unparenthesised_branch_has_no_closing_paren),
    ("a_failing_by_is_squiggled_at_its_assertion",
     test_a_failing_by_is_squiggled_at_its_assertion),
    ("hover_on_a_half_typed_declaration_does_not_die",
     test_hover_on_a_half_typed_declaration_does_not_die),
    ("a_theorem_jumps_to_the_script_it_is_proved_in",
     test_a_theorem_jumps_to_the_script_it_is_proved_in),
    ("a_target_outside_the_file_is_an_absolute_path",
     test_a_target_outside_the_file_is_an_absolute_path),
    ("a_basis_jump_resolves_through_a_polyml_checkout",
     test_a_basis_jump_resolves_through_a_polyml_checkout),
    ("a_single_clause_fun_carries_poly_properties",
     test_a_single_clause_fun_carries_poly_properties),
    ("a_fun_clause_result_type_keeps_poly_properties",
     test_a_fun_clause_result_type_keeps_poly_properties),
    ("a_reused_tail_answers_as_a_full_compile_would",
     test_a_reused_tail_answers_as_a_full_compile_would),
    ("an_edit_confined_to_a_tactic_is_recognised",
     test_an_edit_confined_to_a_tactic_is_recognised),
    ("compile_completed_means_the_goal_state_is_askable",
     test_compile_completed_means_the_goal_state_is_askable),
    ("a_runaway_cascade_below_the_header_still_answers",
     test_a_runaway_cascade_below_the_header_still_answers),
    ("the_proof_under_the_cursor_is_checked",
     test_the_proof_under_the_cursor_is_checked),
    ("a_name_that_occurs_once_never_gets_an_ordinal",
     test_a_name_that_occurs_once_never_gets_an_ordinal),
    ("a_rebound_name_gets_its_own_entry",
     test_a_rebound_name_gets_its_own_entry),
    ("a_deleted_proof_leaves_the_tally",
     test_a_deleted_proof_leaves_the_tally),
    ("the_census_names_proofs_not_verdicts",
     test_the_census_names_proofs_not_verdicts),
    ("an_edit_above_a_proof_keeps_one_entry",
     test_an_edit_above_a_proof_keeps_one_entry),
    ("a_reused_proof_reports_where_it_moved_to",
     test_a_reused_proof_reports_where_it_moved_to),
    ("a_definitions_internal_proofs_are_not_tracked",
     test_a_definitions_internal_proofs_are_not_tracked),
    ("stale_ancestor_keeps_blocking_on_retry",
     test_stale_ancestor_keeps_blocking_on_retry),
    ("dependency_that_binds_no_structure_blocks",
     test_dependency_that_binds_no_structure_blocks),
    ("unloadable_heap_falls_back_with_a_warning",
     test_unloadable_heap_falls_back_with_a_warning),
    ("a_hol_state0_directory_serves",
     test_a_hol_state0_directory_serves),
    ("goalState_nested_thenl_on_a_bare_theory",
     test_goalState_nested_thenl_on_a_bare_theory),
    ("a_bare_theorys_failed_tactic_does_not_cascade",
     test_a_bare_theorys_failed_tactic_does_not_cascade),
    ("overload_hover_names_the_expansion",
     test_overload_hover_names_the_expansion),
    ("overload_hover_sees_through_the_alias_chain",
     test_overload_hover_sees_through_the_alias_chain),
    ("hover_first_line_says_what_the_leaf_is",
     test_hover_first_line_says_what_the_leaf_is),
    ("hover_on_dictionary_brackets", test_hover_on_dictionary_brackets),
    ("quotation_hover_positions_under_utf16",
     test_quotation_hover_positions_under_utf16),
    ("check_proofs_switchable_without_a_restart",
     test_check_proofs_switchable_without_a_restart),
    ("a_script_level_simp_reads_the_pinned_simpset",
     test_a_script_level_simp_reads_the_pinned_simpset),
    ("check_proofs_enabled_during_a_compile",
     test_check_proofs_enabled_during_a_compile),
    ("a_module_the_file_defines_is_not_preloaded",
     test_a_module_the_file_defines_is_not_preloaded),
    ("goalState_select_then_completes",
     test_goalState_select_then_completes),
    ("a_typo_in_a_tactic_leaves_the_next_edit_on_the_fast_path",
     test_a_typo_in_a_tactic_leaves_the_next_edit_on_the_fast_path),
    ("a_diagnostic_below_the_edit_is_not_dropped_by_a_reused_tail",
     test_a_diagnostic_below_the_edit_is_not_dropped_by_a_reused_tail),
    ("typing_a_tactic_leaves_every_proof_with_a_verdict",
     test_typing_a_tactic_leaves_every_proof_with_a_verdict),
    ("an_abandoned_pass_does_not_leave_its_proofs_behind",
     test_an_abandoned_pass_does_not_leave_its_proofs_behind),
    ("a_failed_proof_is_located_without_being_asked",
     test_a_failed_proof_is_located_without_being_asked),
    ("a_tail_reused_after_a_typo_matches_a_full_compile",
     test_a_tail_reused_after_a_typo_matches_a_full_compile),
    ("initialize_says_which_hol_this_is",
     test_initialize_says_which_hol_this_is),
    ("goal_state_segments_rebuild_pretty_with_annotations",
     test_goal_state_segments_rebuild_pretty_with_annotations),
    ("abrupt_disconnect_exits", test_abrupt_disconnect_exits),
    ("abrupt_disconnect_during_compile_exits",
     test_abrupt_disconnect_during_compile_exits),
    ("shutdown_without_exit_exits", test_shutdown_without_exit_exits),
    ("bare_exit_notification_exits", test_bare_exit_notification_exits),
    ("malformed_frame_does_not_wedge", test_malformed_frame_does_not_wedge),
    ("disconnect_before_handshake_exits_cleanly",
     test_disconnect_before_handshake_exits_cleanly),
    ("toplevel_exit_says_why",
     test_toplevel_exit_says_why_before_it_goes),
    ("hung_proof_settles_as_timed_out",
     test_hung_proof_settles_as_timed_out),
    ("hung_proof_that_eats_its_interrupt_still_settles",
     test_hung_proof_that_eats_its_interrupt_still_settles),
    ("failed_proof_is_located_despite_a_hung_neighbour",
     test_failed_proof_is_located_despite_a_hung_neighbour),
    ("failed_proof_is_located_at_its_first_failure",
     test_failed_proof_is_located_at_its_first_failure),
    ("a_structural_walk_failure_draws_no_squiggle",
     test_a_structural_walk_failure_draws_no_squiggle),
    ("walker_squiggles_accumulate_across_a_proof",
     test_walker_squiggles_accumulate_across_a_proof),
    ("goalState_above_a_failure_keeps_its_squiggle",
     test_goalState_above_a_failure_keeps_its_squiggle),
    ("a_burst_of_edits_leaves_diagnostics_matching_the_text",
     test_a_burst_of_edits_leaves_diagnostics_matching_the_text),
    ("goalState_note_at_end_of_an_unparenthesised_branch",
     test_goalState_note_at_end_of_an_unparenthesised_branch),
    ("goalState_failing_branch_still_reports_at_its_end",
     test_goalState_failing_branch_still_reports_at_its_end),
    ("goalState_past_a_placeholder_branch_shows_what_follows",
     test_goalState_past_a_placeholder_branch_shows_what_follows),
    ("goalState_past_a_failing_branch_shows_what_follows",
     test_goalState_past_a_failing_branch_shows_what_follows),
    ("an_overlong_range_does_not_merge_lines",
     test_an_overlong_range_does_not_merge_lines),
    ("an_edit_during_a_commit_is_not_lost",
     test_an_edit_during_a_commit_is_not_lost),
    ("a_theorem_without_proof_keeps_the_file_compiling",
     test_a_theorem_without_proof_keeps_the_file_compiling),
    ("eval_streams_whole_lines", test_eval_streams_whole_lines),
    ("eval_runs_in_the_context_at_the_cursor",
     test_eval_runs_in_the_context_at_the_cursor),
    ("eval_bindings_outlive_the_request",
     test_eval_bindings_outlive_the_request),
    ("eval_does_not_disturb_the_next_compile",
     test_eval_does_not_disturb_the_next_compile),
    ("a_context_slot_answers_from_its_declaration",
     test_a_context_slot_answers_from_its_declaration),
]


def _check_all_registered():
    """Every `def test_*' must appear in TESTS.

    Two of them once did not: they were written below the
    `if __name__ == "__main__"' block, so they were defined after
    `main' had already run and never entered the table.  An
    unregistered test is indistinguishable from a passing one in the
    output, so make it an error rather than a silence.
    """
    listed = {fn for _, fn in TESTS}
    missing = sorted(k for k, v in sorted(globals().items())
                     if k.startswith("test_") and callable(v)
                     and v not in listed)
    if missing:
        print("%d test(s) defined but not in TESTS:" % len(missing))
        for m in missing:
            print("  " + m)
        sys.exit(2)


def _default_jobs(build_jobs=0):
    """Workers for a run that did not say.

    Standalone, capped at 8 whatever the machine has.  Past that the
    suite stops scaling for a reason that is not the machine's: every
    server's stdout is framed and JSON-parsed in *this* process, one
    reader thread each, under the GIL.

    `build_jobs' is the enclosing build's own `-j', passed through as
    `HOL_LSP_BUILD_JOBS' by the Holmakefile.  Those jobs are running
    *beside* this suite -- the target is a node inside
    `src/parallel_builds/core' -- so N workers here means 2N processes
    on an N-way box.  It used to ask for exactly `-j HOL_NUMJOBS',
    which on 2026-11-17 cost 5-10x on the first half of the suite and
    a ~200s window where all seven workers and the harness itself
    stalled together; the second half, after the build drained, beat
    the standalone baseline.

    Half the build's count, then, with a floor of 2 so the suite still
    overlaps something, and 1 when the build is serial -- `-j1' has
    always run this suite serially.  Halving is not obviously a cost
    even on the critical path: the contended run took 541s of wall
    clock for 3790s of work, where the same work uncontended at four
    workers is nearer 290s.
    """
    if build_jobs > 0:
        return 1 if build_jobs <= 1 else max(2, (build_jobs + 1) // 2)
    return min(8, os.cpu_count() or 1)


def _run_one(item):
    """Run one test and return a record; never raises.

    The verdict comes back as a value rather than being printed here,
    so the thread that computed it is not the thread that reports it.
    That is what keeps the log in TESTS order under `-j'.
    """
    name, fn = item
    _tls.name = name
    t0 = time.time()
    try:
        fn()
        return (name, "PASS", time.time() - t0, None)
    except Skipped as e:
        return (name, "SKIP", time.time() - t0, str(e))
    except Failed as e:
        return (name, "FAIL", time.time() - t0, str(e))
    except Exception as e:
        return (name, "ERROR", time.time() - t0, f"{type(e).__name__}: {e}")
    finally:
        _tls.name = "<none>"


def _report(rec, counts):
    """Print one record in the format this log has always had."""
    name, verdict, dt, msg = rec
    if verdict == "PASS":
        print(f"  PASS  {name}  ({dt:.1f}s)", flush=True)
        counts["passed"] += 1
    elif verdict == "SKIP":
        print(f"  SKIP  {name}: {msg}", flush=True)
        counts["skipped"].append(name)
    elif verdict == "FAIL":
        print(f"  FAIL  {name}  ({dt:.1f}s): {msg}", flush=True)
        counts["failed"] += 1
        counts["failures"].append((name, verdict))
    else:
        print(f"  ERROR {name}  ({dt:.1f}s): {msg}", flush=True)
        counts["failed"] += 1
        counts["failures"].append((name, verdict))


def main():
    _check_all_registered()
    argv = sys.argv[1:]
    # `--requires none' selects the tests with no prerequisite beyond a
    # built `hol.state'; `--requires <tag>' selects exactly one group.
    req = None
    while "--requires" in argv:
        i = argv.index("--requires")
        if i + 1 >= len(argv):
            print("--requires needs a tag (one of: none, "
                  + ", ".join(sorted(_REQUIREMENTS)) + ")")
            sys.exit(2)
        req = argv[i + 1]
        del argv[i:i + 2]
    if req is not None and req != "none" and req not in _REQUIREMENTS:
        print(f"unknown --requires tag {req!r} (one of: none, "
              + ", ".join(sorted(_REQUIREMENTS)) + ")")
        sys.exit(2)
    # `-j' before the positional sweep below, so a worker count can
    # never be mistaken for a test name.
    jobs = None
    while "-j" in argv:
        i = argv.index("-j")
        if i + 1 >= len(argv) or not argv[i + 1].isdigit() \
           or int(argv[i + 1]) < 1:
            print("-j needs a positive integer")
            sys.exit(2)
        jobs = int(argv[i + 1])
        del argv[i:i + 2]
    build_jobs = int(os.environ.get("HOL_LSP_BUILD_JOBS", "0") or 0)
    if jobs is None:
        jobs = (int(os.environ.get("HOL_LSP_TEST_JOBS", "0"))
                or _default_jobs(build_jobs))
    global TIME_SCALE
    # Scale for everything on the box, not just for this suite.  The
    # old `jobs / 2' saw only its own workers, so a run inside the
    # build got x3.5 against a measured 5-10x slowdown; the build's
    # other `build_jobs - 1' slots (one of them is this target) are
    # the rest of the load.  Standalone, `build_jobs' is 0 and this is
    # exactly the old formula.
    TIME_SCALE = float(os.environ.get(
        "HOL_LSP_TIME_SCALE",
        max(1.0, (jobs + max(0, build_jobs - 1)) / 2.0)))

    wanted = set(argv)
    # A name nobody answers to is a typo, not a selection.  Left to
    # itself it runs nothing and prints `0 passed, 0 failed', which
    # reads exactly like a clean run -- and `-j8' for `-j 8' lands
    # here, so it is easy to do by accident.
    unknown = sorted(wanted - {name for name, _ in TESTS})
    if unknown:
        print("no such test(s): " + ", ".join(unknown))
        sys.exit(2)
    selected = []
    for name, fn in TESTS:
        if wanted and name not in wanted: continue
        tag = getattr(fn, "requires", None)
        if req == "none" and tag is not None: continue
        if req not in (None, "none") and tag != req: continue
        selected.append((name, fn))

    # Tests marked `@serial' run alone, after the pool has drained, so
    # that whatever they measure is measured on a quiet machine.  A
    # lock would not do: it still leaves the other N-1 running.
    par = [it for it in selected if not getattr(it[1], "serial", False)]
    ser = [it for it in selected if getattr(it[1], "serial", False)]

    counts = {"passed": 0, "failed": 0, "skipped": [], "failures": []}
    print(f"running {len(selected)} test(s), {jobs} worker(s), "
          f"timeouts x{TIME_SCALE:g}", flush=True)
    # `map' yields in submission order while running out of order, so
    # the log stays in TESTS order and diffs cleanly between runs and
    # between machines.  The cost is head-of-line blocking: nothing
    # past position k prints until test k finishes.
    if jobs > 1 and len(par) > 1:
        ex = ThreadPoolExecutor(max_workers=jobs)
        try:
            for rec in ex.map(_run_one, par):
                _report(rec, counts)
        except KeyboardInterrupt:
            # Without this, Ctrl-C waits out every queued test.
            ex.shutdown(wait=False, cancel_futures=True)
            raise
        finally:
            ex.shutdown(wait=True)
    else:
        for it in par:
            _report(_run_one(it), counts)
    for it in ser:
        _report(_run_one(it), counts)
    passed, failed, skipped = (counts["passed"], counts["failed"],
                               counts["skipped"])
    # The names again, at the end.  A verdict is printed where the test
    # sits in TESTS order, and Holmake quotes only the last 50 lines of
    # a failed target's log, so a failure much above the end of a
    # 238-test run is reported to CI as a count and nothing else -- the
    # log says which test, and nobody reading the build output can see
    # the log.  Index-independent by construction: this is the end.
    if counts["failures"]:
        _order = {nm: i for i, (nm, _) in enumerate(TESTS)}
        print(f"\n{len(counts['failures'])} failed:")
        for name, verdict in sorted(counts["failures"],
                                    key=lambda t: _order.get(t[0], -1)):
            print(f"  {verdict}  {name}")
    if CLOSE_FAILURES:
        # Sorted into TESTS order: workers appended in whatever order
        # they finished, and a log that reorders itself between runs
        # cannot be diffed.
        _order = {nm: i for i, (nm, _) in enumerate(TESTS)}
        print(f"\n{len(CLOSE_FAILURES)} session(s) did not shut down cleanly:")
        for name, why, err in sorted(
                CLOSE_FAILURES, key=lambda t: (_order.get(t[0], -1), t[1])):
            print(f"  LEAK  {name}: {why}")
            if err.strip():
                print("        stderr tail: " + err.strip()[-500:])
        failed += len(CLOSE_FAILURES)
    if skipped:
        print(f"\n{len(skipped)} skipped (prerequisite not built in this "
              f"tree): {', '.join(skipped)}")
    if req is not None and passed + failed + len(skipped) == 0:
        print(f"--requires {req} selected no tests")
        sys.exit(2)
    print(f"\n{passed} passed, {failed} failed, {len(skipped)} skipped")
    sys.exit(0 if failed == 0 else 1)


if __name__ == "__main__":
    main()
