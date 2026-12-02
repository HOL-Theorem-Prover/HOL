#!/bin/sh
set -eu
if [ -z "${HOL4_KODKODI:-}${HOL4_KODKODI_EXEC:-}" ] ||
   [ ! -x "${MINISAT_HOME:-}/minisat" ]; then
  echo "skipped: Kodkodi file-limit regression needs Kodkodi and external MiniSat"
else
  "$HOLDIR/bin/hol" --gcthreads=1 run forl_limits
fi
# The fake-launcher cases need what any Kodkodi launch needs.
if ! command -v setsid > /dev/null 2>&1 || [ ! -x /bin/sleep ]; then
  echo "skipped: Kodkodi launcher cases need setsid and /bin/sleep"
  exit 0
fi
scratch=$(mktemp -d)
trap 'rm -f "$scratch/launcher" "$scratch/pid" "$scratch/limit"; rmdir "$scratch"' EXIT HUP INT TERM
cat > "$scratch/launcher" <<'LAUNCHER'
#!/bin/sh
set -eu
cat > /dev/null
first() { printf '*** PROBLEM 1 ***\n---OUTCOME---\nUNSATISFIABLE\n\n'; }
sat() { printf '*** PROBLEM 2 ***\n---OUTCOME---\nSATISFIABLE\n\n'; }
pad() {
  bytes=$1
  {
    dd if=/dev/zero bs=65536 count=$((bytes / 65536)) 2>/dev/null
    if [ $((bytes % 65536)) -gt 0 ]; then
      dd if=/dev/zero bs=$((bytes % 65536)) count=1 2>/dev/null
    fi
  } | tr '\000' ' '
}
case "$FORL_LIMIT_CASE" in
  stream|deadline)
    echo $$ > "$FORL_PIDFILE"
    first
    exec /bin/sleep 60 ;;
  stubborn)
    # A descendant that ignores TERM and outlives the launcher.
    # It writes its own pid once its trap is set, so a cancel can't come
    # before the trap; the file may hold an earlier mode's pid.
    rm -f "$FORL_PIDFILE"
    /bin/sh -c 'trap "" TERM; echo $$ > "$FORL_PIDFILE"; exec /bin/sleep 60' &
    while [ ! -s "$FORL_PIDFILE" ]; do /bin/sleep 0.01; done
    first
    exec /bin/sleep 60 ;;
  errors)
    first
    printf 'Solve error: boom.\nSolve error: boom.\nSolve error: other.\n' >&2
    # A stack trace's frames, and two lines alike in their quoted prefix.
    printf 'java.lang.IllegalStateException: bad\n\tat a.B.c(B.java:1)\n\tat a.B.d(B.java:2)\n\t... 3 more\n' >&2
    long=$(printf '%090d' 0)
    printf '%s\n%s\n' "${long}x" "${long}y" >&2
    exit 0 ;;
  malformed)
    # A result, then a block the parser cannot read.
    first
    printf '*** PROBLEM 2 ***\n---OUTCOME---\nGARBLED\n\n'
    exit 0 ;;
  limit)
    ulimit -f > "$FORL_LIMITFILE"
    first
    exit 0 ;;
  split)
    # A satisfiable block written in two pieces, a second apart.
    first
    printf '*** PROBLEM 2 ***\n---OUTCOME---\nSATISFIABLE\n\n---INSTANCE---\nrelations: {r0 = [['
    sleep 1
    printf 'A0, A0]]}\n\n'
    exit 0 ;;
esac
first
if [ "$FORL_LIMIT_CASE" = stdout ]; then
  pad 16777216
  printf '*** PROBLEM 2 ***\n---OUTCOME---\nUNSATISFIABLE\n\n'
elif [ "$FORL_LIMIT_CASE" = stdout_marker ]; then
  # The 16 MiB prefix ends in ---INST of a later satisfiable problem.
  pad $((16777216 - $(first | wc -c) - $(sat | wc -c) - 7))
  sat
  printf '%s\n' '---INSTANCE---' 'relations:{}' ''
else
  dd if=/dev/zero bs=65536 count=256 2>/dev/null | tr '\000' ' ' >&2
  printf 'AFTER_LIMIT\n' >&2
fi
LAUNCHER
chmod +x "$scratch/launcher"
for mode in stdout stdout_marker stderr stream stubborn deadline errors \
    malformed limit split; do
  FORL_LIMIT_CASE="$mode" HOL4_KODKODI_EXEC="$scratch/launcher" \
    FORL_PIDFILE="$scratch/pid" FORL_LIMITFILE="$scratch/limit" \
    "$HOLDIR/bin/hol" --gcthreads=1 run forl_limits
done
(
  # A smaller inherited hard limit must fail as solver data, not an ML I/O
  # error.
  ulimit -f 262144
  FORL_LIMIT_CASE=inherited HOL4_KODKODI_EXEC="$scratch/launcher" \
    "$HOLDIR/bin/hol" --gcthreads=1 run forl_limits
)
