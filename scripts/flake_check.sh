#!/bin/sh
# Run the solver-backed tests (overflow, symbolic execution) RUNS times in a row while
# 2 x core-count busy loops load the machine. Their results must not depend on load: solver
# work is bounded by resource and conflict limits, not wall clocks.
#
#   scripts/flake_check.sh [RUNS] [extra pytest args]      (RUNS defaults to 20)
#   PYTHON=/path/to/python scripts/flake_check.sh           (default: .venv/bin/python)
#
# Run under `nice -n 20` on a personal laptop so the busy loops stay low-priority.
set -u
cd "$(dirname "$0")/.." || exit 2
runs=${1:-20}
[ $# -gt 0 ] && shift
py=${PYTHON:-.venv/bin/python}
ncpu=$(sysctl -n hw.ncpu 2>/dev/null || nproc)
log=$(mktemp -t flake_check.XXXXXX)

pids=""
cleanup() {
    [ -n "$pids" ] && kill $pids 2>/dev/null
    rm -f "$log"
}
trap cleanup EXIT
trap 'exit 130' INT TERM

i=0
while [ "$i" -lt $((2 * ncpu)) ]; do
    nice -n 20 sh -c 'while :; do :; done' &
    pids="$pids $!"
    i=$((i + 1))
done
echo "$((2 * ncpu)) busy loops running; $runs runs"

fail=0
i=1
while [ "$i" -le "$runs" ]; do
    t0=$(date +%s)
    if "$py" -m pytest -q -p no:cacheprovider tests/test_overflow.py tests/test_overflow_interproc.py \
            tests/test_symb.py tests/test_prove.py tests/test_symb_and_prove_expansion.py "$@" \
            >"$log" 2>&1; then
        echo "run $i/$runs: pass ($(($(date +%s) - t0)) s)"
    else
        fail=$((fail + 1))
        echo "run $i/$runs: FAIL ($(($(date +%s) - t0)) s)"
        grep -E "^(FAILED|ERROR)|passed|failed" "$log"
    fi
    i=$((i + 1))
done
echo "$((runs - fail))/$runs runs passed"
[ "$fail" -eq 0 ]
