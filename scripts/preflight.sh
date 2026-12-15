#!/usr/bin/env bash
# Pre-flight: the checks a change must pass before it merges, locally and in CI.
#   - ruff;
#   - the fast suite (not gpu, not corpus, not slow) on Python 3.11 and 3.13, each in its own
#     venv under out/preflight/ (the project .venv is not touched). It fails when the Metal
#     toolchain is missing (AIRLEAN_REQUIRE_TOOLCHAIN, tests/conftest.py) or when more tests
#     are skipped than tests/skip_baseline.json allows. Every run needs the Lean executables
#     (Lean decides every verdict): without `lake` (elan) pre-flight stops at once; the test
#     session builds them (tests/conftest.py). pytest reports the 25 slowest tests
#     (--durations=25); one over 30 s is listed as a warning: mark it `slow`;
#   - the recorder built with ASan and UBSan, and the clang static analyzer
#     (scripts/sanitize_recorder.sh).
# Prints one line per check and exits non-zero if any check failed. Needs uv.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
LOGS="$(mktemp -d)"
trap 'rm -rf "$LOGS"' EXIT
failed=0

# run NAME CMD...: run a check, print its failure lines and log tail on failure.
run() {
  local name="$1"; shift
  if "$@" >"$LOGS/$name.log" 2>&1; then
    return 0
  fi
  grep -E '^(FAILED|ERROR) ' "$LOGS/$name.log" || true
  tail -n 60 "$LOGS/$name.log"
  return 1
}
pass() { echo "preflight: PASS $*"; }
fail() { echo "preflight: FAIL $*"; failed=1; }

if ! command -v lake >/dev/null && [ ! -x "$HOME/.elan/bin/lake" ]; then
  echo "preflight: FAIL no lake: install elan (https://github.com/leanprover/elan), then \`airlean setup --lean\`"
  exit 1
fi

if run ruff uvx ruff check; then pass "ruff"; else fail "ruff"; fi

markers="not gpu and not corpus and not slow"

for py in 3.11 3.13; do
  venv="$ROOT/out/preflight/py$py"
  [ -x "$venv/bin/python" ] || uv venv -q --python "$py" "$venv"
  if ! run "install-$py" uv pip install -q --python "$venv/bin/python" -e ".[test]"; then
    fail "tests on Python $py: install failed"
    continue
  fi
  max="$("$venv/bin/python" -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' \
         tests/skip_baseline.json "$py")"
  if AIRLEAN_REQUIRE_TOOLCHAIN=1 run "tests-$py" "$venv/bin/python" -m pytest -q -rsfE \
       --durations=25 -p no:cacheprovider -m "$markers"; then
    awk '$1 ~ /^[0-9.]+s$/ && $1 + 0 >= 30 { print "preflight: WARN over 30 s, mark it slow: " $0 }' \
      "$LOGS/tests-$py.log"
    result="$(tail -n 1 "$LOGS/tests-$py.log" | sed 's/^=* *//; s/ *=*$//')"
    skipped="$(tail -n 1 "$LOGS/tests-$py.log" | grep -Eo '[0-9]+ skipped' | grep -Eo '[0-9]+' || echo 0)"
    if [ "$skipped" -gt "$max" ]; then
      grep '^SKIPPED' "$LOGS/tests-$py.log" || true
      fail "tests on Python $py: $skipped skipped, more than the baseline $max (tests/skip_baseline.json)"
    else
      pass "tests on Python $py: $result (skip baseline $max)"
    fi
  else
    fail "tests on Python $py"
  fi
done

if run sanitize scripts/sanitize_recorder.sh; then
  pass "recorder: ASan/UBSan build and clang --analyze"
else
  fail "recorder: ASan/UBSan build and clang --analyze"
fi

exit "$failed"
