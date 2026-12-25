#!/usr/bin/env bash
# Pre-flight: the checks a change must pass before it merges, locally and in CI.
#   - ruff, `uv lock --check`, scripts/lean_forbidden.py, lean/AxiomAudit.lean,
#     lean/StatementsAudit.lean, scripts/prepublish_audit.py, scripts/arch_lint.py,
#     and scripts/sync_hw_profiles.py --check;
#   - the fast suite (not gpu, not corpus, not slow) on Python 3.11 and 3.13, each in its own
#     venv under out/preflight/ (test installs stay under out/preflight/; `uv run --frozen`
#     is used for ruff). It fails when the Metal
#     toolchain is missing (AIRLEAN_REQUIRE_TOOLCHAIN, tests/conftest.py) or when more tests
#     are skipped than tests/skip_baseline.json allows. Every run needs the Lean executables
#     (Lean decides every verdict): without `lake` (elan) pre-flight stops at once; the test
#     session builds them (tests/conftest.py). pytest reports the 25 slowest tests
#     (--durations=25); one over 30 s is listed as a warning: mark it `slow`;
#   - the recorder built with ASan and UBSan, with TSan (scripts/tsan_stress.m), and the clang
#     static analyzer (scripts/sanitize_recorder.sh).
# Prints one line per check and exits non-zero if any check failed. Needs uv.
# Optional flags (used by CI to run sections in parallel; defaults run everything):
#   --only LIST   comma-separated subset of checks,tests,recorder (default: checks,tests,recorder)
#   --py LIST     comma-separated Python versions for tests (default: 3.11,3.13)
#   --paths STR   space-separated pytest paths for sharded CI runs (default: all configured tests)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

ONLY="checks,tests,recorder"
PYS="3.11,3.13"
TEST_PATHS=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --only) [ "$#" -ge 2 ] || { echo "preflight: --only requires a value" >&2; exit 2; }; ONLY="$2"; shift 2 ;;
    --py) [ "$#" -ge 2 ] || { echo "preflight: --py requires a value" >&2; exit 2; }; PYS="$2"; shift 2 ;;
    --paths) [ "$#" -ge 2 ] || { echo "preflight: --paths requires a value" >&2; exit 2; }; TEST_PATHS="$2"; shift 2 ;;
    *) echo "preflight: unknown argument: $1" >&2; exit 2 ;;
  esac
done
if [ -z "$ONLY" ] || [[ "$ONLY" == ,* ]] || [[ "$ONLY" == *, ]] || [[ "$ONLY" == *,,* ]]; then
  echo "preflight: --only must be a non-empty comma-separated list of checks, tests, recorder (got '$ONLY')" >&2
  exit 2
fi
IFS=',' read -r -a only_tokens <<< "$ONLY"
for tok in "${only_tokens[@]}"; do
  case "$tok" in
    checks|tests|recorder) ;;
    *) echo "preflight: unknown --only section: '$tok' (expected checks, tests, recorder)" >&2; exit 2 ;;
  esac
done
want() { [[ ",$ONLY," == *",$1,"* ]]; }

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

need_lake=0
if want tests; then
  need_lake=1
elif want checks && [ "${AIRLEAN_SKIP_AXIOM_AUDIT:-0}" != "1" ]; then
  need_lake=1
fi
if [ "$need_lake" = "1" ]; then
  if [ "${AIRLEAN_PREBUILT_LEAN:-0}" = "1" ] \
      && [ -x "$ROOT/lean/.lake/build/bin/airlean-bin" ] \
      && [ -f "$ROOT/lean/.lake/build/bin/airlean-bin.airlean" ] \
      && [ -x "$ROOT/lean/.lake/build/bin/airlean-test" ] \
      && [ -f "$ROOT/lean/.lake/build/bin/airlean-test.airlean" ]; then
    :
  elif ! command -v lake >/dev/null && [ ! -x "${ELAN_HOME:-$HOME/.elan}/bin/lake" ]; then
    echo "preflight: FAIL no lake: install elan (https://github.com/leanprover/elan), then \`airlean setup --lean\`"
    exit 1
  fi
fi

if want checks; then
  check_names=()
  check_labels=()
  check_pids=()
  start_check() {
    local name="$1" label="$2"; shift 2
    check_names+=("$name")
    check_labels+=("$label")
    ("$@" >"$LOGS/$name.log" 2>&1) &
    check_pids+=("$!")
  }

  start_check ruff "ruff" uv run --frozen --extra test ruff check
  start_check uv-lock "uv.lock" uv lock --check
  start_check lean-forbidden "lean forbidden constructs" python3 scripts/lean_forbidden.py lean
  if [ "${AIRLEAN_SKIP_AXIOM_AUDIT:-0}" != "1" ]; then
    start_check axiom-audit "Lean AxiomAudit" bash -c 'cd lean && lake env lean AxiomAudit.lean'
    start_check statements-audit "Lean StatementsAudit" bash -c 'cd lean && lake env lean StatementsAudit.lean'
  fi
  start_check prepublish-audit "prepublish audit" python3 scripts/prepublish_audit.py
  start_check arch-lint "arch lint" python3 scripts/arch_lint.py
  start_check hw-profiles "hw profiles sync" python3 scripts/sync_hw_profiles.py --check

  for i in "${!check_pids[@]}"; do
    name="${check_names[$i]}"
    label="${check_labels[$i]}"
    if wait "${check_pids[$i]}"; then
      pass "$label"
    else
      grep -E '^(FAILED|ERROR) ' "$LOGS/$name.log" || true
      tail -n 60 "$LOGS/$name.log"
      fail "$label"
    fi
  done
fi

markers="not gpu and not corpus and not slow"

if want tests; then
  IFS=',' read -r -a py_list <<< "$PYS"
  path_args=()
  if [ -n "$TEST_PATHS" ]; then
    read -r -a path_args <<< "$TEST_PATHS"
  fi
  for py in "${py_list[@]}"; do
    venv="$ROOT/out/preflight/py$py"
    [ -x "$venv/bin/python" ] || uv venv -q --python "$py" "$venv"
    if ! run "install-$py" uv pip install -q --python "$venv/bin/python" -e ".[test]"; then
      fail "tests on Python $py: install failed"
      continue
    fi
    skip_log="$LOGS/skips-$py.json"
    xdist_args=()
    if "$venv/bin/python" -c "import xdist" >/dev/null 2>&1; then
      xdist_args=(-n auto --dist loadscope)
    fi
    if AIRLEAN_REQUIRE_TOOLCHAIN=1 AIRLEAN_SKIP_LOG="$skip_log" \
         run "tests-$py" "$venv/bin/python" -m pytest -q -rsfE ${xdist_args[@]+"${xdist_args[@]}"} \
         --durations=25 -p no:cacheprovider -m "$markers" ${path_args[@]+"${path_args[@]}"}; then
      slow_lines="$(awk '$1 ~ /^[0-9.]+s$/ && $1 + 0 >= 30 { print $0 }' "$LOGS/tests-$py.log")"
      if [ -n "$slow_lines" ]; then
        printf '%s\n' "$slow_lines" | sed 's/^/preflight: WARN over 30 s, mark it slow: /'
        if [ "${AIRLEAN_STRICT_SLOW:-0}" = "1" ]; then
          fail "tests on Python $py: fast-suite test exceeded 30 s"
        fi
      fi
      result="$(tail -n 1 "$LOGS/tests-$py.log" | sed 's/^=* *//; s/ *=*$//')"
      if "$venv/bin/python" -c '
import json, re, sys
from pathlib import Path
base = json.loads(Path(sys.argv[1]).read_text("utf-8"))
allowed = base.get(sys.argv[2], base.get("default"))
actual = json.loads(Path(sys.argv[3]).read_text("utf-8"))
match = lambda nid, pat: nid == pat if "*" not in pat else re.fullmatch(re.escape(pat).replace(r"\*", ".*"), nid) is not None
bad = [(k, v) for k, v in sorted(actual.items()) if not any(match(k, p) for p in allowed)]
if bad:
    print(f"unexpected skipped tests for {sys.argv[2]} ({len(bad)} of {len(actual)}):", file=sys.stderr)
    for k, v in bad: print(f"  SKIPPED {k}: {v}", file=sys.stderr)
    sys.exit(1)
print(f"skips ok for {sys.argv[2]}: {len(actual)} skipped, all in baseline ({len(allowed)} allowed)")
' tests/skip_baseline.json "$py" "$skip_log"; then
        pass "tests on Python $py: $result"
      else
        fail "tests on Python $py: unexpected skipped tests (tests/skip_baseline.json)"
      fi
    else
      fail "tests on Python $py"
    fi
    if [ "${CI:-}" = "true" ]; then
      rm -rf "$venv"
    fi
  done
fi

if want recorder; then
  if run sanitize scripts/sanitize_recorder.sh; then
    pass "recorder: ASan/UBSan/TSan builds and clang --analyze"
  else
    fail "recorder: ASan/UBSan/TSan builds and clang --analyze"
  fi
fi

exit "$failed"
