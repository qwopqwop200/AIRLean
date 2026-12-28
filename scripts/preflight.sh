#!/usr/bin/env bash
# Pre-flight: the checks a change must pass before it merges, locally and in CI.
#   - ruff, scripts/audit.py (prepublish + arch lint + Lean forbidden constructs),
#     lean/AxiomAudit.lean, lean/StatementsAudit.lean, and scripts/sync_hw_profiles.py --check;
#   - the fast suite (not gpu, not corpus, not slow) on Python 3.11 and 3.13, each in its own
#     venv under out/preflight/ (test installs stay under out/preflight/;
#     `uv run --no-project --with ruff` is used for ruff). It fails when the Metal
#     toolchain is missing (AIRLEAN_REQUIRE_TOOLCHAIN, tests/conftest.py) or when any test
#     is skipped. Every run needs the Lean executables
#     (Lean decides every verdict): without `lake` (elan) pre-flight stops at once; the test
#     session builds them (tests/conftest.py). pytest reports the 25 slowest tests
#     (--durations=25); one over 30 s is listed as a warning: mark it `slow`;
#   - the recorder built with ASan and UBSan, with TSan (scripts/tsan_stress.m), and the clang
#     static analyzer (`scripts/preflight.sh --only recorder`).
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
if [ -z "$ONLY" ] || [[ "$ONLY" == *$'\n'* ]] || [[ "$ONLY" == ,* ]] || [[ "$ONLY" == *, ]] || [[ "$ONLY" == *,,* ]]; then
  echo "preflight: --only must be a non-empty comma-separated list of checks, tests, recorder (got '$ONLY')" >&2
  exit 2
fi
IFS=',' read -r -a only_tokens <<< "$ONLY"
for tok in ${only_tokens[@]+"${only_tokens[@]}"}; do
  case "$tok" in
    checks|tests|recorder) ;;
    *) echo "preflight: unknown --only section: '$tok' (expected checks, tests, recorder)" >&2; exit 2 ;;
  esac
done
if [ -z "$PYS" ] || [[ "$PYS" == *$'\n'* ]] || [[ "$PYS" == ,* ]] || [[ "$PYS" == *, ]] || [[ "$PYS" == *,,* ]] || [[ ! "$PYS" =~ ^[A-Za-z0-9._+-]+(,[A-Za-z0-9._+-]+)*$ ]]; then
  echo "preflight: --py must be a non-empty comma-separated list of Python versions (got '$PYS')" >&2
  exit 2
fi
want() { [[ ",$ONLY," == *",$1,"* ]]; }

LOGS="$(mktemp -d)"
bg_pids=()
RECORDER_TMP=""
cleanup() {
  local pid
  for pid in ${bg_pids[@]+"${bg_pids[@]}"}; do
    pkill -P "$pid" 2>/dev/null || true; kill "$pid" 2>/dev/null || true
  done
  bg_pids=()
  rm -rf "$LOGS" ${RECORDER_TMP:+"$RECORDER_TMP"}
  RECORDER_TMP=""
}
trap cleanup EXIT; trap 'cleanup; exit 130' INT; trap 'cleanup; exit 143' TERM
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

elan_bin="${ELAN_HOME:-$HOME/.elan}/bin"
if ! command -v lake >/dev/null && [ -x "$elan_bin/lake" ]; then export PATH="$elan_bin:$PATH"; fi
has_prebuilt=0
if [ "${AIRLEAN_PREBUILT_LEAN:-0}" = "1" ] \
    && [ -x "$ROOT/lean/.lake/build/bin/airlean-bin" ] && [ -f "$ROOT/lean/.lake/build/bin/airlean-bin.airlean" ] \
    && [ -x "$ROOT/lean/.lake/build/bin/airlean-test" ] && [ -f "$ROOT/lean/.lake/build/bin/airlean-test.airlean" ]; then
  has_prebuilt=1
fi
if ! command -v lake >/dev/null && { { want checks && [ "${AIRLEAN_SKIP_AXIOM_AUDIT:-0}" != "1" ]; } || { want tests && [ "$has_prebuilt" = "0" ]; }; }; then
  echo "preflight: FAIL no lake: install elan (https://github.com/leanprover/elan), then \`airlean setup --lean\`"
  exit 1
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
    check_pids+=("$!"); bg_pids+=("$!")
  }

  start_check ruff "ruff" uv run --no-project --with ruff ruff check
  if [ "${AIRLEAN_SKIP_AXIOM_AUDIT:-0}" != "1" ]; then
    start_check axiom-audit "Lean AxiomAudit" bash -c 'cd lean && exec lake env lean AxiomAudit.lean'
    start_check statements-audit "Lean StatementsAudit + statements.toml" python3 scripts/audit.py --statements-toml
  fi
  start_check audit "audit, arch lint & forbidden" python3 scripts/audit.py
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
  bg_pids=()
fi

markers="not gpu and not corpus and not slow"

if want tests; then
  IFS=',' read -r -a py_list <<< "$PYS"
  path_args=()
  if [ -n "$TEST_PATHS" ]; then
    read -r -a path_args <<< "$TEST_PATHS"
  fi
  for py in ${py_list[@]+"${py_list[@]}"}; do
    venv="$ROOT/out/preflight/py$py"
    if [ ! -x "$venv/bin/python" ] && ! run "venv-$py" uv venv -q --clear --python "$py" "$venv"; then
      fail "tests on Python $py: venv creation failed"
      continue
    fi
    if ! run "install-$py" uv pip install -q --python "$venv/bin/python" -e ".[test]"; then
      fail "tests on Python $py: install failed"
      continue
    fi
    skip_log="$LOGS/skips-$py.json"
    xdist_args=()
    if "$venv/bin/python" -c "import xdist" >/dev/null 2>&1; then
      xdist_args=(-n auto --dist loadscope)
    fi
    py_failed=0
    if AIRLEAN_REQUIRE_TOOLCHAIN=1 AIRLEAN_SKIP_LOG="$skip_log" \
         run "tests-$py" "$venv/bin/python" -m pytest -q -rsfE ${xdist_args[@]+"${xdist_args[@]}"} \
         --durations=25 -p no:cacheprovider -m "$markers" ${path_args[@]+"${path_args[@]}"}; then
      slow_lines="$(awk '$1 ~ /^[0-9.]+s$/ && $1 + 0 >= 30 { print $0 }' "$LOGS/tests-$py.log")"
      if [ -n "$slow_lines" ]; then
        printf '%s\n' "$slow_lines" | sed 's/^/preflight: WARN over 30 s, mark it slow: /'
        if [ "${AIRLEAN_STRICT_SLOW:-0}" = "1" ]; then
          fail "tests on Python $py: fast-suite test exceeded 30 s"
          py_failed=1
        fi
      fi
      result="$(tail -n 1 "$LOGS/tests-$py.log" | sed 's/^=* *//; s/ *=*$//')"
      if "$venv/bin/python" -c '
import json, sys
from pathlib import Path
actual = json.loads(Path(sys.argv[2]).read_text("utf-8"))
if actual:
    print(f"unexpected skipped tests for {sys.argv[1]} ({len(actual)}):", file=sys.stderr)
    for k, v in sorted(actual.items()): print(f"  SKIPPED {k}: {v}", file=sys.stderr)
    sys.exit(1)
print(f"skips ok for {sys.argv[1]}: 0 skipped")
' "$py" "$skip_log"; then
        if [ "$py_failed" -eq 0 ]; then pass "tests on Python $py: $result"; fi
      else
        fail "tests on Python $py: unexpected skipped tests"
      fi
    else
      fail "tests on Python $py"
    fi
    if [ "${CI:-}" = "true" ]; then
      rm -rf "$venv"
    fi
  done
fi

run_recorder_sanitizers() {
  local src_dir="$ROOT/airlean/interpose"
  local srcs=("$src_dir"/*.m)
  local host_src="$ROOT/lean/ffi/metal_host.m"
  RECORDER_TMP="$(mktemp -d)"
  local tmp="$RECORDER_TMP"
  local out="$tmp/libmtlrec-asan.dylib"
  local tsan_dylib="$tmp/libmtlrec-tsan.dylib"
  local host_asan="$tmp/airlean-metal-host-asan"
  local host_rel="$tmp/airlean-metal-host"

  clang -dynamiclib -fobjc-arc -fvisibility=hidden -O1 -g -Wall -Wno-unused-variable -fsanitize=address,undefined \
    -I"$src_dir" -framework Metal -framework Foundation -lz -lcompression -o "$out" "${srcs[@]}" &
  local pid_asan=$!
  local analyze_names=()
  local analyze_pids=()
  local f base
  for f in "${srcs[@]}"; do
    base="$(basename "$f")"
    analyze_names+=("$base")
    clang --analyze -fobjc-arc -I"$src_dir" -o /dev/null "$f" 2>"$tmp/analyze-$base.txt" &
    analyze_pids+=("$!")
    bg_pids+=("$!")
  done
  clang -fobjc-arc -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
    -framework Metal -framework Foundation -o "$host_asan" "$host_src" &
  local pid_host_asan=$!
  clang -fobjc-arc -O2 -Wall -Wextra -Werror \
    -framework Metal -framework Foundation -o "$host_rel" "$host_src" &
  local pid_host_rel=$!
  clang --analyze -fobjc-arc -o /dev/null "$host_src" 2>"$tmp/host_analyze.txt" &
  local pid_host_analyze=$!
  clang -dynamiclib -fobjc-arc -fvisibility=hidden -O1 -g -Wall -Wno-unused-variable -fsanitize=thread \
    -I"$src_dir" -framework Metal -framework Foundation -lz -lcompression -o "$tsan_dylib" "${srcs[@]}" &
  local pid_tsan_lib=$!
  clang -fobjc-arc -O1 -g -fsanitize=thread -framework Metal -framework Foundation \
    "$ROOT/scripts/tsan_stress.m" -o "$tmp/tsan_stress" &
  local pid_tsan_bin=$!
  bg_pids+=("$pid_asan" "$pid_host_asan" "$pid_host_rel" "$pid_host_analyze" "$pid_tsan_lib" "$pid_tsan_bin")

  local rc=0
  wait "$pid_asan" || rc=1
  local i apid aname alog
  for i in "${!analyze_pids[@]}"; do
    apid="${analyze_pids[$i]}"
    aname="${analyze_names[$i]}"
    alog="$tmp/analyze-$aname.txt"
    if ! wait "$apid"; then
      cat "$alog" >&2; echo "clang --analyze failed on interpose/$aname" >&2; rc=1
    elif grep -q "warning:" "$alog"; then
      cat "$alog" >&2
      echo "clang --analyze: $(grep -c "warning:" "$alog") warning(s) in interpose/$aname" >&2; rc=1
    fi
  done
  wait "$pid_host_asan" || rc=1
  wait "$pid_host_rel" || rc=1
  if ! wait "$pid_host_analyze"; then
    cat "$tmp/host_analyze.txt" >&2; echo "clang --analyze failed on metal_host.m" >&2; rc=1
  elif grep -q "warning:" "$tmp/host_analyze.txt"; then
    cat "$tmp/host_analyze.txt" >&2
    echo "clang --analyze: $(grep -c "warning:" "$tmp/host_analyze.txt") warning(s) in metal_host.m" >&2; rc=1
  fi
  wait "$pid_tsan_lib" || rc=1
  wait "$pid_tsan_bin" || rc=1
  bg_pids=()
  if [ "$rc" -ne 0 ]; then rm -rf "$tmp"; RECORDER_TMP=""; return "$rc"; fi

  ASAN_OPTIONS="detect_leaks=0:halt_on_error=1" UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" \
    "$host_asan" --info >/dev/null || {
      # On headless VMs without a Metal device, `--info` exits 1 with clean JSON; ensure no ASan/UBSan crash (exit >= 128 or 66)
      local hrc=$?
      if [ "$hrc" -ne 1 ]; then rc=$hrc; fi
    }
  local rec_json=""
  local rec_rc=0
  rec_json="$(ASAN_OPTIONS="detect_leaks=0:halt_on_error=1" UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" \
    "$host_asan" --record "$tmp/rec.jsonl" --dylib "$out" --quiet --timeout 10 -- /usr/bin/true)" || rec_rc=$?
  # `/usr/bin/true` is SIP-protected on macOS, so `--record` must fail closed with exit 1 and JSON `ok:false` (never crash >= 128 or 66).
  if [ "$rec_rc" -ne 1 ] || ! printf '%s' "$rec_json" | grep -q '"ok":false'; then
    echo "airlean-metal-host --record ASan/UBSan check failed (rc=$rec_rc): $rec_json" >&2
    rc=1
  fi
  MTLREC_OUT="$tmp/tsan.jsonl" MTLREC_SNAPSHOT=1 MTLREC_EVENTS=1 MTLREC_GPU_SNAPSHOT=1 MTLREC_AFTER=1 \
    TSAN_OPTIONS="halt_on_error=1:exitcode=66" \
    DYLD_INSERT_LIBRARIES="$tsan_dylib" "$tmp/tsan_stress" || rc=$?
  rm -rf "$tmp"; RECORDER_TMP=""
  return "$rc"
}

if want recorder; then
  if run sanitize run_recorder_sanitizers; then
    pass "recorder: ASan/UBSan/TSan builds and clang --analyze"
  else
    fail "recorder: ASan/UBSan/TSan builds and clang --analyze"
  fi
fi

exit "$failed"
