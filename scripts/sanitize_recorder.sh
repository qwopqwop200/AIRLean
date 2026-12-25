#!/usr/bin/env bash
# Check the recorder source (airlean/record/interpose.m):
#   1. build it with AddressSanitizer and UndefinedBehaviorSanitizer;
#   2. build it with ThreadSanitizer and run scripts/tsan_stress.m;
#   3. run the clang static analyzer on it; any analyzer warning fails.
# The normal dylib and airlean/record/build.sh are not touched.
#
# Usage: scripts/sanitize_recorder.sh [OUT_DYLIB]
# Without OUT_DYLIB the sanitized dylib goes to a temporary directory and is deleted.
# To run the recorder tests with it (GPU), build it where the recorder looks for its dylib:
#   dylib=$(AIRLEAN_OUT="$DIR" python -c 'from airlean.record.recorder import dylib_path; print(dylib_path())')
#   scripts/sanitize_recorder.sh "$dylib"
#   AIRLEAN_OUT="$DIR" python -m pytest tests/test_recorder_and_api.py -m "not slow"
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SRC="$ROOT/airlean/record/interpose.m"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
OUT="${1:-$TMP/libmtlrec-asan.dylib}"
mkdir -p "$(dirname "$OUT")"

TSAN_DYLIB="$TMP/libmtlrec-tsan.dylib"

# Run independent ASan build, clang static analyzer, TSan dylib build, and TSan stress build in parallel.
clang -dynamiclib -fobjc-arc -O1 -g -Wall -Wno-unused-variable -fsanitize=address,undefined \
  -framework Metal -framework Foundation -lz -lcompression -o "$OUT" "$SRC" &
pid_asan=$!

clang --analyze -fobjc-arc -o /dev/null "$SRC" 2>"$TMP/analyze.txt" &
pid_analyze=$!

clang -dynamiclib -fobjc-arc -O1 -g -Wall -Wno-unused-variable -fsanitize=thread \
  -framework Metal -framework Foundation -lz -lcompression -o "$TSAN_DYLIB" "$SRC" &
pid_tsan_lib=$!

clang -fobjc-arc -O1 -g -fsanitize=thread -framework Metal -framework Foundation \
  "$ROOT/scripts/tsan_stress.m" -o "$TMP/tsan_stress" &
pid_tsan_bin=$!

rc=0
wait "$pid_asan" || rc=1
if ! wait "$pid_analyze"; then
  cat "$TMP/analyze.txt" >&2
  echo "clang --analyze failed on interpose.m" >&2
  rc=1
elif grep -q "warning:" "$TMP/analyze.txt"; then
  cat "$TMP/analyze.txt" >&2
  echo "clang --analyze: $(grep -c "warning:" "$TMP/analyze.txt") warning(s) in interpose.m" >&2
  rc=1
fi
wait "$pid_tsan_lib" || rc=1
wait "$pid_tsan_bin" || rc=1
[ "$rc" -eq 0 ] || exit "$rc"

MTLREC_OUT="$TMP/tsan.jsonl" MTLREC_EVENTS=1 MTLREC_GPU_SNAPSHOT=1 MTLREC_AFTER=1 \
  TSAN_OPTIONS="halt_on_error=1:exitcode=66" \
  DYLD_INSERT_LIBRARIES="$TSAN_DYLIB" "$TMP/tsan_stress"
