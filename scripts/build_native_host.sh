#!/usr/bin/env bash
# Build the standalone Python-free Objective-C Metal host bridge (`airlean-metal-host`).
#
# TCB boundary: compiles `lean/ffi/metal_host.m` into an independent native binary
# (`out/bin/airlean-metal-host` by default) kept 100% outside Lean 4's TCB.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
SRC="$ROOT_DIR/lean/ffi/metal_host.m"
OUT="${1:-$ROOT_DIR/out/bin/airlean-metal-host}"

mkdir -p "$(dirname "$OUT")"

clang \
  -fobjc-arc \
  -O2 \
  -Wall \
  -Wextra \
  -Werror \
  -framework Foundation \
  -framework Metal \
  "$SRC" \
  -o "$OUT"

echo "Built $OUT"
