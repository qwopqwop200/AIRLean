#!/bin/bash
# usage: run.sh <llama.cpp checkout with a Metal build in build/ (ggml shared libraries in build/bin)> [out dir]
# SOLVE_TRI with n > 2048: the Metal threadgroup buffer (32 * n bytes) exceeds 64 KiB and the result is wrong.
# Builds repro_solve_tri.c (same graph on CPU and Metal, both checked against float64) and runs it.
set -u
SRC=$(cd "$1" && pwd); OUT=${2:-$(mktemp -d)}
HERE=$(cd "$(dirname "$0")" && pwd)
echo "llama.cpp $(git -C "$SRC" describe --tags --always 2>/dev/null) ($(git -C "$SRC" rev-parse --short HEAD 2>/dev/null))"
clang -O1 -std=c11 -I "$SRC/ggml/include" -o "$OUT/repro_solve_tri" "$HERE/repro_solve_tri.c" \
    -L"$SRC/build/bin" -lggml -lggml-base -lggml-cpu -Wl,-rpath,"$SRC/build/bin" || exit 2
"$OUT/repro_solve_tri" "${@:3}" 2>&1 | grep -v '^ggml_metal\|^ggml_backend\|^load_backend\|^register_backend'
exit "${PIPESTATUS[0]}"
