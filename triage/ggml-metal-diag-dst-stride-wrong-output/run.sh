#!/bin/bash
# usage: run.sh <llama.cpp checkout with a Metal build in build/ (ggml shared libraries in build/bin)> [out dir]
# DIAG of an input whose dim-1 stride differs from the output row stride: wrong output and writes past dst.
# Builds repro_diag.c (ggml API, same graph on CPU and on Metal) and runs it for a control case and the failing cases.
set -u
SRC=$(cd "$1" && pwd); OUT=${2:-$(mktemp -d)}
HERE=$(cd "$(dirname "$0")" && pwd)
echo "llama.cpp $(git -C "$SRC" describe --tags --always 2>/dev/null) ($(git -C "$SRC" rev-parse --short HEAD))"
clang -O1 -std=c11 -I "$SRC/ggml/include" -I "$HERE" -o "$OUT/repro_diag" "$HERE/repro_diag.c" \
    -L"$SRC/build/bin" -lggml -lggml-base -lggml-cpu -Wl,-rpath,"$SRC/build/bin" || exit 2
for args in "9 3 contig" "9 3 view" "9 3 perm" "64 8 perm"; do
    echo "== repro_diag $args   (n m layout)"
    rc=$( ( REPRO_CONT_REF=1 "$OUT/repro_diag" $args > "$OUT/o.txt" 2>&1 ); echo $? ) 2>/dev/null
    grep -E '^(CPU|MTL0) |^max |GGML_ASSERT|kernel not found|failed to' "$OUT/o.txt" | sed "s#$SRC/##"
    echo "exit=$rc"
done
