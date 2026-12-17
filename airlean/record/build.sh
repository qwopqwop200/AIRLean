#!/bin/sh
# Build the dispatch-recorder dylib (default: out/cache/record/libmtlrec.dylib)
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
OUT="${1:-$ROOT/out/cache/record/libmtlrec.dylib}"
mkdir -p "$(dirname "$OUT")"
clang -dynamiclib -fobjc-arc -O1 -g -Wall -Wno-unused-variable \
  -framework Metal -framework Foundation -lz -lcompression \
  -o "$OUT" "$HERE/interpose.m"
echo "$OUT"
