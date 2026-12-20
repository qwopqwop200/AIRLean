#!/bin/sh
# GPU gate: golden verdict snapshots of the bench cases and controls in
# tests/golden/gpu/ and the bug folders' gate/ (airlean.engine.bugdb). Compares by default; --update rewrites. See scripts/gpu_gate.py.
#   scripts/gpu_gate.sh [CASE ...] [--update] [--include-optional] [--timeout S] [--max-load L] [--list]
# PYTHON= picks the interpreter (default .venv/bin/python; in a git worktree, which has no
# .venv, the main checkout's, with this tree's airlean first on PYTHONPATH).
cd "$(dirname "$0")/.." || exit 4
py=${PYTHON:-.venv/bin/python}
if [ -z "$PYTHON" ] && [ ! -x .venv/bin/python ]; then
    main=$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)") || exit 4
    py=$main/.venv/bin/python
    export PYTHONPATH="$PWD${PYTHONPATH:+:$PYTHONPATH}"
fi
exec nice -n 20 "$py" scripts/gpu_gate.py "$@"
