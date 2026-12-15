"""Run llama.cpp test-backend-ops GET_ROWS,GET_ROWS_BACK,SET_ROWS on Metal without the recorder,
under AIRLean's current recorder, or under a given recorder dylib, and print a summary.

Run from an AIRLean checkout:
  python rerun.py <llama.cpp build/bin> none|current|<libmtlrec.dylib> <scratch dir>
The recordings go to <scratch dir> and are deleted at the end.
"""
import os
import re
import subprocess
import sys
from pathlib import Path

from airlean.record.recorder import record
from airlean.targets.ggml import tbo_failures

bindir, mode, scratch = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
scratch.mkdir(parents=True, exist_ok=True)
argv = [str(bindir / "test-backend-ops"), "test", "-b", "MTL0", "-o", "GET_ROWS,GET_ROWS_BACK,SET_ROWS"]
rec = scratch / "rerun.jsonl"
# the same recorder settings as the ggml target driver (airlean/targets/ggml.py run())
knobs = dict(MTLREC_SNAPSHOT="1", MTLREC_AFTER="0", MTLREC_SNAPSHOT_MAX=str(8 << 20), MTLREC_DEDUPE_N="2")
n = None
if mode == "none":
    p = subprocess.run(argv, capture_output=True, text=True)
    out, err = p.stdout, p.stderr
elif mode == "current":
    ds = record(argv, rec, snapshot=True, dedupe_n=2, snapshot_max=8 << 20, check=False, timeout=900)
    out, err, n = record.last_stdout, record.last_stderr, len(ds)
else:
    env = dict(os.environ, DYLD_INSERT_LIBRARIES=mode, MTLREC_OUT=str(rec),
               MTLREC_LIBDIR=str(scratch / "libs"), **knobs)
    p = subprocess.run(argv, capture_output=True, text=True, env=env)
    out, err = p.stdout, p.stderr
    n = sum(1 for ln in rec.open() if '"kernel"' in ln) if rec.exists() else 0
for f in scratch.glob("rerun.jsonl*"):
    f.unlink()
passed = [ln.strip() for ln in out.splitlines() if "tests passed" in ln]
print(f"mode {Path(mode).name}: {passed}, {len(tbo_failures(out))} failures, "
      f"recorded dispatches {n}, command-buffer errors on stderr "
      f"{len(re.findall('failed with status', err))}")
