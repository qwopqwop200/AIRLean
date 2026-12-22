"""`airlean dev hunt run`: one unattended pass over new releases.

For each library: fetch the newest release (and with --nightly the newest PyTorch nightly). For a
build that no verify run has seen yet, run the open BUGS.md repros on it and on the build before
it, then diff the two builds. Then write the report. A step that would start after --hours is
skipped and listed, so the pass is time-boxed; the next pass picks it up (the database says what
ran). GPU work runs under the GPU lock (hunt.gpu_lock), one job at a time.

Start it from launchd or cron under `caffeinate -i`, e.g. daily after the MLX release cron
(06:33 UTC) and the PyTorch nightly upload (about 10:30 UTC).
"""
from __future__ import annotations

import json
import time

from airlean.hunt import builds as B
from airlean.hunt import report, store
from airlean.hunt.diff import diff, diff_target
from airlean.hunt.verify import verify


def _seen(con, kind: str, build: str) -> bool:
    """A run of `kind` named `build` (a run that stopped half way counts too)."""
    for (raw,) in con.execute("SELECT args FROM runs WHERE kind = ?", (kind,)):
        try:
            args = json.loads(raw) if raw else {}
        except ValueError:
            continue
        if not isinstance(args, dict):
            continue
        if kind == "verify":
            if "builds" in args:
                if build in (args.get("builds") or ()):
                    return True
            elif isinstance(args.get("args"), list) and len(args["args"]) >= 2 and isinstance(args["args"][1], list):
                if build in args["args"][1]:
                    return True
        elif kind in ("diff", "target-diff"):
            if "new" in args:
                if args.get("new") == build:
                    return True
            elif isinstance(args.get("args"), list) and args["args"] and args["args"][-1] == build:
                return True
        elif build in args.values():
            return True
    return False


def run(libs=("mlx",), nightly: bool = False, hours: float = 8.0, timeout: float = 1800.0, seeds: int = 2,
        db=None, *, dry_run: bool = False) -> int:
    end = time.time() + hours * 3600
    con = store.connect(db)
    rc, skipped = 0, []
    for lib in libs:
        for spec in ["latest"] + (["nightly"] if nightly and lib == "torch" else []):
            if dry_run:
                existing = B.builds(lib)
                prev = existing[-1]["id"] if existing else None
                diff_mode = "target-diff" if lib in ("tinygrad", "ggml") else "diff"
                print(f"[dry-run] {lib} {spec}: fetch -> verify -> {diff_mode} (prev={prev or 'none'})", flush=True)
                continue
            b, new = B.fetch(lib, spec)
            print(f"{lib} {spec}: {b['id']} ({'fetched' if new else 'already here'})", flush=True)
            older = [x for x in B.builds(lib) if x["id"] != b["id"] and B.build_key(x) < B.build_key(b)]
            prev = older[-1]["id"] if older else None
            if not _seen(con, "verify", b["id"]):
                if time.time() > end:
                    skipped.append(f"verify {b['id']}")
                else:
                    rc = max(rc, verify(lib, [x for x in (prev, b["id"]) if x], timeout=timeout, db=db))
            diff_kind = "target-diff" if lib in ("tinygrad", "ggml") else "diff"
            if prev and not _seen(con, diff_kind, b["id"]):
                if time.time() > end:
                    skipped.append(f"diff {prev} {b['id']}")
                else:
                    if lib in ("tinygrad", "ggml"):
                        rc = max(rc, diff_target(lib, prev, b["id"], case_timeout=timeout, db=db))
                    else:
                        rc = max(rc, diff(prev, b["id"], seeds=seeds, db=db))
    if not dry_run:
        print(f"report: {report.write(db)}")
    if skipped:
        print(f"skipped (past --hours): {', '.join(skipped)}")
    return rc
