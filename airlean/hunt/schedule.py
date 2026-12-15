"""`airlean hunt run`: one unattended pass over new releases.

For each library: fetch the newest release (and with --nightly the newest PyTorch nightly). For a
build that no verify run has seen yet, run the open BUGS.md repros on it and on the build before
it, then diff the two builds. Then write the report. A step that would start after --hours is
skipped and listed, so the pass is time-boxed; the next pass picks it up (the database says what
ran). GPU work runs under the GPU lock (hunt.gpu_lock), one job at a time.

Start it from launchd or cron under `caffeinate -i`, e.g. daily after the MLX release cron
(06:33 UTC) and the PyTorch nightly upload (about 10:30 UTC).
"""
from __future__ import annotations

import time

from airlean.hunt import builds as B
from airlean.hunt import report, store
from airlean.hunt.diff import diff
from airlean.hunt.verify import verify


def _seen(con, kind: str, build: str) -> bool:
    """A run of `kind` named `build` (a run that stopped half way counts too)."""
    return con.execute("SELECT 1 FROM runs WHERE kind = ? AND args LIKE ? LIMIT 1",
                       (kind, f'%"{build}"%')).fetchone() is not None


def run(libs=("mlx",), nightly: bool = False, hours: float = 8.0, timeout: float = 1800.0, seeds: int = 2,
        db=None) -> int:
    end = time.time() + hours * 3600
    con = store.connect(db)
    rc, skipped = 0, []
    for lib in libs:
        for spec in ["latest"] + (["nightly"] if nightly and lib == "torch" else []):
            b, new = B.fetch(lib, spec)
            print(f"{lib} {spec}: {b['id']} ({'fetched' if new else 'already here'})", flush=True)
            older = [x for x in B.builds(lib) if B.version_key(x["version"]) < B.version_key(b["version"])]
            prev = older[-1]["id"] if older else None
            if not _seen(con, "verify", b["id"]):
                if time.time() > end:
                    skipped.append(f"verify {b['id']}")
                else:
                    rc = max(rc, verify(lib, [x for x in (prev, b["id"]) if x], timeout=timeout, db=db))
            if prev and not _seen(con, "diff", b["id"]):
                if time.time() > end:
                    skipped.append(f"diff {prev} {b['id']}")
                else:
                    rc = max(rc, diff(prev, b["id"], seeds=seeds, db=db))
    print(f"report: {report.write(db)}")
    if skipped:
        print(f"skipped (past --hours): {', '.join(skipped)}")
    return rc
