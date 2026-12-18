#!/usr/bin/env python3
"""Refresh the golden verdict snapshots in tests/golden/ (see tests/golden_cases.py).

    python scripts/golden_update.py                    # every case
    python scripts/golden_update.py regress_mlx4740_fft hazard_mlx_two_streams_fast
    python scripts/golden_update.py --add-trace REC.jsonl NAME   # new hazard case from a recording
    python scripts/golden_update.py --reports          # the report texts in tests/golden/report/

Prints each case whose snapshot changed and how. A changed verdict must be explained: a line
under "Changes to findings" in CHANGELOG.md (and a BUGS.md section C row for a removed false
positive).
"""
from __future__ import annotations

import argparse
import os
import sys
from pathlib import Path

# Public golden snapshots under tests/golden/ must never pick up unreleased private bug IDs.
os.environ.pop("AIRLEAN_PRIVATE_BUGS", None)

REPO = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(REPO), str(REPO / "tests")]

import golden_cases as G  # noqa: E402


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("cases", nargs="*", help="case names (default: all)")
    ap.add_argument("--add-trace", nargs=2, metavar=("REC", "NAME"),
                    help="cut recording REC (and its .events.jsonl) into tests/fixtures/hazard/NAME.jsonl "
                         "and snapshot case hazard_NAME")
    ap.add_argument("--reports", action="store_true",
                    help="refresh the report texts of tests/golden/report/ instead")
    ap.add_argument("--workers", type=int, default=8)
    a = ap.parse_args(argv)
    if a.reports:
        G.REPORT.mkdir(exist_ok=True)
        for name in G.REPORT_CASES:
            path, text = G.REPORT / f"{name}.txt", G.report_text(name)
            old = path.read_text() if path.exists() else None
            path.write_text(text)
            print(f"{name}: " + ("new" if old is None else "unchanged" if old == text else "changed"))
        return 0
    names = a.cases or G.case_names()
    if a.add_trace:
        G.cut_trace(Path(a.add_trace[0]), a.add_trace[1])
        names = a.cases + [f"hazard_{a.add_trace[1]}"]
    unknown = [n for n in names if n not in G.case_names()]
    if unknown:
        ap.error(f"unknown case(s) {', '.join(unknown)}; valid: {', '.join(G.case_names())}")
    failed = changed = 0
    for name, snap in G.compute_many(names, a.workers).items():
        if isinstance(snap, str):
            print(f"{name}: {snap}")
            failed += 1
            continue
        path = G.GOLDEN / f"{name}.json"
        old = G.load(name) if path.exists() else None
        G.save(snap)
        if old is None:
            print(f"{name}: new")
        else:
            changes = G.diff(old, snap)
            changed += bool(changes)
            print(f"{name}: " + ("unchanged" if not changes else "changed\n  " + "\n  ".join(changes)))
    if changed:
        print(f"{changed} snapshot(s) changed: explain each under 'Changes to findings' in CHANGELOG.md")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
