#!/usr/bin/env python3
"""Check recorded pytest skips (AIRLEAN_SKIP_LOG) against tests/skip_baseline.json.

    python scripts/check_skips.py tests/skip_baseline.json 3.11 /path/to/skips.json

Exits 0 when every skipped test nodeid matches an entry (exact match or literal `*`
wildcard, where `*` matches any substring; `[...]` is literal, not an fnmatch character
class) in the named baseline list; prints every unexpected skip and exits 1 otherwise.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path


def load_allowed(baseline_path: Path, key: str) -> list[str]:
    data = json.loads(Path(baseline_path).read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"{baseline_path} must contain a JSON object")
    if key in data:
        entries = data[key]
    elif "default" in data:
        entries = data["default"]
    else:
        raise ValueError(f"{baseline_path} has neither {key!r} nor 'default' baseline entry")
    if not isinstance(entries, list) or not all(isinstance(x, str) for x in entries):
        raise ValueError(f"{baseline_path}[{key!r}] must be a list of skipped test nodeids")
    return entries


def _matches(nodeid: str, pat: str) -> bool:
    if "*" not in pat:
        return nodeid == pat
    return re.fullmatch(re.escape(pat).replace(r"\*", ".*"), nodeid) is not None


def unexpected_skips(actual: dict[str, str], allowed: list[str]) -> list[tuple[str, str]]:
    """Return sorted (nodeid, reason) pairs in `actual` not matched by any entry in `allowed`."""
    bad = []
    for nodeid, reason in sorted(actual.items()):
        if not any(_matches(nodeid, pat) for pat in allowed):
            bad.append((nodeid, reason))
    return bad


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) != 3:
        print("usage: check_skips.py BASELINE_JSON KEY SKIP_LOG_JSON", file=sys.stderr)
        return 2
    baseline_path, key, log_path = Path(args[0]), args[1], Path(args[2])
    allowed = load_allowed(baseline_path, key)
    if not log_path.is_file():
        print(f"check_skips: missing skip log: {log_path}", file=sys.stderr)
        return 1
    actual = json.loads(log_path.read_text(encoding="utf-8"))
    if not isinstance(actual, dict) or not all(isinstance(k, str) and isinstance(v, str) for k, v in actual.items()):
        print(
            f"check_skips: {log_path} must be a JSON object mapping nodeid strings to reason strings",
            file=sys.stderr,
        )
        return 1
    bad = unexpected_skips(actual, allowed)
    if bad:
        print(f"unexpected skipped tests for {key} ({len(bad)} of {len(actual)} skipped):", file=sys.stderr)
        for nodeid, reason in bad:
            print(f"  SKIPPED {nodeid}: {reason}", file=sys.stderr)
        return 1
    print(f"skips ok for {key}: {len(actual)} skipped, all in baseline ({len(allowed)} allowed)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
