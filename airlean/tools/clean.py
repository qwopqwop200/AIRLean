"""`airlean clean`: delete disposable data under the output root (dry run by default).

Categories (see airlean/paths.py):
  --recordings  out/recordings/ and the legacy recording folders (out/suite, out/regress,
                out/record, out/fuzzsan, out/upstream: only their *.jsonl and libs/ files)
  --cache       out/cache/ and the legacy cache folders (out/air, out/gpu, old recorder dylib)
  --results     out/results/ (never deleted unless asked for explicitly)
  --older-than DAYS  only entries last modified more than DAYS days ago
An entry is one child of a folder of out/recordings/ or out/results/ (one `check` run), or one
child of out/cache/.
Nothing is deleted without --yes. out/venvs/ is never touched.
"""
from __future__ import annotations

import shutil
import time
from pathlib import Path

from airlean.paths import CACHE, OUT, RECORDINGS, RESULTS

LEGACY_RECORDINGS = ["suite", "regress", "record", "fuzzsan", "upstream"]
LEGACY_CACHE = ["air", "gpu", "record/libmtlrec.dylib", "record/libmtlrec.dylib.dSYM"]
_REC_SUFFIXES = (".jsonl", ".jsonl.meta.jsonl", ".jsonl.after.jsonl", ".jsonl.gpu.jsonl", ".jsonl.blobs",
                 ".jsonl.stdout")


def _size(p: Path) -> int:
    if p.is_symlink() or p.is_file():
        return p.lstat().st_size
    return sum(f.lstat().st_size for f in p.rglob("*") if f.is_file() and not f.is_symlink())


def _mtime(p: Path) -> float:
    """The newest modification time of `p` and the files below it (a link's own)."""
    ts = [f.lstat().st_mtime for f in p.rglob("*") if f.is_file()] if p.is_dir() and not p.is_symlink() else []
    return max(ts, default=p.lstat().st_mtime)


def _has_symlink_ancestor(p: Path, root: Path) -> bool:
    """True when any intermediate directory strictly between `root` and `p` is a symlink."""
    cur = p.parent
    while cur != root and cur != cur.parent:
        if cur.is_symlink():
            return True
        cur = cur.parent
    return False


def _entries(root: Path) -> list:
    """Top-level children of root (each deleted as a unit)."""
    return sorted(root.iterdir()) if root.is_dir() and not root.is_symlink() else []


def _runs(root: Path) -> list:
    """The children of root's folders (recordings/check/<run>/, results/suite/<lib>/), each
    deleted as a unit, so that --older-than keeps the recent ones of a folder."""
    return [c for d in _entries(root) for c in (_entries(d) if d.is_dir() and not d.is_symlink() else [d])]


def _legacy_recording_entries() -> list:
    out = []
    for name in LEGACY_RECORDINGS:
        d = OUT / name
        if not d.is_dir() or d.is_symlink():
            continue
        for p in d.rglob("*"):
            if _has_symlink_ancestor(p, d):
                continue
            if p.is_file() and not p.is_symlink() and p.name.endswith(_REC_SUFFIXES) and not p.name.endswith(".findings.jsonl"):
                out.append(p)
            elif p.is_dir() and not p.is_symlink() and p.name == "libs":
                out.append(p)
    # files inside a libs/ dir are covered by the dir itself
    libs = [p for p in out if p.is_dir()]
    return sorted(p for p in out if p.is_dir() or not any(l in p.parents for l in libs))


def plan(recordings: bool, cache: bool, results: bool, older_than: float | None) -> list:
    cand = []
    if recordings:
        cand += _runs(RECORDINGS) + _legacy_recording_entries()
    if cache:
        cand += _entries(CACHE) + [
            p for n in LEGACY_CACHE
            if (p := OUT / n).exists() and not p.is_symlink() and not _has_symlink_ancestor(p, OUT)
        ]
    if results:
        cand += _runs(RESULTS)
    if older_than is not None:
        cutoff = time.time() - older_than * 86400
        cand = [p for p in cand if _mtime(p) < cutoff]
    return cand


def run(*, recordings: bool = False, cache: bool = False, results: bool = False,
        older_than: float | None = None, yes: bool = False) -> int:
    from airlean.cli.formatting import size_text
    if not (recordings or cache or results):
        recordings = cache = True
    items = plan(recordings, cache, results, older_than)
    total = 0
    for p in items:
        n = _size(p)
        total += n
        print(f"{'delete' if yes else 'would delete'} {size_text(n):>10s}  {p}")
    if not items:
        print(f"nothing to delete under {OUT}")
        return 0
    if not yes:
        print(f"\n{len(items)} entr{'y' if len(items) == 1 else 'ies'}, {size_text(total)}. "
              f"Dry run: re-run with --yes to delete.")
        return 0
    from airlean.errors import OK, TOOL
    deleted = 0
    deleted_bytes = 0
    errors: list[tuple[Path, str]] = []
    for p in items:
        n = _size(p)
        try:
            if p.is_dir() and not p.is_symlink():
                shutil.rmtree(p)
            else:
                p.unlink(missing_ok=True)
            deleted += 1
            deleted_bytes += n
        except OSError as exc:
            errors.append((p, str(exc)))
    print(f"\ndeleted {deleted} entr{'y' if deleted == 1 else 'ies'}, {size_text(deleted_bytes)}")
    if errors:
        import sys
        for p, msg in errors:
            print(f"airlean clean: could not delete {p}: {msg}", file=sys.stderr)
        return TOOL
    return OK
