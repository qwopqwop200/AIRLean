"""Stdlib polling watch loop for `airlean kernel --watch`."""
from __future__ import annotations

import math
import os
import re
import sys
import time
from collections.abc import Callable, Sequence
from pathlib import Path

from airlean.errors import OK, TOOL, USAGE, ToolError, UsageError

_LOCAL_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*"([^"]+)"', re.M)
_MAX_EXTRA_DIR_FILES = 2000


def discover_watched_files(
    target: str | Path,
    include_dirs: Sequence[str | Path] = (),
    extra_paths: Sequence[str | Path] = (),
    spec_path: str | Path | None = None,
) -> list[Path]:
    """Return the deduplicated list of files to watch for `airlean kernel --watch`.

    Tracks `target`, recursively discovered local `#include "..."` headers resolved relative to
    each including file and `include_dirs` (including candidate paths for missing headers so
    creating them later triggers a re-run), optional `spec_path`, and any explicit `extra_paths`.
    """
    ordered: list[Path] = []
    seen_order: set[Path] = set()

    def _add(p: Path) -> None:
        if p not in seen_order:
            seen_order.add(p)
            ordered.append(p)

    inc_dirs = tuple(Path(d).expanduser().resolve() for d in include_dirs)
    target_path = Path(target).expanduser().resolve()
    _add(target_path)

    if target_path.suffix != ".metallib":
        scanned: set[Path] = set()
        queue: list[Path] = [target_path]
        while queue:
            cur = queue.pop(0)
            if cur in scanned or not cur.is_file():
                continue
            scanned.add(cur)
            try:
                text = cur.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            search_dirs = (cur.parent, *inc_dirs)
            for match in _LOCAL_INCLUDE_RE.finditer(text):
                inc_name = match.group(1)
                resolved_hit: Path | None = None
                candidates: list[Path] = []
                for base in search_dirs:
                    cand = (base / inc_name).resolve()
                    candidates.append(cand)
                    if resolved_hit is None and cand.is_file():
                        resolved_hit = cand
                if resolved_hit is not None:
                    _add(resolved_hit)
                    if resolved_hit not in scanned:
                        queue.append(resolved_hit)
                else:
                    # Track candidate paths so a previously missing header triggers a re-run when created.
                    for cand in candidates:
                        _add(cand)

    if spec_path:
        _add(Path(spec_path).expanduser().resolve())

    for extra in extra_paths:
        ep = Path(extra).expanduser().resolve()
        _add(ep)
        if ep.is_dir():
            count = 0
            try:
                for child in sorted(ep.rglob("*")):
                    if any(part.startswith(".") for part in child.relative_to(ep).parts):
                        continue
                    if child.is_file():
                        _add(child.resolve())
                        count += 1
                        if count >= _MAX_EXTRA_DIR_FILES:
                            break
            except OSError:
                pass

    return ordered


def snapshot_files(
    paths: Sequence[Path],
    *,
    stat_fn: Callable[[Path], os.stat_result] = os.stat,
) -> dict[str, tuple[int, int] | None]:
    """Map each path string to `(st_mtime_ns, st_size)`, or `None` when inaccessible/missing."""
    out: dict[str, tuple[int, int] | None] = {}
    for p in paths:
        key = str(p)
        try:
            st = stat_fn(p)
            out[key] = (st.st_mtime_ns, st.st_size)
        except OSError:
            out[key] = None
    return out


def watch_kernel(
    run_once: Callable[[], object],
    get_paths: Callable[[], Sequence[Path]] | Sequence[Path],
    *,
    interval: float = 0.5,
    stat_fn: Callable[[Path], os.stat_result] = os.stat,
    sleep_fn: Callable[[float], None] = time.sleep,
    max_cycles: int | None = None,
    stream=None,
    time_fn: Callable[[], str] | None = None,
) -> int:
    """Run `run_once` immediately, then poll watched paths every `interval` seconds.

    Whenever any tracked file's `(mtime_ns, size)` changes (or appears/disappears), print a
    timestamped separator and re-run `run_once`. Supports `run_once` returning either an `int`
    exit code or a `(findings, exit_code)` pair. Catches `KeyboardInterrupt` cleanly and exits 0.
    """
    if not isinstance(interval, (int, float)) or isinstance(interval, bool) or not math.isfinite(interval) or interval <= 0:
        raise UsageError(f"--watch-interval must be a positive number of seconds, got {interval!r}")
    if max_cycles is not None and max_cycles < 1:
        raise UsageError(f"max_cycles must be >= 1, got {max_cycles!r}")

    out = stream if stream is not None else sys.stdout
    now_str = time_fn if time_fn is not None else (lambda: time.strftime("%H:%M:%S"))
    paths_fn: Callable[[], Sequence[Path]] = get_paths if callable(get_paths) else (lambda: list(get_paths))

    prev_findings: list | None = None
    last_rc = OK
    stamp: dict[str, tuple[int, int] | None] | None = None
    last_path_err: str | None = None

    def _run_check(initial_stamp: dict[str, tuple[int, int] | None] | None = None) -> None:
        nonlocal prev_findings, last_rc, stamp, last_path_err
        try:
            if initial_stamp is None:
                stamp = snapshot_files(paths_fn(), stat_fn=stat_fn)
            else:
                stamp = initial_stamp
            last_path_err = None
            result = run_once()
            if isinstance(result, tuple) and len(result) == 2:
                from airlean.checks.kernel import diff_watch_findings, format_finding_line
                findings, rc = result
                last_rc = int(rc)
                if prev_findings is None:
                    if findings:
                        for f in findings:
                            print(format_finding_line(f), file=out, flush=True)
                    else:
                        print("no findings", file=out, flush=True)
                else:
                    added, resolved = diff_watch_findings(prev_findings, findings)
                    if not added and not resolved:
                        print("(no change in findings)", file=out, flush=True)
                    else:
                        for f in resolved:
                            print(f"- {format_finding_line(f)}", file=out, flush=True)
                        for f in added:
                            print(f"+ {format_finding_line(f)}", file=out, flush=True)
                        if not findings:
                            print("all findings resolved (clean)", file=out, flush=True)
                prev_findings = list(findings)
            else:
                last_rc = OK if result is None else int(result)
        except UsageError as exc:
            print(f"watch: {exc}", file=out, flush=True)
            last_rc = USAGE
        except (ToolError, OSError) as exc:
            print(f"watch: {exc}", file=out, flush=True)
            last_rc = TOOL

    try:
        _run_check()
        cycles = 1
        while max_cycles is None or cycles < max_cycles:
            sleep_fn(interval)
            cycles += 1
            try:
                cur_paths = paths_fn()
            except UsageError as exc:
                err_s = str(exc)
                if err_s != last_path_err:
                    print(f"watch: {exc}", file=out, flush=True)
                    last_path_err = err_s
                last_rc = USAGE
                stamp = None
                continue
            last_path_err = None
            cur_stamp = snapshot_files(cur_paths, stat_fn=stat_fn)
            if stamp is None or cur_stamp != stamp:
                old_stamp = stamp or {}
                changed = sorted(
                    Path(k).name
                    for k in set(old_stamp) | set(cur_stamp)
                    if old_stamp.get(k) != cur_stamp.get(k)
                )
                label = ", ".join(changed) if changed else "inputs"
                print(f"--- [{now_str()}] changed: {label} ---", file=out, flush=True)
                _run_check(initial_stamp=cur_stamp)
    except KeyboardInterrupt:
        return OK
    return last_rc
