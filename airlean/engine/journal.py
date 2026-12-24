"""Per-run resumable analysis journal (`airlean analyze --resume`).

Writes completed stage A and stage B launch reports incrementally as JSONL lines so an
interrupted or crashed analysis can resume without re-running completed launches.

A journal entry is reused only when the header matches:
  - the full analysis context (`airlean.engine.cache.context`: AIRLean sources, Lean sources,
    host/toolchain, options, and `AIRLEAN_*` environment), and
  - the recording file's resolved path, byte size, and mtime_ns.

Any mismatch invalidates the old journal cleanly so a resumed run always produces the
same findings and coverage as a fresh run from scratch.
"""
from __future__ import annotations

import hashlib
import json
import os
import threading
from collections.abc import Iterable
from pathlib import Path
from typing import Any

from airlean import paths

JOURNAL_SCHEMA = "airlean-journal"
JOURNAL_SCHEMA_VERSION = 1
STAMP_PREFIX_BYTES = 65536
_COMPANION_SUFFIXES = (".blobs", ".events.jsonl", ".meta.jsonl", ".after.jsonl", ".gpu.jsonl")


def default_journal_path(
    rec: str | Path,
    *,
    shard: tuple[int, int] | None = None,
    only: Iterable[tuple] | None = None,
) -> Path:
    """Default journal location under `out/cache/journals/` keyed by resolved recording path
    (plus shard and/or selected dispatch scope when active so concurrent shards never collide)."""
    h = hashlib.sha256(str(Path(rec).resolve()).encode("utf-8")).hexdigest()[:24]
    parts = [h]
    if shard is not None:
        idx, total = int(shard[0]), int(shard[1])
        parts.append(f"shard-{idx}-of-{total}")
    if only is not None:
        scope_payload = json.dumps(sorted(only), separators=(",", ":"), default=str)
        sh = hashlib.sha256(scope_payload.encode("utf-8")).hexdigest()[:16]
        parts.append(f"only-{sh}")
    return paths.cache("journals") / (".".join(parts) + ".jsonl")


def _content_prefix_sha256(p: Path, *, max_bytes: int = STAMP_PREFIX_BYTES) -> str | None:
    """SHA-256 hex digest of the first `max_bytes` of `p`, or None if unreadable."""
    try:
        with p.open("rb") as fh:
            data = fh.read(max_bytes)
    except OSError:
        return None
    return hashlib.sha256(data).hexdigest()


def _stat_file(p: Path, *, include_digest: bool = True) -> dict[str, Any] | None:
    try:
        st = p.stat()
    except OSError:
        return None
    info: dict[str, Any] = {"size": int(st.st_size), "mtime_ns": int(st.st_mtime_ns)}
    if include_digest:
        digest = _content_prefix_sha256(p)
        if digest is not None:
            info["content_sha256"] = digest
    return info


def _collect_library_paths(ds: Iterable[Any]) -> list[str]:
    found: set[str] = set()

    def _visit_entry(entry: Any) -> None:
        if not isinstance(entry, dict):
            return
        lp = entry.get("library_path")
        if isinstance(lp, str) and lp:
            found.add(lp)
        opts = entry.get("compile_options")
        if isinstance(opts, dict):
            for lib in opts.get("libraries") or ():
                _visit_entry(lib)
        stitched = entry.get("stitched")
        if isinstance(stitched, dict):
            for fn in stitched.get("functions") or ():
                _visit_entry(fn)

    for d in ds:
        lp = getattr(d, "library_path", None)
        if isinstance(lp, str) and lp:
            found.add(lp)
        opts = getattr(d, "compile_options", None)
        if isinstance(opts, dict):
            for lib in opts.get("libraries") or ():
                _visit_entry(lib)
        ex = getattr(d, "extra", None)
        if isinstance(ex, dict):
            for key in ("preloaded_libraries", "linked_functions"):
                for item in ex.get(key) or ():
                    _visit_entry(item)
    return sorted(found)


def recording_stamp(
    rec: str | Path | None,
    ds: Iterable[Any] | None = None,
    *,
    include_content_hash: bool = True,
) -> dict[str, Any]:
    """Identify the recording on disk (main file, companion files, and referenced libraries).

    Includes a SHA-256 prefix/header digest (`content_sha256`) alongside `(size, mtime_ns)` by
    default so same-size, same-mtime edits still invalidate resumed journals.
    """
    if not rec:
        return {}
    p = Path(rec).resolve()
    main = _stat_file(p, include_digest=include_content_hash)
    if main is None:
        return {"path": str(p)}
    stamp: dict[str, Any] = {"path": str(p), **main}
    companions: dict[str, dict[str, Any]] = {}
    for suf in _COMPANION_SUFFIXES:
        info = _stat_file(Path(f"{p}{suf}"), include_digest=include_content_hash)
        if info is not None:
            companions[suf] = info
    if companions:
        stamp["companions"] = companions
    if ds is not None:
        lib_paths = _collect_library_paths(ds)
        if lib_paths:
            from airlean.engine.cache import _regular_file_hash
            stamp["libraries"] = {lp: _regular_file_hash(lp) for lp in lib_paths}
    return stamp


class RunJournal:
    """Append-only JSONL journal for a single resumable `airlean analyze` run."""

    def __init__(self, path: str | Path, ctx: str, stamp: dict[str, Any]):
        self.path = Path(path)
        self.ctx = ctx
        self.stamp = stamp
        self.entries: dict[str, dict[tuple, dict[str, Any]]] = {"a": {}, "b": {}}
        self.resumed_count = 0
        self.complete = False
        self._load_or_reset()

    def _load_or_reset(self) -> None:
        matched = False
        needs_rewrite = False
        valid_rows: list[dict[str, Any]] = []
        if self.path.is_file():
            try:
                text = self.path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                text = ""
            lines = text.splitlines()
            if lines:
                try:
                    hdr = json.loads(lines[0])
                except ValueError:
                    hdr = None
                if (
                    isinstance(hdr, dict)
                    and hdr.get("schema") == JOURNAL_SCHEMA
                    and hdr.get("schema_version") == JOURNAL_SCHEMA_VERSION
                    and hdr.get("context") == self.ctx
                    and hdr.get("recording") == self.stamp
                ):
                    matched = True
                    if text and not text.endswith("\n"):
                        needs_rewrite = True
                    for raw in lines[1:]:
                        s = raw.strip()
                        if not s:
                            continue
                        try:
                            row = json.loads(s)
                        except ValueError:
                            # Ignore a truncated final line left by a mid-write crash/SIGKILL.
                            needs_rewrite = True
                            continue
                        if not isinstance(row, dict):
                            needs_rewrite = True
                            continue
                        stage = row.get("stage")
                        if stage == "complete":
                            self.complete = True
                            valid_rows.append({"stage": "complete"})
                            continue
                        if stage in ("a", "b") and isinstance(row.get("key"), list) and isinstance(row.get("entry"), dict):
                            self.entries[stage][tuple(row["key"])] = row["entry"]
                            valid_rows.append(row)
                        else:
                            needs_rewrite = True
                    self.resumed_count = len(self.entries["a"]) + len(self.entries["b"])

        if not matched or needs_rewrite:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            hdr = {
                "schema": JOURNAL_SCHEMA,
                "schema_version": JOURNAL_SCHEMA_VERSION,
                "context": self.ctx,
                "recording": self.stamp,
            }
            out_lines = [json.dumps(hdr, separators=(",", ":"))]
            if matched:
                for row in valid_rows:
                    out_lines.append(json.dumps(row, separators=(",", ":"), default=str))
            tmp = self.path.with_name(f"{self.path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
            try:
                tmp.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
                os.replace(tmp, self.path)
            except BaseException:
                tmp.unlink(missing_ok=True)
                raise

    def get(self, stage: str, key: tuple) -> dict[str, Any] | None:
        return self.entries.get(stage, {}).get(tuple(key))

    def record(self, stage: str, key: tuple, entry: dict[str, Any]) -> None:
        """Append one completed launch result and flush immediately to disk."""
        k = tuple(key)
        self.entries[stage][k] = entry
        row = {"stage": stage, "key": list(k), "entry": entry}
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self.path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(row, separators=(",", ":"), default=str) + "\n")
            fh.flush()

    def mark_complete(self) -> None:
        self.complete = True
        with self.path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"stage": "complete"}) + "\n")
            fh.flush()
