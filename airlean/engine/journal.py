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
from pathlib import Path
from typing import Any

from airlean import paths

JOURNAL_SCHEMA = "airlean-journal"
JOURNAL_SCHEMA_VERSION = 1


def default_journal_path(rec: str | Path) -> Path:
    """Default journal location under `out/cache/journals/` keyed by resolved recording path."""
    h = hashlib.sha256(str(Path(rec).resolve()).encode("utf-8")).hexdigest()[:24]
    return paths.cache("journals") / f"{h}.jsonl"


def recording_stamp(rec: str | Path | None) -> dict[str, Any]:
    """Identify the recording on disk (path, size, mtime_ns)."""
    if not rec:
        return {}
    p = Path(rec).resolve()
    try:
        st = p.stat()
    except OSError:
        return {"path": str(p)}
    return {"path": str(p), "size": int(st.st_size), "mtime_ns": int(st.st_mtime_ns)}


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
        if self.path.is_file():
            try:
                lines = self.path.read_text(encoding="utf-8", errors="replace").splitlines()
            except OSError:
                lines = []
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
                    for raw in lines[1:]:
                        s = raw.strip()
                        if not s:
                            continue
                        try:
                            row = json.loads(s)
                        except ValueError:
                            # Ignore a truncated final line left by a mid-write crash/SIGKILL.
                            continue
                        if not isinstance(row, dict):
                            continue
                        stage = row.get("stage")
                        if stage == "complete":
                            self.complete = True
                            continue
                        if stage in ("a", "b") and isinstance(row.get("key"), list) and isinstance(row.get("entry"), dict):
                            self.entries[stage][tuple(row["key"])] = row["entry"]
                    self.resumed_count = len(self.entries["a"]) + len(self.entries["b"])

        if not matched:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            hdr = {
                "schema": JOURNAL_SCHEMA,
                "schema_version": JOURNAL_SCHEMA_VERSION,
                "context": self.ctx,
                "recording": self.stamp,
            }
            tmp = self.path.with_name(f"{self.path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
            try:
                tmp.write_text(json.dumps(hdr, separators=(",", ":")) + "\n", encoding="utf-8")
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
