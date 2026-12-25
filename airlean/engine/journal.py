"""Per-run resumable analysis journal (`airlean analyze --resume`)."""
from __future__ import annotations

import hashlib
import json
import os
import threading
from collections.abc import Iterable
from pathlib import Path
from typing import Any

from airlean import paths
from airlean.lean import corecmd

JOURNAL_SCHEMA = "airlean-journal"
JOURNAL_SCHEMA_VERSION = 1
STAMP_PREFIX_BYTES = 65536
_COMPANION_SUFFIXES = (".blobs", ".events.jsonl", ".meta.jsonl", ".after.jsonl", ".gpu.jsonl")


def _jhash(name: str, payload: str, n: int) -> str:
    return corecmd.ask("utilcmd", "cache_key", kernel_name=name, air_sha256=payload)["cache_key"][:n]


def default_journal_path(
    rec: str | Path, *, shard: tuple[int, int] | None = None, only: Iterable[tuple] | None = None,
) -> Path:
    parts = [_jhash("journal", str(Path(rec).resolve()), 24)]
    if shard is not None:
        parts.append(f"shard-{int(shard[0])}-of-{int(shard[1])}")
    if only is not None:
        parts.append(f"only-{_jhash('journal-only', json.dumps(sorted(only), separators=(',', ':'), default=str), 16)}")
    return paths.cache("journals") / (".".join(parts) + ".jsonl")


def _stat_file(p: Path, *, include_digest: bool = True) -> dict[str, Any] | None:
    try:
        st = p.stat()
    except OSError:
        return None
    info: dict[str, Any] = {"size": int(st.st_size), "mtime_ns": int(st.st_mtime_ns)}
    if include_digest:
        try:
            with p.open("rb") as fh:
                info["content_sha256"] = hashlib.sha256(fh.read(STAMP_PREFIX_BYTES)).hexdigest()
        except OSError:
            pass
    return info


def _collect_library_paths(ds: Iterable[Any]) -> list[str]:
    found: set[str] = set()

    def visit(obj: Any) -> None:
        get = obj.get if isinstance(obj, dict) else (lambda k: getattr(obj, k, None))
        if isinstance(lp := get("library_path"), str) and lp:
            found.add(lp)
        for cont, keys in ((get("compile_options"), ("libraries",)), (get("stitched"), ("functions",)),
                           (get("extra"), ("preloaded_libraries", "linked_functions"))):
            if isinstance(cont, dict):
                for key in keys:
                    for item in cont.get(key) or ():
                        visit(item)

    for d in ds:
        visit(d)
    return sorted(found)


def recording_stamp(
    rec: str | Path | None, ds: Iterable[Any] | None = None, *, include_content_hash: bool = True,
) -> dict[str, Any]:
    if not rec:
        return {}
    p = Path(rec).resolve()
    if (main := _stat_file(p, include_digest=include_content_hash)) is None:
        return {"path": str(p)}
    stamp: dict[str, Any] = {"path": str(p), **main}
    comps = {s: i for s in _COMPANION_SUFFIXES
             if (i := _stat_file(Path(f"{p}{s}"), include_digest=include_content_hash))}
    if comps:
        stamp["companions"] = comps
    if ds is not None and (lib_paths := _collect_library_paths(ds)):
        from airlean.engine.cache import _regular_file_hash
        stamp["libraries"] = {lp: _regular_file_hash(lp) for lp in lib_paths}
    return stamp


class RunJournal:
    def __init__(self, path: str | Path, ctx: str, stamp: dict[str, Any]):
        self.path, self.ctx, self.stamp = Path(path), ctx, stamp
        self.entries: dict[str, dict[tuple, dict[str, Any]]] = {"a": {}, "b": {}}
        self.resumed_count, self.complete = 0, False
        self._load_or_reset()

    def _load_or_reset(self) -> None:
        hdr_exp = {"schema": JOURNAL_SCHEMA, "schema_version": JOURNAL_SCHEMA_VERSION,
                   "context": self.ctx, "recording": self.stamp}
        matched, rewrite, valid_rows = False, False, []
        if self.path.is_file():
            try:
                text = self.path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                text = ""
            lines = text.splitlines()
            try:
                hdr = json.loads(lines[0]) if lines else None
            except ValueError:
                hdr = None
            if hdr == hdr_exp:
                matched, rewrite = True, bool(text and not text.endswith("\n"))
                for raw in lines[1:]:
                    if not (s := raw.strip()):
                        continue
                    try:
                        row = json.loads(s)
                    except ValueError:
                        rewrite = True
                        continue
                    if isinstance(row, dict) and row.get("stage") == "complete":
                        self.complete = True
                        valid_rows.append({"stage": "complete"})
                    elif (isinstance(row, dict) and row.get("stage") in ("a", "b")
                          and isinstance(row.get("key"), list) and isinstance(row.get("entry"), dict)):
                        self.entries[row["stage"]][tuple(row["key"])] = row["entry"]
                        valid_rows.append(row)
                    else:
                        rewrite = True
                self.resumed_count = len(self.entries["a"]) + len(self.entries["b"])
        if not matched or rewrite:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            payload = "".join(json.dumps(r, separators=(",", ":"), default=str) + "\n"
                              for r in [hdr_exp, *(valid_rows if matched else ())])
            tmp = self.path.with_name(f"{self.path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
            try:
                tmp.write_text(payload, encoding="utf-8")
                os.replace(tmp, self.path)
            except BaseException:
                tmp.unlink(missing_ok=True)
                raise

    def get(self, stage: str, key: tuple) -> dict[str, Any] | None:
        return self.entries.get(stage, {}).get(tuple(key))

    def _append(self, row: dict[str, Any]) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self.path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(row, separators=(",", ":"), default=str) + "\n")
            fh.flush()

    def record(self, stage: str, key: tuple, entry: dict[str, Any]) -> None:
        k = tuple(key)
        self.entries[stage][k] = entry
        self._append({"stage": stage, "key": list(k), "entry": entry})

    def mark_complete(self) -> None:
        self.complete = True
        self._append({"stage": "complete"})
