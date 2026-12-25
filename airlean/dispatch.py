"""Frozen public data model for recorded Metal dispatches and findings (`tests/contracts/api-v1.json`)."""
from __future__ import annotations

import base64
import json
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

CONFIRMED = "confirmed"
DEFINITE = "definite"
SUSPECT = "suspect"

KINDS = frozenset({
    "oob-read", "oob-write", "oob-tensor", "oob-annotated", "uninit-read", "race",
    "barrier-divergence", "int-overflow", "div-by-zero", "misaligned", "inactive-lane-read",
    "undef-use", "memcpy-overlap", "nonterminating", "output-not-written", "unwritten-output",
    "numeric", "nan-introduced", "launch-limit", "occupancy-hang", "atomic64-emulation",
    "float-cas-compare", "lint-lead", "stack-overflow", "gpu-validation", "unresolved-pointer",
    "gpu-interp-mismatch", "dispatch-race", "gpu-error", "host-race", "unwritten-read",
    "use-after-free", "api-concurrent-use", "precision-loss", "infinite-loop", "non-resident",
    "outside-view-read", "layout-mismatch", "kernel-build-failed", "kernel-identity-mismatch",
    "unsupported",
})


@dataclass
class BufferBinding:
    index: int
    length: int
    offset: int = 0
    buffer_id: str = ""
    alloc_length: int | None = None
    data: bytes | None = None
    data_valid: bool = False
    logical_length: int | None = None
    gpu_address: int | None = None
    data_before: bytes | None = None
    extent: tuple[int, int] | None = None
    extent_src: str | None = None
    extra: dict[str, Any] = field(default_factory=dict)

    def exact(self) -> bool:
        return bool(self.data_valid and self.data is not None and len(self.data) >= self.length)


@dataclass
class BytesBinding:
    index: int
    data: bytes


def _b64_decode(val: Any) -> bytes | None:
    if isinstance(val, bytes):
        return val
    if isinstance(val, str) and val:
        return base64.b64decode(val)
    return None


def _b64_encode(val: bytes | None) -> str | None:
    return base64.b64encode(val).decode("ascii") if isinstance(val, (bytes, bytearray)) else None


@dataclass
class Dispatch:
    kernel: str
    library_kind: str = "source"
    library_path: str | None = None
    source: str | None = None
    compile_options: dict[str, Any] = field(default_factory=dict)
    function_constants: dict[str, Any] = field(default_factory=dict)
    dispatch_kind: str = "threads"
    grid: tuple[int, int, int] = (1, 1, 1)
    threads_per_threadgroup: tuple[int, int, int] = (1, 1, 1)
    threadgroup_memory: dict[str, int] = field(default_factory=dict)
    buffers: list[BufferBinding] = field(default_factory=list)
    bytes_args: list[BytesBinding] = field(default_factory=list)
    origin: str = ""
    seq: int = 0
    command_buffer: int = 0
    pid: int = 0
    epoch: int = 0
    resources: list[BufferBinding] = field(default_factory=list)
    pointer_fixups: list[dict[str, Any]] = field(default_factory=list)
    nil_buffers: list[int] = field(default_factory=list)
    extra: dict[str, Any] = field(default_factory=dict)

    def key(self) -> tuple[int, int, int]:
        return (self.pid, self.epoch, self.seq)

    def buffer(self, index: int) -> BufferBinding | None:
        return next((b for b in self.buffers if b.index == index), None)

    def bytes_at(self, index: int) -> bytes | None:
        return next((b.data for b in self.bytes_args if b.index == index), None)

    def pointer_targets(self) -> dict[str, BufferBinding]:
        return {r.buffer_id: r for r in (*self.buffers, *self.resources) if r.buffer_id}

    def threadgroups_per_grid(self) -> tuple[int, int, int]:
        if self.dispatch_kind == "threadgroups":
            return tuple(self.grid)  # type: ignore[return-value]
        return tuple((g + t - 1) // t if t > 0 else 0 for g, t in zip(self.grid, self.threads_per_threadgroup))  # type: ignore[return-value]

    def threads_per_grid(self) -> tuple[int, int, int]:
        if self.dispatch_kind == "threads":
            return tuple(self.grid)  # type: ignore[return-value]
        return tuple(g * t for g, t in zip(self.grid, self.threads_per_threadgroup))  # type: ignore[return-value]

    def to_dict(self) -> dict[str, Any]:
        def _buf_dict(b: BufferBinding) -> dict[str, Any]:
            d: dict[str, Any] = {
                "index": b.index, "length": b.length, "offset": b.offset,
                "buffer_id": b.buffer_id, "alloc_length": b.alloc_length,
                "data_valid": b.data_valid, "logical_length": b.logical_length,
                "gpu_address": b.gpu_address,
            }
            if b.data is not None:
                d["data_b64"] = _b64_encode(b.data)
            if b.data_before is not None:
                d["data_before_b64"] = _b64_encode(b.data_before)
            if b.extent is not None:
                d["extent"] = list(b.extent)
            if b.extent_src is not None:
                d["extent_src"] = b.extent_src
            return {**b.extra, **d}

        return {
            **self.extra,
            "kernel": self.kernel,
            "library_kind": self.library_kind,
            "library_path": self.library_path,
            "source": self.source,
            "compile_options": self.compile_options,
            "function_constants": self.function_constants,
            "dispatch_kind": self.dispatch_kind,
            "grid": list(self.grid),
            "threads_per_threadgroup": list(self.threads_per_threadgroup),
            "threadgroup_memory": self.threadgroup_memory,
            "buffers": [_buf_dict(b) for b in self.buffers],
            "bytes_args": [{"index": b.index, "data": _b64_encode(b.data) or ""} for b in self.bytes_args],
            "origin": self.origin,
            "seq": self.seq,
            "command_buffer": self.command_buffer,
            "pid": self.pid,
            "epoch": self.epoch,
            "resources": [_buf_dict(r) for r in self.resources],
            "pointer_fixups": self.pointer_fixups,
            "nil_buffers": self.nil_buffers,
        }

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), separators=(",", ":"))

    @classmethod
    def _from_dict(cls, raw: dict[str, Any]) -> Dispatch:
        if "kernel" not in raw:
            raise ValueError("dispatch JSON must be an object with 'kernel'")

        def _parse_buf(b: dict[str, Any]) -> BufferBinding:
            ext = b.get("extent")
            return BufferBinding(
                index=int(b.get("index", 0)),
                length=int(b.get("length", 0)),
                offset=int(b.get("offset", 0)),
                buffer_id=str(b.get("buffer_id", "") or ""),
                alloc_length=(int(b["alloc_length"]) if b.get("alloc_length") is not None else None),
                data=_b64_decode(b.get("data_b64") or b.get("data")),
                data_valid=bool(b.get("data_valid", False)),
                logical_length=(int(b["logical_length"]) if b.get("logical_length") is not None else None),
                gpu_address=(int(b["gpu_address"]) if b.get("gpu_address") is not None else None),
                data_before=_b64_decode(b.get("data_before_b64")),
                extent=(int(ext[0]), int(ext[1])) if isinstance(ext, list) and len(ext) == 2 else None,
                extent_src=b.get("extent_src"),
            )

        def _dim3(v: Any) -> tuple[int, int, int]:
            xs = [int(x) for x in (v or [1, 1, 1])][:3]
            return tuple((xs + [1, 1, 1])[:3])  # type: ignore[return-value]

        bytes_args = [
            BytesBinding(int(x["index"]), _b64_decode(x.get("data")) or b"")
            for x in (raw.get("bytes_args") or []) if isinstance(x, dict)
        ]
        return cls(
            kernel=str(raw["kernel"]),
            library_kind=str(raw.get("library_kind", "source") or "source"),
            library_path=raw.get("library_path"),
            source=raw.get("source"),
            compile_options=dict(raw.get("compile_options") or {}),
            function_constants=dict(raw.get("function_constants") or {}),
            dispatch_kind=str(raw.get("dispatch_kind", "threads") or "threads"),
            grid=_dim3(raw.get("grid")),
            threads_per_threadgroup=_dim3(raw.get("threads_per_threadgroup")),
            threadgroup_memory={str(k): int(v) for k, v in (raw.get("threadgroup_memory") or {}).items()},
            buffers=[_parse_buf(b) for b in (raw.get("buffers") or []) if isinstance(b, dict)],
            bytes_args=bytes_args,
            origin=str(raw.get("origin", "") or ""),
            seq=int(raw.get("seq", 0) or 0),
            command_buffer=int(raw.get("command_buffer", 0) or 0),
            pid=int(raw.get("pid", 0) or 0),
            epoch=int(raw.get("epoch", 0) or 0),
            resources=[_parse_buf(r) for r in (raw.get("resources") or []) if isinstance(r, dict)],
            pointer_fixups=list(raw.get("pointer_fixups") or []),
            nil_buffers=[int(x) for x in (raw.get("nil_buffers") or [])],
        )

    @classmethod
    def from_json(cls, s: str) -> Dispatch:
        raw = json.loads(s)
        if not isinstance(raw, dict):
            raise ValueError("dispatch JSON must be an object with 'kernel'")
        return cls._from_dict(raw)


def load_jsonl(path: str, notes: list | None = None) -> list[Dispatch]:
    p = Path(path)
    if not p.is_file():
        return []
    out: list[Dispatch] = []
    with p.open("r", encoding="utf-8", errors="replace") as fh:
        for lineno, line in enumerate(fh, 1):
            s = line.strip()
            if not s:
                continue
            try:
                raw = json.loads(s)
                if isinstance(raw, dict) and "kernel" in raw:
                    out.append(Dispatch._from_dict(raw))
            except (TypeError, ValueError) as exc:
                if notes is not None:
                    notes.append(f"{p.name}:{lineno}: skipped ({exc})")
    return out


@dataclass
class Finding:
    kind: str
    tier: str
    kernel: str
    message: str
    line: int = 0
    src: str = ""
    thread: tuple[Any, ...] | None = None
    other_thread: tuple[Any, ...] | None = None
    address: str | None = None
    dispatch_origin: str = ""
    details: dict[str, Any] = field(default_factory=dict)
    witness: tuple[Any, ...] | None = field(default=None, compare=False, repr=False)
    obs: dict[str, Any] | None = field(default=None, compare=False, repr=False)

    def key(self) -> tuple[Any, ...]:
        return (self.kind, self.kernel, self.line, (self.details or {}).get("code"))

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        del d["witness"], d["obs"]
        return d
