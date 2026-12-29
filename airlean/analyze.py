"""Frozen public data model, Lean 4 native analysis pipeline, and in-process `check`/`capture` API."""
from __future__ import annotations

import base64
import json
import os
import shutil
import subprocess
import sys
import tempfile
import warnings
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean import client
from airlean import lean as leanexe
from airlean.errors import CONFIRMED, DEFINITE, RunStatus, ToolError, UsageError
from airlean.errors import SUSPECT as SUSPECT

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
    "memoryless-load-store", "msaa-resolve-conflict", "render-feedback-loop",
    "render-compute-barrier", "quad-derivative-after-discard", "quad-derivative-divergent",
    "mesh-output-oob", "mesh-prim-count-race", "rt-blas-tlas-hazard", "rt-scratch-race",
    "rt-ift-slot-oob",
})
NOT_RECORDED = (
    "this process is not recorded: AIRLean's recorder must be loaded when the program starts. "
    "Start it under the recorder: `eval \"$(airlean env)\"`, `pytest --airlean`, or "
    "`airlean check -- python PROGRAM` (docs/usage.md)"
)
RECORDER_VARS = ("DYLD_INSERT_LIBRARIES", "MTLREC_OUT", "MTLREC_TORCH_EXTENTS")


def _b64_decode(val: Any) -> bytes | None:
    if isinstance(val, (bytes, bytearray)):
        return bytes(val)
    return base64.b64decode(val, validate=True) if isinstance(val, str) else None


def _pid_of_origin(origin: str) -> int:
    return next(
        (int(w[8:]) for w in origin.split(" ") if w.startswith("rec:pid=") and w[8:].isascii() and w[8:].isdigit()),
        0,
    )


def _b64_encode(val: bytes | None) -> str | None:
    return base64.b64encode(val).decode("ascii") if isinstance(val, (bytes, bytearray)) else None


def _opt_int(val: Any) -> int | None:
    return None if val is None else int(val)


_BUF_KEYS = frozenset(
    "index length offset buffer_id alloc_length data data_b64 data_valid logical_length gpu_address "
    "data_before data_before_b64 extent extent_src".split()
)
_BYTES_KEYS = frozenset(("index", "data", "attribute_stride"))
_DISPATCH_KEYS = frozenset(
    "kernel library_kind library_path source compile_options function_constants dispatch_kind grid "
    "threads_per_threadgroup threadgroup_memory buffers bytes_args origin seq command_buffer pid "
    "epoch resources pointer_fixups nil_buffers".split()
)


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

    def _to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            **self.extra, "index": self.index, "length": self.length, "offset": self.offset,
            "buffer_id": self.buffer_id, "alloc_length": self.alloc_length,
            "data_valid": self.data_valid, "logical_length": self.logical_length,
            "gpu_address": self.gpu_address,
        }
        if self.data is not None:
            d["data"] = _b64_encode(self.data)
        if self.data_before is not None:
            d["data_before"] = _b64_encode(self.data_before)
        if self.extent is not None:
            d["extent"] = list(self.extent)
        if self.extent_src is not None:
            d["extent_src"] = self.extent_src
        return d

    @classmethod
    def _from_dict(cls, b: dict[str, Any]) -> BufferBinding:
        ext = b.get("extent")
        raw_data = b["data_b64"] if b.get("data_b64") is not None else b.get("data")
        raw_before = b["data_before_b64"] if b.get("data_before_b64") is not None else b.get("data_before")
        return cls(
            index=int(b.get("index", 0)), length=int(b.get("length", 0)), offset=int(b.get("offset", 0)),
            buffer_id=str(b.get("buffer_id") or ""), alloc_length=_opt_int(b.get("alloc_length")),
            data=_b64_decode(raw_data), data_valid=bool(b.get("data_valid", False)),
            logical_length=_opt_int(b.get("logical_length")), gpu_address=_opt_int(b.get("gpu_address")),
            data_before=_b64_decode(raw_before),
            extent=(int(ext[0]), int(ext[1])) if isinstance(ext, list) and len(ext) == 2 else None,
            extent_src=b.get("extent_src"),
            extra={k: v for k, v in b.items() if k not in _BUF_KEYS},
        )


@dataclass
class BytesBinding:
    index: int
    data: bytes
    attribute_stride: int | None = None
    extra: dict[str, Any] = field(default_factory=dict)


@dataclass
class Dispatch:
    """Recorded or constructed compute dispatch.

    ``Dispatch()`` defaults ``dispatch_kind`` to ``"threads"``, while
    ``Dispatch._from_dict()`` defaults an omitted ``dispatch_kind`` to
    ``"threadgroups"`` to match ``lean/AIRLean/Rec/Recording.lean``.
    """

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
        return {
            **self.extra, "kernel": self.kernel, "library_kind": self.library_kind,
            "library_path": self.library_path, "source": self.source,
            "compile_options": self.compile_options, "function_constants": self.function_constants,
            "dispatch_kind": self.dispatch_kind or "threads", "grid": list(self.grid),
            "threads_per_threadgroup": list(self.threads_per_threadgroup),
            "threadgroup_memory": self.threadgroup_memory,
            "buffers": [b._to_dict() for b in self.buffers],
            "bytes_args": [
                {**b.extra, "index": b.index, "data": _b64_encode(b.data) or "",
                 **({"attribute_stride": b.attribute_stride} if b.attribute_stride is not None else {})}
                for b in self.bytes_args
            ],
            "origin": self.origin, "seq": self.seq, "command_buffer": self.command_buffer,
            "pid": self.pid, "epoch": self.epoch, "resources": [r._to_dict() for r in self.resources],
            "pointer_fixups": self.pointer_fixups, "nil_buffers": self.nil_buffers,
        }

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), separators=(",", ":"))

    @classmethod
    def _from_dict(cls, raw: dict[str, Any]) -> Dispatch:
        if "kernel" not in raw:
            raise ValueError("dispatch JSON must be an object with 'kernel'")
        dim3 = lambda v: tuple(([int(x) for x in (v or [1, 1, 1])][:3] + [1, 1, 1])[:3])
        tgm = raw.get("threadgroup_memory")
        if tgm is not None and not isinstance(tgm, dict):
            raise TypeError("threadgroup_memory must be a dict")
        origin = str(raw.get("origin") or "")
        pid = int(raw["pid"]) if raw.get("pid") is not None else _pid_of_origin(origin)
        return cls(
            kernel=str(raw["kernel"]), library_kind=str(raw.get("library_kind") or "source"),
            library_path=raw.get("library_path"), source=raw.get("source"),
            compile_options=dict(raw.get("compile_options") or {}),
            function_constants=dict(raw.get("function_constants") or {}),
            # Recording.lean defaults omitted dispatch_kind to "threadgroups"; to_dict() always emits it explicitly.
            dispatch_kind=str(raw.get("dispatch_kind") or "threadgroups"),
            grid=dim3(raw.get("grid")), threads_per_threadgroup=dim3(raw.get("threads_per_threadgroup")),
            threadgroup_memory={str(k): int(v) for k, v in (tgm or {}).items()},
            buffers=[BufferBinding._from_dict(b) for b in (raw.get("buffers") or []) if isinstance(b, dict)],
            bytes_args=[
                BytesBinding(int(x["index"]), _b64_decode(x.get("data")) or b"", _opt_int(x.get("attribute_stride")),
                             {k: v for k, v in x.items() if k not in _BYTES_KEYS})
                for x in (raw.get("bytes_args") or []) if isinstance(x, dict) and "index" in x
            ],
            origin=origin, seq=int(raw.get("seq") or 0),
            command_buffer=int(raw.get("command_buffer") or 0), pid=pid,
            epoch=int(raw.get("epoch") or 0),
            resources=[BufferBinding._from_dict(r) for r in (raw.get("resources") or []) if isinstance(r, dict)],
            pointer_fixups=list(raw.get("pointer_fixups") or []),
            nil_buffers=[int(x) for x in (raw.get("nil_buffers") or [])],
            extra={k: v for k, v in raw.items() if k not in _DISPATCH_KEYS},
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
            if not (s := line.strip()):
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


def _noop_log(_msg: str) -> None:
    pass


@dataclass
class Coverage:
    launches: int = 0
    full: int = 0
    sampled: list[str] = field(default_factory=list)
    time_limited: list[str] = field(default_factory=list)
    generated: int = 0
    represented: int = 0
    from_cache: int = 0
    apple_replayed: int = 0
    not_analysed: dict[str, int] = field(default_factory=dict)
    apple_not_replayed: dict[str, int] = field(default_factory=dict)
    replay_failed: dict[str, int] = field(default_factory=dict)
    lean_cannot_check: dict[str, int] = field(default_factory=dict)
    lean_no_checker: dict[str, int] = field(default_factory=dict)
    inter_dispatch: str = "not_run"
    gpu_validation: str = "not_run"
    recording: list[str] = field(default_factory=list)
    recorder: list[str] = field(default_factory=list)
    recorder_counts: dict[str, int] = field(default_factory=dict)
    crashed: bool = False

    def fraction(self) -> float:
        return (self.full / self.launches) if self.launches else 1.0

    def none_analysed(self) -> bool:
        return self.launches > 0 and not (
            self.full or self.sampled or self.time_limited or self.generated or self.represented
        )

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["generated_inputs"] = d.pop("generated")
        return d


@dataclass
class Analysis:
    findings: list[Finding] = field(default_factory=list)
    stats: dict[str, Any] = field(default_factory=dict)
    not_analysed: list[tuple[str, str]] = field(default_factory=list)
    dismissed: list[Finding] = field(default_factory=list)
    status: RunStatus = field(default_factory=RunStatus)
    coverage: Coverage = field(default_factory=Coverage)
    certificates: list[Path] = field(default_factory=list)
    air: dict[str, str] = field(default_factory=dict)
    kernels: list[str] = field(default_factory=list)
    skipped: list[str] = field(default_factory=list)
    disagreements: list[dict[str, Any]] = field(default_factory=list)

    def by_tier(self, tier: str) -> list[Finding]:
        return [f for f in self.findings if f.tier == tier]

    def bugs(self) -> list[Finding]:
        return [f for f in self.findings if f.tier in (CONFIRMED, DEFINITE)]


@dataclass(kw_only=True)
class Options:
    gpu: bool = True
    sem: bool = True
    hazard: bool = True
    symb: bool = False
    triage: bool = False
    diffexec: bool = False
    diffexec_max: int = 50
    diffexec_time_limit: float = 15.0
    diffexec_sample: int = 4
    diffexec_budget: float = 30.0
    precision: bool = False
    repeats: int = 3
    workers: int = 4
    gpu_workers: int | None = None
    sem_time_limit: float = 60.0
    budget: float | None = None
    threadgroups: Any = None
    max_per_kernel: int = 0
    canaries: bool = False
    kernels: tuple[str, ...] = ()
    skip_kernels: tuple[str, ...] = ()
    after_mark: str | None = None
    before_mark: str | None = None
    only: set[Any] | None = None
    preview: bool = False
    witness: bool = False
    allow_gpu: bool = False
    untrusted: bool = False
    cache: bool = False
    resume: Any = None
    unchanged: frozenset[Any] = frozenset()
    changed_code: frozenset[Any] = frozenset()
    live: Any = None
    progress: Callable[..., Any] | None = None
    log: Callable[[str], Any] = _noop_log
    suppress: str | Path | None = None


def _coverage_list(val: Any, prefix: str) -> list[str]:
    if isinstance(val, int) and not isinstance(val, bool):
        return [f"{prefix}#{i + 1}" for i in range(max(0, val))]
    return [str(x) for x in val] if isinstance(val, (list, tuple)) else []


def _parse_thread(v: Any) -> tuple[Any, ...] | None:
    if not isinstance(v, (list, tuple)) or not v:
        return None
    if len(v) == 2 and all(isinstance(x, (list, tuple)) for x in v):
        return tuple(tuple(x) for x in v)
    return tuple(v) if all(not isinstance(x, (list, tuple, dict)) for x in v) else None


def _parse_finding(raw: dict[str, Any]) -> Finding:
    details = dict(raw["details"]) if isinstance(raw.get("details"), dict) else {}
    for k in ("fingerprint", "rule", "air_anchor", "source", "seq", "owner", "group", "suppressed_bool"):
        if raw.get(k) is not None and k not in details:
            details[k] = raw[k]
    if "suppressed" not in details:
        sup_val, sup_bool = raw.get("suppressed"), bool(raw.get("suppressed_bool"))
        if sup_val or sup_bool or "suppressed" in raw:
            details["suppressed"] = sup_val if sup_val else (True if sup_bool else sup_val)
    return Finding(
        kind=str(raw.get("kind") or ""), tier=str(raw.get("tier") or "suspect"),
        kernel=str(raw.get("kernel") or ""), message=str(raw.get("message") or ""),
        line=int(raw.get("line") or 0), src=str(raw.get("src") or ""),
        thread=_parse_thread(raw.get("thread")), other_thread=_parse_thread(raw.get("other_thread")),
        address=raw.get("address"), dispatch_origin=str(raw.get("dispatch_origin") or ""), details=details,
    )


_UNSUPPORTED_OPTION_DEFAULTS: tuple[tuple[str, Any], ...] = (
    ("triage", False),
    ("diffexec_time_limit", 15.0),
    ("diffexec_sample", 4),
    ("diffexec_budget", 30.0),
    ("precision", False),
    ("gpu_workers", None),
    ("sem_time_limit", 60.0),
    ("budget", None),
    ("threadgroups", None),
    ("canaries", False),
    ("after_mark", None),
    ("before_mark", None),
    ("only", None),
    ("witness", False),
    ("cache", False),
    ("resume", None),
    ("unchanged", frozenset()),
    ("changed_code", frozenset()),
    ("live", None),
    ("progress", None),
    ("log", _noop_log),
)


def _analysis_from_json(doc: dict[str, Any], ds: list[Dispatch], o: Options) -> Analysis:
    del o
    c = doc.get("coverage") if isinstance(doc.get("coverage"), dict) else {}
    checks = doc.get("checks") if isinstance(doc.get("checks"), dict) else {}
    inter = c.get("inter_dispatch") or checks.get("inter_dispatch") or "not_run"
    gpu_val = c.get("gpu_validation") or checks.get("stage_a") or "not_run"
    cov = Coverage(
        launches=int(c["launches"]) if c.get("launches") is not None else len(ds), full=int(c.get("full") or 0),
        sampled=_coverage_list(c.get("sampled"), "sampled"),
        time_limited=_coverage_list(c.get("time_limited"), "time_limited"),
        generated=int(c.get("generated_inputs", c.get("generated")) or 0), represented=int(c.get("represented") or 0),
        from_cache=int(c.get("from_cache") or 0), apple_replayed=int(c.get("apple_replayed") or 0),
        not_analysed=dict(c.get("not_analysed") or {}), apple_not_replayed=dict(c.get("apple_not_replayed") or {}),
        replay_failed=dict(c.get("replay_failed") or {}), lean_cannot_check=dict(c.get("lean_cannot_check") or {}),
        lean_no_checker=dict(c.get("lean_no_checker") or {}),
        inter_dispatch=str(inter),
        gpu_validation=str(gpu_val),
        recording=list(c.get("recording") or []), recorder=list(c.get("recorder") or []),
        recorder_counts=dict(c.get("recorder_counts") or {}), crashed=bool(c.get("crashed", False)),
    )
    raw_na = doc["not_analysed"] if "not_analysed" in doc and doc["not_analysed"] is not None else (c.get("not_analysed") or [])
    if isinstance(raw_na, dict):
        not_analysed = [(str(k), str(v)) for k, v in raw_na.items()]
    elif isinstance(raw_na, (list, tuple)):
        not_analysed = [(str(x[0]), str(x[1])) for x in raw_na if isinstance(x, (list, tuple)) and len(x) == 2]
    else:
        not_analysed = []
    rec_info = doc.get("recording_info")
    kset = {d.kernel for d in ds if d.kernel} or (
        {str(k["kernel"]) for k in rec_info["kernels"] if isinstance(k, dict) and k.get("kernel")}
        if isinstance(rec_info, dict) and isinstance(rec_info.get("kernels"), list) else set()
    )
    return Analysis(
        findings=[_parse_finding(f) for f in (doc.get("findings") or []) if isinstance(f, dict)],
        stats=dict(doc.get("stats") or {}),
        not_analysed=not_analysed,
        status=RunStatus(tool_failures=list(doc.get("tool_failures") or []), untrusted=list(doc.get("untrusted") or [])),
        coverage=cov, kernels=sorted(kset),
    )


def run_pipeline(ds: list[Dispatch], rec: str | Path | None = None, opts: Options | None = None) -> Analysis:
    """Run the compiled Lean 4 native analysis pipeline on recording `rec` or dispatches `ds`."""
    o = opts or Options()
    unsupported = [name for name, default in _UNSUPPORTED_OPTION_DEFAULTS if getattr(o, name) != default]
    if unsupported:
        raise UsageError(f"unsupported Options field(s) in native Lean pipeline: {', '.join(unsupported)}")
    no_gpu = not o.gpu or bool(os.environ.get("AIRLEAN_NO_GPU"))
    if no_gpu and o.diffexec:
        raise UsageError("diffexec requires GPU replay; cannot be combined with gpu=False or AIRLEAN_NO_GPU")
    bin_path = leanexe.require(leanexe.PROD_BIN, "the native analysis pipeline")
    tmp_ctx: tempfile.TemporaryDirectory[str] | None = None
    if rec is not None:
        if not Path(rec).is_file():
            raise ToolError(f"recording not found: {rec}")
        rec_path = Path(rec).resolve()
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="airlean-pipe-")
        rec_path = Path(tmp_ctx.name) / "dispatches.jsonl"
        rec_path.write_text("".join(d.to_json() + "\n" for d in ds), encoding="utf-8")
        images = sorted({(d.pid, d.epoch) for d in ds}) or [(0, 0)]
        # Emit "requires":["snapshot-validity"] without "commit_recheck" so Recording.applyValidity
        # preserves BufferBinding(data_valid=True) instead of taking the unchecked invalidation branch.
        meta_lines = (
            "".join(
                f'{{"phase":"start","pid":{pid},"epoch":{ep},"requires":["snapshot-validity"]}}\n'
                for pid, ep in images
            )
            + "".join(f'{{"phase":"exit","pid":{pid},"epoch":{ep}}}\n' for pid, ep in images)
        )
        rec_path.with_name(rec_path.name + ".meta.jsonl").write_text(meta_lines, encoding="utf-8")
    try:
        argv = [str(bin_path), "cli", "analyze", str(rec_path), "--json"]
        if not o.gpu or os.environ.get("AIRLEAN_NO_GPU"):
            argv.append("--no-gpu")
        if not o.sem:
            argv.append("--no-sem")
        if not o.hazard:
            argv.append("--no-hazard")
        if o.symb:
            argv.append("--symbolic")
        if o.untrusted:
            argv.append("--untrusted")
        if o.allow_gpu:
            argv.append("--allow-gpu")
        argv.extend(["--repeats", str(o.repeats), "--workers", str(o.workers)])
        if o.diffexec:
            argv.append("--diffexec")
        if o.diffexec or o.diffexec_max != 50:
            argv.extend(["--diffexec-max", str(o.diffexec_max)])
        if o.preview:
            argv.append("--preview")
        if o.max_per_kernel:
            argv.extend(["--max-per-kernel", str(o.max_per_kernel)])
        if o.suppress:
            argv.extend(["--suppress", str(Path(o.suppress).resolve())])
        for k in o.kernels:
            if ks := str(k):
                argv.extend(["--kernel", ks])
        for k in o.skip_kernels:
            if sk := str(k):
                argv.extend(["--skip-kernel", sk])
        env = {k: v for k, v in os.environ.items() if not k.startswith(("DYLD_", "MTLREC_"))}
        env.setdefault("LEAN_ABORT_ON_PANIC", "1")
        proc = subprocess.run(argv, capture_output=True, text=True, encoding="utf-8", errors="replace", env=env)
        raw = proc.stdout.strip()
        if proc.returncode == 2:
            raise UsageError(proc.stderr.strip() or raw or "invalid arguments to native Lean pipeline")
        if proc.returncode not in (0, 1, 3, 4) or (proc.returncode != 0 and not raw):
            raise ToolError(proc.stderr.strip() or raw or f"native Lean pipeline failed (exit {proc.returncode})")
        if not raw:
            raise ToolError("airlean-bin analyze returned empty JSON output")
        try:
            doc = json.loads(raw.split("\n")[-1])
        except json.JSONDecodeError as exc:
            raise ToolError(f"native Lean pipeline returned invalid JSON: {exc}") from exc
        if not isinstance(doc, dict):
            raise ToolError("native Lean pipeline returned non-object JSON")
        sv = doc.get("schema_version")
        if isinstance(sv, bool) or sv != 1:
            raise ToolError(f"native Lean pipeline returned unsupported schema_version: {sv!r}")
        return _analysis_from_json(doc, ds, o)
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


# --- In-process check() & capture() API ---


class NotRecordedError(RuntimeError):
    """check / capture in a process started without the recorder."""


@dataclass
class Capture:
    recording: Path
    analysis: Analysis | None = None

    @property
    def findings(self) -> list[Finding]:
        return self.analysis.findings if self.analysis is not None else []


def synchronize() -> None:
    if (mx := sys.modules.get("mlx.core")) is not None:
        mx.synchronize()
    if (torch := sys.modules.get("torch")) is not None and torch.backends.mps.is_available():
        torch.mps.synchronize()


def evaluate(*trees: Any) -> None:
    if (mx := sys.modules.get("mlx.core")) is None:
        return
    from mlx.utils import tree_flatten
    dest: list[tuple[str, Any]] = []
    tree_flatten(list(trees), destination=dest)
    if arrays := [v for _, v in dest if isinstance(v, mx.array)]:
        mx.eval(arrays)


def move(path: str | Path) -> None:
    resolved = str(Path(path).expanduser().resolve())
    synchronize()
    client.rotate(resolved)
    os.environ["MTLREC_OUT"] = resolved
    synchronize()


def begin(rec: Path) -> str:
    if not client.running():
        raise NotRecordedError(NOT_RECORDED)
    if not (main := os.environ.get("MTLREC_OUT")):
        raise NotRecordedError("MTLREC_OUT is not set in os.environ: the recording to return to is unknown")
    main = str(Path(main).expanduser().resolve())
    move(rec)
    return main


def _inside(path_str: str | None, folder: Path) -> bool:
    try:
        return bool(path_str) and Path(path_str).resolve().is_relative_to(folder.resolve())
    except OSError:
        return False


def end(scratch: Path) -> None:
    move(scratch)


def analyse(rec: Path, options: Options | None = None) -> Analysis:
    saved = {k: os.environ.pop(k) for k in list(os.environ) if k in RECORDER_VARS or k.startswith(("DYLD_", "MTLREC_"))}
    try:
        with client.paused():
            res = run_pipeline(load_jsonl(str(rec)), str(rec), options or Options(workers=1))
    finally:
        os.environ.update(saved)
    if not res.coverage.launches and not any(
        "no launches" in u.lower() or "nothing was recorded" in u.lower() for u in res.status.untrusted
    ):
        res.status.untrusted.append("nothing was recorded")
    return res


def new_folder(kind: str) -> Path:
    base = leanexe.recordings(kind)
    base.mkdir(mode=0o700, parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(prefix=f"{os.getpid()}-", dir=base))


@contextmanager
def capture(options: Options | None = None, keep: bool = False) -> Iterator[Capture]:
    if not client.running():
        raise NotRecordedError(NOT_RECORDED)
    raw_main = os.environ.get("MTLREC_OUT")
    main_before = str(Path(raw_main).expanduser().resolve()) if raw_main else None
    folder = new_folder("api")
    cap = Capture(folder / "capture.jsonl")
    try:
        main = begin(cap.recording)
    except BaseException:
        if main_before and _inside(os.environ.get("MTLREC_OUT"), folder):
            try:
                move(main_before)
            except Exception as e:  # noqa: BLE001
                warnings.warn(f"airlean: failed to restore main recording {main_before}: {e}", RuntimeWarning, stacklevel=2)
        if not _inside(os.environ.get("MTLREC_OUT"), folder):
            shutil.rmtree(folder, ignore_errors=True)
        raise
    ok, primary_exc = False, None
    try:
        yield cap
        ok = True
    except BaseException as exc:
        primary_exc = exc
        raise
    finally:
        try:
            if ok:
                move(folder / "analysis.jsonl")
                cap.analysis = analyse(cap.recording, options)
        except BaseException as exc:
            primary_exc = exc
            raise
        finally:
            try:
                move(main)
            except Exception as e:  # noqa: BLE001
                if primary_exc is None:
                    raise
                warnings.warn(f"airlean: failed to restore main recording {main}: {e}", RuntimeWarning, stacklevel=2)
            finally:
                if not keep and not _inside(os.environ.get("MTLREC_OUT"), folder):
                    shutil.rmtree(folder, ignore_errors=True)


def check(fn: Callable[..., Any], *args: Any, options: Options | None = None, keep: bool = False, **kwargs: Any) -> Analysis:
    if not client.running():
        raise NotRecordedError(NOT_RECORDED)
    evaluate(args, kwargs)
    with capture(options=options, keep=keep) as cap:
        evaluate(fn(*args, **kwargs))
    assert cap.analysis is not None
    return cap.analysis
