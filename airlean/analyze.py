"""Frozen public data model and Lean 4 native analysis pipeline (`tests/api-v1.json`).

All analysis, validation, Stage B/C evaluation, hazard extraction, coverage rollup, and verdict
decisions run natively inside compiled Lean 4 (`airlean-bin cli analyze`). This module provides
the frozen public Python types (`Dispatch`, `BufferBinding`, `Finding`, `Coverage`, `Analysis`,
`Options`, `load_jsonl`, `run_pipeline`) for `airlean.check()`, `airlean.capture()`, and
`pytest --airlean`.
"""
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
from airlean.errors import CONFIRMED, DEFINITE, RunStatus, ToolError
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


def _noop_log(_msg: str) -> None:
    pass


@dataclass
class Coverage:
    """How much of a recording was analysed (frozen public contract `airlean.analyze.Coverage`)."""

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
    inter_dispatch: str = "checked"
    gpu_validation: str = "on"
    recording: list[str] = field(default_factory=list)
    recorder: list[str] = field(default_factory=list)
    recorder_counts: dict[str, int] = field(default_factory=dict)
    crashed: bool = False

    def fraction(self) -> float:
        return (self.full / self.launches) if self.launches else 1.0

    def none_analysed(self) -> bool:
        return self.launches > 0 and self.full == 0 and not self.sampled and not self.time_limited

    def to_dict(self) -> dict[str, Any]:
        return {
            "launches": self.launches,
            "full": self.full,
            "sampled": list(self.sampled),
            "time_limited": list(self.time_limited),
            "generated_inputs": self.generated,
            "represented": self.represented,
            "from_cache": self.from_cache,
            "apple_replayed": self.apple_replayed,
            "not_analysed": dict(self.not_analysed),
            "apple_not_replayed": dict(self.apple_not_replayed),
            "replay_failed": dict(self.replay_failed),
            "lean_cannot_check": dict(self.lean_cannot_check),
            "lean_no_checker": dict(self.lean_no_checker),
            "inter_dispatch": self.inter_dispatch,
            "gpu_validation": self.gpu_validation,
            "recording": list(self.recording),
            "recorder": list(self.recorder),
            "recorder_counts": dict(self.recorder_counts),
            "crashed": self.crashed,
        }


@dataclass
class Analysis:
    """Result of `run_pipeline` / `airlean.check` (frozen public contract `airlean.Analysis`)."""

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
    """Pipeline options (frozen public contract `airlean.Options`)."""

    gpu: bool = True
    sem: bool = True
    hazard: bool = True
    symb: bool = False
    triage: bool = False
    diffexec: bool = False
    diffexec_max: int = 8
    diffexec_time_limit: float = 15.0
    diffexec_sample: int = 4
    diffexec_budget: float = 30.0
    precision: bool = False
    repeats: int = 1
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
    cache: bool = False
    resume: Any = None
    unchanged: frozenset[Any] = frozenset()
    changed_code: frozenset[Any] = frozenset()
    live: Any = None
    progress: Callable[..., Any] | None = None
    log: Callable[[str], Any] = _noop_log
    suppress: str | Path | None = None


def _coverage_list(val: Any, prefix: str) -> list[str]:
    if isinstance(val, bool) or val is None:
        return []
    if isinstance(val, int):
        return [f"{prefix}#{i + 1}" for i in range(max(0, val))]
    if isinstance(val, (list, tuple)):
        return [str(x) for x in val]
    return []


def _parse_finding(raw: dict[str, Any]) -> Finding:
    th = raw.get("thread")
    oth = raw.get("other_thread")
    details: dict[str, Any] = dict(raw["details"]) if isinstance(raw.get("details"), dict) else {}
    for key in ("fingerprint", "rule", "air_anchor", "source", "seq", "owner", "group", "suppressed_bool"):
        if key in raw and key not in details and raw[key] is not None:
            details[key] = raw[key]
    if "suppressed" not in details:
        sup_val = raw.get("suppressed")
        sup_bool = bool(raw.get("suppressed_bool"))
        if sup_val:
            details["suppressed"] = sup_val
        elif sup_bool:
            details["suppressed"] = True
        elif "suppressed" in raw:
            details["suppressed"] = sup_val
    return Finding(
        kind=str(raw.get("kind", "")),
        tier=str(raw.get("tier", "suspect")),
        kernel=str(raw.get("kernel", "")),
        message=str(raw.get("message", "")),
        line=int(raw.get("line", 0) or 0),
        src=str(raw.get("src", "") or ""),
        thread=(tuple(tuple(x) for x in th) if isinstance(th, list) and len(th) == 2 else None),
        other_thread=(tuple(tuple(x) for x in oth) if isinstance(oth, list) and len(oth) == 2 else None),
        address=raw.get("address"),
        dispatch_origin=str(raw.get("dispatch_origin", "") or ""),
        details=details,
    )


def _analysis_from_json(doc: dict[str, Any], ds: list[Dispatch], o: Options) -> Analysis:
    findings = [_parse_finding(f) for f in (doc.get("findings") or []) if isinstance(f, dict)]
    cov_raw = doc.get("coverage") or {}
    cov = Coverage(
        launches=int(cov_raw.get("launches", len(ds)) or 0),
        full=int(cov_raw.get("full", 0) or 0),
        sampled=_coverage_list(cov_raw.get("sampled"), "sampled"),
        time_limited=_coverage_list(cov_raw.get("time_limited"), "time_limited"),
        generated=int(cov_raw.get("generated_inputs", cov_raw.get("generated", 0)) or 0),
        represented=int(cov_raw.get("represented", 0) or 0),
        from_cache=int(cov_raw.get("from_cache", 0) or 0),
        apple_replayed=int(cov_raw.get("apple_replayed", 0) or 0),
        not_analysed=dict(cov_raw.get("not_analysed") or {}),
        apple_not_replayed=dict(cov_raw.get("apple_not_replayed") or {}),
        inter_dispatch=str(cov_raw.get("inter_dispatch", "off" if not o.hazard else "checked")),
        gpu_validation=str(cov_raw.get("gpu_validation", "off" if not o.gpu else "on")),
        recording=list(cov_raw.get("recording") or []),
        recorder=list(cov_raw.get("recorder") or []),
        recorder_counts=dict(cov_raw.get("recorder_counts") or {}),
        crashed=bool(cov_raw.get("crashed", False)),
    )
    status = RunStatus(
        tool_failures=list(doc.get("tool_failures") or []),
        untrusted=list(doc.get("untrusted") or []),
    )
    return Analysis(
        findings=findings,
        stats=dict(doc.get("stats") or {}),
        not_analysed=[
            (str(item[0]), str(item[1]))
            for item in (doc.get("not_analysed") or [])
            if isinstance(item, (list, tuple)) and len(item) == 2
        ],
        status=status,
        coverage=cov,
        kernels=sorted({d.kernel for d in ds if d.kernel}),
    )


def run_pipeline(
    ds: list[Dispatch],
    rec: str | Path | None = None,
    opts: Options | None = None,
) -> Analysis:
    """Run the compiled Lean 4 native analysis pipeline on recording `rec` or dispatches `ds`."""
    o = opts or Options()
    bin_path = leanexe.require(leanexe.PROD_BIN, "the native analysis pipeline")
    tmp_ctx: tempfile.TemporaryDirectory[str] | None = None
    rec_path: Path
    if rec is not None and Path(rec).is_file():
        rec_path = Path(rec)
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="airlean-pipe-")
        rec_path = Path(tmp_ctx.name) / "dispatches.jsonl"
        rec_path.write_text("".join(d.to_json() + "\n" for d in ds), encoding="utf-8")
        meta_path = rec_path.with_name(rec_path.name + ".meta.jsonl")
        meta_path.write_text('{"phase":"start","pid":0,"epoch":0}\n', encoding="utf-8")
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
        if o.max_per_kernel:
            argv.extend(["--max-per-kernel", str(o.max_per_kernel)])
        if o.suppress:
            argv.extend(["--suppress", str(o.suppress)])
        for k in o.kernels:
            argv.extend(["--kernel", str(k)])
        for k in o.skip_kernels:
            argv.extend(["--skip-kernel", str(k)])
        env = {k: v for k, v in os.environ.items() if not k.startswith(("DYLD_", "MTLREC_"))}
        env.setdefault("LEAN_ABORT_ON_PANIC", "1")
        proc = subprocess.run(argv, capture_output=True, text=True, env=env)
        raw = proc.stdout.strip()
        if proc.returncode not in (0, 1, 3, 4) or (proc.returncode == 4 and not raw):
            detail = (
                proc.stderr.strip()
                or raw
                or f"native Lean pipeline failed (exit {proc.returncode})"
            )
            raise ToolError(detail)
        if not raw:
            return Analysis(coverage=Coverage(launches=len(ds)))
        try:
            doc = json.loads(raw.splitlines()[-1])
        except json.JSONDecodeError as exc:
            raise ToolError(f"native Lean pipeline returned invalid JSON: {exc}") from exc
        if not isinstance(doc, dict):
            raise ToolError("native Lean pipeline returned non-object JSON")
        return _analysis_from_json(doc, ds, o)
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


# --- In-process check() & capture() API ---

NOT_RECORDED = (
    "this process is not recorded: AIRLean's recorder must be loaded when the program starts. "
    "Start it under the recorder: `eval \"$(airlean env)\"` in a shell, then run the program "
    "there; or `pytest --airlean` for tests; or check the whole program with "
    "`airlean check -- python PROGRAM` (docs/usage.md)")

# environment variables that make a child process load the recorder or the Python hook:
# removed while AIRLean's own analysis starts its worker processes
RECORDER_VARS = ("DYLD_INSERT_LIBRARIES", "MTLREC_OUT", "MTLREC_TORCH_EXTENTS")


class NotRecordedError(RuntimeError):
    """check / capture in a process the recorder was not loaded into at its start."""


@dataclass
class Capture:
    """What `with capture() as cap` recorded: `analysis` is set when the block ends normally."""
    recording: Path
    analysis: Analysis | None = None

    @property
    def findings(self) -> list[Finding]:
        return self.analysis.findings if self.analysis is not None else []


def synchronize() -> None:
    """Wait for the GPU work MLX and PyTorch (MPS) have submitted, if they are imported."""
    mx = sys.modules.get("mlx.core")
    if mx is not None:
        mx.synchronize()
    torch = sys.modules.get("torch")
    if torch is not None and torch.backends.mps.is_available():
        torch.mps.synchronize()


def evaluate(*trees: Any) -> None:
    """Evaluate the MLX arrays in `trees` (nested lists, tuples and dicts), if MLX is imported:
    MLX is lazy, so an array's GPU work runs when it is evaluated."""
    mx = sys.modules.get("mlx.core")
    if mx is None:
        return
    from mlx.utils import tree_flatten
    dest: list[tuple[str, Any]] = []
    tree_flatten(list(trees), destination=dest)
    arrays = [v for _, v in dest if isinstance(v, mx.array)]
    if arrays:
        mx.eval(arrays)


def move(path: str | Path) -> None:
    """Synchronize and record into `path` from now on (client.rotate); children started later
    follow. Then synchronize again: MLX keeps an empty command buffer open after synchronizing,
    and its "cb" event is in the file left behind; committing it now means later work goes to
    command buffers created in this file (the hazard checker would not know their queue)."""
    resolved = str(Path(path).expanduser().resolve())
    synchronize()
    client.rotate(resolved)
    os.environ["MTLREC_OUT"] = resolved
    synchronize()


def begin(rec: Path) -> str:
    """Move the recorder to `rec` (move); return the recording it leaves."""
    if not client.running():
        raise NotRecordedError(NOT_RECORDED)
    main = os.environ.get("MTLREC_OUT")
    if not main:
        raise NotRecordedError("MTLREC_OUT is not set in os.environ: the recording to return to is unknown")
    main = str(Path(main).expanduser().resolve())
    move(rec)
    return main


def _inside(path_str: str | None, folder: Path) -> bool:
    """Whether `path_str` points inside `folder` (resolved for symlinks)."""
    if not path_str:
        return False
    try:
        return Path(path_str).resolve().is_relative_to(folder.resolve())
    except OSError:
        return False


def end(scratch: Path) -> None:
    """Move the recorder to `scratch`, so the piece's recording is complete."""
    move(scratch)


def default_options() -> Options:
    """Default `analyze.Options` (`workers=1`) passed by `check` and `capture` to the native
    `airlean-bin cli analyze` pipeline."""
    return Options(workers=1)


def analyse(rec: Path, options: Options | None = None) -> Analysis:
    """run_pipeline on recording `rec` (analyze.Analysis), paused, with child processes started
    without the recorder. A recording without launches is not clean: status.untrusted says so.
    options: analyze.Options (default_options())."""
    saved = {
        k: os.environ.pop(k)
        for k in list(os.environ)
        if k in RECORDER_VARS or k.startswith(("DYLD_", "MTLREC_"))
    }
    try:
        with client.paused():
            ds = load_jsonl(str(rec))
            res = run_pipeline(ds, str(rec), options or default_options())
    finally:
        os.environ.update(saved)
    if not res.coverage.launches and not any(
        "no launches" in u.lower() or "nothing was recorded" in u.lower()
        for u in res.status.untrusted
    ):
        res.status.untrusted.append("nothing was recorded")
    return res


def new_folder(kind: str) -> Path:
    """A new private folder for the recordings of one piece, under <out>/recordings/KIND."""
    from airlean.lean import recordings
    base = recordings(kind)
    base.mkdir(mode=0o700, parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(prefix=f"{os.getpid()}-", dir=base))


@contextmanager
def capture(options: Options | None = None, keep: bool = False) -> Iterator[Capture]:
    """Record the GPU work of the block and analyse it when the block ends normally; the
    analysis (analyze.Analysis) is then `cap.analysis`, its findings `cap.findings`. GPU work
    the block leaves unevaluated (lazy MLX arrays) is not part of it: evaluate the results
    inside the block. options: analyze.Options (default_options()); keep: keep the recording
    (`cap.recording`)."""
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
            except Exception as e:  # noqa: BLE001 - best-effort restore; do not mask original begin() error
                warnings.warn(
                    f"airlean: failed to restore main recording {main_before} after begin() error: {e}",
                    RuntimeWarning,
                    stacklevel=2,
                )
        if not _inside(os.environ.get("MTLREC_OUT"), folder):
            shutil.rmtree(folder, ignore_errors=True)
        raise
    ok = False
    primary_exc: BaseException | None = None
    try:
        yield cap
        ok = True
    except BaseException as exc:
        primary_exc = exc
        raise
    finally:
        try:
            if ok:
                end(folder / "analysis.jsonl")
                cap.analysis = analyse(cap.recording, options)
        except BaseException as exc:
            primary_exc = exc
            raise
        finally:
            try:
                move(main)
            except Exception as e:  # noqa: BLE001 - do not mask primary body/analysis exception
                if primary_exc is None:
                    raise
                warnings.warn(
                    f"airlean: failed to restore main recording {main} during cleanup: {e}",
                    RuntimeWarning,
                    stacklevel=2,
                )
            finally:
                if not keep and not _inside(os.environ.get("MTLREC_OUT"), folder):
                    shutil.rmtree(folder, ignore_errors=True)


def check(
    fn: Callable[..., Any],
    *args: Any,
    options: Options | None = None,
    keep: bool = False,
    **kwargs: Any,
) -> Analysis:
    """Call fn(*args, **kwargs) with its GPU work recorded, and return the analysis of that work
    (analyze.Analysis: findings, coverage, status). MLX arrays among the arguments are evaluated
    first, and those in fn's result after it. An exception from fn propagates, unanalysed.
    `options` and `keep` are capture's, not fn's."""
    if not client.running():
        raise NotRecordedError(NOT_RECORDED)
    evaluate(args, kwargs)
    with capture(options=options, keep=keep) as cap:
        evaluate(fn(*args, **kwargs))
    assert cap.analysis is not None
    return cap.analysis
