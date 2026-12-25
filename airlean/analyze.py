"""Thin Python SDK boundary for `airlean.run_pipeline`, `Options`, `Analysis`, and `Coverage`.

All analysis, validation, Stage B/C evaluation, hazard extraction, coverage rollup, and verdict
decisions run natively inside compiled Lean 4 (`airlean-bin cli analyze`). This module preserves
the frozen public Python API (`tests/contracts/api-v1.json`) for `airlean.check()`, `airlean.capture()`,
and `pytest --airlean`.
"""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from airlean.dispatch import CONFIRMED, DEFINITE, Dispatch, Finding
from airlean.errors import RunStatus, ToolError
from airlean.lean import exe as leanexe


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
