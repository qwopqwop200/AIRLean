"""Live validation: `check --live-validation`.

Stage A replays one launch at a time, so it cannot check launches it cannot rebuild: MPS and
MPSGraph pipelines, stitched libraries, Core ML. This runs the program a second time (not the
recorded run) under Metal's shader validation, which instruments every pipeline the process
builds, linked and Apple functions included, and under the API validation layer, with the
recorder writing no snapshots. Each shader-validation report names the kernel; the recorder's
lines of that run say whether the kernel is Apple code and whether its pipeline may come from a
binary archive.

Tiers (findings source "live-validation", a preview checker), decided by verdictcheck (`live`,
lean/AIRLean/Verdict/Replays.lean `liveTier`), which also parses the reports:
  * validation replaces an invalid load by zero and drops an invalid store, so every later
    result of the run may differ from a run without validation: only the first report of the
    run can be CONFIRMED, and only an invalid load or store in a kernel that is not Apple code
    and whose name stands for one code in both runs (a report names its kernel only); every
    later report is SUSPECT;
  * Apple code (airlean.engine.pipeline.apple_origin) is SUSPECT;
  * a launch whose pipeline was built with binary archives may run code validation did not
    instrument: such kernels are counted as "validation coverage unknown", never as checked.
The API layer's curated messages become `api-validation` findings, as in a recording made with
record(api_validation=True) (airlean/hazard/apicheck.py).
"""
from __future__ import annotations

import re
import subprocess
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from types import SimpleNamespace

from airlean.dispatch import Finding

ENV = dict(MTL_SHADER_VALIDATION="1", MTL_SHADER_VALIDATION_REPORT_TO_STDERR="1")
MAX_REPORTS = 200           # shader-validation reports kept per run
MAX_LINES = 40              # lines kept per report (the allocation stack trace is long)
_KERNEL = re.compile(r'(?:executing|used in) (?:compute|kernel) function:? "([^"]+)"')
_OOB = ("oob-read", "oob-write")


_UNFRAMED_START = re.compile(
    r"^(?:Invalid (?:Metal usage:|(?:device|constant|threadgroup|thread) (?:load|store|atomic)|"
    r"(?:load|store|atomic))|Stack Overflow executing (?:compute|kernel) function)"
)


class Reports:
    """A stderr sink for recorder.run_program: keeps the shader-validation reports — both the
    `====`-delimited blocks emitted by macOS 27+ and the blank-line-delimited blocks starting
    with `Invalid ...` / `Stack Overflow ...` emitted by macOS 15/26 — of the program's stderr,
    at most MAX_REPORTS of MAX_LINES lines, and passes nothing on. A `====` block that is not a
    report is the program's own text (unittest writes one such line before each failure): its
    closing line opens the next block instead. Memory stays bounded whatever the program prints."""

    def __init__(self):
        self.reports: list = []
        self.dropped = 0
        self._cur: list | None = None
        self._framed = False
        self._buf = b""

    def write(self, chunk: bytes) -> None:
        *lines, self._buf = (self._buf + chunk).split(b"\n")
        self._buf = self._buf[-(1 << 16):]
        for raw in lines:
            self._line(raw.decode(errors="replace").strip())

    def flush(self) -> None:
        if self._buf:
            tail, self._buf = self._buf.decode(errors="replace").strip(), b""
            if tail:
                self._line(tail)
        if self._cur is not None and not self._framed:
            self._commit(self._cur)
            self._cur = None

    def _commit(self, cur: list) -> None:
        if not (kernel_of(cur) or any(x.startswith("Invalid") or x.startswith("Stack Overflow") for x in cur)):
            return
        if len(self.reports) < MAX_REPORTS:
            self.reports.append(cur)
        else:
            self.dropped += 1

    def _line(self, s: str) -> None:
        if len(s) >= 20 and not s.strip("="):
            cur = self._cur
            if cur is None:
                self._cur, self._framed = [], True
                return
            if not self._framed:
                self._commit(cur)
                self._cur, self._framed = [], True
                return
            if not (kernel_of(cur) or any(x.startswith("Invalid") or x.startswith("Stack Overflow") for x in cur)):
                self._cur, self._framed = [], True
                return
            self._commit(cur)
            self._cur, self._framed = None, False
        elif not s:
            if self._cur is not None and not self._framed:
                self._commit(self._cur)
                self._cur = None
        elif self._cur is None:
            if _UNFRAMED_START.match(s):
                self._cur, self._framed = [s], False
        elif not self._framed and _UNFRAMED_START.match(s):
            self._commit(self._cur)
            self._cur, self._framed = [s], False
        elif len(self._cur) < MAX_LINES:
            self._cur.append(s)


@dataclass
class LiveRun:
    rec: Path                                   # the live run's recording (no snapshots)
    reports: list = field(default_factory=list)  # Reports.reports
    dropped: int = 0                            # reports over MAX_REPORTS
    status: object = None                       # recorder.ProgramStatus of the run


def run(cmd: list | str, rec: Path, timeout: float | None = None, resign_copy: bool = False) -> LiveRun:
    """Run `cmd` once more under shader and API validation, recorded into `rec` without
    snapshots. Its output goes nowhere; the validation reports are kept (Reports)."""
    from airlean.record.recorder import record
    sink = Reports()
    record(cmd, rec, snapshot=False, env=ENV, check=False, tee=(subprocess.DEVNULL, sink),
           timeout=timeout, partial=True, extents=False, events=False, api_validation=True,
           resign_copy=resign_copy)
    sink.flush()
    return LiveRun(Path(rec), sink.reports, sink.dropped, record.last_status)


def kernel_of(report: list) -> str | None:
    for s in report:
        if m := _KERNEL.search(s):
            return m.group(1)
    return None


def findings(live: LiveRun, ds: list) -> tuple[list, str]:
    """The findings of a live run and its line for the coverage block. `ds`: the dispatches of
    the recorded run; a finding's witness is the first of them that ran its kernel, so it is
    labelled (owner, Apple code) like the other findings of that launch."""
    from airlean.dispatch import load_jsonl
    from airlean.engine.pipeline import apple_origin, code_id, tag_code
    from airlean.gpu.check import frame_src
    from airlean.lean import verdict
    live_ds = load_jsonl(str(live.rec)) if live.rec.exists() else []
    apple, archives, first, codes = {}, set(), {}, {}
    for d in [*ds, *live_ds]:
        codes.setdefault(d.kernel, set()).add(code_id(d))
    for d in live_ds:
        if why := apple_origin(d):
            apple.setdefault(d.kernel, why)
        if (d.extra or {}).get("binary_archives"):
            archives.add(d.kernel)
    for d in ds:
        first.setdefault(d.kernel, d)
    # verdictcheck (`live`, Verdict.liveTier) parses the reports and decides their tiers; a report
    # names its kernel only, so it is told every code under that name in both runs
    reqs = []
    for rep in live.reports:
        kernel = kernel_of(rep) or "<unknown kernel>"
        why = apple.get(kernel) or (apple_origin(first[kernel]) if kernel in first else None)
        reqs.append({"lines": rep, "apple": bool(why), "codes": sorted(codes.get(kernel, ()))})
    answers = verdict.decide("live validation", {"op": "live", "reports": reqs})["reports"] if reqs else []
    out = []
    for i, (rep, reports) in enumerate(zip(live.reports, answers)):
        kernel = kernel_of(rep) or "<unknown kernel>"
        why = apple.get(kernel) or (apple_origin(first[kernel]) if kernel in first else None)
        for v in reports:
            kind, tier = v["kind"], v["tier"]
            where = (f"{v['space']} offset {v['offset']}" if v["offset"] is not None
                     else f"{v['space']} {v['address']}" if v["address"] else "")
            text = rep[0][:300] if rep else "?"
            msg = (f"shader validation of a second run of the program: invalid {v['op']} at {where}"
                   if kind in _OOB else f"shader validation of a second run of the program: {text}")
            if i:
                msg += ("; an earlier report of the run may have caused it (validation zero-fills "
                        "invalid loads and drops invalid stores)")
            d = first.get(kernel)
            f = Finding(kind=kind, tier=tier, kernel=kernel, message=msg,
                        src=frame_src(d, v["frame"]) if d else "",
                        details=dict(source="live-validation", order=i, raw=rep[:3],
                                     **({"gpu_frame": v["frame"]} if v["frame"] else {}),
                                     **({"apple_code": why} if why else {})))
            out.append(tag_code([f], d)[0] if d else f)
    # the API layer's messages of the same run
    from airlean.hazard.apicheck import check_validation
    from airlean.record.reader import meta_images
    if live.rec.exists():
        for (pid, epoch), im in meta_images(live.rec).items():
            out += check_validation(SimpleNamespace(pid=pid, epoch=epoch), im)
    kernels = Counter(d.kernel for d in live_ds)
    note = f"live run: {len(live_ds)} launches of {len(kernels)} kernels under shader validation"
    if live.reports or live.dropped:
        note += f", {len(live.reports) + live.dropped} reports"
    if archives:
        note += (f"; validation coverage unknown for {len(archives)} kernels whose pipelines may come "
                 f"from binary archives ({', '.join(sorted(archives)[:3])}{', ...' if len(archives) > 3 else ''})")
    if live.status is not None and not live.status.ok():
        note += f"; the live run {live.status.describe()}"
    return out, note

