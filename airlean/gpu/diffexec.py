"""Stage D: interpreter-vs-GPU differential execution (finding kind `gpu-interp-mismatch`).

A recorded dispatch is run twice from the *same textual AIR*:

  (a) on the real GPU: the .ll the interpreter uses is assembled into a metallib and replayed
      with `airlean.gpu.runner` (so Apple's back end compiles exactly the AIR we interpret),
      `gpu_runs` times;
  (b) in the reference run (`lean_run`): Lean's finder (lean/AIRLean/Sem/Finder.lean, `lake exe
      leaneval` on the launch directory with a `diffexec` key) with stage D's approximations
      (lean/AIRLean/Sem/DiffExec.lean), on the recorded inputs as Lean sets them up
      (lean/AIRLean/Rec/FinderCase.lean). tests/lean/test_diffexec_lean.py compares it with the
      interpreter's run with stage D's hooks (tests/diffexec_ref.py). A launch Lean does not
      take is skipped ("lean: <reason>").

Every output byte the reference run wrote is classified, and only bytes whose reference value is
*determined by the AIR* are compared. Python makes the runs and writes their bytes; verdictcheck
(`stage_d`, lean/AIRLean/Verdict/StageD.lean) reads them and the `.ll` file and decides what is
compared, the tolerances, the caps and the tiers below (`_StageD`). A difference is then a fault after the AIR: Apple's GPU
compiler back end (`fptrunc float -> bfloat` emitted as float -> half) or
hardware behaviour the interpreter does not model.

Byte classes (per binding, per byte; `StageD.exactMismatches` and `StageD.approxCandidates`):

  exact      written by the reference in this run, byte state "clean" (no generated /
             unknown input, no poison / uninitialised / inactive-lane / stale data, no
             schedule-dependent atomic result), and no approximate operation on the value's
             data or control path, and identical over the repeated GPU runs. Compared
             bit-exactly (NaN payloads excepted). Approximate operations are the finder's
             own (as the interpreter's state.APPROX: fast-math division, transcendentals, and
             the back-end deviations of docs/apple-gpu.md 4.1-4.12 that sem labels; Lean is
             at least as approximate, lean/AIRLean/Sem/ApproxRules.lean) plus what this stage
             adds (`DiffExec.mark`): float arithmetic carrying fast-math flags that let the back
             end change the value (fast/reassoc/afn/arcp always; contract when the product is
             inexact; nnan/ninf when a NaN/Inf occurs; nsz when a zero occurs), llvm.fmuladd
             with an inexact product (fused or not is the back end's choice), float SIMD/quad
             sums, products and prefix scans and simdgroup_matrix multiply-accumulate (kept
             approximate although sem models the measured order of 4.9), and the back-end
             choices sem does not model (4.4, 4.5).
  approx     tainted only by approximate operations (exact in a second, 'noapprox' run in
             which these approximations are not tainted), in a binding with a float element
             type. Compared with a tolerance derived by Monte-Carlo arithmetic: the reference
             is re-run `mc_runs` times with every approximate result perturbed by a relative
             2^-10 (plus an absolute term for functions whose error bound is absolute); the
             tolerance is max(16 x the largest deviation seen, 8 ulp, 2^-6 relative). The
             perturbation is >= 2^10 times the per-operation error of the GPU's fast-math
             functions, so a value whose MC spread is small is insensitive to them. An
             infinity is compared as the largest finite value of its sign (`StageD.mcTolerance`).
  other      everything else (not written, tainted by unknown data, nondeterministic on the
             GPU, mixed): never compared.

Tiers:
  CONFIRMED  an exact byte differs, the GPU result is the same in every run, the reference
             ran every threadgroup (no sampling), the kernel uses no atomics and stores no
             pointer-fixup data, no tainted branch controls device stores, no store goes
             through a tainted address, and the reference reports no finding (UB would make
             the divergence the kernel's fault). Also CONFIRMED: the format-confusion
             signature (a bfloat output that holds the IEEE-half encoding of the expected
             value, or the reverse, while it is more than 1/8 off read in its own format) on
             every differing element, two or more of them on the approximate path
             (Lean's Verdict.decide), deterministic, under no cap but sampling, tainted control or
             addresses and a stopped thread (Lean's sigCaps): none of them makes the other
             format's encoding of the right value.
             Also CONFIRMED, with a CONFIRMED `misaligned` finding (details.observed): the only
             interpreter findings are loads whose elements are aligned but whose vector is not
             (sem: SUSPECT misaligned, per-element value), the per-element result differs from
             the deterministic GPU result, and a re-run in which those loads read from the
             address rounded down to R bytes (R = 4, 8 or the vector alignment: Apple's back
             end merges consecutive such loads, docs/apple-gpu.md 3.4) matches the GPU on every
             element it compares, bit-exactly or within its own Monte-Carlo tolerance
             (`StageD.modelStats`).
  SUSPECT    every other reported mismatch (approx bytes beyond tolerance, or an exact
             mismatch under one of the caps); `details["caps"]` says which.

Bindings declared as bytes (`device char*`, as ggml binds every tensor) get the float type of
the kernel's device stores when every device write is a store of that one type and the written
bytes form whole elements (`AirFacts.deviceStoreKind`, `StageD.wholeElements`). Aliasing bindings
of one MTLBuffer are compared once (`StageD.reportOrder`).

Entry point: `python -m airlean.gpu.diffexec <recording.jsonl> [--only KERNEL] [--max N]`.
"""
from __future__ import annotations

import argparse
import contextlib
import itertools
import json
import math
import re
import struct
import sys
import time
from dataclasses import dataclass, field, replace
from pathlib import Path

from airlean.dispatch import CONFIRMED, SUSPECT, Dispatch, Finding
from airlean.errors import ToolError
from airlean.lean import verdict
from airlean.lean.exe import Mismatch

KIND = "gpu-interp-mismatch"

# AIR patterns associated with Apple Metal GPU back-end miscompiles (highest weight first):
# bfloat conversions / bfloat arithmetic, SIMD-group / quad operations, emulated 64-bit ops.
_RISK_BFLOAT_CONV = re.compile(
    r"\bfptrunc\b[^\n]*\bto\s+(?:<\d+\s*x\s*)?bfloat\b"
    r"|\bfpext\s+(?:<\d+\s*x\s*)?bfloat\b"
    r"|@air\.convert\.[^\s(]*bfloat"
)
_RISK_BFLOAT = re.compile(r"\bbfloat\b")
_RISK_SIMD = re.compile(r"@air\.(?:simd_|quad_|simdgroup_matrix)")
_RISK_EMU64 = re.compile(
    r"\b(?:sdiv|udiv|srem|urem)\s+(?:<\d+\s*x\s*)?i64\b"
    r"|@air\.(?:s|u)?mul_hi\.i64"
    r"|\b(?:sitofp|uitofp)\s+(?:<\d+\s*x\s*)?i64\b"
    r"|\b(?:fptosi|fptoui)\b[^\n]*\bto\s+(?:<\d+\s*x\s*)?i64\b"
    r"|\bdouble\b"
)
_RISK_TENSOR = re.compile(r"@air\.(?:matmul2d|convolution2d|tensor_)")
_RISK_RELAXED_MATH = re.compile(r'!"air\.math_mode",\s*i32\s+1\b|"air\.relaxed_math"')


def risk_score_text(text: str) -> tuple[int, list[str]]:
    """Compiler/driver miscompile risk score for textual AIR (`.ll`), used to prioritise the
    default budget-limited Stage D sample. Returns `(score, tags)`; `0` means no risk pattern."""
    score = 0
    tags: list[str] = []
    if _RISK_BFLOAT_CONV.search(text):
        score += 4
        tags.append("bfloat-conv")
    elif _RISK_BFLOAT.search(text):
        score += 3
        tags.append("bfloat")
    if _RISK_SIMD.search(text):
        score += 2
        tags.append("simd-group")
    if _RISK_TENSOR.search(text):
        score += 2
        tags.append("tensor-op")
    if _RISK_RELAXED_MATH.search(text):
        score += 2
        tags.append("relaxed-math")
    if _RISK_EMU64.search(text):
        score += 1
        tags.append("emulated-i64")
    return score, tags


def risk_score(ll_path: str | Path) -> tuple[int, list[str]]:
    """Read textual AIR from `ll_path` and return its `(score, tags)`; `(0, [])` on read error."""
    try:
        text = Path(ll_path).read_text(errors="replace")
    except OSError:
        return 0, []
    return risk_score_text(text)


def dispatch_risk_bonus(d: Dispatch | None, existing_tags: list[str] | tuple[str, ...] = ()) -> tuple[int, list[str]]:
    """Dispatch-level Stage D risk bonus (linked pipelines, pre-offset buffers_before,
    Metal 4.1 relaxed-math compile options), deduplicated against `existing_tags`."""
    if d is None:
        return 0, []
    score = 0
    tags: list[str] = []
    seen = set(existing_tags)
    copts = d.compile_options or {}
    if (copts.get("mathMode") == 1 or copts.get("mathFloatingPointFunctions") == 0) and "relaxed-math" not in seen:
        score += 2
        tags.append("relaxed-math")
    ex = d.extra or {}
    if (ex.get("linked_functions") or ex.get("preloaded_libraries")) and "linked-pipeline" not in seen:
        score += 2
        tags.append("linked-pipeline")
    if any(b.offset > 0 and getattr(b, "data_before", None) for b in d.buffers) and "buffers-before" not in seen:
        score += 1
        tags.append("buffers-before")
    return score, tags


def dispatch_risk_score(ll_path: str | Path | None, d: Dispatch | None = None) -> tuple[int, list[str]]:
    """Combined AIR + dispatch-level Stage D risk score. Adds weight for linked pipelines,
    pre-offset buffer regions (`buffers_before`), and Metal 4.1 relaxed-math compile options."""
    score, tags = risk_score(ll_path) if ll_path else (0, [])
    b_sc, b_tags = dispatch_risk_bonus(d, tags)
    return score + b_sc, tags + b_tags


@dataclass
class DiffOptions:
    gpu_runs: int = 3                 # GPU replays of the same AIR (determinism)
    gpu_timeout: float = 60.0
    isolate: bool = False             # run the GPU replays in a worker subprocess
    time_limit: float = 60.0          # time limit of the first reference run (s)
    full_time: float = 300.0          # re-run every threadgroup for CONFIRMED if the estimate
                                      # for a full run stays below this (s)
    mc_runs: int = 3                  # Monte-Carlo perturbation runs for approx bytes
    mc_rel: float = 2.0 ** -10
    tol_spread: float = 16.0
    tol_ulps: float = 8.0
    tol_rel: float = 2.0 ** -6
    max_report: int = 8               # mismatching elements listed per finding
    shipped_check: bool = True        # also replay the recorded code (shipped binary/source)


# =========================================================================== the reference run

def _nonfinite(x) -> bool:
    if isinstance(x, tuple):
        return any(_nonfinite(v) for v in x)
    if isinstance(x, float):
        return x != x or x in (math.inf, -math.inf)
    return False


@dataclass
class View:
    """Final reference view of one binding."""
    data: bytes
    state: bytes                    # per byte: 1 exact, 2 approximate (nothing generated,
                                    # stale or poison-like), 3 otherwise; 0 not written.
                                    # Approx-only: not exact here, exact in 'noapprox'.
    written: bytearray              # 1 = the run stored to this byte


@dataclass
class InterpRun:
    """Lean's reference run of a launch (`lean_run`)."""
    mode: str
    views: dict                     # binding index -> View
    findings: list
    unsupported: str | None
    notes: list
    tgs_run: list
    total_tgs: int
    elapsed: float
    steps: int
    branch: int | None = None    # line of a non-exact branch that controls device stores
    tainted_dst: int | None = None   # line of a write through a non-exact address
    nonterminating: bool = False
    rounded: int = 0                # loads moved by the merged-load model
    round_failed: int = 0
    tensor_ops: bool = False        # Metal 4 tensor operations (preview model)

    @property
    def full(self) -> bool:
        return len(set(self.tgs_run)) >= self.total_tgs


MAX_THREADGROUPS = 65536            # more: the launch is not run whole (no full re-run)


def lean_run(ll, d: Dispatch, mode: str = "strict", *, tg_sample="auto",
             time_limit: float | None = None, opts: DiffOptions | None = None,
             mc_seed: int = 0, max_steps_per_thread: int = 2_000_000,
             misaligned_round: int = 0, ftz: bool | None = None) -> InterpRun:
    """Stage D's reference run of `d` of AIR file `ll` (the module docstring): `leaneval` on the
    launch directory (`leanstageb.ask`: Lean sets the launch up, lean/AIRLean/Rec/FinderCase.lean) with a
    `diffexec` key (lean/AIRLean/Sem/DiffExec.lean): the finder's run with stage D's
    approximations. mode: 'strict', 'noapprox' (approximate-only results of the operations
    stage D compares with a tolerance are exact) or 'mc' (strict, and approximate results
    perturbed, seed `mc_seed`). misaligned_round: 0 = element-aligned misaligned loads give the
    per-element value; R > 0 = they read from the address rounded down to min(R, vector
    alignment) bytes. ftz: flush fp32 denormals (None: as the module's compile options say).
    time_limit: no threadgroup starts after it (setup included); without it the run takes every
    threadgroup asked for, within `opts.full_time`. A launch Lean does not take (a sparse buffer
    among them) is `unsupported` (stage D skips it). Views: the bytes and classes
    `LeanEval.dxViews` writes per allocation, cut to each buffer binding (`setup`'s bindings)."""
    import numpy as np

    from airlean.engine import sampling
    from airlean.engine.runopts import SemOptions, SemResult
    from airlean.lean import stageb as leanstageb
    opts = opts or DiffOptions()
    t0 = time.time()
    tl = time_limit if time_limit is not None else opts.full_time
    so = SemOptions(time_limit=tl, tg_extra_time=0.0 if mode != "strict" else 5.0, ftz=ftz)
    tpg = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    run = InterpRun(mode, {}, [], None, [], [], tpg[0] * tpg[1] * tpg[2], 0.0, 0)

    def stop(why):
        run.unsupported, run.elapsed = f"lean: {why}", time.time() - t0
        return run
    leanstageb.ready()
    empty = 0 in d.threads_per_threadgroup or 0 in d.threads_per_grid()
    tgs, state = ([], None) if empty else sampling.tg_list(d, so, 0, tg_sample)
    tgs = list(itertools.islice(tgs, MAX_THREADGROUPS + 1))
    if len(tgs) > MAX_THREADGROUPS:
        return stop(f"more than {MAX_THREADGROUPS} threadgroups")
    if tg_sample == "auto":
        tgs += sampling.extra(state, so, len(tgs))
    dx = {"mc_seed": mc_seed if mode == "mc" else None, "mc_rel": opts.mc_rel,
          "round": misaligned_round, "noapprox": mode == "noapprox"}
    if time_limit is not None:
        # no threadgroup starts after the time limit (the interpreter's time limit; the run is
        # then sampled); the threadgroup running then finishes
        dx["stop_after_ms"] = int(1000 * max(0.0, time_limit - (time.time() - t0)))
        tl = 2 * time_limit + 60

    def files(path, r):
        r["dx_files"] = {int(k): (np.fromfile(path / f"dx{k}.data", np.uint8),
                                  np.fromfile(path / f"dx{k}.cls", np.uint8)) for k in r["dx_views"]}
        return r
    r = leanstageb.ask(str(ll), d, tgs, 0, max_steps_per_thread, so, tl,
                       {"diffexec": dx}, read=files)
    if r.get("status") != "ok":
        return stop(r.get("reason") or r.get("status"))
    if "stopped" in r:
        return stop(f"the interpreter stops the launch: {r['stopped']}")
    setup = r["setup"]
    allocs = setup["allocs"]
    for idx, k, start, _w in setup["bindings"]:
        a = allocs[k]
        if a["view"]:
            k = a["view"][0]                        # a view: its holder has all of the MTLBuffer
        else:
            start -= a["sbase"]                     # the case holds the allocation's bytes
        if k not in r["dx_files"]:
            return stop(f"no bytes of buffer({idx})")
        data, cls = r["dx_files"][k]
        n = d.buffer(idx).length
        if start < 0 or start + n > len(data):
            return stop(f"buffer({idx}) outside its allocation")
        c = cls[start:start + n]
        run.views[idx] = View(data[start:start + n].tobytes(), c.tobytes(),
                              bytearray((c != 0).astype(np.uint8).tobytes()))
    run.tgs_run = [tuple(c) for c in r["threadgroups"]]
    res = SemResult()
    res.threadgroups_run = run.tgs_run
    L = leanstageb.Launch(d, setup, res, max_steps_per_thread)
    run.tensor_ops = L.tensor_ops
    run.findings = [leanstageb._finding(L, f) for f in r["findings"]]
    run.steps = r["steps"]
    run.nonterminating = bool(r.get("stopped_nonterminating"))
    dx = r["dx"]
    run.branch, run.tainted_dst = dx["branch"], dx["dst"]
    run.rounded, run.round_failed = dx["rounded"], dx["round_failed"]
    run.elapsed = time.time() - t0
    return run


# =========================================================================== element types

_SCALARS = {"float": 4, "half": 2, "bfloat": 2}      # float element type -> size in bytes


def _decode(kind: str, raw: bytes) -> float:
    if kind == "float":
        return struct.unpack("<f", raw)[0]
    if kind == "half":
        return struct.unpack("<e", raw)[0]
    return struct.unpack("<f", b"\0\0" + raw)[0]


# =========================================================================== comparison

@dataclass
class DiffResult:
    dispatch: Dispatch
    status: str                     # compared | skipped | error
    reason: str = ""
    findings: list = field(default_factory=list)
    stats: dict = field(default_factory=dict)
    caps: list = field(default_factory=list)
    elapsed: float = 0.0

    def to_dict(self) -> dict:
        d = self.dispatch
        return {"seq": d.seq, "kernel": d.kernel, "origin": d.origin, "status": self.status,
                "reason": self.reason, "stats": self.stats, "caps": self.caps,
                "elapsed": round(self.elapsed, 2),
                "findings": [f.to_dict() for f in self.findings]}


def _gpu_runs(d: Dispatch, code: str, n: int, opts: DiffOptions):
    from airlean.gpu.runner import run_on_gpu
    outs = []
    for _ in range(max(1, n)):
        g = run_on_gpu(d, code=code, timeout_s=opts.gpu_timeout, isolate=opts.isolate)
        if g.status != "ok":
            return outs, g
        outs.append(g)
    return outs, None


def gpu_view_of_dispatch(d: Dispatch, ll) -> Dispatch:
    """The dispatch as the reference run sees it, for the GPU replay. The recorder lists every
    aligned 8-byte value that falls inside a registered MTLBuffer's address range as a pointer
    fixup; the reference run's setup rewrites only those in holders whose element type can
    store a pointer (gpucheck.applied_fixups), the replay runner rewrites all of them. A
    coincidental address-like pattern in numeric data (an MLX bool mask, seen with
    gemv_t_outmask) would then be different input on the two sides. Drop the fixups the setup
    does not apply, so the GPU runs on the same bytes."""
    fx = list(getattr(d, "pointer_fixups", None) or ())
    if not fx:
        return d
    from pathlib import Path

    from airlean.gpu.check import applied_fixups
    kept = applied_fixups(fx, Path(ll).read_text(), d.kernel)
    if kept is None or len(kept) == len(fx):    # None: Lean cannot read it, nor run it (skipped)
        return d
    keep = [f for f, _how in kept]
    import copy
    d2 = copy.copy(d)
    d2.pointer_fixups = keep
    return d2


def _fmt_elem(kind, raw: bytes) -> str:
    if kind and len(raw) == _SCALARS[kind]:
        v = _decode(kind, raw)
        return f"0x{int.from_bytes(raw, 'little'):0{2 * len(raw)}x} ({v:.6g})"
    return "0x" + raw[::-1].hex()


def _bits(x: float) -> int:
    """The binary64 bits of x (verdictcheck reads floats exactly that way)."""
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def _float(bits: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


class _StageD:
    """The files of one launch's comparison, and verdictcheck's `stage_d` answer about them
    (lean/AIRLean/Verdict/StageD.lean): Python writes the GPU outputs and the reference runs'
    bytes, Lean decides which bytes are compared, the element types, the tolerances, the caps,
    the merged-load models and the tiers."""

    def __init__(self, d: Dispatch, dg: Dispatch, ll, outs, opts: DiffOptions):
        import tempfile
        from pathlib import Path
        self._tmp = tempfile.TemporaryDirectory(prefix="airlean-staged-")
        self.dir = Path(self._tmp.name)
        gpu = []
        for k, g in enumerate(outs):
            p = self.dir / f"g{k}"
            p.mkdir()
            for idx, b in g.buffers_out.items():
                (p / f"{idx}.bin").write_bytes(b)
            gpu.append({"dir": str(p), "indices": sorted(g.buffers_out)})
        self.base = {"op": "stage_d", "ll": str(ll), "kernel": d.kernel,
                     "bindings": [[b.index, b.offset, b.buffer_id or ""] for b in d.buffers],
                     "dispatch_kind": d.dispatch_kind, "grid": list(d.grid),
                     "tpt": list(d.threads_per_threadgroup), "fixups": len(dg.pointer_fixups or ()),
                     "tol": [_bits(opts.tol_spread), _bits(opts.tol_ulps), _bits(opts.tol_rel)], "gpu": gpu}

    def run(self, name: str, r: InterpRun) -> dict:
        """Run `r`'s bytes written as `name`, and its answer besides them."""
        p = self.dir / name
        p.mkdir()
        for idx, v in r.views.items():
            (p / f"{idx}.data").write_bytes(v.data)
            (p / f"{idx}.cls").write_bytes(v.state)
        return {"dir": str(p), "indices": sorted(r.views), "branch": r.branch, "dst": r.tainted_dst,
                "nonterminating": r.nonterminating, "tgs_run": len(set(r.tgs_run)),
                "rounded": r.rounded, "round_failed": bool(r.round_failed),
                "findings": [[f.kind, f.tier, bool((f.details or {}).get("benign")),
                              int((f.details or {}).get("element_aligned") or 0),
                              int((f.details or {}).get("align") or 0)] for f in r.findings]}

    def ask(self, a: dict, b=None, mc=None, models=()) -> dict:
        req = dict(self.base, a=a, b=b, mc=mc, models=list(models))
        return verdict.decide("stage D's comparison", req)

    def close(self):
        self._tmp.cleanup()


def diff_dispatch(d: Dispatch, opts: DiffOptions | None = None, *, ll=None) -> DiffResult:
    """Compare one dispatch's GPU result with the reference run's (see module docstring). Python
    makes the runs verdictcheck's answers ask for; verdictcheck compares and decides (`_StageD`)."""
    from airlean.engine.pipeline import code_id, ll_for_dispatch
    opts = opts or DiffOptions()
    t0 = time.time()
    res = DiffResult(d, "skipped")

    def done(status, reason=""):
        res.status, res.reason, res.elapsed = status, reason, time.time() - t0
        return res

    from airlean.dispatch import not_interpreted
    if not_interpreted(d.origin or "", d):
        return done("skipped", "pipeline not modelled")
    if d.dispatch_kind not in ("threads", "threadgroups"):
        return done("skipped", f"dispatch kind {d.dispatch_kind}")
    if ll is None:
        ll, how = ll_for_dispatch(d, None)
        if ll is None:
            return done("skipped", f"no AIR: {how}")
    dg = gpu_view_of_dispatch(d, ll)

    # ---- (a) the reference run (Lean), strict classification
    from airlean.lean.exe import Mismatch
    try:
        A = lean_run(ll, d, "strict", time_limit=opts.time_limit, opts=opts)
    except (ToolError, Mismatch):
        raise
    except Exception as e:  # noqa: BLE001 - one dispatch must not stop the batch
        return done("error", f"reference run: {type(e).__name__}: {e}")
    if A.unsupported:
        return done("skipped", A.unsupported)

    # ---- (b) GPU, same AIR
    outs, bad = _gpu_runs(dg, str(ll), opts.gpu_runs, opts)
    if bad is not None:
        return done("skipped", f"gpu: {bad.status} {bad.error[:160]}")
    sd = _StageD(d, dg, ll, outs, opts)
    try:
        A, r, mis = _compare(ll, d, A, sd, opts, res.stats)
    finally:
        sd.close()
    res.caps = r["caps"]
    st = res.stats
    st.update(tgs_total=A.total_tgs, interp_s=round(A.elapsed, 2), approx_elems=r["approx_elems"],
              exact_mismatch=0, tainted_equal_bytes=r["tainted_equal_bytes"], approx_mismatch=0,
              **({"inferred_types": r["inferred"]} if r["inferred"] else {}),
              tgs_run=len(set(A.tgs_run)), exact_bytes=r["exact_bytes"], nondet_bytes=r["nondet_bytes"])

    # ---- findings (Lean's tiers)
    det_note = f"identical in all {len(outs)} GPU runs"
    lib = "shipped metallib" if (d.library_path and not d.source) else "captured source"
    for fd in r["found"]:
        idx, k, path = fd["binding"], fd["kind"], fd["path"]
        ka = _arg_name(ll, d.kernel, idx)
        g = outs[0].buffers_out[idx]
        v = A.views[idx]
        dec = {"tier": fd["tier"], "rule": fd["rule"], "signatures": fd["signatures"]}
        if path == "exact":
            items = [dict(offset=e0, size=e1 - e0, expected=_fmt_elem(k, v.data[e0:e1]),
                          actual=_fmt_elem(k, g[e0:e1]), signature=sig)
                     for (e0, e1, _whole), sig in zip(fd["elements"], fd["signatures"])]
            why = list(r["caps"]) + ([] if r["full"] else [
                f"interpreter sampled {len(set(A.tgs_run))} of {A.total_tgs} threadgroups "
                f"(another threadgroup may also write these bytes)"])
        else:
            items = [dict(offset=e0, size=e1 - e0, expected=_fmt_elem(k, v.data[e0:e1]),
                          actual=_fmt_elem(k, g[e0:e1]), mc_spread=_float(sp), tolerance=_float(tol),
                          signature=sig)
                     for (e0, e1, _w), (_e, sp, tol), sig in zip(fd["elements"], fd["bad"], fd["signatures"])]
            why = list(r["caps"]) + ["approximate path (Monte-Carlo tolerance)"]
        st[f"{path}_mismatch"] += len(items)
        res.findings.append(_finding(d, dec["tier"], idx, ka, k, items, len(items), path, det_note,
                                     why, opts, extra=_decided(dec)))

    if mis is not None:
        for f in res.findings:
            f.details["misaligned_models"] = mis
            if mis.get("confirmed"):
                f.message += (f". The GPU output matches misaligned loads that read from the "
                              f"address rounded down to {mis['round_to']} bytes (merged loads, "
                              f"docs/apple-gpu.md 3.4) on every compared element")
        if mis.get("confirmed"):
            res.findings.insert(0, _misaligned_finding(d, A, mis))
        st["misaligned_model"] = mis.get("round_to") if mis.get("confirmed") else "no match"

    # cross-check with the recorded code (the shipped binary or the runtime-compiled source)
    if res.findings and opts.shipped_check:
        o2, bad2 = _gpu_runs(dg, None, 1, opts)
        for f in res.findings:
            if bad2 is not None:
                f.details["shipped_code"] = f"replay failed: {bad2.status}"
                continue
            if f.kind != KIND:
                continue
            idx = f.details["binding"]
            g1, g2 = outs[0].buffers_out[idx], o2[0].buffers_out.get(idx, b"")
            same = all(g1[it["offset"]:it["offset"] + it["size"]] ==
                       g2[it["offset"]:it["offset"] + it["size"]] for it in f.details["elements"])
            f.details["shipped_code"] = (f"the {lib} gives the same bytes" if same else
                                         f"the {lib} gives different bytes")
    for f in res.findings:
        f.details["code"] = code_id(d)
        f.witness = d.key()
        f.details["ll"] = str(ll)
    return done("compared")


def _compare(ll, d: Dispatch, A: InterpRun, sd: _StageD, opts: DiffOptions, st: dict):
    """The runs verdictcheck's answers ask for, and its last answer: a full re-run when an exact
    element differs on a sampled run, the 'noapprox' run when tainted bytes differ, the perturbed
    runs for the approximate candidates, the merged-load model runs. (A, answer, the models'
    record or None)."""
    a = sd.run("a", A)
    r = sd.ask(a)
    # exact mismatches: full threadgroup coverage for CONFIRMED (the rest of the comparison uses
    # that run)
    if r["exact"] and not r["full"] and A.total_tgs:
        est = A.elapsed / max(1, len(set(A.tgs_run))) * A.total_tgs
        if est <= opts.full_time:
            F = lean_run(ll, d, "strict", tg_sample="all", opts=opts)
            if not F.unsupported:
                A, a = F, sd.run("f", F)
                r = sd.ask(a)
                st["full_rerun"] = True
    b = mc = None
    if r["need_b"]:
        B = lean_run(ll, d, "noapprox", tg_sample=list(A.tgs_run), opts=opts)
        if not B.unsupported:
            b = sd.run("b", B)
            r = sd.ask(a, b)
            if r["cands"]:
                mc = _mc_runs(ll, d, A, sd, "mc", opts)
                if mc is None:
                    st["mc_failed"] = True
                else:
                    r = sd.ask(a, b, mc)
    if not r["misaligned"]:
        return A, r, None
    # element-aligned misaligned loads: the per-element value against merged-load models
    recs, models = [], []
    for R in ([] if r["blocked"] else r["rounds"]):
        X = lean_run(ll, d, "strict", tg_sample=list(A.tgs_run), opts=opts, misaligned_round=R)
        if X.unsupported:
            recs.append({"round_to": R, "matches": False, "rounded_loads": X.rounded, "why": X.unsupported})
            continue
        m = {"round_to": R, "x": sd.run(f"x{R}", X), "y": None, "mc": None}
        models.append(m)
        r = sd.ask(a, b, mc, models)
        if r["models"][-1]["why"] is None and r["need_approx"]:
            Y = lean_run(ll, d, "noapprox", tg_sample=list(X.tgs_run), opts=opts, misaligned_round=R)
            m["y"] = None if Y.unsupported else sd.run(f"y{R}", Y)
            r = sd.ask(a, b, mc, models)
        if r["models"][-1]["need_mc"]:
            m["mc"] = _mc_runs(ll, d, X, sd, f"mc{R}_", opts, R)
            if m["mc"] is not None:
                r = sd.ask(a, b, mc, models)
        recs.append({"n": len(models) - 1, "rounded_loads": X.rounded})
        if r["models"][-1]["matches"]:
            break
    return A, r, {"models": [_model_record(r["models"][x["n"]], x["rounded_loads"]) if "n" in x else x
                             for x in recs],
                  "blocked": r["blocked"], "confirmed": r["confirmed"], "round_to": r["round_to"]}


def _model_record(m: dict, rounded_loads: int) -> dict:
    """The details of one merged-load model run, from verdictcheck's answer."""
    rec = {"round_to": m["round_to"], "matches": m["matches"], "rounded_loads": rounded_loads}
    if m["why"] is not None:
        rec["why"] = m["why"]
    else:
        rec.update(exact_bytes=m["exact_bytes"], approx_elems=m["approx_elems"], mismatches=m["mismatches"],
                   covered=m["covered"])
    return rec


def _mc_runs(ll, d, A: InterpRun, sd: _StageD, name: str, opts: DiffOptions, misaligned_round: int = 0):
    """`opts.mc_runs` perturbed runs over A's threadgroups, written for verdictcheck; None if
    `opts.mc_runs <= 0` or one failed."""
    if opts.mc_runs <= 0:
        return None
    out = []
    for j in range(opts.mc_runs):
        C = lean_run(ll, d, "mc", tg_sample=list(A.tgs_run), opts=opts, mc_seed=1000 + j,
                     misaligned_round=misaligned_round)
        if C.unsupported:
            return None
        out.append(sd.run(f"{name}{j}", C))
    return out


def _misaligned_finding(d, A: InterpRun, mis: dict) -> Finding:
    """CONFIRMED `misaligned` (observed): the GPU result is the merged-load model's."""
    f0 = next(f for f in A.findings if f.kind == "misaligned" and f.tier == SUSPECT
              and (f.details or {}).get("element_aligned"))
    R = mis["round_to"]
    det = dict(f0.details or {})
    det.update(observed=True, source="diffexec", round_to=R, models=mis["models"], rule="misaligned-merged-load")
    head = f0.message.split(" (each ")[0]
    elem = det.get("element_aligned")
    msg = (f"{head} (each {elem}-byte element is naturally aligned). OBSERVED on the GPU: the "
           f"output is not the per-element result but exactly what these loads give when they "
           f"read from the address rounded down to {R} bytes (Apple's back end merges "
           f"consecutive misaligned vector loads; docs/apple-gpu.md 3.4)")
    import dataclasses
    return dataclasses.replace(f0, tier=CONFIRMED, kernel=f0.kernel or d.kernel, message=msg,
                               dispatch_origin=f0.dispatch_origin or d.origin, details=det)


def _decided(dec: dict) -> dict:
    """The details a decision adds to a finding: its signatures, its rule when CONFIRMED."""
    sigs = sorted({s for s in dec["signatures"] if s}) or None
    return dict(signature=sigs, **({"rule": dec["rule"]} if dec["rule"] else {}))


def _arg_name(ll, kernel, idx) -> str:
    """The name of the buffer argument at [[buffer(idx)]] (Lean reads it), or ""."""
    from airlean.errors import Unsupported
    from airlean.lean import airinfo
    try:
        a = airinfo.buffer_arg(airinfo.kernel(ll, kernel), idx)
    except Unsupported:
        return ""
    return (a or {}).get("name") or ""


def _finding(d, tier, idx, name, kind, items, n_bad, path, det_note, why, opts, extra=None):
    shown = items[:opts.max_report]
    parts = [f"+{it['offset']}: expected {it['expected']}, GPU {it['actual']}"
             + (f" [{it['signature']}]" if it.get("signature") else "") for it in shown]
    sig = (extra or {}).get("signature")
    msg = (f"GPU result differs from the AIR interpreter on the same AIR ({path} path, "
           f"{det_note}): buffer({idx}) '{name}' {kind or 'bytes'}: {n_bad} element(s) differ; "
           + "; ".join(parts) + (" ..." if len(items) > len(shown) else ""))
    if sig:
        msg += (f". Signature {', '.join(sig)}: the stored bits are the other 16-bit float "
                f"format's encoding of the expected value")
    if tier == SUSPECT and why:
        msg += ". SUSPECT: " + "; ".join(why)
    det = dict(source="diffexec", binding=idx, path=path, element_type=kind,
               elements=items[:64], n_elements=n_bad, caps=why,
               offsets=[it["offset"] for it in items[:100000]])
    det.update(extra or {})
    return Finding(kind=KIND, tier=tier, kernel=d.kernel, message=msg,
                   address=f"buffer({idx})+{items[0]['offset']}" if items else None,
                   dispatch_origin=d.origin, details=det)


# =========================================================================== recordings

def iter_recording(path, only: set | None = None):
    """The dispatches of a recording as a stream (airlean.record.reader.iter_dispatches: snapshots are
    read when used), only those of the kernels in `only` when given."""
    from airlean.record.reader import iter_dispatches
    return (d for d in iter_dispatches(path) if not only or d.kernel in only)


def diff_recording(path, *, only=None, max_n: int | None = None, per_kernel: int = 1,
                   opts: DiffOptions | None = None, exact_only: bool = True, chain=False,
                   progress=None) -> list:
    """Run the stage over a recording: one dispatch per launch signature, at most
    `per_kernel` per (kernel, code), at most `max_n` dispatches compared."""
    only = set(only) if only else None
    source = iter_recording(path, only)
    if chain:
        from airlean.dispatch import load_jsonl
        source = [d for d in load_jsonl(str(path)) if not only or d.kernel in only]
    return diff_dispatches(source, max_n=max_n, per_kernel=per_kernel, opts=opts,
                           exact_only=exact_only, chain=chain, progress=progress, rec=path)


def diff_dispatches(source, *, max_n: int | None = None, per_kernel: int = 1,
                    opts: DiffOptions | None = None, exact_only: bool = True, chain=False,
                    progress=None, rec=None, deadline: float | None = None) -> list:
    """diff_recording over dispatches already in memory (used by `airlean analyze/check
    --diffexec`). With `chain`, invalid snapshots are first reconstructed by chained GPU replay."""
    from airlean.analyze import _inputs_exact
    from airlean.engine.pipeline import code_id, launch_signature
    opts = opts or DiffOptions()
    seen_sig, per = set(), {}
    out = []
    compared = 0
    if chain:
        from airlean.analyze import recording_events
        from airlean.gpu.check import check_dispatches, with_reconstructed_inputs
        chks = check_dispatches(list(source), validate=False, plain_isolate=opts.isolate,
                                dedupe=False, keep_outputs=False, events=recording_events(rec),
                                deadline=deadline)
        source = (with_reconstructed_inputs(c.dispatch, c) for c in chks)
    for d in source:
        if max_n is not None and compared >= max_n:
            break
        if deadline is not None and time.monotonic() >= deadline:
            break
        if exact_only and not _inputs_exact(d):
            continue
        sig = launch_signature(d)
        if sig in seen_sig:
            continue
        seen_sig.add(sig)
        key = (d.kernel, code_id(d))
        if per.get(key, 0) >= per_kernel:
            continue
        per[key] = per.get(key, 0) + 1
        d_opts = opts
        if deadline is not None:
            rem = deadline - time.monotonic()
            if rem <= 0.0:
                break
            if rem < opts.time_limit or rem < opts.full_time:
                d_opts = replace(opts, time_limit=min(opts.time_limit, rem),
                                 full_time=min(opts.full_time, rem))
        try:
            r = diff_dispatch(d, d_opts)
        except (ToolError, Mismatch):  # verdictcheck failed or Lean mismatch: exit 4
            raise
        except Exception as e:  # noqa: BLE001
            r = DiffResult(d, "error", f"{type(e).__name__}: {e}")
        out.append(r)
        compared += r.status == "compared"
        if progress:
            progress(r)
    return out


def _print_result(r: DiffResult, fh=sys.stdout):
    d = r.dispatch
    st = r.stats
    head = f"[{r.status}] seq={d.seq} {d.kernel}"
    if r.status != "compared":
        print(f"{head}: {r.reason}", file=fh)
    else:
        print(f"{head}: exact bytes {st.get('exact_bytes', 0)}, approx elements "
              f"{st.get('approx_elems', 0)}, tgs {st.get('tgs_run')}/{st.get('tgs_total')}, "
              f"mismatches exact {st.get('exact_mismatch', 0)} approx "
              f"{st.get('approx_mismatch', 0)} ({r.elapsed:.1f}s)", file=fh)
    for f in r.findings:
        print(f"  {f.tier.upper()} {f.kind}: {f.message}", file=fh)
    fh.flush()


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        prog="python -m airlean.gpu.diffexec",
        description="Interpreter-vs-GPU differential execution of recorded dispatches "
                    "(finding kind gpu-interp-mismatch).")
    ap.add_argument("recording", nargs="+")
    ap.add_argument("--only", action="append", help="kernel name (repeatable)")
    ap.add_argument("--max", type=int, default=None, help="dispatches to compare per recording")
    ap.add_argument("--per-kernel", type=int, default=1)
    ap.add_argument("--gpu-runs", type=int, default=3)
    ap.add_argument("--time-limit", type=float, default=60.0)
    ap.add_argument("--full-time", type=float, default=300.0)
    ap.add_argument("--mc-runs", type=int, default=3)
    ap.add_argument("--allow-inexact", action="store_true",
                    help="also compare dispatches whose snapshots are not all exact (relies on "
                         "the interpreter's taint for the unknown bytes)")
    ap.add_argument("--chain", action="store_true",
                    help="reconstruct invalid snapshots by chained GPU replay (loads the whole "
                         "recording)")
    ap.add_argument("--isolate", action="store_true", help="GPU replays in a worker process")
    ap.add_argument("--out", help="write one JSON line per dispatch here")
    a = ap.parse_args(argv)
    opts = DiffOptions(gpu_runs=a.gpu_runs, time_limit=a.time_limit, full_time=a.full_time,
                       mc_runs=a.mc_runs, isolate=a.isolate)
    totals = dict(compared=0, skipped=0, error=0, confirmed=0, suspect=0)
    from airlean.errors import TOOL, ToolError
    from airlean.lean.exe import Mismatch
    try:
        with open(a.out, "a") if a.out else contextlib.nullcontext() as fo:
            for rec in a.recording:
                print(f"== {rec}", flush=True)

                def prog(r, rec=rec):
                    _print_result(r)
                    totals[r.status] = totals.get(r.status, 0) + 1
                    for f in r.findings:
                        totals["confirmed" if f.tier == CONFIRMED else "suspect"] += 1
                    if fo:
                        fo.write(json.dumps(dict(r.to_dict(), recording=str(rec))) + "\n")
                        fo.flush()
                diff_recording(rec, only=a.only, max_n=a.max, per_kernel=a.per_kernel, opts=opts,
                               exact_only=not a.allow_inexact, chain=a.chain, progress=prog)
    except (ToolError, Mismatch) as e:
        print(f"airlean.gpu.diffexec: tool failure: {e}", file=sys.stderr)
        return TOOL
    print("summary: " + ", ".join(f"{k} {v}" for k, v in totals.items()))
    return 1 if totals["confirmed"] else 0


if __name__ == "__main__":
    sys.exit(main())
