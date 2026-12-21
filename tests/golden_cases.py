"""Golden verdict snapshots, GPU-free: how each case is computed and compared.

A case is one JSON file `tests/golden/<case>.json`: {"case": name, "launches": [...]}. Each
launch entry holds the kernel, `inputs_exact`, `not_analysed` (the reason the interpreter
stopped, or null), `time_limited` and the findings as (kind, tier, kernel, line), sorted.
Hazard findings also carry `where` (the pair of sequence numbers and the finding's code).

Cases:
  regress_<id>       the known-bug fixtures of tests/fixtures/regress/ (manifest.json): the
                     buggy and the fixed kernel on the recorded dispatch, through
                     pipeline.analyze_dispatch (launch checks, float-CAS lint, interpreter) with
                     the manifest's threadgroup sample; the launch-limit fixture (#4717) runs
                     pipeline.check_launch only, as tests/targets/test_regression_known.py does
  kernels_sem_cases  launches of tests/kernels/sem_cases.metal built as in
                     tests/sem/test_sem_kernels.py (needs the Metal toolchain, no GPU)
  kernels_stage8     launches of tests/kernels/stage8_cases.metal plus Metal 4 tensor-op scope/
                     uniform AIR (SpecUlp, depth2d OOB, texture race, simdgroup_barrier, relaxed-
                     flag race, infinite-loop, non-resident, tensor-op-scope, tensor-op-uniform;
                     needs the Metal toolchain, no GPU)
  hazard_<name>      MLX ordering traces in tests/fixtures/hazard/ (data, library paths and
                     sources stripped), checked by hazard.check_recording at the buffer level
                     (no AIR, no interpreter, no GPU), so the verdicts do not depend on the
                     machine; DEFINITE hazard tiers need the AIR and the data (GPU golden)

Report cases (REPORT_CASES, `tests/golden/report/<case>.txt`, tests/cli/test_report_groups.py) keep
the text `check --all --no-gpu` prints for three of these cases: the findings in groups, the
coverage block and the summary (report_text).

Every finding passes the runtime tier guards (airlean.engine.findings) first, as in the tool; under
pytest a guard violation fails the case. The interpreter runs with a fixed seed and without the time-adaptive extra threadgroups
(`tg_extra_time=0`), so verdicts do not depend on machine speed. A launch that reaches
TIME_LIMIT is marked `time_limited`; its findings and reason are stored but not compared.

The GPU gate (scripts/gpu_gate.py, snapshots in tests/golden/gpu/ and the bug folders' gate/) and the real-recording
ledger (scripts/ledger.py) reuse the snapshot format, `diff` and `fixed_sampling`.
"""
from __future__ import annotations

import contextlib
import functools
import gzip
import json
import tempfile
import time
from pathlib import Path

TESTS = Path(__file__).resolve().parent
GOLDEN = TESTS / "golden"
FX = TESTS / "fixtures" / "regress"
HZ = TESTS / "fixtures" / "hazard"
MANIFEST = json.loads((FX / "manifest.json").read_text())
TIME_LIMIT = 300.0
TIME_DEPENDENT = ("findings", "not_analysed", "status")   # status: GPU gate case entries
NOT_COMPARED = ("time_limited", "nondeterministic")   # nondeterministic: GPU gate, see gpu_gate.py


# --------------------------------------------------------------------------- case list

def case_names() -> list[str]:
    return ([f"regress_{c['id']}" for c in MANIFEST] + ["kernels_sem_cases", "kernels_stage8"]
            + sorted(f"hazard_{p.name[:-len('.jsonl')]}" for p in HZ.glob("*.jsonl")
                     if not p.name.endswith(".events.jsonl")))


def needs_toolchain(name: str) -> bool:
    return name.startswith("kernels_")


def launch_names(name: str) -> list[str]:
    if name.startswith("regress_"):
        c = _manifest(name)
        if "buggy_ll" not in c:
            return ["launch"] + [f"fixed[{i}]" for i in range(len(_dispatches(c["fixed_dispatches"])))]
        return ["buggy", "fixed"] if "fixed_ll" in c else ["buggy"]
    if name == "kernels_sem_cases":
        return list(_sem_case_dispatches())
    if name == "kernels_stage8":
        return list(_stage8_case_specs())
    if name.startswith("hazard_"):
        return ["trace"]
    raise KeyError(name)


# --------------------------------------------------------------------------- computing

def compute_launch(name: str, launch: str) -> dict:
    if name.startswith("regress_"):
        return _regress_launch(_manifest(name), launch)
    if name == "kernels_sem_cases":
        return _sem_case_launch(launch)
    if name == "kernels_stage8":
        return _stage8_case_launch(launch)
    if name.startswith("hazard_"):
        return _hazard_trace(name[len("hazard_"):])
    raise KeyError(name)


def compute_many(names: list[str], workers: int = 8) -> dict:
    """name -> snapshot dict, or -> "error: ..." when the case could not be computed. Launches
    run in parallel worker processes (the slowest regression launches take ~15 s each)."""
    jobs = [(n, l) for n in names for l in launch_names(n)]
    got: dict = {}
    if workers <= 1 or len(jobs) <= 1:
        for j in jobs:
            got[j] = _job(j)
    else:
        import concurrent.futures as cf
        import multiprocessing as mp
        with cf.ProcessPoolExecutor(min(workers, len(jobs)), mp_context=mp.get_context("spawn")) as ex:
            got = dict(zip(jobs, ex.map(_job, jobs)))
    out = {}
    for n in names:
        ls = [got[(n, l)] for l in launch_names(n)]
        errs = [x for x in ls if isinstance(x, str)]
        out[n] = errs[0] if errs else {"case": n, "launches": ls}
    return out


def _job(job):
    try:
        return compute_launch(*job)
    except Exception as e:  # noqa: BLE001 - reported as a failure of this case
        return f"error: {job[1]}: {type(e).__name__}: {e}"


def _finding(f) -> dict:
    out = {"kind": f.kind, "tier": f.tier, "kernel": f.kernel, "line": f.line}
    det = f.details or {}
    if det.get("source") == "hazard":
        out["where"] = f"seq {det.get('seq_a')}->{det.get('seq_b')} {det.get('code')}"
    return out


# producers outside the interpreter whose CONFIRMED/DEFINITE findings name a rule id
_RULED = ("launch", "hazard", "hazard-launch", "hazard-gpu-error", "diffexec")


def _sorted(findings) -> list:
    # through the runtime tier guards, as at the tool's merge points (raises under pytest)
    from rule_ids import rule_ids

    from airlean.engine.findings import guard_tiers
    findings = list(findings)
    for f in findings:      # every DEFINITE names its rule (tests/sem/test_finding_rules.py)
        det = f.details or {}
        src = det.get("source", "sem")
        if ((f.tier == "definite" and src in ("sem", "symb", "hazard-sem")) or (f.tier in ("definite", "confirmed")
                and src in _RULED)) and det.get("rule") not in rule_ids():
            raise AssertionError(f"{f.tier.upper()} {f.kind} at line {f.line} without a known rule: "
                                 f"{det.get('rule')!r}")
    return sorted((_finding(f) for f in guard_tiers(findings)), key=lambda x: json.dumps(x, sort_keys=True))


class _OneLL:
    """Stands in for pipeline.AirIndex: every kernel is in one .ll file."""

    def __init__(self, ll):
        self.ll = Path(ll)

    def find(self, kernel):
        return self.ll


def _lean_replay(d, rep, rec: bytes) -> None:
    """airlean-check replays the stage-B faults before the tier guards, as
    analyze.analyze_dispatches does (rec: the recording that holds the launch)."""
    from collections import Counter

    from airlean.engine import verify
    reps = [f for f in rep.findings if verify.replayed(f)]
    if not reps:
        return
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "launch.jsonl"
        path.write_bytes(rec)
        line = verify.dispatch_lines(path, {d.key()}).get(d.key())
        verify.lean_replay(reps, [(f, verify.certificate(f, d, d, rep.ll, path, line))
                                  for f in reps if verify.certifiable(f)], Counter())


def _analyse(launch: str, d, ll, tg_sample="auto", rec=None) -> dict:
    from sem_ref import SemOptions

    from airlean.analyze import _inputs_exact
    from airlean.engine.pipeline import analyze_dispatch
    exact = _inputs_exact(d)
    if tg_sample != "auto":
        tg_sample = [tuple(x) for x in tg_sample]
    t0 = time.monotonic()
    rep = analyze_dispatch(d, _OneLL(ll), prefer_index=True, tg_sample=tg_sample,
                           options=SemOptions(time_limit=TIME_LIMIT, tg_extra_time=0, ftz=True, nax=False))
    _lean_replay(d, rep, rec if rec is not None else (d.to_json() + "\n").encode())
    return {"launch": launch, "kernel": d.kernel, "inputs_exact": exact,
            "not_analysed": rep.unsupported or rep.error,
            "time_limited": time.monotonic() - t0 >= TIME_LIMIT,
            "findings": _sorted(rep.findings)}


# --------------------------------------------------------------------------- regression fixtures

def _manifest(name: str) -> dict:
    return next(c for c in MANIFEST if f"regress_{c['id']}" == name)


def _dispatches(fname: str) -> list:
    from airlean.dispatch import Dispatch
    with gzip.open(FX / fname, "rt") as f:
        return [Dispatch.from_json(line) for line in f if line.strip()]


def _regress_launch(c: dict, launch: str) -> dict:
    from airlean.analyze import _inputs_exact
    from airlean.engine.pipeline import check_launch
    if "buggy_ll" not in c:
        d = (_dispatches(c["dispatch"])[0] if launch == "launch"
             else _dispatches(c["fixed_dispatches"])[int(launch[6:-1])])
        return {"launch": launch, "kernel": d.kernel, "inputs_exact": _inputs_exact(d),
                "not_analysed": None, "time_limited": False, "findings": _sorted(check_launch(d))}
    (d,) = _dispatches(c["dispatch"])
    gz = c[f"{launch}_ll"]
    with tempfile.TemporaryDirectory() as tmp:
        ll = Path(tmp) / gz[:-3]
        ll.write_bytes(gzip.decompress((FX / gz).read_bytes()))
        return _analyse(launch, d, ll, c.get("tg_sample", "auto"),
                        gzip.decompress((FX / c["dispatch"]).read_bytes()))


# --------------------------------------------------------------------------- tests/kernels

def _sem_case_dispatches() -> dict:
    """launch name -> Dispatch: the launches tests/sem/test_sem_kernels.py builds (seeded data)."""
    import numpy as np
    from test_sem_kernels import buf, dispatch, i32, u32

    def f32(n):
        return np.random.default_rng(1).standard_normal(n).astype(np.float32)

    def z(n, dt=np.float32):
        return buf(1, np.zeros(n, dt))

    out = {}
    for k in ("oob_read_bug", "oob_read_ok"):
        out[k] = dispatch(k, (4,), (256,), [buf(0, f32(1000)), z(1024)], [u32(2, 1000)],
                          kind="threadgroups")
    # no data for the input: generated and tainted
    out["oob_read_bug[generated]"] = dispatch("oob_read_bug", (4,), (256,),
                                              [buf(0, nbytes=4000), buf(1, nbytes=4096)],
                                              [u32(2, 1000)], kind="threadgroups")
    for k in ("oob_write_bug", "oob_write_ok"):
        out[k] = dispatch(k, (1024,), (256,), [buf(0, f32(1000)), z(1000)], [u32(2, 1000)])
    for k in ("tg_race_bug", "tg_race_ok"):
        out[k] = dispatch(k, (128,), (64,), [buf(0, f32(128)), z(128)])
    for k in ("xtg_race_bug", "xtg_race_ok"):
        out[k] = dispatch(k, (4,), (32,), [buf(0, np.zeros(1, np.uint32))], kind="threadgroups")
    for k in ("barrier_div_bug", "barrier_div_ok", "uninit_bug", "uninit_ok"):
        out[k] = dispatch(k, (64,), (64,), [buf(0, np.zeros(64, np.float32))])
    for k in ("idx_overflow_bug", "idx_overflow_ok"):
        out[k] = dispatch(k, (8,), (8,), [buf(0, f32(64)), z(8)], [i32(2, 0x40000000), i32(3, 64)])
    for k in ("div_zero_bug", "div_zero_ok"):
        out[k] = dispatch(k, (32,), (32,), [buf(0, np.arange(32, dtype=np.int32)), z(32, np.int32)],
                          [i32(2, 0)])
    for k in ("shuffle_inactive_bug", "shuffle_inactive_ok"):
        out[k] = dispatch(k, (24,), (24,), [buf(0, f32(24)), z(24)])
    for k, off in (("misaligned_bug", 1), ("misaligned_bug", 4), ("misaligned_elem_bug", 2),
                   ("misaligned_elem_bug", 16)):
        out[f"{k}[off={off}]"] = dispatch(k, (8,), (8,), [buf(0, f32(64)), z(32)], [u32(2, off)])
    out["reduce_sum"] = dispatch("reduce_sum", (4,), (256,), [buf(0, f32(1000)), z(4)],
                                 [u32(2, 1000)], kind="threadgroups")
    out["softmax_row"] = dispatch("softmax_row", (3,), (64,), [buf(0, f32(300) * 3), z(300)],
                                  [u32(2, 100)], kind="threadgroups")
    return out


def _sem_case_launch(launch: str) -> dict:
    from test_sem_kernels import ll_path
    return _analyse(launch, _sem_case_dispatches()[launch], ll_path())


@functools.lru_cache(maxsize=1)
def _stage8_ll_path() -> Path:
    from airlean.air.compile import compile_metal
    return compile_metal(TESTS / "kernels" / "stage8_cases.metal")


def _stage8_case_specs() -> dict:
    """launch name -> (Dispatch, ll_kind): Stage 8 golden launches (SpecUlp, depth2d OOB,
    texture race, simdgroup_barrier, relaxed-flag race, infinite-loop, non-resident,
    tensor-op-scope, tensor-op-uniform)."""
    import struct

    import numpy as np

    from airlean.dispatch import BufferBinding, Dispatch

    def buf(idx: int, arr: np.ndarray, *, bid: str | None = None, alloc: int | None = None) -> BufferBinding:
        raw = arr.tobytes()
        return BufferBinding(
            index=idx,
            length=len(raw),
            buffer_id=bid or f"b{idx}",
            alloc_length=alloc if alloc is not None else len(raw),
            data=raw,
            data_valid=True,
        )

    def make_d(kernel: str, grid, tptg, buffers, *, kind: str = "threads", extra=None,
               resources=None, pointer_fixups=None) -> Dispatch:
        return Dispatch(
            kernel=kernel,
            dispatch_kind=kind,
            grid=grid,
            threads_per_threadgroup=tptg,
            pid=1,
            seq=0,
            buffers=buffers,
            resources=resources or [],
            pointer_fixups=pointer_fixups or [],
            extra=extra or {},
        )

    out: dict = {}
    x4 = np.array([0.0, 0.5, 1.0, 1.5], dtype=np.float32)
    z4 = np.zeros(4, dtype=np.float32)
    for k in ("spec_ulp_branch_bug", "spec_ulp_branch_ok"):
        out[k] = (make_d(k, (4, 1, 1), (4, 1, 1), [buf(0, x4), buf(1, z4)]), "metal")
    ones4 = np.ones(4, dtype=np.float32)
    out["spec_ulp_straddle_suspect"] = (
        make_d("spec_ulp_straddle_suspect", (4, 1, 1), (4, 1, 1), [buf(0, ones4), buf(1, z4)]),
        "metal",
    )

    for tag, width in (("tex_depth_oob_bug", 2), ("tex_depth_oob_ok", 4)):
        tex = [{"index": 0, "type": 2, "pixel_format": 252, "width": width, "height": 2,
                "depth": 1, "mipmap_levels": 1, "array_length": 1}]
        out[tag] = (make_d("tex_depth_read", (4, 1, 1), (4, 1, 1), [buf(0, z4)],
                           extra={"textures": tex}), "metal")

    tex_rw = [{"index": 0, "type": 2, "pixel_format": 125, "width": 8, "height": 1,
               "depth": 1, "mipmap_levels": 1, "array_length": 1}]
    z8 = np.zeros(8, dtype=np.float32)
    for k in ("tex_race_bug", "tex_race_ok"):
        out[k] = (make_d(k, (8, 1, 1), (8, 1, 1), [buf(0, z8)], extra={"textures": tex_rw}), "metal")

    z64 = np.zeros(64, dtype=np.float32)
    for k in ("simd_bar_bug", "simd_bar_ok"):
        out[k] = (make_d(k, (64, 1, 1), (64, 1, 1), [buf(0, z64)]), "metal")

    for k in ("mp_relaxed_bug", "mp_relacq_ok"):
        out[k] = (
            make_d(
                k, (2, 1, 1), (1, 1, 1),
                [buf(0, np.zeros(1, np.int32)), buf(1, np.zeros(1, np.int32)), buf(2, np.zeros(1, np.int32))],
                kind="threadgroups",
            ),
            "metal",
        )

    for tag, stride in (("infinite_loop_bug", 0), ("infinite_loop_ok", 4)):
        arr = np.array([stride, 1, 2, 3], dtype=np.int32)
        out[tag] = (make_d("stride_loop", (4, 1, 1), (4, 1, 1), [buf(0, arr), buf(1, np.zeros(4, np.int32))]), "metal")

    src_va, dst_va = 0x1_0000_0000, 0x2_0000_0000
    args_bytes = struct.pack("<QQ", src_va, dst_va)
    for tag, resident in (("non_resident_bug", "none"), ("non_resident_ok", "use")):
        src_r = BufferBinding(
            index=-1, buffer_id="src", length=16, alloc_length=16, gpu_address=src_va,
            data=x4.tobytes(), data_valid=True, extra={"resident": resident},
        )
        dst_r = BufferBinding(
            index=-1, buffer_id="dst", length=16, alloc_length=16, gpu_address=dst_va,
            data=z4.tobytes(), data_valid=True, extra={"resident": "use"},
        )
        args_b = BufferBinding(index=0, length=len(args_bytes), buffer_id="args",
                               alloc_length=len(args_bytes), data=args_bytes, data_valid=True)
        fixups = [
            {"in": "buffer", "index": 0, "offset": 0, "target": "src", "target_offset": 0},
            {"in": "buffer", "index": 0, "offset": 8, "target": "dst", "target_offset": 0},
        ]
        out[tag] = (
            make_d("non_resident_ptr", (4, 1, 1), (4, 1, 1), [args_b],
                   resources=[src_r, dst_r], pointer_fixups=fixups),
            "metal",
        )

    for tag, tpt in (("tensor_op_scope_bug", 64), ("tensor_op_scope_ok", 128)):
        out[tag] = (
            make_d(
                "k", (1, 1, 1), (tpt, 1, 1),
                [buf(0, np.zeros(1, np.int32), bid="0x1"), buf(1, np.zeros(1, np.int32), bid="0x2")],
                kind="threadgroups",
            ),
            "tensor_scope",
        )

    a512 = np.random.default_rng(0).integers(-4, 5, 512).astype(np.float32)
    mm_bufs = [
        BufferBinding(0, 1024, buffer_id="0xa", alloc_length=1024, data=bytes(1024), data_valid=True),
        BufferBinding(1, 2048, buffer_id="0xb", alloc_length=2048, data=a512.tobytes(), data_valid=True),
    ]
    out["tensor_op_uniform_bug"] = (make_d("k", (32, 1, 1), (32, 1, 1), mm_bufs), "tensor_uniform_bug")
    out["tensor_op_uniform_ok"] = (make_d("k", (32, 1, 1), (32, 1, 1), mm_bufs), "tensor_uniform_ok")
    return out


def _stage8_case_launch(launch: str) -> dict:
    from air_ref import air_file
    from test_sem_ir import mod
    from test_sem_tensor import EXTRA as TENSOR_EXTRA
    from test_sem_tensor import _body as tensor_body

    d, kind = _stage8_case_specs()[launch]
    if kind == "metal":
        ll = _stage8_ll_path()
    elif kind == "tensor_scope":
        body = (
            "  %s = call i32 @air.get_simdgroup_size.i32()\n  %t = shl i32 %s, 2\n"
            "  call void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8* null, i32 %t)\n"
            "  ret void"
        )
        extra = (
            "declare i32 @air.get_simdgroup_size.i32()\n"
            "declare void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8*, i32)\n"
        )
        ll = air_file(mod(body, extra))
    elif kind == "tensor_uniform_bug":
        ll = air_file(mod(tensor_body(split="site"), TENSOR_EXTRA))
    elif kind == "tensor_uniform_ok":
        ll = air_file(mod(tensor_body(), TENSOR_EXTRA))
    else:
        raise KeyError(kind)
    return _analyse(launch, d, ll)


# --------------------------------------------------------------------------- hazard traces

def _hazard_trace(trace: str) -> dict:
    from airlean import hazard
    fs = hazard.check_recording(HZ / f"{trace}.jsonl", sem=False, gpu=False)
    return {"launch": "trace", "findings": _sorted(fs)}


def cut_trace(rec: Path, name: str) -> Path:
    """Copy a recording and its ordering trace to tests/fixtures/hazard/<name>.jsonl, keeping
    only what the buffer-level hazard check reads (buffer data, library paths and sources go)."""
    import shutil

    from airlean.dispatch import load_jsonl
    from airlean.hazard import events_path
    HZ.mkdir(parents=True, exist_ok=True)
    out = HZ / f"{name}.jsonl"
    with open(out, "w") as fh:
        for d in load_jsonl(str(rec)):
            d.library_path, d.source, d.library_kind, d.compile_options = None, None, "unknown", {}
            for b in d.buffers + d.resources:
                b.data, b.data_before, b.data_valid, b.gpu_address = None, None, False, None
            fh.write(d.to_json() + "\n")
    shutil.copyfile(events_path(rec), events_path(out))
    return out


# --------------------------------------------------------------------------- comparing

def fixed_sampling() -> None:
    """Stage B in this process without the time-adaptive extra threadgroups (as `_analyse`),
    for code that builds its own SemOptions (airlean.analyze, airlean.dev.bench). Interpreter
    workers in other processes are not affected: callers analyse with workers=1."""
    import functools

    import sem_ref as S

    import airlean.engine.runopts as R
    for M in (R, S):
        if not isinstance(M.SemOptions, functools.partial):
            M.SemOptions = functools.partial(M.SemOptions, tg_extra_time=0)


def load(name: str, root: Path = GOLDEN) -> dict:
    return json.loads((root / f"{name}.json").read_text())


def save(snap: dict, root: Path = GOLDEN, name: str = "") -> None:
    root.mkdir(exist_ok=True)
    (root / f"{name or snap['case']}.json").write_text(json.dumps(snap, indent=1) + "\n")


def _fmt(f: dict) -> str:
    s = f"{f['kind']} {f['tier']} {f['kernel']}:{f['line']}"
    return s + (f" {f['where']}" if "where" in f else "")


def diff(want: dict, got: dict) -> list[str]:
    """Human-readable differences; empty when the snapshots agree (time-limited outcomes are
    not compared)."""
    w = {x["launch"]: x for x in want["launches"]}
    g = {x["launch"]: x for x in got["launches"]}
    out = [f"launch {n}: missing" for n in w if n not in g]
    out += [f"launch {n}: new" for n in g if n not in w]
    for n in (n for n in w if n in g):
        a, b = w[n], g[n]
        if b.get("time_limited") and not a.get("time_limited"):
            out.append(f"launch {n}: time_limited False -> True (run timed out before matching snapshot)")
            continue
        timed = bool(a.get("time_limited"))
        for k in sorted(set(a) | set(b)):
            if k in NOT_COMPARED or (timed and k in TIME_DEPENDENT) or a.get(k) == b.get(k):
                continue
            if k == "findings":
                fa, fb = [_fmt(f) for f in a[k]], [_fmt(f) for f in b[k]]
                out += [f"launch {n}: - {s}" for s in fa if s not in fb]
                out += [f"launch {n}: + {s}" for s in fb if s not in fa]
            else:
                out.append(f"launch {n}: {k} {a.get(k)!r} -> {b.get(k)!r}")
    return out


# --------------------------------------------------------------------------- report text

REPORT = GOLDEN / "report"
REPORT_CASES = ("regress_mlx4740_fft", "regress_mlx4430_strided_scan",
                "hazard_mlx_two_streams_fast_synch")


def report_text(name: str) -> str:
    """What `check --all --no-gpu` prints for case `name` after the program's status: the whole
    pipeline (analyze.run_pipeline) on the buggy kernel of a regression fixture, or at the
    buffer level on a hazard trace; the interpreter without time-adaptive threadgroups."""
    from unittest import mock

    from airlean import cli
    from airlean.analyze import Options, run_pipeline
    from airlean.dispatch import load_jsonl
    from airlean.engine import pipeline, runopts
    from airlean.engine.findings import group_findings
    with tempfile.TemporaryDirectory() as tmp, contextlib.ExitStack() as stack:
        stack.enter_context(mock.patch.object(
            runopts, "SemOptions", functools.partial(runopts.SemOptions, tg_extra_time=0)))
        if name.startswith("hazard_"):
            rec = str(HZ / f"{name[len('hazard_'):]}.jsonl")
            ds, opts = load_jsonl(rec), Options(gpu=False, sem=False, workers=1)
        else:
            c = _manifest(name)
            ll = Path(tmp) / "buggy.ll"
            ll.write_bytes(gzip.decompress((FX / c["buggy_ll"]).read_bytes()))
            stack.enter_context(mock.patch.object(pipeline, "ll_for_dispatch",
                                                  lambda d, index, prefer_index=False: (ll, "fixture")))
            rec, ds, opts = None, _dispatches(c["dispatch"]), Options(gpu=False, workers=1)
        res = run_pipeline(ds, rec, opts)
    lines = [x for g in group_findings(res.findings) for x in cli.format_group(g)]
    lines += cli.coverage_lines(res.coverage)
    if not res.bugs():
        lines.append(cli.summary_line(res))
    return cli.tidy("\n".join(lines)) + "\n"
