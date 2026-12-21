"""GPU confirmation: a sentinel replay of a launch over the pipeline limit, and a replay of a
racing pair without and with a barrier. Each replay runs in a fresh process
(`python -m airlean.hazard.replay`, airlean.gpu.runner.run_worker)."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

from ..dispatch import DEFINITE, Dispatch
from . import lean


def _sentinel_replay(d: Dispatch, max_threads: int = 0) -> dict:
    """A replay of `d` (pipeline built with the recorded maxTotalThreadsPerThreadgroup) with two
    different sentinel fills, and of a control launch of the same kernel within the limit on the
    same bytes: {"status", "unchanged": no byte of a bound buffer changed, "control_changed"}
    (Lean reads the GPU skipping the launch from it, HazardCaps.launchConfirm)."""
    return _subprocess({"what": "launch", "d": json.loads(d.to_json()), "max_threads": max_threads}, 60)


def _subprocess(req: dict, timeout_s: float) -> dict:
    """The answer of a replay worker (_worker) to `req`, or {"status": why it gave none}."""
    from ..gpu.runner import run_worker
    p, r = run_worker("airlean.hazard.replay", req, timeout_s)
    if r is not None:
        return r
    if isinstance(p, subprocess.TimeoutExpired):
        return {"status": "timeout"}
    return {"status": f"exit {p.returncode}", "stderr": p.stderr[-1500:]}


def _replay_launch(q: dict) -> dict:
    from ..gpu import runner as R
    d = Dispatch.from_json(q["d"])
    st = R._metal()                       # noqa: SLF001
    Metal, dev = st["Metal"], st["dev"]
    kind, payload = R.resolve_code(d)
    lib = R._library(st, kind, payload, d.compile_options or {})        # noqa: SLF001
    pso0 = R._pipeline(st, lib, d)                                       # noqa: SLF001
    mx = int(q.get("max_threads") or 0)
    pso = pso0
    if mx and int(pso0.maxTotalThreadsPerThreadgroup()) != mx:
        desc = Metal.MTLComputePipelineDescriptor.new()
        fn = None
        try:
            fn = lib.newFunctionWithName_(d.kernel) if not d.function_constants else None
        except Exception:  # noqa: BLE001
            fn = None
        if fn is None:
            return {"status": "unsupported", "why": "function constants"}
        desc.setComputeFunction_(fn)
        desc.setMaxTotalThreadsPerThreadgroup_(mx)
        r = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(desc, 0, None, None)
        pso = r[0]
        if pso is None or int(pso.maxTotalThreadsPerThreadgroup()) != mx:
            return {"status": "unsupported", "why": "cannot rebuild the pipeline limit"}

    def changed(fill: int, tpt) -> bool | None:
        """Some byte of a bound buffer changed (None: the command buffer failed)."""
        bufs, imgs = {}, {}
        for b in d.buffers:
            key = b.buffer_id or f"__{b.index}"
            size = max(16, b.offset + b.length, b.alloc_length or 0)
            if key not in bufs:
                img = bytes([(fill + 17 * b.index) & 0xFF]) * size
                mb = dev.newBufferWithLength_options_(size, Metal.MTLResourceStorageModeShared)
                mb.contents().as_buffer(size)[:] = img
                bufs[key], imgs[key] = mb, img
        cb = st["queue"].commandBuffer()
        enc = cb.computeCommandEncoder()
        enc.setComputePipelineState_(pso)
        for b in d.buffers:
            enc.setBuffer_offset_atIndex_(bufs[b.buffer_id or f"__{b.index}"], b.offset, b.index)
        for ba in d.bytes_args:
            enc.setBytes_length_atIndex_(ba.data, len(ba.data), ba.index)
        for idx, ln in (d.threadgroup_memory or {}).items():
            enc.setThreadgroupMemoryLength_atIndex_(int(ln), int(idx))
        g = Metal.MTLSizeMake(*[int(x) for x in d.grid])
        t = Metal.MTLSizeMake(*[int(x) for x in tpt])
        if d.dispatch_kind == "threads":
            enc.dispatchThreads_threadsPerThreadgroup_(g, t)
        else:
            enc.dispatchThreadgroups_threadsPerThreadgroup_(g, t)
        enc.endEncoding()
        cb.commit()
        cb.waitUntilCompleted()
        if cb.status() != Metal.MTLCommandBufferStatusCompleted:
            return None
        return any(bytes(mb.contents().as_buffer(len(imgs[key]))) != imgs[key]
                   for key, mb in bufs.items())

    # the control: the same launch with threadgroups shrunk to the pipeline's limit
    tpt = (list(d.threads_per_threadgroup) + [1, 1, 1])[:3]
    small, lim = [int(x) for x in tpt], max(1, int(pso.maxTotalThreadsPerThreadgroup()))
    while small[0] * small[1] * small[2] > lim:
        i = small.index(max(small))
        small[i] = (small[i] + 1) // 2
    r = {"status": "ok", "unchanged": True, "control_changed": False}
    for fill in (0xA5, 0x3C):
        c, k = changed(fill, tpt), changed(fill, small)
        if c is None or k is None:
            return {"status": "error"}
        r["unchanged"] = r["unchanged"] and not c
        r["control_changed"] = r["control_changed"] or k
    return r


def confirm_launch_limits(findings: list, dmap: dict) -> None:
    for f in findings:
        det = f.details or {}
        if f.kind != "launch-limit" or f.tier != DEFINITE or det.get("what") != "threads-per-threadgroup":
            continue
        d = dmap.get((det.get("pid"), det.get("epoch", 0), det.get("seq")))
        if d is None or not (d.source or d.library_path) or d.pointer_fixups:
            continue
        r = _sentinel_replay(d, int(det.get("max_threads") or 0))
        tier, det["replay_skipped"] = lean.confirm(["launch", f.tier, r.get("status") == "ok",
                                                    bool(r.get("unchanged")),
                                                    bool(r.get("control_changed"))])
        if tier != f.tier:
            f.tier = tier
            f.message += ("; CONFIRMED: a replay of this launch changed no byte of any bound buffer, "
                          "while the same launch within the limit did")


def replay_pair(da: Dispatch, db: Dispatch, *, runs: int = 64, timeout_s: float = 120) -> dict:
    """Run da then db on the GPU in one concurrent compute encoder without a barrier, up to
    `runs` times, and twice serialised (barrier between them). Returns {"status", "differs",
    "runs", "ref_stable", "buffers"}; differs = concurrent runs whose buffers differ from the
    serialised result. Runs in a fresh process (timeouts, GPU faults)."""
    return _subprocess({"what": "pair", "a": json.loads(da.to_json()), "b": json.loads(db.to_json()),
                        "runs": runs}, timeout_s)


_JITTER_SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void airlean_jitter(device uint* sink [[buffer(0)]], constant uint& iters [[buffer(1)]],
                           uint i [[thread_position_in_grid]]) {
    uint x = i * 2654435761u + iters + 1u;
    for (uint k = 0; k < iters; ++k) x = x * 1664525u + 1013904223u;
    sink[i] = x;
}
"""
_JITTER_PLAN = (
    (0, 32), (1, 32), (0, 128), (1, 128), (0, 512), (1, 512), (0, 2048), (1, 2048),
)


def _replay_pair(q: dict) -> dict:
    import struct

    from ..gpu import runner as R
    da, db = Dispatch.from_json(q["a"]), Dispatch.from_json(q["b"])
    st = R._metal()                       # noqa: SLF001 - same process-local Metal state
    Metal, dev = st["Metal"], st["dev"]
    psos = []
    for d in (da, db):
        kind, payload = R.resolve_code(d)
        lib = R._library(st, kind, payload, d.compile_options or {})   # noqa: SLF001
        psos.append(R._pipeline(st, lib, d))                           # noqa: SLF001
    # Lightweight ALU jitter kernel to perturb concurrent dispatch overlap without touching any
    # target buffer or the serialized reference run.
    jitter_pso = None
    jitter_sink = None
    try:
        jlib = R._library(st, "source", _JITTER_SRC, {})               # noqa: SLF001
        jfn = jlib.newFunctionWithName_("airlean_jitter")
        if jfn is not None:
            jpso, _ = dev.newComputePipelineStateWithFunction_error_(jfn, None)
            if jpso is not None:
                jitter_pso = jpso
                jitter_sink = dev.newBufferWithLength_options_(128, Metal.MTLResourceStorageModeShared)
    except Exception:  # noqa: BLE001 - jitter is best-effort timing perturbation only
        jitter_pso = None
    # initial memory: a's view for its buffers, b's view for the others
    init: dict = {}
    sizes: dict = {}
    for d in (da, db):
        for b in d.buffers:
            key = b.buffer_id or f"__{d.seq}_{b.index}"
            sizes[key] = max(sizes.get(key, 16), b.offset + b.length, b.alloc_length or 0)
    for d in (db, da):        # a last: its view wins
        for b in d.buffers:
            key = b.buffer_id or f"__{d.seq}_{b.index}"
            img = init.setdefault(key, bytearray(sizes[key]))
            if b.data_before:
                k = min(len(b.data_before), b.offset)
                img[:k] = b.data_before[:k]
            if b.data:
                k = min(len(b.data), sizes[key] - b.offset)
                img[b.offset:b.offset + k] = b.data[:k]

    def once(barrier: bool, jitter: tuple[int, int] = (0, 0)):
        bufs = {}
        for key, img in init.items():
            mb = dev.newBufferWithLength_options_(len(img), Metal.MTLResourceStorageModeShared)
            mb.contents().as_buffer(len(img))[:] = bytes(img)
            bufs[key] = mb
        cb = st["queue"].commandBuffer()
        enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
        j_slot, j_iters = jitter
        for k, (d, pso) in enumerate(((da, psos[0]), (db, psos[1]))):
            if k == 1 and barrier:
                enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
            if not barrier and jitter_pso is not None and j_iters > 0 and k == j_slot:
                enc.setComputePipelineState_(jitter_pso)
                enc.setBuffer_offset_atIndex_(jitter_sink, 0, 0)
                j_bytes = struct.pack("<I", int(j_iters))
                enc.setBytes_length_atIndex_(j_bytes, len(j_bytes), 1)
                enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(32, 1, 1),
                                                           Metal.MTLSizeMake(32, 1, 1))
            enc.setComputePipelineState_(pso)
            for b in d.buffers:
                enc.setBuffer_offset_atIndex_(bufs[b.buffer_id or f"__{d.seq}_{b.index}"], b.offset, b.index)
            for ba in d.bytes_args:
                enc.setBytes_length_atIndex_(ba.data, len(ba.data), ba.index)
            for idx, ln in (d.threadgroup_memory or {}).items():
                enc.setThreadgroupMemoryLength_atIndex_(int(ln), int(idx))
            g = Metal.MTLSizeMake(*[int(x) for x in d.grid])
            t = Metal.MTLSizeMake(*[int(x) for x in d.threads_per_threadgroup])
            if d.dispatch_kind == "threads":
                enc.dispatchThreads_threadsPerThreadgroup_(g, t)
            else:
                enc.dispatchThreadgroups_threadsPerThreadgroup_(g, t)
        enc.endEncoding()
        cb.commit()
        cb.waitUntilCompleted()
        if cb.status() != Metal.MTLCommandBufferStatusCompleted:
            return None
        return {k: bytes(mb.contents().as_buffer(len(init[k]))) for k, mb in bufs.items()}

    if da.pointer_fixups or db.pointer_fixups:
        return {"status": "unsupported", "why": "pointer fixups"}
    return _pair_runs(once, int(q.get("runs", 64)))


def _pair_runs(once, runs: int) -> dict:
    """replay_pair's verdict from once(barrier[, jitter]) -> final buffers (None: the command
    buffer failed): two serialised runs, then up to `runs` concurrent ones (stop at 3 that differ),
    mixing plain concurrent runs with ALU jitter perturbations after the first 4 trials.
    After each concurrent run that differs, another serialised run must still give the
    reference: a kernel whose result varies anyway (atomics in any order) differs there too,
    and then the difference is not the race (ref_stable False)."""
    ref = once(True)
    ref2 = once(True)
    if ref is None or ref2 is None:
        return {"status": "error"}
    stable = ref == ref2
    differs, done = 0, 0
    diff_bufs = set()
    while stable and done < runs and differs < 3:
        jitter = _JITTER_PLAN[(done - 4) % len(_JITTER_PLAN)] if done >= 4 else (0, 0)
        try:
            r = once(False, jitter)
        except TypeError:
            r = once(False)
        done += 1
        bad = [k for k in r if r[k] != ref[k]] if r is not None else []
        if bad:
            stable = once(True) == ref
            differs += 1
            diff_bufs.update(bad)
    return {"status": "ok", "differs": differs, "runs": done, "ref_stable": stable,
            "buffers": sorted(diff_bufs)}


def confirm_races(findings: list, dmap: dict, *, runs: int = 64, budget: int = 8, full=None) -> None:
    """Promote to CONFIRMED the first `budget` DEFINITE dispatch-race pairs of two dispatches
    whose replay in one concurrent encoder (replay_pair) differs from the serialised result,
    which was stable. full: as for check_races."""
    full = full or (lambda d: d)
    n = 0
    for f in findings:
        det = f.details or {}
        if f.kind != "dispatch-race" or f.tier != DEFINITE or n >= budget:
            continue
        if det.get("op_a") != "dispatch" or det.get("op_b") != "dispatch":
            continue
        if det.get("alias_buffer") or det.get("heap_uid") is not None:
            continue
        da = dmap.get((det.get("pid"), det.get("epoch", 0), det.get("seq_a")))
        db = dmap.get((det.get("pid"), det.get("epoch", 0), det.get("seq_b")))
        if da is None or db is None or not (da.source or da.library_path) or not (db.source or db.library_path):
            continue
        n += 1
        r = replay_pair(full(da), full(db), runs=runs)
        det["replay"] = r
        target_buf = det.get("buffer")
        diff_bufs = set(r.get("buffers") or ())
        conflict = str(det.get("conflict") or "")
        # For write/write the shared buffer itself must differ; for read-involved races
        # (write/read, read/write, atomic/read, read/atomic) the reader's output buffer may
        # differ while the shared buffer settles to the writer's final value.
        if not target_buf or target_buf in diff_bufs:
            relevant = bool(diff_bufs)
        elif "read" in conflict:
            reader = db if conflict.endswith("/read") else da
            reader_bufs = {b.buffer_id for b in reader.buffers + reader.resources if b.buffer_id}
            relevant = bool(diff_bufs & reader_bufs)
        else:
            relevant = False
        differs = int(r.get("differs") or 0) if relevant else 0
        tier = lean.confirm(["race", f.tier, r.get("status") == "ok", bool(r.get("ref_stable")),
                             differs, det.get("rule") or "dispatch-race"])
        if tier != f.tier:
            f.tier = tier
            f.message += (f"; CONFIRMED: replaying the pair without a barrier gave a different result "
                          f"than serialised in {r['differs']}/{r['runs']} runs")


def _worker(req_path: str, resp_path: str) -> int:
    q = json.loads(Path(req_path).read_text())
    r = _replay_launch(q) if q["what"] == "launch" else _replay_pair(q)
    Path(resp_path).write_text(json.dumps(r))
    return 0


if __name__ == "__main__":
    sys.exit(_worker(sys.argv[1], sys.argv[2]))
