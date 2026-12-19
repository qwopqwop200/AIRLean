"""Q6 limits: device / pipeline limits, threadgroup memory size, grids with more than 2^32
threads (does the dispatch truncate?), per-dimension grid sizes."""
from __future__ import annotations

import numpy as np

from eval.research.harness import gpu

HDR = "#include <metal_stdlib>\nusing namespace metal;\n"
SRC = HDR + r"""
kernel void count_tg(device atomic_uint* c [[buffer(0)]], device atomic_uint* maxtg [[buffer(1)]],
                     uint lid [[thread_index_in_threadgroup]], uint3 tg [[threadgroup_position_in_grid]],
                     uint3 ntg [[threadgroups_per_grid]], uint3 gid [[thread_position_in_grid]]) {
  if (lid != 0) return;
  atomic_fetch_add_explicit(&c[0], 1u, memory_order_relaxed);
  atomic_fetch_max_explicit(&maxtg[0], tg.x, memory_order_relaxed);
  atomic_fetch_max_explicit(&maxtg[1], tg.y, memory_order_relaxed);
  atomic_fetch_max_explicit(&maxtg[2], gid.x, memory_order_relaxed);
}
kernel void big_tg(device uint* o [[buffer(0)]], uint lid [[thread_index_in_threadgroup]]) {
  threadgroup uint t[8192];
  t[lid] = lid;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  o[lid] = t[1023 - lid];
}
kernel void dyn_tg(device uint* o [[buffer(0)]], threadgroup uint* t [[threadgroup(0)]], uint lid [[thread_index_in_threadgroup]]) {
  t[lid] = lid;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  o[lid] = t[(lid + 1) & 1023];
}
"""


def device_limits():
    g = gpu()
    d = g.dev
    p = g.pso(SRC, "count_tg")
    mt = d.maxThreadsPerThreadgroup()
    return {"name": str(d.name()), "maxThreadsPerThreadgroup": [mt.width, mt.height, mt.depth],
            "maxThreadgroupMemoryLength": int(d.maxThreadgroupMemoryLength()),
            "maxBufferLength": int(d.maxBufferLength()),
            "recommendedMaxWorkingSetSize": int(d.recommendedMaxWorkingSetSize()),
            "pso_maxTotalThreadsPerThreadgroup": int(p.maxTotalThreadsPerThreadgroup()),
            "pso_threadExecutionWidth": int(p.threadExecutionWidth()),
            "families": [f for f in range(1001, 1012) if d.supportsFamily_(f)],
            "supportsFamily_Metal4": bool(d.supportsFamily_(5002)) if hasattr(d, "supportsFamily_") else None}


def tg_memory():
    g = gpu()
    out = {}
    r = g.run(SRC, "big_tg", (1,), (1024,), [np.zeros(1024, np.uint32)], kind="threadgroups")
    out["static_32KiB"] = r.status
    for ln in (32768, 32768 + 16):
        r = g.run(SRC, "dyn_tg", (1,), (1024,), [np.zeros(1024, np.uint32)], kind="threadgroups",
                  tgmem={0: ln})
        out[f"dynamic_{ln}"] = r.status + (" " + r.error[:200] if not r.ok else "")
    return out


def grid_overflow():
    """dispatchThreadgroups with 2^32 + k threads in x: how many threadgroups execute?"""
    g = gpu()
    out = {}
    for ntg, tgsz in (((1 << 26) + 3, 64), ((1 << 22) + 1, 1024)):
        r = g.run(SRC, "count_tg", (ntg,), (tgsz,), [np.zeros(1, np.uint32), np.zeros(3, np.uint32)],
                  kind="threadgroups", timeout=120)
        total = ntg * tgsz
        ent = {"threadgroups": ntg, "threads_per_tg": tgsz, "total_threads": total,
               "exceeds_2^32": total > (1 << 32), "status": r.status}
        if r.ok:
            ent["threadgroups_executed"] = int(r.bufs[0][0])
            ent["max_tg_x_seen"] = int(r.bufs[1][0])
            ent["max_thread_position_x_seen"] = int(r.bufs[1][2])
            ent["gpu_s"] = round(r.gpu_s, 3)
        out[f"{ntg}x{tgsz}"] = ent
    # dispatchThreads with 2^32 + 64 threads
    r = g.run(SRC, "count_tg", ((1 << 32) + 64,), (64,), [np.zeros(1, np.uint32), np.zeros(3, np.uint32)],
              kind="threads", timeout=120)
    out["dispatchThreads_2^32+64"] = {"status": r.status, "threadgroups_executed": int(r.bufs[0][0]) if r.ok else None,
                                      "expected": (1 << 26) + 1, "error": r.error[:200]}
    # 2D grid with 2^32+ threads in total but each dimension < 2^32 (no overflow expected)
    r = g.run(SRC, "count_tg", (1 << 16, (1 << 11) + 1), (32, 32), [np.zeros(1, np.uint32), np.zeros(3, np.uint32)],
              kind="threadgroups", timeout=120)
    out["2d_65536x2049_tg_of_1024"] = {"status": r.status, "threadgroups_executed": int(r.bufs[0][0]) if r.ok else None,
                                       "expected": (1 << 16) * ((1 << 11) + 1)}
    return out


def run_all():
    return {"device": device_limits(), "threadgroup_memory": tg_memory(), "grid": grid_overflow()}


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=1))
