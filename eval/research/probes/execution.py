"""Q1 execution model: SIMD width, lock-step, forward progress, partial threadgroups,
exited threads at barriers, barrier divergence."""
from __future__ import annotations

import numpy as np

from eval.research.harness import gpu

HDR = "#include <metal_stdlib>\nusing namespace metal;\n"

# --------------------------------------------------------------------------- builtins
BUILTINS = HDR + r"""
kernel void b1(device uint* o [[buffer(0)]],
               uint2 gid [[thread_position_in_grid]],
               uint2 lid [[thread_position_in_threadgroup]],
               uint2 tptg [[threads_per_threadgroup]],
               uint2 dtptg [[dispatch_threads_per_threadgroup]],
               uint2 tgp [[threadgroup_position_in_grid]],
               uint2 grid [[threads_per_grid]]) {
  uint tidx = 0, sg = 0, lane = 0, w = 0, nsg = 0;
  // scalar builtins via functions keep the signature homogeneous
  lane = simd_prefix_exclusive_sum(1u);
  w = simd_sum(1u);
  uint ballot = (uint)(ulong)simd_ballot(true);
  uint slot = gid.y * grid.x + gid.x;
  device uint* r = o + slot * 12;
  r[0] = tptg.x; r[1] = tptg.y; r[2] = dtptg.x; r[3] = dtptg.y;
  r[4] = tgp.x; r[5] = tgp.y; r[6] = lid.x; r[7] = lid.y;
  r[8] = lane; r[9] = w; r[10] = ballot; r[11] = grid.x;
}
kernel void b2(device uint* o [[buffer(0)]],
               uint2 gid [[thread_position_in_grid]],
               uint2 grid [[threads_per_grid]],
               uint tidx [[thread_index_in_threadgroup]],
               uint sg [[simdgroup_index_in_threadgroup]],
               uint lane [[thread_index_in_simdgroup]],
               uint w [[threads_per_simdgroup]],
               uint nsg [[simdgroups_per_threadgroup]],
               uint dnsg [[dispatch_simdgroups_per_threadgroup]]) {
  uint slot = gid.y * grid.x + gid.x;
  device uint* r = o + slot * 6;
  r[0] = tidx; r[1] = sg; r[2] = lane; r[3] = w; r[4] = nsg; r[5] = dnsg;
}
"""


def partial_threadgroups():
    g = gpu()
    res = {}
    # 1D: 100 threads, tg 64 -> edge group of 36
    for name, grid, tg in [("1d", (100, 1), (64, 1)), ("2d", (20, 7), (16, 4))]:
        n = grid[0] * grid[1]
        r1 = g.run(BUILTINS, "b1", grid, tg, [np.zeros(n * 12, np.uint32)])
        r2 = g.run(BUILTINS, "b2", grid, tg, [np.zeros(n * 6, np.uint32)])
        a = r1.bufs[0].reshape(grid[1], grid[0], 12)
        b = r2.bufs[0].reshape(grid[1], grid[0], 6)
        last = a[-1, -1]
        lastb = b[-1, -1]
        res[name] = {
            "grid": grid, "tg": tg,
            "edge_threads_per_threadgroup": [int(last[0]), int(last[1])],
            "edge_dispatch_threads_per_threadgroup": [int(last[2]), int(last[3])],
            "edge_threads_per_simdgroup_builtin": int(lastb[3]),
            "edge_simdgroups_per_threadgroup": int(lastb[4]),
            "edge_dispatch_simdgroups_per_threadgroup": int(lastb[5]),
            "edge_active_lanes_simd_sum": int(last[9]),
            "edge_ballot": hex(int(last[10])),
        }
        if name == "2d":
            # the edge tg in x has 4 x 4 threads: is thread_index_in_threadgroup computed with
            # the actual width (4) or the dispatch width (16)?
            ex = []
            for y in range(4):
                for x in range(16, 20):
                    ex.append((x - 16, y, int(b[y, x, 0]), int(b[y, x, 1]), int(b[y, x, 2])))
            res[name]["edge_x_tg_lid_tidx_sg_lane"] = ex
    return res


# --------------------------------------------------------------------------- lock-step
LOCKSTEP = HDR + r"""
// Each lane writes its slot, then (no barrier) reads its neighbour's slot.
// V selects volatile (compiler must keep program order) or plain threadgroup memory.
kernel void ls_tg(device uint* stale [[buffer(0)]], constant uint& iters [[buffer(1)]],
                  uint lid [[thread_position_in_threadgroup]],
                  uint lane [[thread_index_in_simdgroup]],
                  uint tgid [[threadgroup_position_in_grid]]) {
  volatile threadgroup uint buf[1024];
  uint s = 0;
  uint base = lid - lane;
  for (uint it = 1; it <= iters; ++it) {
    buf[lid] = it;
    uint v = buf[base + ((lane + 1) & 31)];
    s += (v != it);
  }
  stale[tgid * 1024 + lid] = s;
}
kernel void ls_tg_plain(device uint* stale [[buffer(0)]], constant uint& iters [[buffer(1)]],
                  uint lid [[thread_position_in_threadgroup]],
                  uint lane [[thread_index_in_simdgroup]],
                  uint tgid [[threadgroup_position_in_grid]]) {
  threadgroup uint buf[1024];
  uint s = 0;
  uint base = lid - lane;
  for (uint it = 1; it <= iters; ++it) {
    buf[lid] = it;
    uint v = buf[base + ((lane + 1) & 31)];
    s += (v != it);
  }
  stale[tgid * 1024 + lid] = s;
}
// device-memory version: per-simdgroup region in a device buffer
kernel void ls_dev(device uint* stale [[buffer(0)]], constant uint& iters [[buffer(1)]],
                   volatile device uint* buf [[buffer(2)]],
                   uint gid [[thread_position_in_grid]],
                   uint lane [[thread_index_in_simdgroup]]) {
  uint s = 0;
  uint base = gid - lane;
  for (uint it = 1; it <= iters; ++it) {
    buf[gid] = it;
    uint v = buf[base + ((lane + 1) & 31)];
    s += (v != it);
  }
  stale[gid] = s;
}
// cross-simdgroup version (no barrier): simdgroup k reads simdgroup k+1's slots
kernel void ls_xsg(device uint* stale [[buffer(0)]], constant uint& iters [[buffer(1)]],
                  uint lid [[thread_position_in_threadgroup]],
                  uint tgid [[threadgroup_position_in_grid]],
                  uint ntg [[threads_per_threadgroup]]) {
  volatile threadgroup uint buf[1024];
  uint s = 0;
  for (uint it = 1; it <= iters; ++it) {
    buf[lid] = it;
    uint v = buf[(lid + 32) % ntg];
    s += (v != it);
  }
  stale[tgid * 1024 + lid] = s;
}
// divergent: odd lanes write in one branch, even lanes read the odd neighbour in the other.
// Which branch runs first is the compiler's/hardware's choice; we record what is observed.
kernel void ls_div(device uint* o [[buffer(0)]], constant uint& iters [[buffer(1)]],
                   uint lid [[thread_position_in_threadgroup]],
                   uint lane [[thread_index_in_simdgroup]],
                   uint tgid [[threadgroup_position_in_grid]]) {
  volatile threadgroup uint buf[1024];
  buf[lid] = 0;
  simdgroup_barrier(mem_flags::mem_threadgroup);
  uint seen_new = 0;
  for (uint it = 1; it <= iters; ++it) {
    if (lane & 1) {
      buf[lid] = it;
    } else {
      seen_new += (buf[lid ^ 1] == it);
    }
  }
  o[tgid * 1024 + lid] = seen_new;
}
kernel void ls_div_rev(device uint* o [[buffer(0)]], constant uint& iters [[buffer(1)]],
                   uint lid [[thread_position_in_threadgroup]],
                   uint lane [[thread_index_in_simdgroup]],
                   uint tgid [[threadgroup_position_in_grid]]) {
  volatile threadgroup uint buf[1024];
  buf[lid] = 0;
  simdgroup_barrier(mem_flags::mem_threadgroup);
  uint seen_new = 0;
  for (uint it = 1; it <= iters; ++it) {
    if ((lane & 1) == 0) {
      seen_new += (buf[lid ^ 1] == it);
    } else {
      buf[lid] = it;
    }
  }
  o[tgid * 1024 + lid] = seen_new;
}
"""


def lockstep(iters=2000, ntg=256, tgsz=1024):
    g = gpu()
    it = np.array([iters], np.uint32)
    out = {}
    for k in ("ls_tg", "ls_tg_plain", "ls_xsg"):
        _tot, runs = 0, []
        for rep in range(3):
            r = g.run(LOCKSTEP, k, (ntg,), (tgsz,), [np.zeros(ntg * 1024, np.uint32), it],
                      kind="threadgroups")
            s = int(r.bufs[0].astype(np.int64).sum())
            runs.append(s)
        out[k] = {"stale_reads_per_run": runs, "reads_per_run": ntg * tgsz * iters}
    n = ntg * tgsz
    runs = []
    for rep in range(3):
        r = g.run(LOCKSTEP, "ls_dev", (n,), (tgsz,), [np.zeros(n, np.uint32), it,
                                                      np.zeros(n, np.uint32)])
        runs.append(int(r.bufs[0].astype(np.int64).sum()))
    out["ls_dev"] = {"stale_reads_per_run": runs, "reads_per_run": n * iters}
    for k in ("ls_div", "ls_div_rev"):
        r = g.run(LOCKSTEP, k, (ntg,), (tgsz,), [np.zeros(ntg * 1024, np.uint32), it],
                  kind="threadgroups")
        a = r.bufs[0].reshape(ntg, 1024)[:, :tgsz]
        even = a[:, 0::2]
        out[k] = {"even_lane_saw_value_of_same_iteration_fraction":
                  float(even.astype(np.float64).sum() / (even.size * iters)),
                  "distinct_counts": sorted(set(int(x) for x in np.unique(even)))[:8]}
    return out


# Intra-SIMD-group shapes for the interpreter's classification (docs/apple-gpu.md section 1,
# lean SimdOrder / SimdPhases): one SIMD group per threadgroup, 64 ints of buf / out each.
SHAPES = HDR + r"""
#define ARGS device int* buf [[buffer(0)]], device int* out [[buffer(1)]], \
             uint l [[thread_position_in_threadgroup]], uint g [[threadgroup_position_in_grid]]
// two guarded regions one after the other: read region, then write region
kernel void ls_seq(ARGS) {
  uint b = g * 64;
  if (l < 16) out[b + l] = buf[b + l + 16];
  if (l >= 16) buf[b + l] = int(l);
}
// lane 0 stores in an arm, every lane loads after the merge (LLVM moves the load into the
// other arm: in the AIR the two accesses are in two arms)
kernel void ls_merge(ARGS) {
  uint b = g * 64;
  if (l == 0) buf[b] = 5;
  out[b + l] = buf[b];
}
// a collective in one arm only; the other arm reads what the first writes after it
kernel void ls_div_coll(ARGS) {
  uint b = g * 64;
  if (l < 16) { int v = simd_sum(1); buf[b + l] = v; }
  else out[b + l] = buf[b + l - 16];
}
// lanes 24..31 return; a collective of the others between store and neighbour load
kernel void ls_coll_return(ARGS) {
  uint b = g * 64;
  if (l >= 24) return;
  buf[b + l] = int(l);
  int s = simd_sum(1);
  out[b + l] = buf[b + (l + 1) % 24] + s;
}
// one store instruction, every lane its own value, one word
kernel void ls_same_store(ARGS) {
  buf[g * 64] = int(l) + 1;
}
"""


def lockstep_shapes(ntg=4096, reps=200):
    """Distinct per-threadgroup outcomes (out[0:32], buf[0]) of each shape over reps runs."""
    g = gpu()
    res = {}
    for k in ("ls_seq", "ls_merge", "ls_div_coll", "ls_coll_return", "ls_same_store"):
        seen = {}
        for _ in range(reps):
            r = g.run(SHAPES, k, (ntg,), (32,), [np.zeros(ntg * 64, np.int32),
                                                np.zeros(ntg * 64, np.int32)], kind="threadgroups")
            rows = np.concatenate([r.bufs[1].reshape(ntg, 64)[:, :32],
                                   r.bufs[0].reshape(ntg, 64)[:, :1]], axis=1)
            for row, c in zip(*np.unique(rows, axis=0, return_counts=True)):
                key = (tuple(int(v) for v in row[:32]), int(row[32]))
                seen[key] = seen.get(key, 0) + int(c)
        res[k] = {"threadgroup_runs": ntg * reps, "distinct": len(seen),
                  "outcomes": [{"out": list(o), "buf0": x, "count": c}
                               for (o, x), c in sorted(seen.items(), key=lambda e: -e[1])[:3]]}
    return res


# --------------------------------------------------------------------------- forward progress
PROGRESS = HDR + r"""
// intra-simdgroup spin: lane 0 sets a flag that the other lanes wait for (divergent).
kernel void fp_lane(device uint* o [[buffer(0)]], device atomic_uint* flag [[buffer(1)]],
                    constant uint& maxspin [[buffer(2)]],
                    uint lane [[thread_index_in_simdgroup]], uint gid [[thread_position_in_grid]]) {
  uint n = 0;
  if (lane != 0) {
    while (atomic_load_explicit(&flag[gid / 32], memory_order_relaxed) == 0 && n < maxspin) n++;
  } else {
    atomic_store_explicit(&flag[gid / 32], 1u, memory_order_relaxed);
  }
  o[gid] = n;
}
// same, but the writer is in the 'if' branch
kernel void fp_lane_rev(device uint* o [[buffer(0)]], device atomic_uint* flag [[buffer(1)]],
                    constant uint& maxspin [[buffer(2)]],
                    uint lane [[thread_index_in_simdgroup]], uint gid [[thread_position_in_grid]]) {
  uint n = 0;
  if (lane == 0) {
    atomic_store_explicit(&flag[gid / 32], 1u, memory_order_relaxed);
  } else {
    while (atomic_load_explicit(&flag[gid / 32], memory_order_relaxed) == 0 && n < maxspin) n++;
  }
  o[gid] = n;
}
// inter-simdgroup within a threadgroup: simdgroup 1 sets, simdgroup 0 waits.
kernel void fp_sg(device uint* o [[buffer(0)]], constant uint& maxspin [[buffer(2)]],
                  uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  threadgroup atomic_uint f;
  if (lid == 0) atomic_store_explicit(&f, 0u, memory_order_relaxed);
  threadgroup_barrier(mem_flags::mem_threadgroup);
  uint n = 0;
  if (lid < 32) {
    while (atomic_load_explicit(&f, memory_order_relaxed) == 0 && n < maxspin) n++;
  } else if (lid == 32) {
    atomic_store_explicit(&f, 1u, memory_order_relaxed);
  }
  if (lid == 0) o[tg] = n;
}
// inter-threadgroup: waiter tg w waits for setter tg s (bounded)
kernel void fp_tg(device uint* o [[buffer(0)]], device atomic_uint* flag [[buffer(1)]],
                  constant uint& maxspin [[buffer(2)]], constant uint2& ws [[buffer(3)]],
                  uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  if (lid != 0) return;
  if (tg == ws.y) atomic_store_explicit(flag, 1u, memory_order_relaxed);
  if (tg == ws.x) {
    uint n = 0;
    while (atomic_load_explicit(flag, memory_order_relaxed) == 0 && n < maxspin) n++;
    o[0] = n;
  }
}
kernel void fp_all(device uint* o [[buffer(0)]], device atomic_uint* flag [[buffer(1)]],
                   constant uint& maxspin [[buffer(2)]],
                   uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]],
                   uint ntg [[threadgroups_per_grid]]) {
  if (lid != 0) return;
  if (tg == ntg - 1) { atomic_store_explicit(flag, 1u, memory_order_relaxed); o[tg] = 0; return; }
  uint n = 0;
  while (atomic_load_explicit(flag, memory_order_relaxed) == 0 && n < maxspin) n++;
  o[tg] = n;
}
"""


def forward_progress(maxspin=200000):
    g = gpu()
    ms = np.array([maxspin], np.uint32)
    out = {}
    for k in ("fp_lane", "fp_lane_rev"):
        n = 64 * 32
        r = g.run(PROGRESS, k, (n,), (64,), [np.zeros(n, np.uint32), np.zeros(n // 32, np.uint32), ms],
                  timeout=60)
        a = r.bufs[0].reshape(-1, 32)[:, 1:] if r.ok else None
        out[k] = {"status": r.status,
                  "waiters_hit_spin_limit_fraction": float((a >= maxspin).mean()) if a is not None else None,
                  "median_spins": float(np.median(a)) if a is not None else None}
    r = g.run(PROGRESS, "fp_sg", (64,), (64,), [np.zeros(64, np.uint32), None, ms],
              kind="threadgroups", timeout=60)
    out["fp_sg"] = {"status": r.status, "waiter_hit_limit_fraction":
                    float((r.bufs[0] >= maxspin).mean()) if r.ok else None,
                    "median_spins": float(np.median(r.bufs[0])) if r.ok else None}
    res = {}
    for ntg in (8, 1 << 16, 1 << 20):
        for name, ws in (("first_waits_for_last", (0, ntg - 1)), ("last_waits_for_first", (ntg - 1, 0))):
            r = g.run(PROGRESS, "fp_tg", (ntg,), (32,),
                      [np.full(1, 0xFFFFFFFF, np.uint32), np.zeros(1, np.uint32), ms,
                       np.array(ws, np.uint32)], kind="threadgroups", timeout=60)
            res[f"{ntg}tg_{name}"] = {"status": r.status,
                                      "spins": int(r.bufs[0][0]) if r.ok else None,
                                      "gave_up": bool(r.ok and r.bufs[0][0] >= maxspin)}
    out["inter_threadgroup"] = res
    out["maxspin"] = maxspin
    # occupancy-bound execution: every threadgroup except the last spins on a flag that only
    # the last threadgroup sets. If not all threadgroups are co-resident, the early ones can
    # only finish by giving up (bounded spin) -> count of give-ups ~ resident capacity.
    occ = {}
    for ntg, tgsz in ((2048, 32), (16384, 32), (4096, 1024)):
        r = g.run(PROGRESS, "fp_all", (ntg,), (tgsz,),
                  [np.zeros(ntg, np.uint32), np.zeros(1, np.uint32), np.array([20000], np.uint32)],
                  kind="threadgroups", timeout=120)
        if r.ok:
            a = r.bufs[0][:-1]
            occ[f"{ntg}x{tgsz}"] = {"gave_up": int((a >= 20000).sum()),
                                    "first_success_tg": int(np.argmax(a < 20000)) if (a < 20000).any() else None,
                                    "gpu_s": round(r.gpu_s, 3)}
        else:
            occ[f"{ntg}x{tgsz}"] = {"status": r.status, "error": r.error[:200]}
    out["all_wait_for_last"] = occ
    return out


# --------------------------------------------------------------------------- progress litmus
# Progress litmus tests after Sorensen et al., OOPSLA 2021 (LOBE/OBE; docs/apple-gpu.md section 1),
# for the model of lean/AIRLean/Model/Progress.lean: threadgroups launched in index order, a resident
# threadgroup keeps being scheduled while others spin. Thread 0 of each threadgroup acts;
# spins are bounded (`maxspin` loads), so a would-be hang shows up as a give-up.
RS6 = HDR + r"""
#define LCG(x) ((x) * 1664525u + 1013904223u)
// Instance k uses two threadgroups. Layout: mode bit 0 = 0 chunked (threadgroups 2k, 2k+1),
// 1 round-robin (k, k + ninst). Mode bit 1 = 0: the earlier one releases and the later one
// waits (LOBE); 1: the earlier one waits for the later one. Mode bit 2: both wait for each
// other (a two-threadgroup barrier). The releaser first works `work` iterations.
kernel void rs6_mp(device uint* o [[buffer(0)]], device atomic_uint* flag [[buffer(1)]],
                   device uint* sink [[buffer(2)]], constant uint4& p [[buffer(3)]],
                   uint lid [[thread_position_in_threadgroup]],
                   uint tg [[threadgroup_position_in_grid]]) {
  if (lid != 0) return;
  uint maxspin = p.x, work = p.y, ninst = p.z, mode = p.w;
  uint inst = (mode & 1) ? tg % ninst : tg / 2;
  uint role = (mode & 1) ? tg / ninst : tg % 2;          // 0 earlier, 1 later
  if (mode & 4) {
    uint x = tg;
    for (uint i = 0; i < work; i++) x = LCG(x);
    sink[tg] = x;
    atomic_store_explicit(&flag[2 * inst + role], 1u, memory_order_relaxed);
    uint n = 0;
    while (atomic_load_explicit(&flag[2 * inst + 1 - role], memory_order_relaxed) == 0
           && n < maxspin) n++;
    o[2 * inst + role] = n;
    return;
  }
  bool waiter = (mode & 2) ? role == 0 : role == 1;
  if (!waiter) {
    uint x = tg;
    for (uint i = 0; i < work; i++) x = LCG(x);
    sink[tg] = x;
    atomic_store_explicit(&flag[inst], 1u, memory_order_relaxed);
  } else {
    uint n = 0;
    while (atomic_load_explicit(&flag[inst], memory_order_relaxed) == 0 && n < maxspin) n++;
    o[inst] = n;
  }
}
// Spin lock (the OBE test Apple A12/A14 failed): every threadgroup takes one global lock, works
// in the critical section, releases. A holder starved by the spinners makes them give up.
kernel void rs6_lock(device atomic_uint* lock [[buffer(0)]], device uint* o [[buffer(1)]],
                     device atomic_uint* cnt [[buffer(2)]], constant uint2& p [[buffer(3)]],
                     uint lid [[thread_position_in_threadgroup]],
                     uint tg [[threadgroup_position_in_grid]]) {
  if (lid != 0) return;
  uint n = 0;
  while (atomic_exchange_explicit(lock, 1u, memory_order_relaxed) != 0 && n < p.x) n++;
  if (n >= p.x) { o[tg] = 0xFFFFFFFFu; return; }
  uint x = tg;
  for (uint i = 0; i < p.y; i++) x = LCG(x);
  atomic_fetch_add_explicit(cnt, x | 1u, memory_order_relaxed);
  atomic_store_explicit(lock, 0u, memory_order_relaxed);
  o[tg] = n;
}
"""


def progress_litmus(ninst=16384, maxspin=1 << 21, reps=3):
    """Progress litmus tests (LOBE/OBE) on this GPU. Each row reports give-ups (would-be hangs)
    over `reps` runs and the largest spin count of the waiters that succeeded. LOBE rows (later
    waits for earlier) and pair barriers of adjacent threadgroups must never give up under the
    model; the round-robin 'earlier waits for later' rows are the control (the releaser is ninst
    positions later)."""
    g = gpu()
    out = {"ninst": ninst, "maxspin": maxspin, "reps": reps}
    rows = [("lobe_chunked", 0), ("lobe_round_robin", 1), ("earlier_waits_chunked", 2),
            ("earlier_waits_round_robin", 3), ("pair_barrier_chunked", 4)]
    for tgsz in (32, 1024):
        for work in (0, 20000):
            for name, mode in rows:
                gave, worst, st = 0, 0, "ok"
                for _ in range(reps):
                    nflag = 2 * ninst
                    ms = maxspin if mode != 3 else 1 << 14     # control: give up quickly
                    r = g.run(RS6, "rs6_mp", (2 * ninst,), (tgsz,),
                              [np.zeros(nflag, np.uint32), np.zeros(nflag, np.uint32),
                               np.zeros(2 * ninst, np.uint32),
                               np.array([ms, work, ninst, mode], np.uint32)],
                              kind="threadgroups", timeout=60)
                    if not r.ok:
                        st = r.status
                        break
                    a = r.bufs[0][:nflag if mode & 4 else ninst]
                    gave += int((a >= ms).sum())
                    worst = max(worst, int(a[a < ms].max()) if (a < ms).any() else 0)
                out[f"{name}_tg{tgsz}_work{work}"] = {"status": st, "gave_up": gave,
                                                      "max_spins": worst}
    for ntg, work in ((2, 20000), (64, 2000), (1024, 200), (8192, 0)):
        gave, st = 0, "ok"
        for _ in range(reps):
            r = g.run(RS6, "rs6_lock", (ntg,), (32,),
                      [np.zeros(1, np.uint32), np.zeros(ntg, np.uint32), np.zeros(1, np.uint32),
                       np.array([maxspin, work], np.uint32)], kind="threadgroups", timeout=60)
            if not r.ok:
                st = r.status
                break
            gave += int((r.bufs[1] == 0xFFFFFFFF).sum())
        out[f"spin_lock_{ntg}tg_work{work}"] = {"status": st, "gave_up": gave}
    return out


# --------------------------------------------------------------------------- barriers
BARRIERS = HDR + r"""
// (a) a whole simdgroup exits before the barrier; the others use the barrier
kernel void bar_exit_sg(device uint* o [[buffer(0)]], uint lid [[thread_position_in_threadgroup]],
                        uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint t[128];
  if (lid >= 64) return;
  t[lid] = lid + 1;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  o[tg * 64 + lid] = t[63 - lid];
}
// (b) odd lanes exit; even lanes barrier
kernel void bar_exit_lanes(device uint* o [[buffer(0)]], uint lid [[thread_position_in_threadgroup]],
                           uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint t[128];
  if (lid & 1) return;
  t[lid] = lid + 1;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  o[tg * 128 + lid] = t[126 - lid];
}
// (c) two different barrier instructions in the two halves (simdgroup-uniform divergence)
kernel void bar_two_sites(device uint* o [[buffer(0)]], uint lid [[thread_position_in_threadgroup]],
                          uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint t[64];
  t[lid] = 0;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  uint r;
  if (lid < 32) {
    t[lid] = 100 + lid;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    r = t[lid + 32];
  } else {
    t[lid] = 200 + lid;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    r = t[lid - 32];
  }
  o[tg * 64 + lid] = r;
}
// (d) a barrier only one simdgroup reaches; the other simdgroup stays alive and later
// reaches a second barrier.
kernel void bar_skip_sg(device uint* o [[buffer(0)]], uint lid [[thread_position_in_threadgroup]],
                        uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint t[64];
  t[lid] = lid;
  if (lid < 32) threadgroup_barrier(mem_flags::mem_threadgroup);
  t[lid] += 1000;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  o[tg * 64 + lid] = t[63 - lid];
}
// (e) lane-divergent barrier inside one simdgroup (lanes 0..15 only)
kernel void bar_lane_div(device uint* o [[buffer(0)]], uint lid [[thread_position_in_threadgroup]],
                         uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint t[64];
  t[lid] = lid;
  if ((lid & 31) < 16) threadgroup_barrier(mem_flags::mem_threadgroup);
  o[tg * 64 + lid] = t[63 - lid] + 1;
}
// (f) barrier inside a loop with per-simdgroup trip counts (2 vs 3)
kernel void bar_loop(device uint* o [[buffer(0)]], uint lid [[thread_position_in_threadgroup]],
                     uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint t[64];
  uint n = lid < 32 ? 2 : 3;
  uint acc = 0;
  for (uint i = 0; i < n; ++i) {
    t[lid] = i;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    acc += t[63 - lid];
  }
  o[tg * 64 + lid] = acc;
}
"""


def barriers():
    g = gpu()
    out = {}
    ntg = 64
    r = g.run(BARRIERS, "bar_exit_sg", (ntg,), (128,), [np.zeros(ntg * 64, np.uint32)],
              kind="threadgroups", timeout=10)
    exp = np.tile(64 - np.arange(64), ntg)
    out["exit_whole_simdgroup_then_barrier"] = {"status": r.status,
                                                "correct": bool(r.ok and (r.bufs[0] == exp).all())}
    r = g.run(BARRIERS, "bar_exit_lanes", (ntg,), (128,), [np.zeros(ntg * 128, np.uint32)],
              kind="threadgroups", timeout=10)
    if r.ok:
        a = r.bufs[0].reshape(ntg, 128)[:, 0::2]
        exp = 126 - np.arange(0, 128, 2) + 1
        out["exit_odd_lanes_then_barrier"] = {"status": r.status, "correct": bool((a == exp).all())}
    else:
        out["exit_odd_lanes_then_barrier"] = {"status": r.status, "error": r.error[:300]}
    r = g.run(BARRIERS, "bar_two_sites", (ntg,), (64,), [np.zeros(ntg * 64, np.uint32)],
              kind="threadgroups", timeout=10)
    if r.ok:
        a = r.bufs[0].reshape(ntg, 64)
        lid = np.arange(64)
        exp = np.where(lid < 32, 200 + lid + 32, 100 + lid - 32)
        out["two_barrier_sites_simdgroup_uniform"] = {
            "status": r.status, "matched_like_one_barrier_fraction": float((a == exp).mean())}
    else:
        out["two_barrier_sites_simdgroup_uniform"] = {"status": r.status, "error": r.error[:300]}
    for k in ("bar_skip_sg", "bar_lane_div", "bar_loop"):
        r = g.run(BARRIERS, k, (ntg,), (64,), [np.zeros(ntg * 64, np.uint32)],
                  kind="threadgroups", timeout=10)
        ent = {"status": r.status}
        if r.ok:
            a = r.bufs[0].reshape(ntg, 64)
            ent["distinct_rows"] = len({tuple(x) for x in a})
            ent["row0_head"] = [int(x) for x in a[0, :4]] + [int(x) for x in a[0, 32:36]]
        else:
            ent["error"] = r.error[:300]
        out[k] = ent
    return out


def run_all():
    return {"partial_threadgroups": partial_threadgroups(), "lockstep": lockstep(),
            "lockstep_shapes": lockstep_shapes(), "forward_progress": forward_progress(), "barriers": barriers()}


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=1, default=str))
