"""Pure-stdlib Metal Shading Language (`.metal`) litmus kernel generator.

Generates self-contained MSL compute kernels for the seven standard weak-memory
litmus tests (`MP`, `SB`, `LB`, `IRIW`, `CoRR`, `WRC`, `RWC`) parameterized by:
- memory scope: `threadgroup` (cross-SIMD-group shared memory) or `device`
  (cross-threadgroup global memory with cache-line-strided permuted slots),
- atomic memory order: `relaxed`, `acq_rel`, or `seq_cst`,
- explicit barrier/fence: `none`, `tg_barrier`, `device_barrier`, or `mtl_fence`,
- optional `cache_thrash` helper-thread stress traffic to increase cache-line
  contention and expose weak memory reorderings on real Apple Silicon GPUs.

Every generated kernel writes four `uint` register outputs per trial `k` into
`out_regs[4 * k + 0..3]` without inter-thread write-write races.
"""
from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass

LITMUS_KINDS: tuple[str, ...] = ("MP", "SB", "LB", "IRIW", "CoRR", "WRC", "RWC")
MEM_SCOPES: tuple[str, ...] = ("threadgroup", "device")
MEM_ORDERS: tuple[str, ...] = ("relaxed", "acq_rel", "seq_cst")
FENCE_KINDS: tuple[str, ...] = ("none", "tg_barrier", "device_barrier", "mtl_fence")

_NUM_ACTORS: dict[str, int] = {
    "MP": 2,
    "SB": 2,
    "LB": 2,
    "CoRR": 2,
    "WRC": 3,
    "RWC": 3,
    "IRIW": 4,
}

_NUM_REGISTERS: dict[str, int] = {
    "MP": 2,
    "SB": 2,
    "LB": 2,
    "CoRR": 2,
    "WRC": 3,
    "RWC": 3,
    "IRIW": 4,
}

_WEAK_DESCRIPTIONS: dict[str, str] = {
    "MP": "r0 == 1 && r1 == 0 (observed flag=1 with stale data=0)",
    "SB": "r0 == 0 && r1 == 0 (both threads missed the other's store)",
    "LB": "r0 == 1 && r1 == 1 (cyclic load-store reordering)",
    "IRIW": "r0 == 1 && r1 == 0 && r2 == 1 && r3 == 0 (non-multi-copy-atomic writes)",
    "CoRR": "r1 < r0 (same-location coherence violation: newer write then older write)",
    "WRC": "r0 == 1 && r1 == 1 && r2 == 0 (non-transitive write-to-read causality)",
    "RWC": "r0 == 1 && r1 == 0 && r2 == 0 (read-to-write causality violation)",
}


@dataclass(frozen=True)
class LitmusSpec:
    """Configuration of one parameterized Metal weak-memory litmus test."""

    kind: str
    scope: str = "device"
    order: str = "relaxed"
    fence: str = "none"
    cache_thrash: bool = True
    stride: int = 64

    def __post_init__(self) -> None:
        if self.kind not in LITMUS_KINDS:
            raise ValueError(f"unsupported litmus kind {self.kind!r}; expected one of {LITMUS_KINDS}")
        if self.scope not in MEM_SCOPES:
            raise ValueError(f"unsupported scope {self.scope!r}; expected one of {MEM_SCOPES}")
        if self.order not in MEM_ORDERS:
            raise ValueError(f"unsupported memory order {self.order!r}; expected one of {MEM_ORDERS}")
        if self.fence not in FENCE_KINDS:
            raise ValueError(f"unsupported fence {self.fence!r}; expected one of {FENCE_KINDS}")
        if self.stride < 1:
            raise ValueError(f"stride must be >= 1, got {self.stride}")

    @property
    def name(self) -> str:
        """Canonical MSL kernel function identifier."""
        return f"litmus_{self.kind.lower()}_{self.scope}_{self.order}_{self.fence}"

    @property
    def num_actors(self) -> int:
        return _NUM_ACTORS[self.kind]

    @property
    def num_registers(self) -> int:
        return _NUM_REGISTERS[self.kind]

    def to_dict(self) -> dict[str, object]:
        return {
            "kind": self.kind,
            "scope": self.scope,
            "order": self.order,
            "fence": self.fence,
            "cache_thrash": self.cache_thrash,
            "stride": self.stride,
        }

    @staticmethod
    def from_dict(data: dict[str, object]) -> LitmusSpec:
        return LitmusSpec(
            kind=str(data["kind"]),
            scope=str(data.get("scope", "device")),
            order=str(data.get("order", "relaxed")),
            fence=str(data.get("fence", "none")),
            cache_thrash=bool(data.get("cache_thrash", True)),
            stride=int(data.get("stride", 64)),  # type: ignore[arg-type]
        )


@dataclass(frozen=True)
class GeneratedLitmusKernel:
    """Generated Metal Shading Language source and metadata for one litmus test."""

    spec: LitmusSpec
    kernel_name: str
    source: str
    num_actors: int
    num_registers: int
    uses_scratch: bool
    weak_outcome_description: str


def is_weak_outcome(kind: str, outcome: tuple[int, int, int, int]) -> bool:
    """Mirror of `AIRLean.Model.Litmus.isWeakOutcome`."""
    if kind not in LITMUS_KINDS:
        raise ValueError(f"unsupported litmus kind {kind!r}")
    r0, r1, r2, r3 = outcome
    if kind == "MP":
        return r0 == 1 and r1 == 0
    if kind == "SB":
        return r0 == 0 and r1 == 0
    if kind == "LB":
        return r0 == 1 and r1 == 1
    if kind == "IRIW":
        return r0 == 1 and r1 == 0 and r2 == 1 and r3 == 0
    if kind == "CoRR":
        return r1 < r0
    if kind == "WRC":
        return r0 == 1 and r1 == 1 and r2 == 0
    # RWC
    return r0 == 1 and r1 == 0 and r2 == 0


def canonical_weak_outcome(kind: str) -> tuple[int, int, int, int]:
    """Mirror of `AIRLean.Model.Litmus.canonicalWeakOutcome`."""
    table: dict[str, tuple[int, int, int, int]] = {
        "MP": (1, 0, 0, 0),
        "SB": (0, 0, 0, 0),
        "LB": (1, 1, 0, 0),
        "IRIW": (1, 0, 1, 0),
        "CoRR": (2, 1, 0, 0),
        "WRC": (1, 1, 0, 0),
        "RWC": (1, 0, 0, 0),
    }
    if kind not in table:
        raise ValueError(f"unsupported litmus kind {kind!r}")
    return table[kind]


def _mem_flag_for_scope(scope: str) -> str:
    return "mem_flags::mem_threadgroup" if scope == "threadgroup" else "mem_flags::mem_device"


def _thread_scope_for_scope(scope: str) -> str:
    return "thread_scope_threadgroup" if scope == "threadgroup" else "thread_scope_device"


def _emit_fence_stmt(scope: str, fence: str) -> str:
    if fence == "none":
        return "/* no explicit fence */"
    if fence == "tg_barrier":
        return f"threadgroup_barrier({_mem_flag_for_scope(scope)});"
    if fence == "device_barrier":
        return "atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);"
    # mtl_fence: device-level barrier semantics when exercised in single-dispatch mode
    return (
        "atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);"
        " /* mtl_fence */"
    )


def _emit_atomic_helpers(scope: str, order: str) -> str:
    """Emit MSL inline helpers for loads and stores at `(scope, order)`."""
    addr = "threadgroup" if scope == "threadgroup" else "device"
    mflag = _mem_flag_for_scope(scope)
    tscope = _thread_scope_for_scope(scope)

    if order == "relaxed":
        return f"""
static inline void litmus_store({addr} atomic_uint* p, uint v) {{
  atomic_store_explicit(p, v, memory_order_relaxed);
}}

static inline uint litmus_load({addr} atomic_uint* p) {{
  return atomic_load_explicit(p, memory_order_relaxed);
}}
"""
    if order == "acq_rel":
        if scope == "device":
            return f"""
static inline void litmus_store({addr} atomic_uint* p, uint v) {{
#if __METAL_VERSION__ >= 410
  atomic_store_explicit(p, v, memory_order_release, {mflag});
#else
  atomic_thread_fence({mflag}, memory_order_seq_cst, {tscope});
  atomic_store_explicit(p, v, memory_order_relaxed);
#endif
}}

static inline uint litmus_load({addr} atomic_uint* p) {{
#if __METAL_VERSION__ >= 410
  return atomic_load_explicit(p, memory_order_acquire, {mflag});
#else
  uint v = atomic_load_explicit(p, memory_order_relaxed);
  atomic_thread_fence({mflag}, memory_order_seq_cst, {tscope});
  return v;
#endif
}}
"""
        return f"""
static inline void litmus_store({addr} atomic_uint* p, uint v) {{
  atomic_thread_fence({mflag}, memory_order_seq_cst, {tscope});
  atomic_store_explicit(p, v, memory_order_relaxed);
}}

static inline uint litmus_load({addr} atomic_uint* p) {{
  uint v = atomic_load_explicit(p, memory_order_relaxed);
  atomic_thread_fence({mflag}, memory_order_seq_cst, {tscope});
  return v;
}}
"""
    # seq_cst
    return f"""
static inline void litmus_store({addr} atomic_uint* p, uint v) {{
  atomic_thread_fence({mflag}, memory_order_seq_cst, {tscope});
  atomic_store_explicit(p, v, memory_order_relaxed);
  atomic_thread_fence({mflag}, memory_order_seq_cst, {tscope});
}}

static inline uint litmus_load({addr} atomic_uint* p) {{
  atomic_thread_fence({mflag}, memory_order_seq_cst, {tscope});
  uint v = atomic_load_explicit(p, memory_order_relaxed);
  atomic_thread_fence({mflag}, memory_order_seq_cst, {tscope});
  return v;
}}
"""


def _emit_actor_body(spec: LitmusSpec) -> str:
    """Emit the per-actor litmus body using pointers `px`, `py`, `out_regs`, and `k`."""
    fence_stmt = _emit_fence_stmt(spec.scope, spec.fence)
    kind = spec.kind

    if kind == "MP":
        return f"""  if (actor == 0u) {{
    litmus_store(px, 1u);
    {fence_stmt}
    litmus_store(py, 1u);
  }} else if (actor == 1u) {{
    uint r0 = litmus_load(py);
    {fence_stmt}
    uint r1 = litmus_load(px);
    out_regs[4u * k + 0u] = r0;
    out_regs[4u * k + 1u] = r1;
    out_regs[4u * k + 2u] = 0u;
    out_regs[4u * k + 3u] = 0u;
  }}"""

    if kind == "SB":
        return f"""  if (actor == 0u) {{
    litmus_store(px, 1u);
    {fence_stmt}
    uint r0 = litmus_load(py);
    out_regs[4u * k + 0u] = r0;
    out_regs[4u * k + 2u] = 0u;
  }} else if (actor == 1u) {{
    litmus_store(py, 1u);
    {fence_stmt}
    uint r1 = litmus_load(px);
    out_regs[4u * k + 1u] = r1;
    out_regs[4u * k + 3u] = 0u;
  }}"""

    if kind == "LB":
        return f"""  if (actor == 0u) {{
    uint r0 = litmus_load(px);
    {fence_stmt}
    litmus_store(py, 1u);
    out_regs[4u * k + 0u] = r0;
    out_regs[4u * k + 2u] = 0u;
  }} else if (actor == 1u) {{
    uint r1 = litmus_load(py);
    {fence_stmt}
    litmus_store(px, 1u);
    out_regs[4u * k + 1u] = r1;
    out_regs[4u * k + 3u] = 0u;
  }}"""

    if kind == "CoRR":
        return f"""  if (actor == 0u) {{
    litmus_store(px, 1u);
    {fence_stmt}
    litmus_store(px, 2u);
  }} else if (actor == 1u) {{
    uint r0 = litmus_load(px);
    {fence_stmt}
    uint r1 = litmus_load(px);
    out_regs[4u * k + 0u] = r0;
    out_regs[4u * k + 1u] = r1;
    out_regs[4u * k + 2u] = 0u;
    out_regs[4u * k + 3u] = 0u;
  }}"""

    if kind == "WRC":
        return f"""  if (actor == 0u) {{
    litmus_store(px, 1u);
    {fence_stmt}
  }} else if (actor == 1u) {{
    uint r0 = litmus_load(px);
    {fence_stmt}
    if (r0 == 1u) {{
      litmus_store(py, 1u);
    }}
    out_regs[4u * k + 0u] = r0;
  }} else if (actor == 2u) {{
    uint r1 = litmus_load(py);
    {fence_stmt}
    uint r2 = litmus_load(px);
    out_regs[4u * k + 1u] = r1;
    out_regs[4u * k + 2u] = r2;
    out_regs[4u * k + 3u] = 0u;
  }}"""

    if kind == "RWC":
        return f"""  if (actor == 0u) {{
    litmus_store(px, 1u);
    {fence_stmt}
  }} else if (actor == 1u) {{
    uint r0 = litmus_load(px);
    {fence_stmt}
    uint r1 = litmus_load(py);
    out_regs[4u * k + 0u] = r0;
    out_regs[4u * k + 1u] = r1;
  }} else if (actor == 2u) {{
    litmus_store(py, 1u);
    {fence_stmt}
    uint r2 = litmus_load(px);
    out_regs[4u * k + 2u] = r2;
    out_regs[4u * k + 3u] = 0u;
  }}"""

    # IRIW (4 actors)
    return f"""  if (actor == 0u) {{
    litmus_store(px, 1u);
    {fence_stmt}
  }} else if (actor == 1u) {{
    litmus_store(py, 1u);
    {fence_stmt}
  }} else if (actor == 2u) {{
    uint r0 = litmus_load(px);
    {fence_stmt}
    uint r1 = litmus_load(py);
    out_regs[4u * k + 0u] = r0;
    out_regs[4u * k + 1u] = r1;
  }} else if (actor == 3u) {{
    uint r2 = litmus_load(py);
    {fence_stmt}
    uint r3 = litmus_load(px);
    out_regs[4u * k + 2u] = r2;
    out_regs[4u * k + 3u] = r3;
  }}"""


def _emit_stress_block(enabled: bool) -> str:
    if not enabled:
        return "    return;"
    return """    uint s = tg * 1103515245u + lid * 12345u + seed;
    for (uint i = 0u; i < 32u; ++i) {
      s = s * 1664525u + 1013904223u;
      scratch[(s >> 8u) & scratch_mask] = s;
    }
    return;"""


def generate_litmus_kernel(spec: LitmusSpec) -> GeneratedLitmusKernel:
    """Generate a complete, compilable `.metal` compute kernel for `spec`."""
    helpers = _emit_atomic_helpers(spec.scope, spec.order)
    body = _emit_actor_body(spec)
    stress = _emit_stress_block(spec.cache_thrash)
    n_actors = spec.num_actors
    n_regs = spec.num_registers
    kname = spec.name

    scratch_param = "device uint* scratch [[buffer(3)]], " if spec.cache_thrash else ""
    scratch_mask_param = "constant uint& scratch_mask [[buffer(6)]], " if spec.cache_thrash else ""

    if spec.scope == "device":
        kernel_src = f"""// AIRLean Hardware Weak-Memory Litmus Kernel
// kind={spec.kind} scope={spec.scope} order={spec.order} fence={spec.fence} cache_thrash={spec.cache_thrash}
// weak outcome: {_WEAK_DESCRIPTIONS[spec.kind]}
#include <metal_stdlib>
using namespace metal;

#define LITMUS_STRIDE {spec.stride}u
#define LITMUS_ACTORS {n_actors}u
{helpers}
kernel void {kname}(
    device atomic_uint* x_buf [[buffer(0)]],
    device atomic_uint* y_buf [[buffer(1)]],
    device uint* out_regs [[buffer(2)]],
    {scratch_param}constant uint& ntrials [[buffer(4)]],
    constant uint& seed [[buffer(5)]],
    {scratch_mask_param}uint lid [[thread_position_in_threadgroup]],
    uint tg [[threadgroup_position_in_grid]]) {{
  uint k = tg / LITMUS_ACTORS;
  uint actor = tg % LITMUS_ACTORS;
  if (k >= ntrials) {{
    return;
  }}
  if (lid != 0u) {{
{stress}
  }}
  // Permute x and y onto distinct cache lines across concurrent trials.
  uint px_idx = ((k * 2654435761u + seed) % ntrials) * LITMUS_STRIDE;
  uint py_idx = ((k * 40503u + seed * 7u + 13u) % ntrials) * LITMUS_STRIDE;
  // Light ALU jitter to increase writer/reader overlap across threadgroups.
  uint jitter = (tg * 2246822519u + seed) & 15u;
  uint acc = seed ^ tg;
  for (uint j = 0u; j < jitter; ++j) {{
    acc = acc * 1664525u + 1013904223u;
  }}
  if (ntrials == 0xFFFFFFFFu) {{
    out_regs[0u] = acc;
  }}
  device atomic_uint* px = &x_buf[px_idx];
  device atomic_uint* py = &y_buf[py_idx];
{body}
}}
"""
    else:
        # threadgroup scope: distinct SIMD-groups inside one threadgroup
        kernel_src = f"""// AIRLean Hardware Weak-Memory Litmus Kernel
// kind={spec.kind} scope={spec.scope} order={spec.order} fence={spec.fence} cache_thrash={spec.cache_thrash}
// weak outcome: {_WEAK_DESCRIPTIONS[spec.kind]}
#include <metal_stdlib>
using namespace metal;

#define LITMUS_ACTORS {n_actors}u
{helpers}
kernel void {kname}(
    device atomic_uint* x_unused [[buffer(0)]],
    device atomic_uint* y_unused [[buffer(1)]],
    device uint* out_regs [[buffer(2)]],
    {scratch_param}constant uint& ntrials [[buffer(4)]],
    constant uint& seed [[buffer(5)]],
    {scratch_mask_param}uint lid [[thread_position_in_threadgroup]],
    uint tg [[threadgroup_position_in_grid]]) {{
  (void)x_unused;
  (void)y_unused;
  uint k = tg;
  if (k >= ntrials) {{
    return;
  }}
  threadgroup atomic_uint tg_mem[64];
  if (lid == 0u) {{
    atomic_store_explicit(&tg_mem[0], 0u, memory_order_relaxed);
    atomic_store_explicit(&tg_mem[32], 0u, memory_order_relaxed);
  }}
  threadgroup_barrier(mem_flags::mem_threadgroup);

  uint actor = lid >> 5u;
  uint lane = lid & 31u;
  if (lane != 0u || actor >= LITMUS_ACTORS) {{
{stress}
  }}
  threadgroup atomic_uint* px = &tg_mem[0];
  threadgroup atomic_uint* py = &tg_mem[32];
{body}
}}
"""

    return GeneratedLitmusKernel(
        spec=spec,
        kernel_name=kname,
        source=kernel_src,
        num_actors=n_actors,
        num_registers=n_regs,
        uses_scratch=spec.cache_thrash,
        weak_outcome_description=_WEAK_DESCRIPTIONS[spec.kind],
    )


def default_litmus_suite(
    *,
    kinds: Iterable[str] = LITMUS_KINDS,
    scopes: Iterable[str] = MEM_SCOPES,
    orders: Iterable[str] = ("relaxed", "acq_rel", "seq_cst"),
    fences: Iterable[str] = ("none", "tg_barrier", "device_barrier"),
    cache_thrash: bool = True,
) -> list[LitmusSpec]:
    """Build a curated default litmus test matrix avoiding redundant combinations."""
    suite: list[LitmusSpec] = []
    seen: set[tuple[str, str, str, str]] = set()
    for kind in kinds:
        for scope in scopes:
            for order in orders:
                for fence in fences:
                    # Keep unfenced tests for every order, plus fenced relaxed tests.
                    if order != "relaxed" and fence != "none":
                        continue
                    key = (kind, scope, order, fence)
                    if key in seen:
                        continue
                    seen.add(key)
                    suite.append(
                        LitmusSpec(
                            kind=kind,
                            scope=scope,
                            order=order,
                            fence=fence,
                            cache_thrash=cache_thrash,
                        )
                    )
    return suite


__all__ = [
    "FENCE_KINDS",
    "GeneratedLitmusKernel",
    "LITMUS_KINDS",
    "LitmusSpec",
    "MEM_ORDERS",
    "MEM_SCOPES",
    "canonical_weak_outcome",
    "default_litmus_suite",
    "generate_litmus_kernel",
    "is_weak_outcome",
]
