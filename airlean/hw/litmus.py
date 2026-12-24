"""`airlean hw-litmus` — Hardware Weak Memory Model Litmus Auto-Hunter (wavecheck-backed)."""
from __future__ import annotations

import argparse
import collections
import ctypes
import json
import struct
import sys
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path

from airlean.hw.registry import PROFILES_DIR, HardwareLimits, HardwareProfile, load_profiles, profile_for
from airlean.lean import wavecheck

LITMUS_KINDS: tuple[str, ...] = ("MP", "SB", "LB", "IRIW", "CoRR", "WRC", "RWC")
MEM_SCOPES: tuple[str, ...] = ("threadgroup", "device")
MEM_ORDERS: tuple[str, ...] = ("relaxed", "acq_rel", "seq_cst")
FENCE_KINDS: tuple[str, ...] = ("none", "tg_barrier", "device_barrier", "mtl_fence")
_ACTORS = {"MP": 2, "SB": 2, "LB": 2, "CoRR": 2, "WRC": 3, "RWC": 3, "IRIW": 4}
_CANON_WEAK: dict[str, tuple[int, int, int, int]] = {
    "MP": (1, 0, 0, 0), "SB": (0, 0, 0, 0), "LB": (1, 1, 0, 0),
    "IRIW": (1, 0, 1, 0), "CoRR": (2, 1, 0, 0), "WRC": (1, 1, 0, 0), "RWC": (1, 0, 0, 0),
}


@dataclass(frozen=True)
class LitmusSpec:
    kind: str
    scope: str = "device"
    order: str = "relaxed"
    fence: str = "none"
    cache_thrash: bool = True
    stride: int = 64

    def __post_init__(self) -> None:
        for val, allowed, label in ((self.kind, LITMUS_KINDS, "litmus kind"), (self.scope, MEM_SCOPES, "scope"),
                                    (self.order, MEM_ORDERS, "memory order"), (self.fence, FENCE_KINDS, "fence")):
            if val not in allowed:
                raise ValueError(f"unsupported {label} {val!r}")
        if self.stride < 1:
            raise ValueError(f"stride must be >= 1, got {self.stride}")

    @property
    def name(self) -> str:
        return f"litmus_{self.kind.lower()}_{self.scope}_{self.order}_{self.fence}"

    @property
    def num_actors(self) -> int:
        return _ACTORS[self.kind]

    @property
    def num_registers(self) -> int:
        return _ACTORS[self.kind]

    def to_dict(self) -> dict[str, object]:
        return {"kind": self.kind, "scope": self.scope, "order": self.order,
                "fence": self.fence, "cache_thrash": self.cache_thrash, "stride": self.stride}

    @staticmethod
    def from_dict(d: dict[str, object]) -> LitmusSpec:
        return LitmusSpec(
            str(d["kind"]), str(d.get("scope", "device")), str(d.get("order", "relaxed")),
            str(d.get("fence", "none")), bool(d.get("cache_thrash", True)), int(d.get("stride", 64)),  # type: ignore[arg-type]
        )


@dataclass(frozen=True)
class GeneratedLitmusKernel:
    spec: LitmusSpec
    kernel_name: str
    source: str
    num_actors: int
    num_registers: int
    uses_scratch: bool
    weak_outcome_description: str


def is_weak_outcome(kind: str, out: tuple[int, int, int, int]) -> bool:
    r0, r1, r2, r3 = out
    checks = {
        "MP": r0 == 1 and r1 == 0, "SB": r0 == 0 and r1 == 0, "LB": r0 == 1 and r1 == 1,
        "IRIW": r0 == 1 and r1 == 0 and r2 == 1 and r3 == 0, "CoRR": r1 < r0,
        "WRC": r0 == 1 and r1 == 1 and r2 == 0, "RWC": r0 == 1 and r1 == 0 and r2 == 0,
    }
    if kind not in checks:
        raise ValueError(f"unsupported litmus kind {kind!r}")
    return checks[kind]


def canonical_weak_outcome(kind: str) -> tuple[int, int, int, int]:
    if kind not in _CANON_WEAK:
        raise ValueError(f"unsupported litmus kind {kind!r}")
    return _CANON_WEAK[kind]


def generate_litmus_kernel(spec: LitmusSpec) -> GeneratedLitmusKernel:
    res = wavecheck.ask(
        "litmus_kernel", kind=spec.kind, scope=spec.scope, order=spec.order,
        fence=spec.fence, cache_thrash=spec.cache_thrash, stride=spec.stride,
    )
    return GeneratedLitmusKernel(
        spec, str(res["kernel_name"]), str(res["source"]), int(res["num_actors"]),
        int(res["num_registers"]), bool(res["uses_scratch"]), str(res["weak_outcome_description"]),
    )


def default_litmus_suite(
    *, kinds: Iterable[str] = LITMUS_KINDS, scopes: Iterable[str] = MEM_SCOPES,
    orders: Iterable[str] = MEM_ORDERS, fences: Iterable[str] = ("none", "tg_barrier", "device_barrier"),
    cache_thrash: bool = True,
) -> list[LitmusSpec]:
    return [LitmusSpec(k, s, o, f, cache_thrash=cache_thrash) for k in kinds for s in scopes for o in orders for f in fences]


@dataclass(frozen=True)
class LitmusHistogram:
    spec: LitmusSpec
    counts: dict[tuple[int, int, int, int], int]
    reproducible_runs: int = 1
    hardware_confirmed: bool = False

    @property
    def total_iterations(self) -> int:
        return sum(self.counts.values())

    @property
    def weak_count(self) -> int:
        return sum(c for o, c in self.counts.items() if is_weak_outcome(self.spec.kind, o))

    @property
    def strongest_weak_outcome(self) -> tuple[int, int, int, int]:
        weak = [(c, o) for o, c in self.counts.items() if c > 0 and is_weak_outcome(self.spec.kind, o)]
        return sorted(weak, key=lambda x: (-x[0], x[1]))[0][1] if weak else canonical_weak_outcome(self.spec.kind)

    def to_observation(self, profile: HardwareProfile) -> LitmusObservation:
        return LitmusObservation(self.spec, profile, self.total_iterations, self.weak_count,
                                 self.strongest_weak_outcome, self.hardware_confirmed, self.reproducible_runs)

    def to_dict(self) -> dict[str, object]:
        return {"spec": self.spec.to_dict(), "counts": [[list(o), c] for o, c in sorted(self.counts.items())],
                "reproducible_runs": self.reproducible_runs, "hardware_confirmed": self.hardware_confirmed}

    @staticmethod
    def from_dict(d: dict[str, object]) -> LitmusHistogram:
        counts: dict[tuple[int, int, int, int], int] = {}
        for out_raw, cnt in d.get("counts", []):  # type: ignore[union-attr]
            v = (list(out_raw) + [0, 0, 0, 0])[:4]
            k = (int(v[0]), int(v[1]), int(v[2]), int(v[3]))
            counts[k] = counts.get(k, 0) + int(cnt)
        return LitmusHistogram(LitmusSpec.from_dict(d["spec"]), counts,  # type: ignore[arg-type]
                               int(d.get("reproducible_runs", 1)), bool(d.get("hardware_confirmed", False)))  # type: ignore[arg-type]


@dataclass(frozen=True)
class LitmusObservation:
    spec: LitmusSpec
    profile: HardwareProfile
    total_iterations: int
    weak_count: int
    weak_outcome: tuple[int, int, int, int]
    hardware_confirmed: bool
    reproducible_runs: int


@dataclass(frozen=True)
class LitmusVerdict:
    spec: LitmusSpec
    profile_id: str
    classification: str
    tier: str
    flagged: bool
    reason: str
    weak_count: int
    total_iterations: int
    reproducible_runs: int
    weak_outcome: tuple[int, int, int, int]
    decider: str = "lean"

    def to_dict(self) -> dict[str, object]:
        return {
            "spec": self.spec.to_dict(), "profile_id": self.profile_id, "classification": self.classification,
            "tier": self.tier, "flagged": self.flagged, "reason": self.reason, "weak_count": self.weak_count,
            "total_iterations": self.total_iterations, "reproducible_runs": self.reproducible_runs,
            "weak_outcome": list(self.weak_outcome), "decider": self.decider,
        }


def decide_litmus_lean(observations: Sequence[LitmusObservation], **_kw: object) -> list[LitmusVerdict]:
    if not observations:
        return []
    reqs = [
        {
            "op": "litmus_gate", "kind": o.spec.kind, "scope": o.spec.scope, "order": o.spec.order, "fence": o.spec.fence,
            "profile": {
                "id": o.profile.id, "family": o.profile.family, "macos": o.profile.macos,
                "os_build": o.profile.os_build, "chip": o.profile.chip,
                "verified_rules": list(o.profile.verified_rules), "verified_sources": list(o.profile.verified_sources),
            },
            "total_iterations": o.total_iterations, "weak_count": o.weak_count, "weak_outcome": list(o.weak_outcome),
            "hardware_confirmed": o.hardware_confirmed, "reproducible_runs": o.reproducible_runs,
        }
        for o in observations
    ]
    return [
        LitmusVerdict(o.spec, str(a["profile_id"]), str(a["classification"]), str(a["tier"]), bool(a["flagged"]),
                      str(a["reason"]), o.weak_count, o.total_iterations, o.reproducible_runs, o.weak_outcome, "lean")
        for o, a in zip(observations, wavecheck.ask_batch(reqs), strict=True)
    ]


def evaluate_histograms(histograms: Sequence[LitmusHistogram], profile: HardwareProfile, **_kw: object) -> list[LitmusVerdict]:
    return decide_litmus_lean([h.to_observation(profile) for h in histograms])


def evaluate_histogram(histogram: LitmusHistogram, profile: HardwareProfile, **_kw: object) -> LitmusVerdict:
    return evaluate_histograms([histogram], profile)[0]


def metal_available() -> bool:
    if sys.platform != "darwin":
        return False
    try:
        import Metal  # type: ignore[import-not-found]
        return Metal.MTLCreateSystemDefaultDevice() is not None
    except Exception:  # noqa: BLE001
        return False


def run_litmus_on_metal(
    spec: LitmusSpec, *, trials_per_run: int = 4096, runs: int = 3, threads_per_tg: int = 128, seed: int = 1
) -> LitmusHistogram:
    if sys.platform != "darwin":
        raise RuntimeError("Metal litmus execution requires macOS")
    import Metal  # type: ignore[import-not-found]
    dev = Metal.MTLCreateSystemDefaultDevice()
    if dev is None:
        raise RuntimeError("no Metal GPU device available")
    gen = generate_litmus_kernel(spec)
    lib, err = dev.newLibraryWithSource_options_error_(gen.source, Metal.MTLCompileOptions.new(), None)
    if lib is None:
        raise RuntimeError(f"failed to compile {gen.kernel_name}: {err}")
    pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_(gen.kernel_name), None)
    if pso is None:
        raise RuntimeError(f"failed to create PSO for {gen.kernel_name}: {err}")
    tpg = min(max(threads_per_tg, gen.num_actors * 32 if spec.scope == "threadgroup" else 32), int(pso.maxTotalThreadsPerThreadgroup()))
    mode, xy_b, out_b, s_words = Metal.MTLResourceStorageModeShared, max(4, trials_per_run * spec.stride * 4), max(4, trials_per_run * 16), 1 << 18
    bx, by, bo = (dev.newBufferWithLength_options_(n, mode) for n in (xy_b, xy_b, out_b))
    bs = dev.newBufferWithLength_options_(s_words * 4, mode) if gen.uses_scratch else None
    q, counts, repro = dev.newCommandQueue(), collections.Counter(), 0
    for i in range(runs):
        for buf, ln in ((bx, xy_b), (by, xy_b), (bo, out_b)):
            ctypes.memset(ctypes.addressof(ctypes.c_char.from_buffer(buf.contents().as_buffer(ln))), 0, ln)
        cb = q.commandBuffer()
        enc = cb.computeCommandEncoder()
        enc.setComputePipelineState_(pso)
        for slot, buf in ((0, bx), (1, by), (2, bo)):
            enc.setBuffer_offset_atIndex_(buf, 0, slot)
        if bs is not None:
            enc.setBuffer_offset_atIndex_(bs, 0, 3)
            enc.setBytes_length_atIndex_(struct.pack("<I", s_words - 1), 4, 6)
        enc.setBytes_length_atIndex_(struct.pack("<I", trials_per_run), 4, 4)
        enc.setBytes_length_atIndex_(struct.pack("<I", (seed + i * 9973) & 0xFFFFFFFF), 4, 5)
        n_tgs = trials_per_run * gen.num_actors if spec.scope == "device" else trials_per_run
        enc.dispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(n_tgs, 1, 1), Metal.MTLSizeMake(tpg, 1, 1))
        enc.endEncoding()
        cb.commit()
        cb.waitUntilCompleted()
        if int(cb.status()) == 5:
            raise RuntimeError(f"litmus GPU command buffer failed: {cb.error()}")
        saw = False
        for out in struct.iter_unpack("<IIII", bytes(bo.contents().as_buffer(out_b))):
            counts[out] += 1
            saw = saw or is_weak_outcome(spec.kind, out)
        repro += int(saw)
    return LitmusHistogram(spec, dict(counts), repro, True)


def detect_host_profile(*, profile_id: str | None = None, profiles_dir: Path = PROFILES_DIR) -> HardwareProfile:
    profiles = load_profiles(profiles_dir)
    if profile_id is not None:
        for p in profiles:
            if p.id == profile_id:
                return p
        raise ValueError(f"unknown hardware profile id {profile_id!r}")
    try:
        from airlean.tools import doctor
        build = doctor.current_build()
    except Exception:  # noqa: BLE001
        build = None
    if build and any(build) and (matched := profile_for(*build, profiles_dir=profiles_dir)) is not None:
        return matched
    return HardwareProfile("unprofiled-host", "unknown", "Apple0", "0.0", "UNKNOWN", "unknown", HardwareLimits(), None, (), (), False)


def run_suite(
    specs: Sequence[LitmusSpec] | None = None, *, profile: HardwareProfile | None = None,
    trials_per_run: int = 4096, runs: int = 3, **_kw: object,
) -> list[LitmusVerdict]:
    prof = profile if profile is not None else detect_host_profile()
    return evaluate_histograms([run_litmus_on_metal(s, trials_per_run=trials_per_run, runs=runs) for s in (specs or default_litmus_suite())], prof)


def _parse_csv(raw: str, allowed: tuple[str, ...], flag: str) -> list[str]:
    items = [p.strip() for p in raw.split(",") if p.strip()]
    if (bad := [x for x in items if x not in allowed]):
        raise ValueError(f"invalid {flag} value(s) {bad}; expected subset of {allowed}")
    return items


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean hw-litmus", description="Apple Silicon Metal weak-memory litmus suite.")
    for opt, dflt in (("--kinds", ",".join(LITMUS_KINDS)), ("--scopes", ",".join(MEM_SCOPES)),
                      ("--orders", ",".join(MEM_ORDERS)), ("--fences", "none,tg_barrier,device_barrier")):
        p.add_argument(opt, default=dflt)
    p.add_argument("--trials", "--iterations", dest="trials", type=int, default=4096)
    p.add_argument("--runs", type=int, default=3)
    p.add_argument("--no-cache-thrash", action="store_true")
    p.add_argument("--profile", default=None)
    p.add_argument("--from-histogram", type=Path, default=None)
    p.add_argument("--json", nargs="?", const="-", default=None)
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    profile = detect_host_profile(profile_id=args.profile)
    if args.from_histogram is not None:
        raw = json.loads(args.from_histogram.read_text(encoding="utf-8"))
        verdicts = evaluate_histograms([LitmusHistogram.from_dict(x) for x in (raw if isinstance(raw, list) else [raw])], profile)
    else:
        specs = default_litmus_suite(
            kinds=_parse_csv(args.kinds, LITMUS_KINDS, "--kinds"), scopes=_parse_csv(args.scopes, MEM_SCOPES, "--scopes"),
            orders=_parse_csv(args.orders, MEM_ORDERS, "--orders"), fences=_parse_csv(args.fences, FENCE_KINDS, "--fences"),
            cache_thrash=not args.no_cache_thrash,
        )
        verdicts = run_suite(specs, profile=profile, trials_per_run=args.trials, runs=args.runs)
    if args.json:
        payload = json.dumps([v.to_dict() for v in verdicts], indent=2) + "\n"
        print(payload, end="") if args.json == "-" else Path(args.json).write_text(payload, encoding="utf-8")
    else:
        for v in verdicts:
            print(f"{f'[{v.tier.upper()}]' if v.flagged else '[OK]'} {v.spec.name}: {v.classification} "
                  f"(weak={v.weak_count}/{v.total_iterations}, runs={v.reproducible_runs})")
    return 1 if any(v.flagged and v.tier == "confirmed" for v in verdicts) else 0


if __name__ == "__main__":
    raise SystemExit(main())
