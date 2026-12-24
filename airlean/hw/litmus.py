"""`airlean hw-litmus` — Hardware Weak Memory Model Litmus Auto-Hunter.

Compiles and runs Metal Shading Language litmus kernels (`airlean.hw.litmus_kernels`)
on Apple Silicon GPUs when macOS Metal is available, aggregates outcome histograms
across repeated runs, and evaluates every observation against committed
`HardwareProfile` records (`airlean.hw.registry`) and the Lean 4 `LitmusGate`
decider (`lean/AIRLean/Verdict/LitmusGate.lean`).

Also supports deterministic offline / mock histogram evaluation for non-GPU CI tests.
"""
from __future__ import annotations

import argparse
import collections
import ctypes
import json
import struct
import subprocess
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

from airlean.hw.litmus_kernels import (
    FENCE_KINDS,
    LITMUS_KINDS,
    MEM_ORDERS,
    MEM_SCOPES,
    LitmusSpec,
    canonical_weak_outcome,
    default_litmus_suite,
    generate_litmus_kernel,
    is_weak_outcome,
)
from airlean.hw.registry import (
    PROFILES_DIR,
    HardwareLimits,
    HardwareProfile,
    load_profiles,
    profile_for,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_LEAN_DIR = REPO_ROOT / "lean"

_LEAN_KIND = {
    "MP": ".MP",
    "SB": ".SB",
    "LB": ".LB",
    "IRIW": ".IRIW",
    "CoRR": ".CoRR",
    "WRC": ".WRC",
    "RWC": ".RWC",
}
_LEAN_SCOPE = {"threadgroup": ".threadgroup", "device": ".device"}
_LEAN_ORDER = {"relaxed": ".relaxed", "acq_rel": ".acqRel", "seq_cst": ".seqCst"}
_LEAN_FENCE = {
    "none": ".none",
    "tg_barrier": ".tgBarrier",
    "device_barrier": ".deviceBarrier",
    "mtl_fence": ".mtlFence",
}


@dataclass(frozen=True)
class LitmusHistogram:
    """Aggregated outcome counts from one or more executions of a litmus kernel."""

    spec: LitmusSpec
    counts: dict[tuple[int, int, int, int], int]
    reproducible_runs: int = 1
    hardware_confirmed: bool = False

    @property
    def total_iterations(self) -> int:
        return sum(self.counts.values())

    @property
    def weak_count(self) -> int:
        return sum(c for out, c in self.counts.items() if is_weak_outcome(self.spec.kind, out))

    @property
    def strongest_weak_outcome(self) -> tuple[int, int, int, int]:
        """Most frequently observed weak outcome, or the canonical weak outcome when none seen."""
        weak_items = [(c, out) for out, c in self.counts.items() if c > 0 and is_weak_outcome(self.spec.kind, out)]
        if not weak_items:
            return canonical_weak_outcome(self.spec.kind)
        weak_items.sort(key=lambda pair: (-pair[0], pair[1]))
        return weak_items[0][1]

    def to_observation(self, profile: HardwareProfile) -> LitmusObservation:
        return LitmusObservation(
            spec=self.spec,
            profile=profile,
            total_iterations=self.total_iterations,
            weak_count=self.weak_count,
            weak_outcome=self.strongest_weak_outcome,
            hardware_confirmed=self.hardware_confirmed,
            reproducible_runs=self.reproducible_runs,
        )

    def to_dict(self) -> dict[str, object]:
        return {
            "spec": self.spec.to_dict(),
            "counts": [[list(out), count] for out, count in sorted(self.counts.items())],
            "reproducible_runs": self.reproducible_runs,
            "hardware_confirmed": self.hardware_confirmed,
        }

    @staticmethod
    def from_dict(data: dict[str, object]) -> LitmusHistogram:
        spec = LitmusSpec.from_dict(data["spec"])  # type: ignore[arg-type]
        raw_counts = data.get("counts", [])
        counts: dict[tuple[int, int, int, int], int] = {}
        for item in raw_counts:  # type: ignore[union-attr]
            out_raw, cnt = item
            vals = list(out_raw) + [0, 0, 0, 0]
            key = (int(vals[0]), int(vals[1]), int(vals[2]), int(vals[3]))
            counts[key] = counts.get(key, 0) + int(cnt)
        return LitmusHistogram(
            spec=spec,
            counts=counts,
            reproducible_runs=int(data.get("reproducible_runs", 1)),  # type: ignore[arg-type]
            hardware_confirmed=bool(data.get("hardware_confirmed", False)),
        )


@dataclass(frozen=True)
class LitmusObservation:
    """Inputs matching `AIRLean.Verdict.LitmusGate.LitmusObservation`."""

    spec: LitmusSpec
    profile: HardwareProfile
    total_iterations: int
    weak_count: int
    weak_outcome: tuple[int, int, int, int]
    hardware_confirmed: bool
    reproducible_runs: int


@dataclass(frozen=True)
class LitmusVerdict:
    """Verdict matching `AIRLean.Verdict.LitmusGate.LitmusVerdict`."""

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
    decider: str

    def to_dict(self) -> dict[str, object]:
        return {
            "spec": self.spec.to_dict(),
            "profile_id": self.profile_id,
            "classification": self.classification,
            "tier": self.tier,
            "flagged": self.flagged,
            "reason": self.reason,
            "weak_count": self.weak_count,
            "total_iterations": self.total_iterations,
            "reproducible_runs": self.reproducible_runs,
            "weak_outcome": list(self.weak_outcome),
            "decider": self.decider,
        }


# --------------------------------------------------------------------------- spec predicates
# Exact offline mirrors of `AIRLean.Model.Litmus` & `AIRLean.Verdict.LitmusGate`
# for non-GPU / non-Lean CI unit tests; production verdicts use `decide_litmus_lean`.


def fence_covers_scope(fence: str, scope: str) -> bool:
    """Mirror of `AIRLean.Model.Litmus.fenceCoversScope`."""
    if fence == "none":
        return False
    if fence == "tg_barrier":
        return scope == "threadgroup"
    if fence in ("device_barrier", "mtl_fence"):
        return True
    raise ValueError(f"unsupported fence {fence!r}")


def weak_allowed_under_msl_spec(kind: str, scope: str, order: str, fence: str) -> bool:
    """Mirror of `AIRLean.Model.Litmus.weakAllowedUnderMslSpec`."""
    fenced = fence_covers_scope(fence, scope)
    if kind == "CoRR":
        return False
    if kind in ("MP", "LB", "WRC"):
        return not (order in ("acq_rel", "seq_cst") or fenced)
    if kind in ("SB", "IRIW", "RWC"):
        return not (order == "seq_cst" or fenced)
    raise ValueError(f"unsupported litmus kind {kind!r}")


def allowed_under_msl_spec(spec: LitmusSpec, outcome: tuple[int, int, int, int]) -> bool:
    """Mirror of `AIRLean.Model.Litmus.allowedUnderMslSpec`."""
    if not is_weak_outcome(spec.kind, outcome):
        return True
    return weak_allowed_under_msl_spec(spec.kind, spec.scope, spec.order, spec.fence)


def profile_permits_relaxed_weak(profile: HardwareProfile) -> bool:
    """Mirror of `AIRLean.Model.Litmus.profilePermitsRelaxedWeak`."""
    return "race-relaxed-flag" in profile.verified_rules


def allowed_under_profile(
    profile: HardwareProfile,
    spec: LitmusSpec,
    outcome: tuple[int, int, int, int],
) -> bool:
    """Mirror of `AIRLean.Model.Litmus.allowedUnderProfile`."""
    if not allowed_under_msl_spec(spec, outcome):
        return False
    if not is_weak_outcome(spec.kind, outcome):
        return True
    return profile_permits_relaxed_weak(profile) or (spec.scope == "threadgroup" and spec.fence == "none")


def decide_litmus_offline(obs: LitmusObservation) -> LitmusVerdict:
    """Offline/mock mirror of `AIRLean.Verdict.LitmusGate.decideLitmus` for non-GPU CI tests."""
    if obs.weak_count == 0:
        return LitmusVerdict(
            spec=obs.spec,
            profile_id=obs.profile.id,
            classification="consistent",
            tier="none",
            flagged=False,
            reason="no weak outcomes observed",
            weak_count=0,
            total_iterations=obs.total_iterations,
            reproducible_runs=obs.reproducible_runs,
            weak_outcome=obs.weak_outcome,
            decider="offline-mirror",
        )

    msl_ok = allowed_under_msl_spec(obs.spec, obs.weak_outcome)
    prof_ok = allowed_under_profile(obs.profile, obs.spec, obs.weak_outcome)
    repro_confirmed = (
        obs.hardware_confirmed
        and obs.reproducible_runs >= 2
        and obs.weak_count <= obs.total_iterations
    )

    if not msl_ok:
        return LitmusVerdict(
            spec=obs.spec,
            profile_id=obs.profile.id,
            classification="msl-spec-violation",
            tier="confirmed" if repro_confirmed else "suspect",
            flagged=True,
            reason=(
                "reproducible hardware weak outcome forbidden by MSL memory model"
                if repro_confirmed
                else "unconfirmed or single-run weak outcome forbidden by MSL memory model"
            ),
            weak_count=obs.weak_count,
            total_iterations=obs.total_iterations,
            reproducible_runs=obs.reproducible_runs,
            weak_outcome=obs.weak_outcome,
            decider="offline-mirror",
        )

    if not prof_ok:
        return LitmusVerdict(
            spec=obs.spec,
            profile_id=obs.profile.id,
            classification="profile-drift",
            tier="confirmed" if repro_confirmed else "suspect",
            flagged=True,
            reason=(
                "reproducible MSL-allowed weak outcome contradicts HardwareProfile assumptions"
                if repro_confirmed
                else "unconfirmed or single-run MSL-allowed weak outcome outside HardwareProfile"
            ),
            weak_count=obs.weak_count,
            total_iterations=obs.total_iterations,
            reproducible_runs=obs.reproducible_runs,
            weak_outcome=obs.weak_outcome,
            decider="offline-mirror",
        )

    return LitmusVerdict(
        spec=obs.spec,
        profile_id=obs.profile.id,
        classification="expected-weak",
        tier="none",
        flagged=False,
        reason="weak outcome allowed by both MSL spec and HardwareProfile",
        weak_count=obs.weak_count,
        total_iterations=obs.total_iterations,
        reproducible_runs=obs.reproducible_runs,
        weak_outcome=obs.weak_outcome,
        decider="offline-mirror",
    )


# --------------------------------------------------------------------------- Lean 4 decider


def _lean_str(s: str) -> str:
    return json.dumps(s)


def _lean_str_list(items: Sequence[str]) -> str:
    return "[" + ", ".join(_lean_str(x) for x in items) + "]"


def _lean_profile_expr(p: HardwareProfile) -> str:
    mbw = "none" if p.mma_block_width is None else f"some {p.mma_block_width}"
    return (
        "({ "
        f"id := {_lean_str(p.id)}, "
        f"family := {_lean_str(p.family)}, "
        f"macos := {_lean_str(p.macos)}, "
        f"osBuild := {_lean_str(p.os_build)}, "
        f"chip := {_lean_str(p.chip)}, "
        f"simdWidth := {p.limits.simd_width}, "
        f"maxThreads := {p.limits.max_threads_per_threadgroup}, "
        f"tgMemoryApiLimit := {p.limits.tg_memory_api_limit}, "
        f"tgMemoryWorks := {p.limits.tg_memory_works}, "
        f"gridAxisWrap := {p.limits.grid_axis_wrap}, "
        f"verifiedRules := {_lean_str_list(p.verified_rules)}, "
        f"verifiedSources := {_lean_str_list(p.verified_sources)}, "
        f"allowsMeasuredTags := {'true' if p.allows_measured_tags else 'false'}, "
        f"fp32Ftz := {'true' if p.fp32_ftz else 'false'}, "
        f"tensorNax := {'true' if p.tensor_nax else 'false'}, "
        f"naxCoopTensorLayoutVerified := {'true' if p.nax_coop_tensor_layout_verified else 'false'}, "
        f"naxConv2dLayoutVerified := {'true' if p.nax_conv2d_layout_verified else 'false'}, "
        f"mmaBlockWidth := {mbw} "
        "} : AIRLean.Verdict.HardwareProfile)"
    )


def _lean_obs_expr(obs: LitmusObservation) -> str:
    r0, r1, r2, r3 = obs.weak_outcome
    return (
        "({ "
        "test := { "
        f"kind := {_LEAN_KIND[obs.spec.kind]}, "
        f"scope := {_LEAN_SCOPE[obs.spec.scope]}, "
        f"order := {_LEAN_ORDER[obs.spec.order]}, "
        f"fence := {_LEAN_FENCE[obs.spec.fence]} "
        "}, "
        f"profile := {_lean_profile_expr(obs.profile)}, "
        f"totalIterations := {obs.total_iterations}, "
        f"weakCount := {obs.weak_count}, "
        f"weakOutcome := {{ r0 := {r0}, r1 := {r1}, r2 := {r2}, r3 := {r3} }}, "
        f"hardwareConfirmed := {'true' if obs.hardware_confirmed else 'false'}, "
        f"reproducibleRuns := {obs.reproducible_runs} "
        "} : AIRLean.Verdict.LitmusGate.LitmusObservation)"
    )


def decide_litmus_lean(
    observations: Sequence[LitmusObservation],
    *,
    lean_dir: Path | None = None,
    timeout_s: float = 120.0,
) -> list[LitmusVerdict]:
    """Evaluate a batch of `LitmusObservation`s directly in Lean 4 (`AIRLean.Verdict.LitmusGate`)."""
    if not observations:
        return []
    ldir = lean_dir if lean_dir is not None else DEFAULT_LEAN_DIR
    lines = [
        "import AIRLean.Verdict.LitmusGate",
        "open AIRLean.Model.Litmus AIRLean.Verdict.LitmusGate",
        "#eval do",
    ]
    for idx, obs in enumerate(observations):
        lines.append(f"  let v{idx} := decideLitmus {_lean_obs_expr(obs)}")
        lines.append(
            f'  IO.println s!"LITMUS_VERDICT:{idx}|{{v{idx}.classification.code}}'
            f'|{{v{idx}.tier.code}}|{{v{idx}.flagged}}|{{v{idx}.reason}}"'
        )
    snippet = "\n".join(lines) + "\n"
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=ldir,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean LitmusGate evaluation failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")

    parsed: dict[int, tuple[str, str, bool, str]] = {}
    for raw in proc.stdout.splitlines():
        if not raw.startswith("LITMUS_VERDICT:"):
            continue
        payload = raw[len("LITMUS_VERDICT:") :]
        parts = payload.split("|", 4)
        if len(parts) != 5:
            continue
        idx = int(parts[0])
        parsed[idx] = (parts[1], parts[2], parts[3] == "true", parts[4])

    if len(parsed) != len(observations):
        raise RuntimeError(
            f"Lean LitmusGate returned {len(parsed)}/{len(observations)} verdicts; stdout={proc.stdout!r}"
        )

    out: list[LitmusVerdict] = []
    for idx, obs in enumerate(observations):
        cls, tier, flagged, reason = parsed[idx]
        out.append(
            LitmusVerdict(
                spec=obs.spec,
                profile_id=obs.profile.id,
                classification=cls,
                tier=tier,
                flagged=flagged,
                reason=reason,
                weak_count=obs.weak_count,
                total_iterations=obs.total_iterations,
                reproducible_runs=obs.reproducible_runs,
                weak_outcome=obs.weak_outcome,
                decider="lean",
            )
        )
    return out


def evaluate_histograms(
    histograms: Sequence[LitmusHistogram],
    profile: HardwareProfile,
    *,
    use_lean: bool = False,
    lean_dir: Path | None = None,
) -> list[LitmusVerdict]:
    """Evaluate one or more `LitmusHistogram`s against `profile`."""
    observations = [h.to_observation(profile) for h in histograms]
    if use_lean:
        return decide_litmus_lean(observations, lean_dir=lean_dir)
    return [decide_litmus_offline(obs) for obs in observations]


def evaluate_histogram(
    histogram: LitmusHistogram,
    profile: HardwareProfile,
    *,
    use_lean: bool = False,
    lean_dir: Path | None = None,
) -> LitmusVerdict:
    """Evaluate a single `LitmusHistogram` against `profile`."""
    return evaluate_histograms([histogram], profile, use_lean=use_lean, lean_dir=lean_dir)[0]


# --------------------------------------------------------------------------- Metal GPU runner


def metal_available() -> bool:
    """Return True when macOS Metal (`pyobjc-framework-Metal`) has a usable default device."""
    if sys.platform != "darwin":
        return False
    try:
        import Metal  # type: ignore[import-not-found]
    except Exception:  # noqa: BLE001
        return False
    try:
        return Metal.MTLCreateSystemDefaultDevice() is not None
    except Exception:  # noqa: BLE001
        return False


def _buf_read_bytes(mtl_buf, length: int) -> bytes:
    mv = mtl_buf.contents().as_buffer(length)
    return bytes(mv)


def _buf_zero(mtl_buf, length: int) -> None:
    mv = mtl_buf.contents().as_buffer(length)
    ctypes.memset(ctypes.addressof(ctypes.c_char.from_buffer(mv)), 0, length)


def run_litmus_on_metal(
    spec: LitmusSpec,
    *,
    trials_per_run: int = 4096,
    runs: int = 3,
    threads_per_tg: int = 128,
    seed: int = 1,
) -> LitmusHistogram:
    """Compile and execute `spec` on the real macOS Metal GPU across `runs` independent dispatches."""
    if sys.platform != "darwin":
        raise RuntimeError("Metal litmus execution requires macOS")
    try:
        import Metal  # type: ignore[import-not-found]
    except Exception as exc:  # noqa: BLE001
        raise RuntimeError("pyobjc-framework-Metal is required to run litmus tests on GPU") from exc

    device = Metal.MTLCreateSystemDefaultDevice()
    if device is None:
        raise RuntimeError("no Metal GPU device available")

    gen = generate_litmus_kernel(spec)
    opts = Metal.MTLCompileOptions.new()
    lib, err = device.newLibraryWithSource_options_error_(gen.source, opts, None)
    if lib is None:
        raise RuntimeError(f"failed to compile litmus kernel {gen.kernel_name}: {err}")
    fn = lib.newFunctionWithName_(gen.kernel_name)
    if fn is None:
        raise RuntimeError(f"kernel function {gen.kernel_name!r} not found in compiled library")
    pso, err = device.newComputePipelineStateWithFunction_error_(fn, None)
    if pso is None:
        raise RuntimeError(f"failed to create compute PSO for {gen.kernel_name}: {err}")

    min_threads = max(threads_per_tg, gen.num_actors * 32 if spec.scope == "threadgroup" else 32)
    tpg = min(min_threads, int(pso.maxTotalThreadsPerThreadgroup()))

    mode = Metal.MTLResourceStorageModeShared
    xy_bytes = max(4, trials_per_run * spec.stride * 4)
    out_bytes = max(4, trials_per_run * 4 * 4)
    scratch_words = 1 << 18  # 1 MiB scratch buffer for cache thrashing
    scratch_mask = scratch_words - 1

    buf_x = device.newBufferWithLength_options_(xy_bytes, mode)
    buf_y = device.newBufferWithLength_options_(xy_bytes, mode)
    buf_out = device.newBufferWithLength_options_(out_bytes, mode)
    buf_scratch = device.newBufferWithLength_options_(scratch_words * 4, mode) if gen.uses_scratch else None

    queue = device.newCommandQueue()
    counts: collections.Counter[tuple[int, int, int, int]] = collections.Counter()
    reproducible_runs = 0

    for run_idx in range(runs):
        _buf_zero(buf_x, xy_bytes)
        _buf_zero(buf_y, xy_bytes)
        _buf_zero(buf_out, out_bytes)

        cb = queue.commandBuffer()
        enc = cb.computeCommandEncoder()
        enc.setComputePipelineState_(pso)
        enc.setBuffer_offset_atIndex_(buf_x, 0, 0)
        enc.setBuffer_offset_atIndex_(buf_y, 0, 1)
        enc.setBuffer_offset_atIndex_(buf_out, 0, 2)
        if buf_scratch is not None:
            enc.setBuffer_offset_atIndex_(buf_scratch, 0, 3)
        ntrials_bytes = struct.pack("<I", trials_per_run)
        seed_bytes = struct.pack("<I", (seed + run_idx * 9973) & 0xFFFFFFFF)
        enc.setBytes_length_atIndex_(ntrials_bytes, 4, 4)
        enc.setBytes_length_atIndex_(seed_bytes, 4, 5)
        if buf_scratch is not None:
            mask_bytes = struct.pack("<I", scratch_mask)
            enc.setBytes_length_atIndex_(mask_bytes, 4, 6)

        num_tgs = trials_per_run * gen.num_actors if spec.scope == "device" else trials_per_run
        enc.dispatchThreadgroups_threadsPerThreadgroup_(
            Metal.MTLSizeMake(num_tgs, 1, 1),
            Metal.MTLSizeMake(tpg, 1, 1),
        )
        enc.endEncoding()
        cb.commit()
        cb.waitUntilCompleted()
        if int(cb.status()) == 5:  # MTLCommandBufferStatusError
            raise RuntimeError(f"litmus GPU command buffer failed: {cb.error()}")

        raw = _buf_read_bytes(buf_out, out_bytes)
        run_saw_weak = False
        for outcome in struct.iter_unpack("<IIII", raw):
            counts[outcome] += 1
            if is_weak_outcome(spec.kind, outcome):
                run_saw_weak = True
        if run_saw_weak:
            reproducible_runs += 1

    return LitmusHistogram(
        spec=spec,
        counts=dict(counts),
        reproducible_runs=reproducible_runs,
        hardware_confirmed=True,
    )


# --------------------------------------------------------------------------- profile & CLI


def detect_host_profile(
    *,
    profile_id: str | None = None,
    profiles_dir: Path = PROFILES_DIR,
) -> HardwareProfile:
    """Resolve a committed `HardwareProfile` by id or host detection, or build a conservative default."""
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

    if build and any(build):
        matched = profile_for(*build, profiles_dir=profiles_dir)
        if matched is not None:
            return matched
        family, macos, os_build, chip = build
        return HardwareProfile(
            id=f"unprofiled-{family.lower() or 'unknown'}",
            chip=chip or "unknown",
            family=family or "Apple0",
            macos=macos or "0.0",
            os_build=os_build or "UNKNOWN",
            metal_toolchain="unknown",
            limits=HardwareLimits(),
            mathtab_sha256=None,
            verified_rules=(),
            verified_sources=(),
            allows_measured_tags=False,
        )

    return HardwareProfile(
        id="unprofiled-host",
        chip="unknown",
        family="Apple0",
        macos="0.0",
        os_build="UNKNOWN",
        metal_toolchain="unknown",
        limits=HardwareLimits(),
        mathtab_sha256=None,
        verified_rules=(),
        verified_sources=(),
        allows_measured_tags=False,
    )


def run_suite(
    specs: Sequence[LitmusSpec] | None = None,
    *,
    profile: HardwareProfile | None = None,
    trials_per_run: int = 4096,
    runs: int = 3,
    use_lean: bool = True,
    lean_dir: Path | None = None,
) -> list[LitmusVerdict]:
    """Execute `specs` on Metal and return Lean/offline `LitmusVerdict`s."""
    active_profile = profile if profile is not None else detect_host_profile()
    active_specs = list(specs) if specs is not None else default_litmus_suite()
    histograms = [
        run_litmus_on_metal(spec, trials_per_run=trials_per_run, runs=runs)
        for spec in active_specs
    ]
    return evaluate_histograms(histograms, active_profile, use_lean=use_lean, lean_dir=lean_dir)


def _parse_csv(raw: str, allowed: tuple[str, ...], flag: str) -> list[str]:
    items = [part.strip() for part in raw.split(",") if part.strip()]
    bad = [x for x in items if x not in allowed]
    if bad:
        raise ValueError(f"invalid {flag} value(s) {bad}; expected subset of {allowed}")
    return items


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="airlean hw-litmus",
        description="Run Apple Silicon Metal weak-memory litmus tests and judge outcomes via Lean 4.",
    )
    p.add_argument("--kinds", default=",".join(LITMUS_KINDS), help="Comma-separated litmus test kinds")
    p.add_argument("--scopes", default=",".join(MEM_SCOPES), help="Comma-separated memory scopes")
    p.add_argument("--orders", default=",".join(MEM_ORDERS), help="Comma-separated memory orders")
    p.add_argument(
        "--fences",
        default="none,tg_barrier,device_barrier",
        help=f"Comma-separated fence kinds ({','.join(FENCE_KINDS)})",
    )
    p.add_argument("--trials", type=int, default=4096, help="Trials per GPU dispatch run")
    p.add_argument("--runs", type=int, default=3, help="Independent GPU runs for reproducibility")
    p.add_argument("--no-cache-thrash", action="store_true", help="Disable helper-thread scratch traffic")
    p.add_argument("--profile", default=None, help="Committed HardwareProfile id override")
    p.add_argument(
        "--from-histogram",
        type=Path,
        default=None,
        help="Evaluate an offline/mock JSON histogram file instead of running on Metal GPU",
    )
    p.add_argument(
        "--offline-decider",
        action="store_true",
        help="Use offline Python mirror instead of invoking Lean 4 (for non-Lean CI environments)",
    )
    p.add_argument("--json", action="store_true", help="Emit verdicts as JSON")
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    profile = detect_host_profile(profile_id=args.profile)
    use_lean = not args.offline_decider

    if args.from_histogram is not None:
        raw = json.loads(args.from_histogram.read_text(encoding="utf-8"))
        items = raw if isinstance(raw, list) else [raw]
        histograms = [LitmusHistogram.from_dict(item) for item in items]
        verdicts = evaluate_histograms(histograms, profile, use_lean=use_lean)
    else:
        kinds = _parse_csv(args.kinds, LITMUS_KINDS, "--kinds")
        scopes = _parse_csv(args.scopes, MEM_SCOPES, "--scopes")
        orders = _parse_csv(args.orders, MEM_ORDERS, "--orders")
        fences = _parse_csv(args.fences, FENCE_KINDS, "--fences")
        specs = default_litmus_suite(
            kinds=kinds,
            scopes=scopes,
            orders=orders,
            fences=fences,
            cache_thrash=not args.no_cache_thrash,
        )
        verdicts = run_suite(
            specs,
            profile=profile,
            trials_per_run=args.trials,
            runs=args.runs,
            use_lean=use_lean,
        )

    if args.json:
        print(json.dumps([v.to_dict() for v in verdicts], indent=2))
    else:
        for v in verdicts:
            tag = f"[{v.tier.upper()}]" if v.flagged else "[OK]"
            print(
                f"{tag} {v.spec.name}: {v.classification} "
                f"(weak={v.weak_count}/{v.total_iterations}, runs={v.reproducible_runs}, decider={v.decider})"
            )

    return 1 if any(v.flagged and v.tier == "confirmed" for v in verdicts) else 0


__all__ = [
    "LitmusHistogram",
    "LitmusObservation",
    "LitmusVerdict",
    "allowed_under_msl_spec",
    "allowed_under_profile",
    "build_parser",
    "decide_litmus_lean",
    "decide_litmus_offline",
    "detect_host_profile",
    "evaluate_histogram",
    "evaluate_histograms",
    "fence_covers_scope",
    "main",
    "metal_available",
    "profile_permits_relaxed_weak",
    "run_litmus_on_metal",
    "run_suite",
    "weak_allowed_under_msl_spec",
]

if __name__ == "__main__":
    raise SystemExit(main())
