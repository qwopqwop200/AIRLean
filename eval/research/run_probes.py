"""Run hardware probes and write or compare against eval/research/results.json.

    .venv/bin/python eval/research/run_probes.py                     # all probes (~5-10 min on M4 Pro)
    .venv/bin/python eval/research/run_probes.py fp oob              # a subset (updates results.json)
    .venv/bin/python eval/research/run_probes.py --compare --fast    # drift check vs results.json

Each probe group runs in its own process (eval.research.harness.run_isolated) so that a GPU fault
or hang in one cannot affect the others; OOB / misaligned groups also run under Metal shader
validation. Results are merged into eval/research/results.json together with machine info.

With ``--compare``, ``eval/research/results.json`` is never modified. Each probe output is compared
against the baseline; any drift reports the dependent ``airlean.hazard.assumptions.REGISTRY`` facts,
``docs/apple-gpu.md`` sections, and Lean rule ids, and exits with status 1.
"""
from __future__ import annotations

import argparse
import json
import platform
import subprocess
import sys
import time
from collections.abc import Iterable
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from airlean.hazard.assumptions import REGISTRY  # noqa: E402
from eval.research.harness import run_isolated  # noqa: E402

# (result key, module, function, kwargs, validation, timeout s)
PROBES = [
    ("execution.partial_threadgroups", "execution", "partial_threadgroups", {}, False, 120),
    ("execution.lockstep", "execution", "lockstep", {}, False, 600),
    ("execution.lockstep_shapes", "execution", "lockstep_shapes", {}, False, 300),
    ("execution.forward_progress", "execution", "forward_progress", {}, False, 600),
    ("execution.progress_litmus", "execution", "progress_litmus", {}, False, 600),
    ("execution.barriers", "execution", "barriers", {}, False, 300),
    ("memory.message_passing", "memory", "mp", {}, False, 900),
    ("memory.store_buffering", "memory", "sb", {}, False, 300),
    ("memory.corr", "memory", "corr", {}, False, 300),
    ("memory.tg_barrier_device", "memory", "tgbar", {}, False, 300),
    ("memory.sync_patterns", "sync", "run_all", {"reps": 100}, False, 900),
    ("oob.no_validation", "oob", "run_all", {"validation": False}, False, 300),
    ("oob.shader_validation", "oob", "run_all", {"validation": True}, True, 600),
    ("oob.unbound_buffer", "oob", "unbound_buffer", {}, False, 120),
    ("fp.arithmetic", "fp", "arithmetic", {}, False, 600),
    ("fp.contraction", "fp", "contraction", {}, False, 300),
    ("fp.denormals", "fp", "denormals", {}, False, 120),
    ("fp.nan", "fp", "nans", {}, False, 120),
    ("fp.math_ulp", "fp", "math_ulp", {}, False, 900),
    ("fp.conversions", "fp", "conversions", {}, False, 600),
    ("fp.fract_mix_sign", "fp", "fract_mix_sign", {}, False, 120),
    ("fp.half_math_exhaustive", "hwmodels", "math16_summary", {}, False, 900),
    ("fp.rcp_model", "hwmodels", "rcp_fit", {}, False, 600),
    ("atomics", "atomics", "run_all", {}, False, 300),
    ("atomics.float_cmpxchg", "atomics", "float_cmpxchg", {}, False, 120),
    ("atomics.misaligned_validation", "atomics", "misaligned", {}, True, 300),
    ("limits", "limits", "run_all", {}, False, 600),
    ("tensor", "tensor", "run_all", {}, False, 300),
    ("packed.numerics", "packed", "numerics", {}, False, 120),
    ("packed.mx_matmul2d", "packed", "mx_matmul2d", {}, False, 120),
    ("intrinsics", "intrinsics", "run_all", {}, False, 120),
    ("anomalies", "anomalies", "run_all", {}, False, 120),
    ("hazards.ordering", "hazards", "ordering", {"runs": 50}, False, 300),
    ("hazards.ordering_war", "hazards", "ordering", {"runs": 50, "direction": "WAR"}, False, 300),
    ("hazards.ordering_waw", "hazards", "ordering", {"runs": 50, "direction": "WAW"}, False, 300),
    ("hazards.ordering_blits", "hazards", "ordering_blits", {"runs": 50}, False, 300),
    ("hazards.tracked_pass_edge", "hazards", "tracked_pass_edge", {"runs": 50}, False, 120),
    ("hazards.ordering_icb", "hazards", "ordering_icb", {"runs": 50}, False, 300),
    ("hazards.ordering_mtl4", "hazards", "ordering_mtl4", {"runs": 50}, False, 300),
    ("hazards.limits", "hazards", "limits", {}, False, 120),
    ("hazards.gpu_error", "hazards", "gpu_error", {}, False, 120),
    ("perf.device_stride", "perf", "device_stride", {}, False, 120),
    ("perf.tg_stride", "perf", "tg_stride", {}, False, 120),
    ("driver_bugs", "driver_bugs", "run_all", {}, False, 180),
]

# Fast deterministic fact probes suitable for the scheduled `apple` job.
FAST_DRIFT_PROBES: tuple[str, ...] = (
    "execution.partial_threadgroups",
    "fp.denormals",
    "fp.nan",
    "fp.fract_mix_sign",
    "packed.numerics",
    "packed.mx_matmul2d",
    "intrinsics",
    "atomics.float_cmpxchg",
    "oob.no_validation",
    "anomalies",
    "limits",
    "hazards.limits",
)

# Assumptions -> Lean rule ids (RuleIds.lean) that depend on each measured fact.
FACT_RULES: dict[str, tuple[str, ...]] = {
    "SIMD_WIDTH": ("inactive-lane-use", "tensor-op-scope"),
    "MAX_THREADS_PER_THREADGROUP": ("launch-threads",),
    "TG_MEMORY_API_LIMIT": ("launch-tg-memory",),
    "TG_MEMORY_WORKS": ("launch-tg-memory",),
    "UDIV_CONST_WRONG_FROM": ("gpu-interp-mismatch",),
    "GRID_AXIS_WRAP": ("grid-axis-wrap",),
    "POPCOUNT_SELECT_ALL_ONES": ("gpu-interp-mismatch",),
    "BF16_UNIFORM_CONVERSION": ("format-signature",),
    "HALF_MINMAX_CONSTANT": ("gpu-interp-mismatch",),
    "FP32_ROUNDING": ("gpu-interp-mismatch",),
    "FAST_DIV_MAX_ULP": ("gpu-interp-mismatch",),
    "NARROW_SQRT_RCP": ("gpu-interp-mismatch",),
    "MATH_FUNCTIONS_ULP": ("gpu-interp-mismatch",),
    "FP32_DENORMALS_FLUSHED": ("gpu-interp-mismatch",),
    "CANONICAL_NAN": ("gpu-interp-mismatch",),
    "MINMAX_TIES": ("gpu-interp-mismatch",),
    "UNINIT_READS_ZERO": ("uninit-use",),
    "WEAK_MESSAGE_PASSING": ("race-relaxed-flag",),
    "NO_FORWARD_PROGRESS": ("infinite-loop",),
    "PACKED_FLOAT_FORMAT": ("gpu-interp-mismatch",),
    "MX_MATMUL2D_SCALE": ("gpu-interp-mismatch",),
    "DOT_FMA_CHAIN": ("gpu-interp-mismatch",),
    "NEXTAFTER_BITS": ("gpu-interp-mismatch",),
    "MADSAT_ZERO_ANOMALY": ("gpu-interp-mismatch",),
    "INT_DIV_BY_ZERO": ("div-by-zero",),
    "SIMDGROUP_MATRIX_MAC": ("gpu-interp-mismatch",),
    "SIMDGROUP_BARRIER": ("race",),
    "MTL4_ORDERING": ("dispatch-race", "dispatch-race-war-waw"),
}

# Probe keys whose direct rules aren't tied through a single REGISTRY entry.
PROBE_RULES: dict[str, tuple[str, ...]] = {
    "fp.fract_mix_sign": ("gpu-interp-mismatch",),
    "packed.numerics": ("gpu-interp-mismatch",),
    "packed.mx_matmul2d": ("gpu-interp-mismatch",),
    "intrinsics": ("gpu-interp-mismatch", "div-by-zero"),
    "atomics.float_cmpxchg": ("gpu-interp-mismatch",),
    "driver_bugs": ("gpu-interp-mismatch",),
    "hazards.ordering": ("dispatch-race",),
    "hazards.ordering_war": ("dispatch-race-war-waw",),
    "hazards.ordering_waw": ("dispatch-race-war-waw",),
    "hazards.ordering_mtl4": ("dispatch-race", "dispatch-race-war-waw"),
    "hazards.gpu_error": ("gpu-error",),
}

# Keys ignored during deterministic drift comparison (timing, per-host RAM size, raw pointers).
_VOLATILE_KEYS = frozenset({
    "_elapsed_s", "elapsed_s", "gpu_s", "ms", "ns_per_simd_access", "vs_stride_1",
    "address_deltas_bytes_first8", "maxBufferLength", "recommendedMaxWorkingSetSize",
})

# Litmus probes whose exact hit counts vary across runs; check qualitative presence instead.
_QUALITATIVE_PATHS = frozenset({
    "memory.message_passing/plain_data+relaxed_atomic_flag",
    "memory.store_buffering",
    "memory.corr",
    "memory.sync_patterns",
    "execution.forward_progress/all_wait_for_last",
    "execution.lockstep",
    "execution.lockstep_shapes",
    "execution.progress_litmus",
    "hazards.ordering",
    "hazards.ordering_war",
    "hazards.ordering_waw",
    "hazards.ordering_blits",
    "hazards.ordering_icb",
    "hazards.ordering_mtl4",
    "hazards.tracked_pass_edge",
})


def machine():
    info = {"python": sys.version.split()[0], "platform": platform.platform()}
    cmds = (
        ("metal_compiler", ["xcrun", "-sdk", "macosx", "metal", "--version"], True),
        ("macos", ["sw_vers", "-productVersion"], False),
        ("macos_build", ["sw_vers", "-buildVersion"], False),
        ("chip", ["sysctl", "-n", "machdep.cpu.brand_string"], False),
    )
    for key, argv, first_line in cmds:
        try:
            r = subprocess.run(argv, capture_output=True, text=True, timeout=30)
            out = (r.stdout or "").strip()
            if r.returncode == 0 and out:
                info[key] = out.splitlines()[0] if first_line else out
        except Exception as e:  # pragma: no cover
            info.setdefault("errors", {})[key] = str(e)
    return info


def _lookup(doc: dict, path: str):
    cur = doc
    for part in path.split("/"):
        if not isinstance(cur, dict) or part not in cur:
            return None
        cur = cur[part]
    return cur


def _strip_volatile(val):
    if isinstance(val, dict):
        return {k: _strip_volatile(v) for k, v in val.items() if k not in _VOLATILE_KEYS}
    if isinstance(val, list):
        return [_strip_volatile(x) for x in val]
    return val


def _qualitative_signature(val):
    """Collapse stochastic hit counts in litmus dicts to booleans (> 0 vs == 0)."""
    if isinstance(val, dict):
        return {k: _qualitative_signature(v) for k, v in val.items() if k not in _VOLATILE_KEYS}
    if isinstance(val, list):
        return [_qualitative_signature(x) for x in val]
    if isinstance(val, bool):
        return val
    if isinstance(val, (int, float)):
        return val > 0
    return val


def dependents_for_path(path: str) -> tuple[list[str], list[str], list[str]]:
    """Return ``(facts, rules, doc_sections)`` that depend on a probe result ``path``."""
    probe = path.split("/", 1)[0]
    facts: list[str] = []
    rules: set[str] = set(PROBE_RULES.get(probe, ()))
    docs: set[str] = set()
    for name, fact in REGISTRY.items():
        if any(p == path or p.startswith(path + "/") or path.startswith(p + "/") for p in fact.results):
            facts.append(name)
            rules.update(FACT_RULES.get(name, ()))
            if fact.docs:
                docs.add(f"docs/apple-gpu.md §{fact.docs}")
    return sorted(facts), sorted(rules), sorted(docs)


def compare_results(
    baseline: dict,
    current: dict,
    *,
    probe_keys: Iterable[str] | None = None,
) -> list[dict]:
    """Compare measured ``current`` probe results against ``baseline`` (``eval/research/results.json``).

    Returns a list of drift records, each naming ``path``, ``probe``, ``facts``, ``rules``,
    ``docs``, ``baseline``, and ``current``. An empty list means all checked facts match.
    """
    keys = list(probe_keys) if probe_keys is not None else [
        k for k in current if not k.startswith("_") and k in baseline
    ]
    drifts: list[dict] = []
    for key in keys:
        reg_paths = sorted({
            p for f in REGISTRY.values() for p in f.results if p == key or p.startswith(key + "/")
        })
        check_paths = reg_paths if reg_paths else [key]
        for path in check_paths:
            base_val = _lookup(baseline, path)
            cur_val = _lookup(current, path)
            if base_val is None and cur_val is None:
                continue
            if path in _QUALITATIVE_PATHS:
                same = _qualitative_signature(base_val) == _qualitative_signature(cur_val)
            else:
                same = _strip_volatile(base_val) == _strip_volatile(cur_val)
            if not same:
                facts, rules, docs = dependents_for_path(path)
                drifts.append({
                    "path": path,
                    "probe": key,
                    "facts": facts,
                    "rules": rules,
                    "docs": docs,
                    "baseline": _strip_volatile(base_val),
                    "current": _strip_volatile(cur_val),
                })
    return drifts


def format_drifts(drifts: list[dict]) -> str:
    if not drifts:
        return "hardware facts: ok (0 drifts)"
    lines = [f"hardware facts drift detected ({len(drifts)} path(s)):"]
    for d in drifts:
        facts = ", ".join(d["facts"]) or "(direct probe)"
        rules = ", ".join(d["rules"]) or "(none)"
        docs = ", ".join(d["docs"]) or "-"
        lines.append(f"  - {d['path']}")
        lines.append(f"    facts: {facts}")
        lines.append(f"    rules: {rules} ({docs})")
        b_s = json.dumps(d["baseline"], sort_keys=True, default=str)
        c_s = json.dumps(d["current"], sort_keys=True, default=str)
        lines.append(f"    baseline: {b_s[:240]}")
        lines.append(f"    current:  {c_s[:240]}")
    return "\n".join(lines)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("select", nargs="*", help="probe keys or module names to run")
    ap.add_argument("--compare", action="store_true",
                    help="compare against --baseline instead of updating eval/research/results.json")
    ap.add_argument("--fast", action="store_true",
                    help="select the fast deterministic fact probes (for scheduled drift checks)")
    ap.add_argument("--baseline", type=Path, default=HERE / "results.json",
                    help="baseline results JSON for --compare (default: eval/research/results.json)")
    a = ap.parse_args(argv)

    sel = set(a.select)
    if a.fast:
        sel.update(FAST_DRIFT_PROBES)

    out_path = HERE / "results.json"
    if a.compare:
        if not a.baseline.exists():
            print(f"error: baseline not found: {a.baseline}", file=sys.stderr)
            return 2
        baseline = json.loads(a.baseline.read_text())
        measured: dict = {"_machine": machine(), "_date": time.strftime("%Y-%m-%d %H:%M:%S")}
        ran: list[str] = []
        for key, mod, fn, kw, val, to in PROBES:
            if sel and mod not in sel and key not in sel:
                continue
            t0 = time.monotonic()
            print(f"[probe] {key} ...", flush=True)
            r = run_isolated(mod, fn, validation=val, timeout=to, args=kw)
            if isinstance(r, dict):
                r["_elapsed_s"] = round(time.monotonic() - t0, 1)
            measured[key] = r
            ran.append(key)
        drifts = compare_results(baseline, measured, probe_keys=ran)
        print(format_drifts(drifts), flush=True)
        return 1 if drifts else 0

    results = json.loads(out_path.read_text()) if (sel and out_path.exists()) else {}
    results["_machine"] = machine()
    results["_date"] = time.strftime("%Y-%m-%d %H:%M:%S")
    for key, mod, fn, kw, val, to in PROBES:
        if sel and mod not in sel and key not in sel:
            continue
        t0 = time.monotonic()
        print(f"[probe] {key} ...", flush=True)
        r = run_isolated(mod, fn, validation=val, timeout=to, args=kw)
        if isinstance(r, dict):
            r["_elapsed_s"] = round(time.monotonic() - t0, 1)
        results[key] = r
        out_path.write_text(json.dumps(results, indent=1, default=str))
    print(f"wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
