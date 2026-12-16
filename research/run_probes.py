"""Run every hardware probe and write research/results.json.

    .venv/bin/python research/run_probes.py            # all probes (~5-10 min on M4 Pro)
    .venv/bin/python research/run_probes.py fp oob     # a subset

Each probe group runs in its own process (research.harness.run_isolated) so that a GPU fault
or hang in one cannot affect the others; OOB / misaligned groups also run under Metal shader
validation. Results are merged into research/results.json together with machine info.
"""
from __future__ import annotations

import json
import platform
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from research.harness import run_isolated  # noqa: E402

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
    ("anomalies", "anomalies", "run_all", {}, False, 120),
    ("hazards.ordering", "hazards", "ordering", {"runs": 50}, False, 300),
    ("hazards.ordering_war", "hazards", "ordering", {"runs": 50, "direction": "WAR"}, False, 300),
    ("hazards.ordering_waw", "hazards", "ordering", {"runs": 50, "direction": "WAW"}, False, 300),
    ("hazards.ordering_blits", "hazards", "ordering_blits", {"runs": 50}, False, 300),
    ("hazards.tracked_pass_edge", "hazards", "tracked_pass_edge", {"runs": 50}, False, 120),
    ("hazards.ordering_icb", "hazards", "ordering_icb", {"runs": 50}, False, 300),
    ("hazards.limits", "hazards", "limits", {}, False, 120),
    ("hazards.gpu_error", "hazards", "gpu_error", {}, False, 120),
    ("perf.device_stride", "perf", "device_stride", {}, False, 120),
    ("perf.tg_stride", "perf", "tg_stride", {}, False, 120),
]


def machine():
    info = {"python": sys.version.split()[0], "platform": platform.platform()}
    try:
        info["metal_compiler"] = subprocess.run(["xcrun", "metal", "--version"], capture_output=True,
                                                text=True).stdout.splitlines()[0]
        info["macos"] = subprocess.run(["sw_vers", "-productVersion"], capture_output=True,
                                       text=True).stdout.strip()
        info["chip"] = subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True,
                                      text=True).stdout.strip()
    except Exception as e:  # pragma: no cover
        info["error"] = str(e)
    return info


def main(argv):
    sel = set(argv)
    out_path = HERE / "results.json"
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


if __name__ == "__main__":
    main(sys.argv[1:])
