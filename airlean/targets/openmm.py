"""OpenMM Metal (`openmm-metal`) target driver: first non-ML, atomics-focused GPU target.

OpenMM's Metal platform relies heavily on fixed-point / CAS atomic force accumulation
(`atomic_fetch_add_explicit`, `atomic_compare_exchange_weak_explicit`), pairwise nonbonded tile
reductions with threadgroup barriers, and constraint/integrator kernels.

Supports two ways to record and analyse OpenMM Metal kernels:

1. **Python OpenMM workload mode (`--python PY`)**: runs small self-contained molecular dynamics
   workloads (`lennard_jones`, `harmonic_bonded`, `nonbonded_cutoff`, `langevin_steps`) using
   `openmm.Platform.getPlatformByName("Metal")` under AIRLean's recorder.
2. **Native test binary mode (`--build-dir BUILD_DIR` or `--bin BIN`)**: discovers and records
   `openmm-metal` C++ unit test binaries (`TestMetal*`, e.g. `TestMetalNonbondedForce`,
   `TestMetalHarmonicBondForce`) directly under AIRLean.

Usage:
    python -m airlean.targets.openmm --python /path/to/openmm-python [--workloads lennard_jones]
    python -m airlean.targets.openmm --build-dir /path/to/openmm-metal/build [--filter Nonbonded]
    python -m airlean.targets.openmm --bin /path/to/TestMetalNonbondedForce [-- --extra-args]
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from collections import Counter
from pathlib import Path

from ..paths import OUT
from .driver import exit_status, log_row, uniquify_kernel_names

DEFAULT_TAG = "openmm_metal"

# Self-contained Python workload snippets requiring only `openmm` (no external PDB/FF files).
WORKLOADS: dict[str, str] = {
    "lennard_jones": """
import openmm as mm
from openmm import unit
sys_obj = mm.System()
nb = mm.NonbondedForce()
nb.setNonbondedMethod(mm.NonbondedForce.NoCutoff)
for i in range(64):
    sys_obj.addParticle(39.95 * unit.amu)
    nb.addParticle(0.0, 0.34 * unit.nanometer, 0.996 * unit.kilojoules_per_mole)
sys_obj.addForce(nb)
integ = mm.VerletIntegrator(0.001 * unit.picosecond)
plat = mm.Platform.getPlatformByName("Metal")
ctx = mm.Context(sys_obj, integ, plat)
pos = [mm.Vec3((i % 4) * 0.45, ((i // 4) % 4) * 0.45, (i // 16) * 0.45) for i in range(64)]
ctx.setPositions(pos)
integ.step(2)
st = ctx.getState(getEnergy=True, getForces=True)
assert st.getPotentialEnergy().value_in_unit(unit.kilojoules_per_mole) == st.getPotentialEnergy().value_in_unit(unit.kilojoules_per_mole)
print("openmm:lennard_jones ok")
""".strip(),
    "harmonic_bonded": """
import openmm as mm
from openmm import unit
sys_obj = mm.System()
bf = mm.HarmonicBondForce()
af = mm.HarmonicAngleForce()
for i in range(32):
    sys_obj.addParticle(12.0 * unit.amu)
for i in range(31):
    bf.addBond(i, i + 1, 0.15 * unit.nanometer, 1000.0 * unit.kilojoules_per_mole / unit.nanometer**2)
for i in range(30):
    af.addAngle(i, i + 1, i + 2, 1.9, 200.0 * unit.kilojoules_per_mole / unit.radian**2)
sys_obj.addForce(bf)
sys_obj.addForce(af)
integ = mm.VerletIntegrator(0.001 * unit.picosecond)
plat = mm.Platform.getPlatformByName("Metal")
ctx = mm.Context(sys_obj, integ, plat)
ctx.setPositions([mm.Vec3(i * 0.14, (i % 2) * 0.05, 0.0) for i in range(32)])
integ.step(2)
print("openmm:harmonic_bonded ok")
""".strip(),
    "nonbonded_cutoff": """
import openmm as mm
from openmm import unit
sys_obj = mm.System()
box = 2.4 * unit.nanometer
sys_obj.setDefaultPeriodicBoxVectors(mm.Vec3(box, 0, 0), mm.Vec3(0, box, 0), mm.Vec3(0, 0, box))
nb = mm.NonbondedForce()
nb.setNonbondedMethod(mm.NonbondedForce.CutoffPeriodic)
nb.setCutoffDistance(0.9 * unit.nanometer)
for i in range(64):
    sys_obj.addParticle(39.95 * unit.amu)
    nb.addParticle((0.5 if i % 2 == 0 else -0.5) * unit.elementary_charge,
                   0.34 * unit.nanometer, 0.996 * unit.kilojoules_per_mole)
sys_obj.addForce(nb)
integ = mm.LangevinMiddleIntegrator(300 * unit.kelvin, 1 / unit.picosecond, 0.002 * unit.picosecond)
plat = mm.Platform.getPlatformByName("Metal")
ctx = mm.Context(sys_obj, integ, plat)
ctx.setPositions([mm.Vec3((i % 4) * 0.55, ((i // 4) % 4) * 0.55, (i // 16) * 0.55) for i in range(64)])
integ.step(2)
print("openmm:nonbonded_cutoff ok")
""".strip(),
    "langevin_steps": """
import openmm as mm
from openmm import unit
sys_obj = mm.System()
bf = mm.HarmonicBondForce()
for i in range(32):
    sys_obj.addParticle(12.0 * unit.amu)
for i in range(0, 32, 2):
    bf.addBond(i, i + 1, 0.15 * unit.nanometer, 800.0 * unit.kilojoules_per_mole / unit.nanometer**2)
    sys_obj.addConstraint(i, i + 1, 0.15 * unit.nanometer)
sys_obj.addForce(bf)
integ = mm.LangevinMiddleIntegrator(300 * unit.kelvin, 1.0 / unit.picosecond, 0.002 * unit.picosecond)
plat = mm.Platform.getPlatformByName("Metal")
ctx = mm.Context(sys_obj, integ, plat)
ctx.setPositions([mm.Vec3(i * 0.15, (i % 2) * 0.05, 0.0) for i in range(32)])
integ.step(4)
print("openmm:langevin_steps ok")
""".strip(),
}

_CATEGORY_TOKENS = (
    ("nonbonded", ("nonbonded", "pme", "ewald", "coulomb", "lennard", "lj", "neighbor", "findblock")),
    ("bonded", ("bond", "angle", "torsion", "rb_", "cmap", "harmonic", "customcompound")),
    ("integration", ("integrate", "verlet", "langevin", "shake", "settle", "ccma", "constraint", "step")),
    ("reduction", ("reduce", "sum", "energy", "clearbuffer", "force")),
)


def classify_openmm_kernel(kernel: str) -> str:
    """Classify an OpenMM Metal kernel name into a coarse MD domain family."""
    low = kernel.lower()
    for cat, toks in _CATEGORY_TOKENS:
        if any(t in low for t in toks):
            return cat
    return "other"


def has_atomics_source(d) -> bool:
    """True when dispatch `d`'s recorded Metal source references atomics or fences."""
    src = getattr(d, "source", None) or ""
    return any(tok in src for tok in ("atomic_", "threadgroup_barrier", "atomic_thread_fence"))


def discover_test_binaries(build_dir: str | Path, *, pattern: str = "") -> list[Path]:
    """Find executable `TestMetal*` binaries under an OpenMM / openmm-metal CMake build directory."""
    root = Path(build_dir)
    if not root.is_dir():
        return []
    found: list[Path] = []
    for p in sorted(root.rglob("TestMetal*")):
        if not p.is_file() or not os.access(p, os.X_OK):
            continue
        if p.suffix in (".o", ".d", ".dylib", ".a", ".metal", ".metallib", ".cmake"):
            continue
        if pattern and pattern.lower() not in p.name.lower():
            continue
        found.append(p)
    return found


def record_workload(
    workload: str,
    root: Path,
    *,
    python: str | None = None,
    snapshot_max: int = 4 << 20,
    timeout: float = 600.0,
) -> dict:
    """Record one built-in Python OpenMM Metal workload under AIRLean."""
    from ..record.recorder import record

    if workload not in WORKLOADS:
        raise ValueError(f"unknown OpenMM workload {workload!r}; expected one of {sorted(WORKLOADS)}")
    py = python or sys.executable
    rec_path = root / "rec" / f"{workload}.jsonl"
    rec_path.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    ds = record(
        [py, "-c", WORKLOADS[workload]],
        rec_path,
        snapshot=True,
        dedupe_n=2,
        snapshot_max=snapshot_max,
        check=False,
        timeout=timeout,
        env={"OPENMM_DEFAULT_PLATFORM": "Metal"},
    )
    st = record.last_status
    (root / "rec" / f"{workload}.stdout.txt").write_text(record.last_stdout, encoding="utf-8")
    (root / "rec" / f"{workload}.stderr.txt").write_text(record.last_stderr, encoding="utf-8")
    cats = Counter(classify_openmm_kernel(d.kernel) for d in ds)
    return {
        "run": workload,
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "atomics_dispatches": sum(1 for d in ds if has_atomics_source(d)),
        "categories": dict(sorted(cats.items())),
        "program_ok": st.ok(),
        "program": st.describe(),
        "secs": time.time() - t0,
    }


def record_binary(
    binary: Path,
    root: Path,
    *,
    name: str | None = None,
    extra: list[str] | None = None,
    resign_copy: bool = False,
    snapshot_max: int = 4 << 20,
    timeout: float = 600.0,
) -> dict:
    """Record a built OpenMM Metal C++ binary (`TestMetal*` or custom harness) under AIRLean."""
    from ..record.recorder import record

    if not binary.exists():
        raise FileNotFoundError(f"OpenMM Metal binary not found: {binary}")
    run_name = name or binary.name
    rec_path = root / "rec" / f"{run_name}.jsonl"
    rec_path.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    ds = record(
        [str(binary), *(extra or [])],
        rec_path,
        snapshot=True,
        dedupe_n=2,
        snapshot_max=snapshot_max,
        check=False,
        timeout=timeout,
        resign_copy=resign_copy,
        env={"OPENMM_DEFAULT_PLATFORM": "Metal"},
    )
    st = record.last_status
    (root / "rec" / f"{run_name}.stdout.txt").write_text(record.last_stdout, encoding="utf-8")
    (root / "rec" / f"{run_name}.stderr.txt").write_text(record.last_stderr, encoding="utf-8")
    cats = Counter(classify_openmm_kernel(d.kernel) for d in ds)
    return {
        "run": run_name,
        "binary": str(binary),
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "atomics_dispatches": sum(1 for d in ds if has_atomics_source(d)),
        "categories": dict(sorted(cats.items())),
        "program_ok": st.ok(),
        "program": st.describe(),
        "secs": time.time() - t0,
    }


def analyze_recording(
    root: Path,
    *,
    name: str,
    workers: int = 4,
    sem_time_limit: float = 60.0,
    max_per_kernel: int = 4,
    atomics_only: bool = False,
    gpu: bool = True,
) -> dict:
    """Analyse recorded OpenMM Metal launches through stages A and B (`run_pipeline`)."""
    from ..analyze import Options, run_pipeline
    from ..dispatch import CONFIRMED, DEFINITE, load_jsonl

    rec_path = root / "rec" / f"{name}.jsonl"
    if not rec_path.is_file():
        return {"run": name, "error": "no recording", "bugs": 0}
    ds = load_jsonl(rec_path)
    if atomics_only:
        sel = [d for d in ds if has_atomics_source(d)]
    else:
        sel = ds
    if not sel:
        return {
            "run": name,
            "dispatches": len(ds),
            "selected": 0,
            "bugs": 0,
            "tiers": {},
            "findings": [],
            "coverage": {},
            "not_analysed": [],
            "secs": 0.0,
        }
    uniquify_kernel_names(sel)
    t0 = time.time()
    res = run_pipeline(
        sel,
        rec_path,
        Options(
            gpu=gpu,
            sem=True,
            hazard=True,
            workers=workers,
            sem_time_limit=sem_time_limit,
            max_per_kernel=max_per_kernel,
        ),
    )
    bugs = [f for f in res.findings if f.tier in (CONFIRMED, DEFINITE)]
    tiers = dict(Counter(f.tier for f in res.findings))
    cov = res.coverage.to_dict()
    not_an = Counter(r for _, r in res.not_analysed).most_common(6)
    out_json = root / f"{name}.findings.json"
    out_json.write_text(
        json.dumps(
            {
                "run": name,
                "dispatches": len(ds),
                "selected": len(sel),
                "tiers": tiers,
                "findings": [f.to_dict() for f in res.findings],
                "coverage": cov,
                "not_analysed": not_an,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    return {
        "run": name,
        "dispatches": len(ds),
        "selected": len(sel),
        "bugs": len(bugs),
        "tiers": tiers,
        "findings": [f.to_dict() for f in res.findings],
        "coverage": cov,
        "not_analysed": not_an,
        "secs": time.time() - t0,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Record and analyse OpenMM Metal compute kernels")
    ap.add_argument("--python", default=None, help="Python interpreter with openmm + openmm-metal installed")
    ap.add_argument("--workloads", nargs="*", default=None, choices=sorted(WORKLOADS),
                    help="Built-in OpenMM Python workloads to record")
    ap.add_argument("--build-dir", type=Path, default=None,
                    help="openmm-metal CMake build directory containing TestMetal* binaries")
    ap.add_argument("--filter", default="", help="Substring filter for TestMetal* binaries")
    ap.add_argument("--bin", type=Path, default=None, help="Single OpenMM Metal test binary to record")
    ap.add_argument("--resign-copy", action="store_true",
                    help="Use --resign-copy when recording hardened-runtime binaries")
    ap.add_argument("--tag", default=DEFAULT_TAG, help=f"Output subfolder under out/targets/ (default: {DEFAULT_TAG})")
    ap.add_argument("--list", action="store_true", help="List built-in OpenMM Python workloads and exit")
    ap.add_argument("--no-record", action="store_true", help="Reuse existing recordings under out/targets/<tag>/rec/")
    ap.add_argument("--no-analyze", action="store_true", help="Skip Stage A/B analysis after recording")
    ap.add_argument("--no-gpu", action="store_true", help="Skip Stage A GPU replay during analysis")
    ap.add_argument("--runs", default="", help="Comma-separated recording names to analyse with --no-record")
    ap.add_argument("--atomics-only", action="store_true",
                    help="Restrict stage B analysis to dispatches whose source uses atomics/barriers")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--sem-time-limit", type=float, default=60.0)
    ap.add_argument("--max-per-kernel", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=600.0)
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="Extra arguments for --bin (after --)")
    args = ap.parse_args(argv)

    if args.list:
        for name in sorted(WORKLOADS):
            print(name)
        return 0

    extra = list(args.extra)
    if extra and extra[0] == "--":
        extra = extra[1:]

    root = OUT / "targets" / args.tag
    root.mkdir(parents=True, exist_ok=True)
    log = root / "openmm.log"

    rows: list[dict] = []
    run_names: list[str] = []
    if not args.no_record:
        if args.bin is not None:
            try:
                r = record_binary(args.bin, root, extra=extra, resign_copy=args.resign_copy, timeout=args.timeout)
                run_names.append(r["run"])
            except Exception as exc:  # noqa: BLE001
                r = {"run": args.bin.name, "error": f"record: {type(exc).__name__}: {exc}"[:2000]}
            rows.append(r)
            log_row(log, "record", r, 240)
        elif args.build_dir is not None:
            bins = discover_test_binaries(args.build_dir, pattern=args.filter)
            if not bins:
                print(f"error: no TestMetal* binaries found under {args.build_dir}", file=sys.stderr)
                return 2
            for b in bins:
                try:
                    r = record_binary(b, root, resign_copy=args.resign_copy, timeout=args.timeout)
                    run_names.append(r["run"])
                except Exception as exc:  # noqa: BLE001
                    r = {"run": b.name, "error": f"record: {type(exc).__name__}: {exc}"[:2000]}
                rows.append(r)
                log_row(log, "record", r, 240)
        else:
            chosen = args.workloads or ["lennard_jones", "harmonic_bonded"]
            for w in chosen:
                try:
                    r = record_workload(w, root, python=args.python, timeout=args.timeout)
                    run_names.append(r["run"])
                except Exception as exc:  # noqa: BLE001
                    r = {"run": w, "error": f"record: {type(exc).__name__}: {exc}"[:2000]}
                rows.append(r)
                log_row(log, "record", r, 240)
    else:
        if args.runs:
            run_names = [n.strip() for n in args.runs.split(",") if n.strip()]
        elif args.workloads:
            run_names = list(args.workloads)
        else:
            rec_dir = root / "rec"
            if rec_dir.is_dir():
                run_names = sorted(
                    p.stem for p in rec_dir.glob("*.jsonl") if not p.name.endswith(".meta.jsonl")
                )
        if not run_names:
            rows.append({"run": args.tag, "error": "no recordings found for --no-record"})

    n_bugs = 0
    if not args.no_analyze:
        for nm in run_names:
            try:
                a = analyze_recording(
                    root, name=nm, workers=args.workers,
                    sem_time_limit=args.sem_time_limit, max_per_kernel=args.max_per_kernel,
                    atomics_only=args.atomics_only, gpu=not args.no_gpu,
                )
            except Exception as exc:  # noqa: BLE001
                a = {"run": nm, "error": f"analyze: {type(exc).__name__}: {exc}"[:2000], "bugs": 0}
            log_row(log, "analyze", a, 240)
            rows.append(a)
            n_bugs += a.get("bugs", 0)
    return exit_status(rows, n_bugs)


if __name__ == "__main__":
    raise SystemExit(main())
