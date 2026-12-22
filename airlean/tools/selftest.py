"""`airlean selftest`: AIRLean's own verdicts on this machine, against the ones committed reference snapshots. It runs the GPU gate, scripts/gpu_gate.py, in compare mode: each
case is a known bug, which must be found, or a control, which must give no finding, and its
verdicts must equal its snapshot in tests/golden/gpu/.

By default it runs the gate cases that need only the README install (MLX 0.32.4 in the
repository's .venv): the MLX bug cases, their fixed twins and the MLX controls. `--full` runs
all of them; most of the others need interpreters under out/venvs/ (other MLX and PyTorch
versions, builds of MLX main), and a case that cannot run is a failure, as in the gate.

Exit status as the gate's: 0 every case as committed, 1 a case's verdicts differ, 4 a case
could not run (or the gate could not start).
"""
from __future__ import annotations

import importlib.util
import platform
import re
import subprocess
import sys
from pathlib import Path

from airlean.errors import FINDINGS, OK, TOOL, ToolError
from airlean.paths import REPO

GATE = REPO / "scripts" / "gpu_gate.py"
DEFAULT_VENV = "mlx0324"        # airlean.dev.bench.VENVS: the repository's .venv, MLX 0.32.4
CASE_LINE = re.compile(r"^(\S+): (unchanged|changed|new|FAILED) ")
BUNDLED_EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def run_gate(cases: list) -> tuple:
    """The gate on `cases` (all when empty), its output shown as it comes: (exit status, lines)."""
    lines: list[str] = []
    with subprocess.Popen(
        [sys.executable, str(GATE), *cases],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    ) as p:
        try:
            assert p.stdout is not None
            for line in p.stdout:
                print(line, end="", flush=True)
                lines.append(line.rstrip("\n"))
            return p.wait(), lines
        except BaseException:
            p.terminate()
            try:
                p.wait(timeout=5)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
            raise


def outcomes(lines: list) -> dict:
    """Case id -> pass, differ or could not run, from the gate's per-case lines."""
    word = {"unchanged": "pass", "changed": "differ", "new": "differ", "FAILED": "could not run"}
    return {m[1]: word[m[2]] for m in map(CASE_LINE.match, lines) if m}


def share_block(m: dict, family: str, toolchain: str, result: dict, venvs: set) -> str:
    """The summary to paste into a platform report: the machine, the versions and the outcome
    per case. Only values AIRLean reads from the system and the library versions; no paths."""
    from airlean import __version__
    libs = sorted({m.get(f"venv:{v}", "missing") for v in venvs} - {"missing"})
    by = {w: [c for c, x in result.items() if x == w] for w in ("pass", "differ", "could not run")}
    lines = ["```", f"airlean selftest: airlean {__version__} ({m.get('airlean', 'unknown')})",
             f"chip: {m.get('gpu', 'unknown')}, GPU family {family}",
             f"macOS: {m.get('macos', 'unknown')}",
             f"Metal toolchain: {toolchain}",
             *(f"interpreter: {x}" for x in libs),
             f"{len(result)} cases: {len(by['pass'])} pass, {len(by['differ'])} differ, "
             f"{len(by['could not run'])} could not run",
             *(f"{w}: {' '.join(cs)}" for w, cs in by.items() if cs and w != "pass"), "```"]
    return "\n".join(lines)


def _wheel_cases() -> list[tuple[str, Path, bool]]:
    """Bundled (case_id, script_path, expect_bug) pairs runnable from an installed wheel."""
    libs = ["metal"] + [lib for lib in ("mlx", "torch") if importlib.util.find_spec(lib)]
    out = []
    for lib in libs:
        for suffix, expect_bug in (("_oob.py", True), ("_oob_fixed.py", False)):
            p = BUNDLED_EXAMPLES / f"{lib}{suffix}"
            if p.is_file():
                out.append((p.stem, p, expect_bug))
    return out


WHEEL_CASE_TIMEOUT = 300


def _run_wheel_case(prog: Path, expect_bug: bool, *, timeout: float = WHEEL_CASE_TIMEOUT) -> tuple[str, str]:
    """Run `airlean check` on a bundled example; return (outcome, detail)."""
    try:
        r = subprocess.run(
            [sys.executable, "-m", "airlean.cli", "check", "-q", "--", sys.executable, str(prog)],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return "could not run", f"timed out after {timeout:.0f}s"
    if expect_bug:
        if r.returncode == FINDINGS and "[CONFIRMED] oob-read" in r.stdout and "[DEFINITE] oob-read" in r.stdout:
            return "pass", ""
        if r.returncode in (OK, FINDINGS):
            return "differ", f"expected CONFIRMED+DEFINITE oob-read (exit 1), got exit {r.returncode}"
        return "could not run", f"exit {r.returncode}: {(r.stderr or r.stdout).strip().splitlines()[-1:]}"
    if r.returncode == OK:
        if "no findings" in r.stdout:
            return "pass", ""
        last = (r.stdout or "").strip().splitlines()
        return "differ", f"expected no findings (exit 0), got: {last[-1] if last else 'no output'}"
    if r.returncode == FINDINGS:
        return "differ", "expected no findings (exit 0), got exit 1"
    return "could not run", f"exit {r.returncode}: {(r.stderr or r.stdout).strip().splitlines()[-1:]}"


def _wheel_manifest() -> dict:
    from airlean import cli
    env = cli.host_environment()
    libs = [f"python {platform.python_version()}"]
    for lib, mod in (("mlx", "mlx.core"), ("torch", "torch"), ("numpy", "numpy")):
        if importlib.util.find_spec(lib):
            try:
                v = getattr(importlib.import_module(mod), "__version__", "?")
            except Exception:  # noqa: BLE001
                v = "?"
            libs.append(f"{lib} {v}")
    return {"airlean": env.get("airlean_commit") or "wheel",
            "gpu": env.get("gpu") or "unknown",
            "macos": f"{env.get('macos') or '?'} ({env.get('macos_build') or '?'})",
            "venv:wheel": " ".join(libs)}


def run_wheel(full: bool = False, share: bool = False) -> int:
    """Self-test for an installed wheel (no source checkout): run `doctor --probes` and the
    bundled buggy/fixed example pairs."""
    from airlean.tools import doctor
    if full:
        print("airlean selftest: --full gate cases need the source checkout; running bundled wheel self-test",
              file=sys.stderr)
    if doctor.run(with_probes=True) != OK:
        return TOOL
    cases = _wheel_cases()
    if not cases:
        raise ToolError(f"bundled self-test examples not found under {BUNDLED_EXAMPLES}")
    result: dict[str, str] = {}
    for name, prog, expect_bug in cases:
        outcome, detail = _run_wheel_case(prog, expect_bug)
        result[name] = outcome
        print(f"{name}: {outcome}" + (f" ({detail})" if detail else ""), flush=True)
    if share:
        try:
            family = doctor.device()[1] or "not Apple"
        except RuntimeError:
            family = "none (no Metal device)"
        tc = doctor.toolchain()
        print("\nPaste this into a platform report (no paths or user names):\n")
        print(share_block(_wheel_manifest(), family, tc.detail if tc.status == doctor.OK else "missing",
                          result, {"wheel"}))
    if "could not run" in result.values():
        return TOOL
    if "differ" in result.values():
        return FINDINGS
    return OK


def run_conformance(*, run_gpu: bool = True) -> int:
    """Run the WGSL/MSL conformance suite (`airlean.fuzz.conformance`) and report pass/fail."""
    try:
        from airlean.fuzz.conformance import run_conformance_suite
    except ModuleNotFoundError as exc:
        if exc.name in ("airlean.fuzz", "airlean.fuzz.conformance"):
            from airlean.errors import UsageError
            raise UsageError(
                "`selftest --conformance` requires a source checkout (dev fuzzer packages are not bundled in the wheel)"
            ) from None
        raise
    results = run_conformance_suite(run_gpu=run_gpu)
    failed = 0
    for r in results:
        status = "pass" if r.ok else "FAIL"
        detail = f" ({r.note})" if r.note else (f" (unsupported: {r.lean_unsupported})" if r.lean_unsupported else "")
        print(f"conformance {r.category}/{r.name}: {status} [gpu={r.gpu_status}]{detail}", flush=True)
        if not r.ok:
            failed += 1
    print(f"conformance: {len(results) - failed}/{len(results)} passed", flush=True)
    return FINDINGS if failed else OK


def run(full: bool = False, share: bool = False, conformance: bool = False, no_gpu: bool = False) -> int:
    if conformance:
        return run_conformance(run_gpu=not no_gpu)
    if not GATE.exists():
        return run_wheel(full=full, share=share)
    from airlean.dev import bench
    from airlean.tools import doctor
    cases = [] if full else [c.id for c in bench.registry() if c.venv == DEFAULT_VENV]
    m = bench.manifest()
    if not full and " mlx 0.32.4" not in m.get(f"venv:{DEFAULT_VENV}", ""):
        raise ToolError(f"selftest runs its cases with {bench.VENVS[DEFAULT_VENV]}, which needs "
                        f"mlx==0.32.4 (found: {m.get(f'venv:{DEFAULT_VENV}')}); see the README "
                        f"quick start")
    code, lines = run_gate(cases)
    result = outcomes(lines)
    if code == FINDINGS and "differ" not in result.values():    # Python's exit status of a traceback
        print("airlean: tool failure: the gate ended with exit 1 but no case differs: it crashed (see above)",
              file=sys.stderr)
        code = TOOL
    if share:
        try:
            family = doctor.device()[1] or "not Apple"
        except RuntimeError:
            family = "none (no Metal device)"
        tc = doctor.toolchain()
        venvs = {c.venv for c in bench.registry() if c.id in result}
        print("\nPaste this into a platform report (no paths or user names):\n")
        print(share_block(m, family, tc.detail if tc.status == doctor.OK else "missing", result, venvs))
    return code
