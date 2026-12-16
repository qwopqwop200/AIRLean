"""`airlean prove`: prove that a kernel meets a Lean-checked specification (docs/prove.md).

The kernel is compiled to AIR as `airlean kernel` compiles it (`kernel.COMPILE_OPTIONS`), and
`lake exe proveCheck` decides the specification over the AIR: `proved` (with a checked LRAT
certificate), `refuted` (with inputs on which the Lean semantics faults or breaks an `ensure`)
or `unknown`. A refutation that ends with wrong output is replayed on the GPU when asked: the
GPU's output buffers are compared with the Lean semantics' (`gpu` in the result).
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Optional

from . import leanexe
from .errors import ToolError, UsageError

# exit status of `airlean prove`
EXIT = {"proved": 0, "refuted": 1, "unknown": 3}


def require() -> str:
    """The path of proveCheck; ToolError (exit 4) unless it is built from the current Lean
    sources (airlean.leanexe) and the project's CaDiCaL is there."""
    exe = leanexe.require("proveCheck", "airlean prove")
    if not leanexe.cadical():
        raise ToolError("airlean prove needs CaDiCaL: `elan which cadical` failed in lean/")
    return str(exe)


def air_of(source: Path) -> Path:
    """The AIR text of a .metal file (compiled as `airlean kernel` does), or a .ll as it is."""
    if source.suffix == ".ll":
        return source
    from .air.compile import CompileError, compile_metal
    from .kernel import COMPILE_OPTIONS
    from .pipeline import compile_flags_for_options
    std, fast, extra = compile_flags_for_options(COMPILE_OPTIONS)
    try:
        return compile_metal(source, std=std, fast_math=fast, extra_flags=extra)
    except CompileError as e:
        raise UsageError(f"{source} does not compile:\n{getattr(e, 'stderr', '') or e}") from None


def prove(source, spec, *, timeout: int = 60, samples: int = 16, seed: int = 1,
          cert: Optional[str] = None, check_cert: Optional[str] = None) -> dict:
    """proveCheck's result for the kernel of `source` (.metal or AIR .ll) and the spec file."""
    exe = require()
    ll = air_of(Path(source))
    args = [exe, str(spec), str(ll), "--cadical", leanexe.cadical(), "--timeout", str(timeout),
            "--samples", str(samples), "--seed", str(seed)]
    if cert:
        args += ["--cert", str(cert)]
    if check_cert:
        args += ["--check-cert", str(check_cert)]
    from . import sandbox
    wall = max(int(timeout) * 4 + 30, 60)
    try:
        r = subprocess.run(
            args,
            capture_output=True,
            text=True,
            timeout=wall,
            env=sandbox.scrub_env(allow_airlean=True),
            preexec_fn=sandbox.rlimit_preexec(cpu_seconds=wall, fsize_bytes=sandbox.UNTRUSTED_FSIZE_LIMIT),
        )
    except subprocess.TimeoutExpired:
        raise ToolError(f"proveCheck timed out after {wall}s") from None
    try:
        return json.loads(r.stdout)
    except json.JSONDecodeError:
        raise ToolError(f"proveCheck: {r.stdout[-500:]} {r.stderr[-500:]}") from None


def spec_launch(spec_path) -> tuple[str, tuple, tuple, dict]:
    """(kernel, grid, threadgroup, {threadgroup slot: bytes}) of a spec file."""
    kernel, grid, tg, tgmem = "", (1, 1, 1), (1, 1, 1), {}
    for line in Path(spec_path).read_text().splitlines():
        words = line.split("#")[0].split()
        if not words:
            continue
        if words[0] == "kernel":
            kernel = words[1]
        elif words[0] in ("grid", "threadgroup"):
            dims = (tuple(int(w) for w in words[1:]) + (1, 1))[:3]
            grid, tg = (dims, tg) if words[0] == "grid" else (grid, dims)
        elif words[0] == "threadgroup_memory":
            tgmem[words[1]] = int(words[2])
    return kernel, grid, tg, tgmem


def gpu_replay(source, spec, result: dict) -> str:
    """Run a `wrong result` counterexample on the GPU: `confirmed` when every buffer the GPU
    returns equals the Lean semantics' output, else which differ."""
    cex = result.get("counterexample") or {}
    if cex.get("kind") != "wrong result":
        return "not applicable: the counterexample is a fault"
    if Path(source).suffix != ".metal":
        return "not applicable: no Metal source"
    from .dispatch import BufferBinding, Dispatch
    from .gpu.runner import run_on_gpu
    from .kernel import COMPILE_OPTIONS
    kernel, grid, tg, tgmem = spec_launch(spec)
    ins = {b["slot"]: bytes.fromhex(b["hex"]) for b in cex["inputs"].values()}
    outs = {b["slot"]: bytes.fromhex(b["hex"]) for b in cex["outputs"].values()}
    # the launch `airlean kernel` builds, with the spec's threadgroup memory
    d = Dispatch(kernel=kernel, library_kind="source", source=Path(source).read_text(),
                 compile_options=dict(COMPILE_OPTIONS), dispatch_kind="threads", grid=grid,
                 threads_per_threadgroup=tg, threadgroup_memory=tgmem, origin="airlean prove",
                 buffers=[BufferBinding(index=i, length=len(b), buffer_id=f"buf{i}",
                                        alloc_length=len(b), data=b, data_valid=True)
                          for i, b in sorted(ins.items())])
    g = run_on_gpu(d)
    if g.status != "ok":
        return f"not run: {g.status}"
    diff = [f"buffer({i})" for i, want in sorted(outs.items())
            if bytes(g.buffers_out.get(i, b"")) != want]
    return "confirmed" if not diff else "differs: " + ", ".join(diff)


def render(source, spec, r: dict) -> str:
    """A short text report of a result."""
    st = r.get("status", "error")
    lines = [f"{st.upper()}: {r.get('kernel', '')} ({source}, {spec})"]
    if st in ("unknown", "error"):
        lines.append(f"  reason: {r.get('reason', '')}")
    if st == "proved":
        c = r.get("certificate")
        lines.append(f"  certificate: {c}" if c else "  certificate: checked, not saved (--cert DIR)")
    cex = r.get("counterexample")
    if cex:
        if cex["kind"] == "fault":
            lines.append(f"  fault: {cex['fault']}")
            for o in cex.get("obligations", []):
                lines.append(f"  broken: {o}")
        else:
            for f in cex.get("failed", []):
                lines.append(f"  fails: ensure {f}")
        lines.append(f"  found by: {cex['origin']}")
        if r.get("symbolic"):
            lines.append(f"  not modelled symbolically: {r['symbolic']}")
        for name, b in cex["inputs"].items():
            lines.append(f"  input {name} ({b['type']}): {b['hex'][:64]}"
                         f"{'...' if len(b['hex']) > 64 else ''}")
    if "gpu" in r:
        lines.append(f"  gpu: {r['gpu']}")
    t = r.get("times")
    if t:
        lines.append("  times (ms): " + ", ".join(f"{k[:-3]} {v}" for k, v in t.items()
                                                 if k.endswith("_ms")))
    return "\n".join(lines)


def cmd_prove(a) -> int:
    """`airlean prove SOURCE SPEC`: exit 0 proved, 1 refuted, 3 unknown (2 usage, 4 tool)."""
    r = prove(a.source, a.spec, timeout=a.timeout, samples=a.samples, seed=a.seed, cert=a.cert,
              check_cert=a.check_cert)
    if r.get("status") == "error":
        raise UsageError(r.get("reason", "proveCheck failed"))
    if a.gpu and r.get("status") == "refuted":
        r["gpu"] = gpu_replay(a.source, a.spec, r)
    if a.json:
        Path(a.json).write_text(json.dumps(r, indent=1) + "\n")
    print(render(a.source, a.spec, r))
    return EXIT.get(r.get("status"), 3)
