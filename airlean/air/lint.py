"""Static checks on a kernel's AIR that need no execution.

float-cas-compare (found by Lean: lean/AIRLean/Verdict/Lint.lean)
    `atomic_compare_exchange_*` on `atomic<float>` lowers to `air.atomic.*.cmpxchg.*.f32`, which
    exchanges the 32-bit pattern and returns the old value. Some Metal compilers decide success
    by comparing the returned value with the expected one as *floats* (`fcmp ueq` / `fcmp oeq`)
    instead of bitwise. Under a float comparison +0.0 == -0.0, subnormals == 0 (flush to zero),
    and NaN either equals everything (`ueq`) or nothing (`oeq`). A compare-and-swap loop then
    exits although nothing was stored (a lost update: e.g. min(+0, -0, -1) returns -0.0) or never
    exits (NaN with `oeq`). Found in PyTorch 2.15.0 (BUGS.md N11): every float32
    scatter_reduce / index_reduce amin/amax/prod/mean kernel of the shipped metallib. The current
    offline compiler emits `icmp eq` on the bit patterns, so recompiling the same source hides it;
    the check therefore runs on the code that actually ships.

    The finding is DEFINITE: the loop's exit condition is a fact of the code, and the failing
    inputs (a location holding a zero of the other sign, or a subnormal, while another thread
    updates it) are ordinary data for any min/max/product.

lint-lead (barrier_leads)
    A branch on a thread-dependent value whose successors reach different threadgroup barriers
    first. Thread-dependent: derived from a thread / SIMD-lane position argument through
    def-use, and phis at the join of such a branch. Paths that return are ignored (exited
    threads do not block a barrier on Apple GPUs). A call to a function that contains a barrier
    counts as one. Always SUSPECT: a lead for a launch that puts threads of one threadgroup on
    such a launch to get the stage B finder's verdict). Lean derives the leads
    (verdictcheck `barrier-leads`, lean/AIRLean/Verdict/BarrierLint.lean); Python only formats them.
"""
from __future__ import annotations

import hashlib
import os
import re
import struct
from pathlib import Path

from ..dispatch import DEFINITE, SUSPECT, Finding

_ASKED: dict = {}       # sha1 of a module text -> its _lean_lint answer (one question per process)


def _lean_lint(text: str, kernel: str = "") -> tuple:
    """verdictcheck's lint findings of a module ((function, line, predicate, cmpxchg line)), each
    DEFINITE (Lint.findings_sound); () when the Lean parser rejects it."""
    from airlean.lean import verdict
    key = (hashlib.sha1(text.encode()).hexdigest(), kernel, os.environ.get("AIRLEAN_SEAL_LOG", ""))
    if key not in _ASKED:
        req = {"op": "lint", "text": text}
        if kernel:
            req["kernel"] = kernel
        (got,) = verdict.ask([req])
        if len(_ASKED) >= 256:
            _ASKED.clear()
        _ASKED[key] = () if "error" in got else tuple(
            (x["function"], x["line"], x["predicate"], x["cmpxchg_line"])
            for x in got.get("findings") or ())
    return _ASKED[key]


def float_cas_compare(text: str, kernel: str) -> list:
    """Findings for compare-exchange loops on atomic<float> whose success test is a float
    comparison feeding a branch (an equality compare: an ordering test of the returned value is
    the loop's own condition). Lean finds them (docs/lean.md "Float-CAS lint"):
    verdictcheck's lint reads the module with its own parser and scans all of its functions (the
    loop is usually inlined into the kernel, but may sit in a callee); Python words them. A
    module the Lean parser rejects gets none. Only a module whose text names a `cmpxchg` is
    asked: every finding's call names one. verdictcheck missing, stale or failing is a
    ToolError (verdict.ask)."""
    if "cmpxchg" not in text:
        return []
    found = []
    for name, line, pred, cas_line in _lean_lint(text, kernel):
        where = "" if name == kernel else f" (in {name})"
        found.append(Finding(
            kind="float-cas-compare", tier=DEFINITE, kernel=kernel, line=line,
            message=(f"compare-and-swap loop on atomic<float>{where} decides success with "
                     f"`fcmp {pred}` on the returned value instead of comparing bits: when the "
                     f"location holds a value that compares equal but differs in bits (+0.0/-0.0, a "
                     f"subnormal vs 0, NaN payloads) the exchange fails yet the loop exits, so "
                     f"that thread's update is lost"
                     + (" (with `oeq` a stored NaN never compares equal and the loop spins)"
                        if pred == "oeq" else "")),
            details={"source": "lint", "cmpxchg_line": cas_line, "predicate": pred,
                     "lean": "verified: verdictcheck lint"}))
    return found


def barrier_leads(text: str, kernel=None) -> dict:
    """SUSPECT `lint-lead` findings per kernel of the module `text` (of `kernel`, or of every
    kernel): verdictcheck derives them (`barrier-leads`, lean/AIRLean/Verdict/BarrierLint.lean)
    from the module its own parser reads. ValueError when the Lean parser rejects the module;
    ToolError when verdictcheck is missing, stale or fails."""
    from airlean.lean import verdict
    (got,) = verdict.ask([{"op": "barrier-leads", "text": text, "kernel": kernel}])
    if "error" in got:
        raise ValueError(str(got["error"])[:300])
    out = {}
    for k in got["kernels"]:
        out[k["name"]] = [Finding(
            kind="lint-lead", tier=SUSPECT, kernel=k["name"], line=x["line"],
            message=(f"threadgroup barrier in thread-dependent control flow: the branch at AIR line "
                     f"{x['line']} depends on the thread's position, and its sides reach different "
                     f"barriers first (AIR lines {', '.join(map(str, x['barriers']))}); a launch with "
                     f"threads of one threadgroup on both sides diverges at the barrier (a lead: run "
                     f"such a launch to get the stage B finder's verdict)"),
            details={"source": "lint", "rule": "barrier-uniformity", "barriers": x["barriers"]})
            for x in k["leads"]]
    return out


def _decode_bits(fkind: str, bits: int) -> float:
    """Decode an IEEE float bit pattern (`half`, `bfloat`, `float`, `double`) to Python float."""
    if fkind == "half":
        return float(struct.unpack("<e", struct.pack("<H", bits & 0xFFFF))[0])
    if fkind == "bfloat":
        return float(struct.unpack("<f", struct.pack("<I", (bits & 0xFFFF) << 16))[0])
    if fkind == "float":
        return float(struct.unpack("<f", struct.pack("<I", bits & 0xFFFFFFFF))[0])
    if fkind == "double":
        return float(struct.unpack("<d", struct.pack("<Q", bits & 0xFFFFFFFFFFFFFFFF))[0])
    return float("nan")


def sentinel_leads(text: str, kernel=None) -> dict:
    """SUSPECT `lint-lead` findings per function of the module `text` (of `kernel`, or of every
    defined function): verdictcheck derives them (`sentinel-leads`,
    lean/AIRLean/Verdict/SentinelLint.lean) for float max/min reductions seeded with a large finite
    sentinel constant instead of +-inf. Always SUSPECT only; feed leads to
    `airlean.fuzz.sentinel_variant` to confirm via the Lean fuzz gate."""
    from airlean.lean import verdict
    (got,) = verdict.ask([{"op": "sentinel-leads", "text": text, "kernel": kernel}])
    if "error" in got:
        raise ValueError(str(got["error"])[:300])
    out = {}
    for k in got["kernels"]:
        fs = []
        for x in k["leads"]:
            val = _decode_bits(x["fkind"], int(x["bits"]))
            ide = "-inf" if x["dir"] == "max" else "+inf"
            fs.append(Finding(
                kind="lint-lead", tier=SUSPECT, kernel=k["name"], line=x["line"],
                message=(f"float {x['dir']} reduction (`{x['callee']}`) at AIR line {x['line']} "
                         f"is seeded with finite sentinel {val:g} (AIR line {x['seed_line']}) "
                         f"instead of {ide}: rows whose elements all lie beyond {val:g} can "
                         f"return the sentinel instead of the true extremum (a lead: run a "
                         f"variant query beyond {val:g} through the fuzz gate to confirm)"),
                details={"source": "lint", "rule": "identity-sentinel", "dir": x["dir"],
                         "fkind": x["fkind"], "bits": int(x["bits"]), "sentinel": val,
                         "seed_line": x["seed_line"], "callee": x["callee"]}))
        out[k["name"]] = fs
    return out


def main(argv=None) -> int:
    """`python -m airlean.air.lint FILE.ll | LIB.metallib ... [-k REGEX] [--rule ...]`: print
    lint-lead findings (barrier divergence and/or finite identity sentinels) of every kernel."""
    import argparse

    ap = argparse.ArgumentParser(prog="python -m airlean.air.lint", description=main.__doc__)
    ap.add_argument("inputs", nargs="+")
    ap.add_argument("--kernel", "-k", default=None, help="regex on kernel names")
    ap.add_argument("--rule", choices=("barrier", "sentinel", "all"), default="barrier",
                    help="which lint-lead rule to run (default: barrier)")
    a = ap.parse_args(argv)
    rx = re.compile(a.kernel) if a.kernel else None
    from .compile import CompileError, list_metallib_functions, ll_from_metallib
    n = leads = 0
    for inp in a.inputs:
        if inp.endswith(".metallib"):
            try:
                fns = list_metallib_functions(inp)
            except (OSError, CompileError) as e:
                print(f"{inp}: not analysed ({type(e).__name__}: {e})")
                continue
            jobs = [(k, lambda k=k, inp=inp: ll_from_metallib(inp, k)) for k in fns
                    if not rx or rx.search(k)]
        else:
            jobs = [(None, lambda inp=inp: inp)]
        for k, ll in jobs:
            try:
                src = Path(ll()).read_text()
                got: dict = {}
                if a.rule in ("barrier", "all"):
                    for nm, fs in barrier_leads(src, k).items():
                        got.setdefault(nm, []).extend(fs)
                if a.rule in ("sentinel", "all"):
                    for nm, fs in sentinel_leads(src, k).items():
                        got.setdefault(nm, []).extend(fs)
            except (OSError, ValueError, CompileError, KeyError) as e:  # one bad module must not stop the audit
                print(f"{k or inp}: not analysed ({type(e).__name__}: {e})")
                continue
            for name, fs in got.items():
                if rx and not rx.search(name):
                    continue
                n += 1
                leads += len(fs)
                for f in fs:
                    print(f"SUSPECT lint-lead {name} AIR line {f.line}: {f.message}")
    print(f"{n} kernels, {leads} leads")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
