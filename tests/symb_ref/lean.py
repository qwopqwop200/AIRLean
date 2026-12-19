"""Reference: stage C's proofs of a finding as the Python engine asked them (the production
ones are lean/AIRLean/Symb/Search.lean's). symbcheck itself is run through airlean.symb.lean.

    check_fault(hyps, claim) -> (bool, str)
        whether Lean proves that `claim` holds for every value of the free inputs that
        satisfies `hyps` (and that `hyps` can be satisfied); a model Lean gives that does not
        satisfy the query here is a tool bug (Mismatch, exit 4)
    air_claim(module, M, d, known, kind, line, tg, lid, tmp) -> str | None
        the `symbcheck --air` input line for "thread (tg, lid) of launch d reaches the fault":
        Lean builds the formula from the AIR itself (AIRLean.Symb.SymEval)
    check_air(module, M, d, known, kind, line, w, hyps, claim) -> (bool, str) | None
        Lean's answer to that claim, checked against the search's answer to the stage-C query;
        None when Lean cannot build the formula (then check_fault decides)
"""
from __future__ import annotations

import json
import tempfile
from pathlib import Path

from airlean.lean import exe as leanexe
from airlean.symb import bv
from airlean.symb.lean import Mismatch, _mismatch, run  # noqa: F401

TIMEOUT = 20            # seconds of CaDiCaL per query of a finding
FUEL = 2_000_000        # steps of the witness thread (run_dispatch's max_steps_per_thread)
AIR_KINDS = ("oob-read", "oob-write", "div-by-zero", "int-overflow")    # what `symbcheck --air` can claim
AIR_KNOWN_LIMIT = 1 << 26   # known bytes written for one claim (more: the to_query path)


def require() -> None:
    """ToolError (exit 4) unless symbcheck is built and current."""
    leanexe.require("symbcheck", "the reference stage C engine")


def _search(cs):
    """The search's answer (solver.py) to the conjunction of cs: 'sat', 'unsat' or 'unknown'."""
    from airlean.symb.solver import Solver

    from .engine import _symbcheck
    s = Solver(run=_symbcheck)
    return s.check(bv.And(*cs))[0]


def check_fault(hyps, claim, timeout=TIMEOUT) -> tuple[bool, str]:
    """(True, symbcheck's answer) when Lean proves that the Boolean `claim` holds for every value
    of the free inputs that satisfies the Booleans `hyps`, and that `hyps` can be satisfied (an
    `invalid` answer whose inputs Lean evaluated); else (False, why). A model that does not
    satisfy its query here, or symbcheck answering `error`, is a tool bug (`_mismatch`). The
    caller calls `require()` first."""
    neg = [*hyps, bv.Not(claim)]
    names_neg, names_hyps = {}, {}
    proof, model = run([bv.to_query(neg, names_neg), bv.to_query(hyps, names_hyps)],
                       timeout=timeout)
    verdict = proof.split()[0]
    for ans, cs, names in ((proof, neg, names_neg), (model, hyps, names_hyps)):
        if ans.startswith("error"):
            return _mismatch(f"symbcheck rejects a query of the symbolic engine: {ans}")
        if ans.startswith("invalid") and bv.value(bv.And(*cs), bv.model(ans, names)) != 1:
            return _mismatch(f"symbcheck's model `{ans}` does not satisfy the query "
                             f"{bv.sexpr(bv.And(*cs))}")
    if verdict != "valid":
        if verdict == "invalid":
            return False, f"the fault does not happen for every value of the unknown data " \
                          f"(Lean: {proof})"
        return False, f"unchecked: {proof}"
    if model.startswith("valid"):
        return False, "unchecked: the hypotheses of the witness are unsatisfiable"
    if not model.startswith("invalid"):
        return False, f"unchecked: hypotheses: {model}"
    return True, proof


# --------------------------------------------------------------------------- claims from the AIR

_TRIMMED: dict = {}     # (AIR source, kernel) -> the AIR with what the kernel does not use blanked


def _air_text(module, kernel) -> str:
    from trim_ref import trim_air
    key = (getattr(module, "source_path", ""), module.text and hash(module.text), kernel)
    t = _TRIMMED.get(key)
    if t is None:
        if len(_TRIMMED) >= 32:
            _TRIMMED.pop(next(iter(_TRIMMED)))
        text = module.text or Path(module.source_path).read_text()
        t = _TRIMMED[key] = trim_air(text, kernel,
                                     set(module.functions) | set(module.static_inits or ()))
    return t


def _ranges(state: bytes, s: int) -> list:
    from trim_ref import ranges
    return ranges(state, s)


def air_claim(module, M, d, known, kind, line, tg, lid, tmp: Path, fuel=FUEL) -> str | None:
    """The `symbcheck --air` line (lean/SymbCheck.lean) of the claim that thread (tg, lid) of
    launch `d` reaches `kind` at `line`. `M` is the interpreter's Machine after setup (its
    allocations, global addresses and argument values are the launch facts); `known` maps an
    allocation id to whether its bytes stay as recorded for the whole launch (Engine.conc_ok);
    files go to `tmp`. None for a kind symbcheck cannot claim, or too many known bytes."""
    if kind not in AIR_KINDS:
        return None
    air = tmp / "kernel.ll"
    air.write_text(_air_text(module, d.kernel))
    over = getattr(M, "size_override", None) or {}
    allocs, total = [], 0
    for a in M.allocs:
        if a.kind in ("null", "gpuva", "alloca") or not a.live:
            continue
        size = over.get(a.uid, a.size)
        ent = {"id": a.uid, "size": size, "file": None, "known": []}
        if known.get(a.uid) and a.uid not in over and a.sparse is None:
            rs = _ranges(bytes(a.state[a.sbase:a.sbase + size]), 1)
            if rs:
                total += size
                if total > AIR_KNOWN_LIMIT:
                    return None
                f = tmp / f"a{a.uid}.bin"
                f.write_bytes(bytes(a.data[a.sbase:a.sbase + size]))
                ent.update(file=str(f), known=rs)
        allocs.append(ent)
    nparams = len(module.functions[d.kernel].params)
    args = []
    for i in range(nparams):
        v = M.arg_values.get(i)
        args.append(v[1] if v and v[0] == "builtin" else
                    v[0] if v and isinstance(v[0], int) else None)
    return json.dumps({
        "air": str(air), "kernel": d.kernel, "ftz": bool(M.ftz), "allocs": allocs,
        "globals": {n: M.allocs[u].base for n, u in M.global_uid.items()}, "args": args,
        "dispatch": d.dispatch_kind, "grid": list(d.grid),
        "threadgroup_size": list(d.threads_per_threadgroup),
        "threadgroups_per_grid": list(d.threadgroups_per_grid()), "tg": list(tg),
        "lid": list(lid), "kind": kind, "line": line, "fuel": fuel}) + "\n"


def check_air(module, M, d, known, kind, line, w, hyps, claim,
              timeout=TIMEOUT) -> tuple[bool, str] | None:
    """(True, symbcheck's answer) when Lean proves, from the AIR, that witness `w` reaches the
    fault for every value of the unknown data; (False, why) when it shows it does not; None when
    it cannot build the formula or decide it (the caller asks check_fault). The search proving
    the stage-C query (hyps, claim) where Lean refutes the claim is a tool bug (`_mismatch`),
    as is `error`. The reverse is not: the stage-C query reads as unknown some bytes Lean's
    evaluator knows (a misaligned load of a read-only buffer, more than 64 candidate
    addresses), so Lean can prove what the query cannot."""
    with tempfile.TemporaryDirectory(prefix="airlean-symb-") as tmp:
        q = air_claim(module, M, d, known, kind, line, w["tg"], w["lid"], Path(tmp))
        if q is None:
            return None
        ans, = run([q], timeout=timeout, args=("--air",))
    verdict = ans.split()[0]
    if verdict == "error":
        return _mismatch(f"symbcheck --air fails on a claim of the symbolic engine: {ans}")
    if verdict not in ("valid", "invalid"):
        return None
    neg = [*hyps, bv.Not(claim)]
    z = _search(neg) if verdict == "invalid" else None
    if z == "unsat":
        return _mismatch(f"symbcheck from the AIR answers `{ans}` where the search answers {z} "
                         f"on the stage-C query: {bv.sexpr(bv.And(*neg))}")
    if verdict == "valid":
        return True, ans
    return False, f"the fault does not happen for every value of the unknown data " \
                  f"(Lean, from the AIR: {ans})"
