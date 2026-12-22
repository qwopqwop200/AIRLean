"""Stage C's drivers: all-threads mode, symbolic-size mode, pipeline stage. Lean searches,
confirms and proves (`leaneval --symb`, lean/AIRLean/Symb/Search.lean and Sizes.lean); this
module writes the launch directory and turns the answer into findings. The Python engine it
replaced is tests/symb_ref/, the reference the Lean one is tested against."""
from __future__ import annotations

import copy
import hashlib
import json
import os
from dataclasses import dataclass, field

from airlean.dispatch import DEFINITE, SUSPECT, Dispatch, Finding
from airlean.errors import ToolError

from . import bv, lean, solver

QUERY_CONFLICTS = solver.CONFLICTS   # CaDiCaL's conflicts per query (twice that in size mode)
WALL_CAP = 4                # the wall clock stops a check at WALL_CAP times its budget
LIGHT_LIMIT = 1 << 26       # bytes of a buffer hashed into the cache key


@dataclass
class SymbResult:
    findings: list = field(default_factory=list)   # DEFINITE (confirmed) and SUSPECT
    verdict: str = "incomplete"
    stats: dict = field(default_factory=dict)

    def definite(self):
        return [f for f in self.findings if f.tier == DEFINITE]


# --------------------------------------------------------------------------- helpers

def _data_sig(d) -> str | None:
    """Content digest for the stage C result cache, or None when an exact buffer exceeds
    `LIGHT_LIMIT` (skipping the cache instead of colliding on unhashed bytes)."""
    from airlean.dispatch import LazyBytes, stored
    h = hashlib.blake2b(digest_size=12)

    def _feed(tag: bytes, b) -> bool:
        h.update(tag)
        h.update(repr((b.index, b.length, b.offset, b.alloc_length, b.buffer_id, b.data_valid,
                       b.logical_length, getattr(b, "extent", None),
                       getattr(b, "extent_src", None))).encode())
        if b.data_valid:
            for field_name, ftag in (("data", b"\x01D"), ("data_before", b"\x01B")):
                v = stored(b, field_name)
                if v is None and field_name in getattr(b, "__dict__", ()):
                    v = getattr(b, field_name)
                if v is not None:
                    if len(v) > LIGHT_LIMIT:
                        return False
                    raw = v.get() if isinstance(v, LazyBytes) else v
                    h.update(ftag + len(raw).to_bytes(8, "little"))
                    h.update(raw)
        return True

    for b in sorted(d.buffers, key=lambda b: b.index):
        if not _feed(b"\x00BUF", b):
            return None
    for r in sorted(getattr(d, "resources", ()), key=lambda r: (r.buffer_id, r.offset, r.length, r.index)):
        if not _feed(b"\x00RES", r):
            return None
    return h.hexdigest()


_CACHE: dict = {}
_CACHE_MAX = 512


def _cache_put(key, val):
    if len(_CACHE) >= _CACHE_MAX:
        _CACHE.pop(next(iter(_CACHE)))
    _CACHE[key] = val


# --------------------------------------------------------------------------- symbolic sizes

class SymSpec:
    """Symbolic host parameters for check_symbolic_sizes.

    sym maps a name to one of
        ("bytes", index, byte_offset, bits)  an integer field of setBytes(index)
        ("buffer_length", index)             BufferBinding.length of buffer(index) in bytes
        ("tgmem", index)                     threadgroup_memory[index] length in bytes (alias: "threadgroup_memory")
        ("grid", axis)                       Dispatch.grid[axis]
        ("tptg", axis)                       Dispatch.threads_per_threadgroup[axis]
    Every variable is a 64-bit bit-vector (bv.py; so preconditions can be written without
    worrying about overflow of the host arithmetic); setBytes fields are its low `bits`.
    pre(V) receives {name: bv term} and returns a bv Boolean (the host contract). Lean narrows
    the inputs the contract bounds (lean/AIRLean/Symb/Sizes.lean).
    """

    def __init__(self, sym, pre):
        self.sym = dict(sym)
        self.pre = pre


def concretize(d: Dispatch, spec: SymSpec, vals: dict) -> Dispatch:
    """A concrete Dispatch for a model of the symbolic parameters (buffers resized; their
    contents are the recorded bytes repeated, or zeros, and marked valid)."""
    d2 = copy.copy(d)
    d2.buffers = [copy.copy(b) for b in d.buffers]
    d2.bytes_args = [copy.copy(b) for b in d.bytes_args]
    d2.threadgroup_memory = dict(d.threadgroup_memory)
    grid = list(d.grid)
    tptg = list(d.threads_per_threadgroup)
    touched_buf_idx: set[int] = set()
    for n, desc in spec.sym.items():
        v = vals[n]
        if desc[0] == "bytes":
            idx, off, bits = desc[1], desc[2], desc[3]
            for bb in d2.bytes_args:
                if bb.index == idx:
                    raw = bytearray(bb.data)
                    if len(raw) < off + bits // 8:
                        raw += bytes(off + bits // 8 - len(raw))
                    raw[off:off + bits // 8] = (v & ((1 << bits) - 1)).to_bytes(bits // 8, "little")
                    bb.data = bytes(raw)
        elif desc[0] == "grid":
            grid[desc[1]] = v
        elif desc[0] == "tptg":
            tptg[desc[1]] = v
        elif desc[0] in ("tgmem", "threadgroup_memory"):
            d2.threadgroup_memory[str(desc[1])] = v
        elif desc[0] == "buffer_length":
            if v > 256 << 20:
                raise ToolError(f"symbolic concretize: buffer_length {v} exceeds 256 MiB cap")
            touched_buf_idx.add(desc[1])
            for b in d2.buffers:
                if b.index == desc[1]:
                    src = b.data or b""
                    if src:
                        reps = v // len(src) + 1
                        data = (src * reps)[:v]
                    else:
                        data = bytes(v)
                    b.length = v
                    b.alloc_length = b.offset + v
                    b.data = data
                    b.data_valid = True
                    b.logical_length = None
    if touched_buf_idx:
        group_max: dict[str, int] = {}
        for b in d2.buffers:
            if b.buffer_id and b.index in touched_buf_idx:
                ext = b.offset + b.length
                group_max[b.buffer_id] = max(group_max.get(b.buffer_id, 0), ext)
        for b in d2.buffers:
            if b.buffer_id in group_max and b.index not in touched_buf_idx and b.offset > 0:
                group_max[b.buffer_id] = max(group_max[b.buffer_id], b.offset + b.length)
        for b in d2.buffers:
            if b.buffer_id not in group_max:
                continue
            max_alloc = group_max[b.buffer_id]
            if max_alloc > 256 << 20:
                raise ToolError(f"symbolic concretize: buffer allocation {max_alloc} exceeds 256 MiB cap")
            if b.index not in touched_buf_idx and b.offset == 0:
                src = b.data or b""
                data = (src * (max_alloc // len(src) + 1))[:max_alloc] if src else bytes(max_alloc)
                b.length = max_alloc
                b.alloc_length = max_alloc
                b.data = data
                b.data_valid = True
                b.logical_length = None
            else:
                b.alloc_length = max_alloc
    d2.grid = tuple(grid)
    d2.threads_per_threadgroup = tuple(tptg)
    return d2


# --------------------------------------------------------------------------- Lean

def _dump_dir():
    """AIRLEAN_SYMB_DUMP: the directory where leaneval writes every query of the search as a
    symbcheck input (docs/analyses.md#symbolic-execution-stage-c-airleansymb), or None."""
    return os.environ.get("AIRLEAN_SYMB_DUMP") or None


def _lean_answer(ll, d, symb: dict, timeout: float) -> dict:
    """leaneval --symb's answer for launch d of AIR file `ll`: the launch directory (monitorlean.write_launch,
    the threadgroups the interpreter's auto sample would run, the case key `symb`), whose case,
    search, confirmation and proofs are Lean's (lean/AIRLean/Symb/Search.lean). ToolError (exit
    4) when leaneval is not current, fails, or reports a tool bug."""
    import tempfile
    from pathlib import Path

    from airlean.engine import sampling
    from airlean.engine.runopts import SemOptions
    from airlean.lean import exe as leanexe
    from airlean.lean import monitor as monitorlean
    from airlean.lean import stageb as leanstageb
    exe = leanexe.require("leaneval", "the symbolic stage (--symbolic)")
    opt = SemOptions()
    try:
        tgs = list(sampling.tg_list(d, opt, 0, "auto")[0])[:leanstageb.MAX_THREADGROUPS]
    except Exception:  # noqa: BLE001 - an empty or odd grid: the setup says so
        tgs = []
    with tempfile.TemporaryDirectory(prefix="airlean-symb-") as tmp:
        monitorlean.write_launch(Path(tmp), str(ll), d, tgs, 2_000_000, 0,
                                 opt, case={"symb": symb})
        args = ["--symb"]
        cad = leanexe.cadical()
        if cad:
            args += ["--cadical", str(cad)]
        rcp = monitorlean.rcp_file()
        if rcp:
            args += ["--rcp", str(rcp)]
        math = leanstageb._math_file(str(ll))
        if math not in (None, ...):
            args += ["--math", str(math)]
        try:
            line, = leanexe.run(exe, [tmp], args=args, timeout=timeout)
        except leanexe.LeanError as e:
            raise ToolError(f"leaneval --symb failed: {e}") from None
    r = json.loads(line)
    if r.get("status") == "error":
        raise lean.Mismatch(f"tool bug, please report: {r.get('reason')}")
    return r


def _result(d, r, mode, sample=None) -> SymbResult:
    """leaneval --symb's answer as a SymbResult: a DEFINITE is the finder's finding on the
    witness threadgroup (leanstageb._finding) with the search's details."""
    from airlean.engine.runopts import SemResult
    from airlean.lean import stageb as leanstageb
    if r.get("status") != "ok":
        return SymbResult([], "incomplete",
                          {"incomplete_reasons": {f"setup: {r.get('reason')}": 1}})
    L = leanstageb.Launch(d, r["setup"], SemResult(), 2_000_000)
    out = []
    for x in r["findings"]:
        sym = x.get("symbolic_values")
        if x["tier"] == "definite":
            f = leanstageb._finding(L, x["finding"])
            f.dispatch_origin = d.origin
            f.message = f"[symbolic {mode}] {f.message}"
            f.details = dict(f.details or {}, symbcheck=x["symbcheck"],
                             symbcheck_path=x["symbcheck_path"], source="symb", mode=mode,
                             symb_condition=x["msg"], witness_tg=list(x["witness_tg"]),
                             witness_lid=list(x["witness_lid"]), symb_region=x["region"])
            if sample is not None:
                f.details["in_concrete_sample"] = tuple(x["witness_tg"]) in sample
            if sym is not None:
                f.details["symbolic_values"] = sym
                dc = dict(x["dispatch"])
                dc["buffer_lengths"] = {int(k): v for k, v in dc["buffer_lengths"].items()}
                f.details["dispatch"] = dc
        else:
            th = x.get("thread")
            f = Finding(
                kind=x["kind"], tier=SUSPECT, kernel=d.kernel, line=x["line"],
                message=f"[symbolic {mode}] {x['msg']} - not confirmed concretely: {x['reason']}",
                thread=(tuple(th[0]), tuple(th[1])) if th else None, dispatch_origin=d.origin,
                details={"source": "symb", "mode": mode, "reason": x["reason"],
                         "data_dependent": x["data_dependent"],
                         **({"symbolic_values": sym} if sym is not None else {})})
        out.append(f)
    return SymbResult(out, r["verdict"], r["stats"])


def check_all_threads(ll, d, *, budget_s=30, unroll=64, query_conflicts=QUERY_CONFLICTS,
                      confirm=True, confirm_budget_s=None, attempts=3,
                      use_cache=True) -> SymbResult:
    """Decide for ALL threads of ALL threadgroups of the recorded launch `d` of AIR file `ll` whether an
    out-of-bounds access, an integer overflow reaching an address/branch/divisor, a division
    by zero or `unreachable` is possible. Scalar arguments and sizes stay as recorded.
    Lean searches (`leaneval --symb`); findings are DEFINITE only after Lean's finder
    reproduced them on the witness threadgroup and Lean proved them."""
    from airlean.engine.pipeline import launch_signature
    st = os.stat(ll)
    dump_dir = _dump_dir()
    seal_log = os.environ.get("AIRLEAN_SEAL_LOG", "")
    cache_ok = bool(use_cache and not dump_dir and not seal_log)
    dsig = _data_sig(d) if cache_ok else None
    key = (
        (str(ll), st.st_size, st.st_mtime_ns, d.kernel, launch_signature(d),
         dsig, budget_s, unroll, query_conflicts, confirm, confirm_budget_s, attempts)
        if dsig is not None else None
    )
    hit = _CACHE.get(key) if (cache_ok and key is not None) else None
    if hit is not None:
        return copy.deepcopy(hit)
    symb = {"budget_s": budget_s, "unroll": unroll, "conflicts": query_conflicts,
            "confirm": confirm, "attempts": attempts, "wall_cap": WALL_CAP,
            **({"confirm_budget_s": confirm_budget_s} if confirm_budget_s is not None else {})}
    if dump_dir:
        symb["dump"] = os.path.abspath(dump_dir)
    cb = confirm_budget_s if confirm_budget_s is not None else budget_s
    r = _lean_answer(ll, d, symb, timeout=min(WALL_CAP * budget_s + 2 * cb + 120, 86400))
    try:
        from airlean.engine import sampling
        from airlean.engine.runopts import SemOptions
        sample = set(sampling.tg_list(d, SemOptions(), 0, "auto")[0])
    except Exception:  # noqa: BLE001
        sample = None
    res = _result(d, r, "all-threads", sample)
    if cache_ok and key is not None:
        _cache_put(key, copy.deepcopy(res))
    return res


def check_symbolic_sizes(ll, d, sym: dict, pre, *, budget_s=120, unroll=64,
                         query_conflicts=2 * QUERY_CONFLICTS,
                         confirm=True, confirm_budget_s=None, attempts=3, split=True,
                         max_splits=256) -> SymbResult:
    """Like check_all_threads, but the parameters named in `sym` (see SymSpec) are symbolic
    and constrained only by the host contract `pre`; device buffer contents are unknown.
    Counterexamples are turned into concrete Dispatches (resized buffers) and confirmed with
    Lean's finder before they are reported as DEFINITE. Lean searches (`leaneval --symb`, the
    case key `symb.sizes`): `pre` goes there as the symbcheck query of its term.

    split: enumerate the feasible symbolic threadgroup sizes and explore each one separately
    (keeps the thread-position arithmetic linear); used when there are at most max_splits of
    them, otherwise one exploration with everything symbolic."""
    with bv.fresh_context():
        V = {n: bv.BitVec(n, 64) for n in sym}
        p = pre(V) if pre is not None else None
        qnames: dict[str, bv.T] = {}
        text = bv.to_query([p], names=qnames) if p is not None else None
        id_to_qname = {t.id: qn for qn, t in qnames.items()}
        used = set(qnames)
        wire_names: dict[str, str] = {}
        for n, term in V.items():
            if term.id in id_to_qname:
                wire_names[n] = id_to_qname[term.id]
            else:
                wn = "".join(c if c.isalnum() or c in "_." else "_" for c in str(n)) or "v"
                while wn in used:
                    wn += "_"
                used.add(wn)
                wire_names[n] = wn
    rev_names = {wn: n for n, wn in wire_names.items()}
    symb = {"budget_s": budget_s, "unroll": unroll, "conflicts": query_conflicts,
            "confirm": confirm, "attempts": attempts, "wall_cap": WALL_CAP,
            **({"confirm_budget_s": confirm_budget_s} if confirm_budget_s is not None else {}),
            "sizes": {"sym": [[wire_names[n], list(desc)] for n, desc in sym.items()], "pre": text,
                      "split": split, "max_splits": max_splits}}
    if _dump_dir():
        symb["dump"] = os.path.abspath(_dump_dir())
    cb = confirm_budget_s if confirm_budget_s is not None else budget_s
    r = _lean_answer(ll, d, symb, timeout=min(WALL_CAP * budget_s + 4 * cb + 120, 86400))
    res = _result(d, r, "symbolic-sizes")
    for f in res.findings:
        sv = (f.details or {}).get("symbolic_values")
        if isinstance(sv, dict):
            f.details["symbolic_values"] = {rev_names.get(k, k): v for k, v in sv.items()}
    return res


def symbolic_stage(dispatches, index=None, *, budget_s=30, unroll=64, progress=None,
                   include_suspect=False) -> list:
    """Pipeline stage: all-threads symbolic check of every distinct launch. The caller passes
    only the launches the concrete interpreter did not run whole (analyze._sem_one). Returns
    findings (DEFINITE only unless include_suspect) with details['source'] == 'symb' and
    details['symb_verdict']. A ToolError (no current leaneval, leaneval --symb failing, or Lean and
    the search disagreeing) stops the stage; any other error skips the kernel."""
    from airlean.engine.pipeline import launch_signature, linked_ll_for_dispatch
    from airlean.errors import Unsupported
    out = []
    seen = set()
    todo = []
    for d in dispatches:
        sig = launch_signature(d)
        if sig in seen:
            continue
        seen.add(sig)
        todo.append(d)
    for i, d in enumerate(todo):
        try:
            ll, how = linked_ll_for_dispatch(d, index)
        except Unsupported:
            continue
        if ll is None:
            continue
        try:
            r = check_all_threads(ll, d, budget_s=budget_s, unroll=unroll)
        except Unsupported:
            continue
        for f in r.findings:
            if f.tier == DEFINITE or include_suspect:
                f.details["symb_verdict"] = r.verdict
                out.append(f)
        if progress:
            progress(i, len(todo), d, r)
    return out
