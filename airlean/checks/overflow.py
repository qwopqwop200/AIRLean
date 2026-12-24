"""Static 32-bit address-overflow finder for AIR (``python -m airlean.checks.overflow``).

For every memory access through a kernel buffer argument, the byte offset from the buffer
start is rebuilt twice from the kernel's AIR:

* ``W``: the value the IR computes (i32 / i16 arithmetic wraps; ``nsw``/``nuw`` overflow is
  treated as the wrapped value, which is what the hardware produces for the poison), and
* ``E``: the exact, unbounded value of the same expression (every source value read with its
  own signedness, every operation done on mathematical integers).

The analysis runs in Lean (``overflowcheck`` (``airlean-bin``), docs/lean.md): an access
it proves clean is clean and gets no search, a wrap in a thread of a recorded launch is
DEFINITE, and the other accesses are searched (lean/AIRLean/Overflow/Search.lean) for launch /
argument values with ``W != E`` while the exact address stays inside a buffer of at most ``cap``
bytes, under the facts the kernel itself establishes (dominating branch conditions, loop exit
conditions, thread ids below the grid, Metal's threadgroup limits) and a few realism
assumptions (non-negative scalar arguments, grid dimensions below 2^31, at most ``cap``
threads). CaDiCaL decides each query; an unsatisfiable answer counts only when Lean's LRAT
checker accepts its proof, a model only when Lean evaluates it. If one is satisfiable, a small
buffer for which it still is (the exact end address) is searched by coordinate descent and
reported with the argument values of that model (the trigger) and the operation that wrapped
first. This module sends the kernel (its ``.ll``, the recorded launch and function constants)
and prints the answers. A missing or stale overflowcheck, a crash or a timeout is a tool
failure (ToolError, exit 4).

The search's results are SUSPECT: whether the host ever passes such sizes is outside the kernel.
See docs/analyses.md#static-32-bit-address-overflow-analysis-airleanchecksoverflow for the method, validation, and limitations.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

from airlean.errors import ToolError

DEFAULT_CAP = 64 << 30          # largest buffer considered (bytes)
# Work limits count solver work, not wall clocks, so a query gives the same answer on a busy
# machine: CaDiCaL's conflicts per query, and per access and per kernel the work of the
# queries (estimated nanoseconds from the CNF size and the conflicts a query was allowed when it
# stopped; lean/AIRLean/Overflow/Search.lean).
DEFAULT_CONFLICTS = 50_000      # first query of an access (a few seconds)
MIN_WORK = 20_000_000_000       # whole minimisation of one access (about 20 s)
KERNEL_WORK = 150_000_000_000   # one kernel: no new access is started past it (2-3 min)
WALL_CAP_S = 600.0              # one kernel, wall clock: a safety cap only (machine load)


@dataclass
class KernelResult:
    kernel: str
    ll: str
    reports: list = field(default_factory=list)
    accesses: int = 0
    narrow_accesses: int = 0
    unknown: int = 0
    undecided: list = field(default_factory=list)       # (AIR line, access) of the unknown
    error: str | None = None
    seconds: float = 0.0
    lean_clean: int = 0                 # accesses Lean proved clean (no search)
    lean_definite: list = field(default_factory=list)   # wraps at the recorded sizes
    lean_error: str | None = None    # Lean's interval check could not analyse the kernel
    searched: list = field(default_factory=list)        # (AIR line, access) of the searched
    accum_checks: list = field(default_factory=list)    # Lean loop-carried i32 accumulator checks (SUSPECT/SAFE)


# --------------------------------------------------------------------------- Lean

def lean_run(requests) -> list:
    """Answers of `overflowcheck` (`airlean-bin`, lean/Cmd/OverflowCheck.lean), one per request, from the
    run's overflowcheck process (airlean.lean.exe). Lean decides: a `clean` access is covered by
    the theorem `acc_exact` / `clean_sound`; a `wrap` is a thread of the model where the offset
    wraps (`run_sound`). ToolError when overflowcheck is not built or current, crashes, times
    out or answers what is not JSON."""
    from airlean.lean import exe as leanexe
    return leanexe.ask_json("overflowcheck", "python -m airlean.checks.overflow", requests)


def lean_request(ll, kname, info, *, cap=DEFAULT_CAP, fc_values=None, launch=None, witness=None):
    """One request for kernel `kname` of AIR file `ll` (`info`: Lean's reading of it,
    `airinfo.kernel`): free sizes (the realism assumptions in docs/analyses.md), or the recorded
    `launch` (recorded=True: constant-buffer values, threads per threadgroup, threadgroups and
    threads per grid). `witness`: leaf values (`report["model"]`) to run as threads. Lean
    parses the .ll itself."""
    fcs = {e["global"] for e in info["function_constants"]} | set(info["ext_globals"])
    fcv = fc_values or {}
    req = {"kernel": kname, "cap": cap, "fc": [[g, fcv.get(g)] for g in sorted(x for x in fcs if x)],
           "air": str(ll)}
    if launch is not None:
        req.update(recorded=True, rec=[[p, o, b, v] for (p, o, b), v in launch["rec"].items()],
                   tptg=list(launch["tptg"]), tgpg=list(launch["tgpg"]), tpg=list(launch["tpg"]))
    if witness is not None:
        req["witness"] = witness
    return req


def lean_definite(ans) -> list:
    """Accesses of a recorded launch that overflowcheck calls DEFINITE (`definiteWrap`, theorem
    `definite_sound`): the offset wraps in a thread of that launch for every value of the loaded
    data, inside a buffer of at most `cap` bytes, with no `nsw`/`nuw` on the offset's computation
    (a wrap there would be undefined behaviour, which the compiler may evaluate in 64 bits)."""
    return [a for a in ans.get("accesses", []) if a.get("definite")]


def lean_accum_check(specs) -> list:
    """Evaluate loop-carried integer reduction accumulator bounds via Lean's `overflowcheck`
    (`AIRLean.Overflow.AccumBounds`, theorems `accumSafeSigned32B_sound` and
    `accumExceedsSigned32B_witness`). Each spec is a dict with `kind`, `trip_count`, optional
    `init`, and optional `max_step`/`step_lo`/`step_hi`. Results are strictly SAFE / SUSPECT /
    UNKNOWN (never promoted by Python)."""
    return lean_run([{"accum_check": dict(s)} for s in specs])


def _search(*, conflicts, kernel_work, budget_s, recorded, launch, lean_clean) -> dict:
    """The `search` part of an overflowcheck request (lean/Cmd/OverflowCheck.lean)."""
    from airlean.lean import exe as leanexe
    cad = leanexe.cadical()
    if not cad:
        raise ToolError(f"the overflow search needs CaDiCaL: `elan which cadical` failed in lean/ "
                        f"(run `{leanexe.FIX}`)")
    s = {"cadical": cad, "conflicts": int(conflicts), "kernel_work": int(kernel_work),
         "min_work": MIN_WORK, "budget_ms": int(budget_s * 1000), "retries": 2,
         "rec": [[p, o, b, v] for (p, o, b), v in (recorded or {}).items()]}
    if launch is not None:
        s["launch"] = {"rec": [[p, o, b, v] for (p, o, b), v in launch["rec"].items()],
                       "tptg": list(launch["tptg"]), "tgpg": list(launch["tgpg"]),
                       "tpg": list(launch["tpg"])}
    if not lean_clean:
        s["lean_clean"] = False
    return s


def _report(r) -> dict:
    """A report of the answer: its trigger ([description, value, recorded value]) as a dict."""
    r = dict(r)
    trig = {}
    for desc, v, rec in r["trigger"]:
        trig[desc] = {"value": v} if rec is None else {"value": v, "recorded": rec}
    r["trigger"] = trig
    return r


def analyze_kernel(ll, kname, info, *, cap=DEFAULT_CAP, conflicts=DEFAULT_CONFLICTS,
                   recorded=None, fc_values=None, kernel_work=KERNEL_WORK, budget_s=WALL_CAP_S,
                   launch=None, lean_clean=True) -> KernelResult:
    """The accesses of kernel `kname` of AIR file `ll` (`info`: `airinfo.kernel`'s answer),
    analysed by overflowcheck. No access is started once the
    kernel's queries did kernel_work units of work (the same in every run), or, as a safety cap
    that depends on machine load, budget_s seconds: either sets `error`, and the accesses left
    are not analysed.

    Lean decides first: an access it proves clean is clean and gets no search (`lean_clean`
    False: every access is searched); with a recorded `launch` a wrap in one of its threads is
    DEFINITE (`lean_definite`). `recorded`: constant-buffer values shown beside the trigger."""
    t0 = time.time()
    kr = KernelResult(kname, str(ll))
    req = lean_request(ll, kname, info, cap=cap, fc_values=fc_values)
    req["search"] = _search(conflicts=conflicts, kernel_work=kernel_work, budget_s=budget_s,
                            recorded=recorded, launch=launch, lean_clean=lean_clean)
    (ans,) = lean_run([req])
    if "tool_error" in ans:
        raise ToolError(f"overflowcheck: {ans['tool_error']}")
    kr.lean_error = ans.get("lean_error")
    if "accesses" not in ans:       # a module Lean's parser rejects: not analysed
        kr.lean_error = kr.lean_error or ans.get("error")
        kr.error = f"overflowcheck: {ans.get('error')}"
        kr.seconds = time.time() - t0
        return kr
    if kr.lean_error == "not asked":
        kr.lean_error = None
    kr.lean_definite = ans.get("lean_definite", [])
    kr.accesses, kr.unknown = ans["accesses"], ans["unknown"]
    kr.narrow_accesses, kr.lean_clean = ans["narrow_accesses"], ans["lean_clean"]
    kr.undecided = [tuple(x) for x in ans["undecided"]]
    kr.searched = [tuple(x) for x in ans.get("searched", [])]
    kr.error = ans.get("error")
    kr.reports = [_report(r) for r in ans["reports"]]
    kr.seconds = time.time() - t0
    return kr


def analyze_ll(ll_path, kernels=None, **kw) -> list:
    from airlean.errors import Unsupported
    from airlean.lean import airinfo
    ll_path = str(ll_path)
    names = kernels if kernels is not None else airinfo.kernels(ll_path)
    out = []
    for k in names:
        try:
            info = airinfo.kernel(ll_path, k)
        except Unsupported as e:
            out.append(KernelResult(k, ll_path, error=f"parse: {e}"))
            continue
        out.append(analyze_kernel(ll_path, k, info, **kw))
    return out


def analyze_metallib(path, kernels, cache_dir=None, jobs=1, **kw) -> list:
    """The kernels' results, in order; `jobs` worker processes analyse them at once (the
    same results: each kernel has its own table of terms)."""
    if jobs > 1 and len(kernels) > 1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(min(jobs, len(kernels))) as ex:
            parts = ex.map(_metallib_one, [(path, k, cache_dir, kw) for k in kernels])
            return [r for part in parts for r in part]
    return [r for k in kernels for r in _metallib_one((path, k, cache_dir, kw))]


def _metallib_one(task) -> list:
    from airlean.air.compile import ll_from_metallib
    path, k, cache_dir, kw = task
    try:
        ll = ll_from_metallib(path, k, out_dir=cache_dir)
    except Exception as e:  # noqa: BLE001
        return [KernelResult(k, str(path), error=f"extract: {e}")]
    return analyze_ll(ll, [k], **kw)


def _recorded_values(d, info):
    """(param index, byte offset, bits) -> value for every setBytes argument."""
    rec = {}
    for i, ka in enumerate(info["args"]):
        if ka["kind"] != "buffer" or ka["location_index"] is None:
            continue
        data = d.bytes_at(ka["location_index"])
        if data is None:
            b = d.buffer(ka["location_index"])
            if b is not None and b.data is not None and b.data_valid and len(b.data) <= 4096:
                data = b.data
        if data is None:
            continue
        for bits in (8, 16, 32, 64):
            n = bits // 8
            for off in range(0, len(data) - n + 1, n):
                rec[(i, off, bits)] = int.from_bytes(data[off:off + n], "little")
    return rec


def _fc_values(d, info):
    out = {}
    fcs = d.function_constants or {}
    for e in info["function_constants"]:
        if e.get("global") is None:
            continue
        fc = fcs.get(str(e.get("index")))
        if fc is None:
            continue
        v = fc.get("value")
        if isinstance(v, bool):
            v = int(v)
        if isinstance(v, int):
            out[e["global"]] = v
    return out


def _code_group_key(d) -> tuple:
    from airlean.engine.pipeline import code_id
    return (d.kernel, code_id(d), json.dumps(d.function_constants, sort_keys=True, default=str))


def _grouped_dispatches(jsonl, kernel_re=None) -> list[list]:
    """Group all matching dispatches of a recording by distinct (kernel, code, function constants),
    preserving first-appearance order."""
    from airlean.record.reader import iter_dispatches
    groups: dict[tuple, list] = {}
    order: list[tuple] = []
    for d in iter_dispatches(jsonl):
        if kernel_re is not None and not kernel_re.search(d.kernel):
            continue
        key = _code_group_key(d)
        if key not in groups:
            groups[key] = []
            order.append(key)
        groups[key].append(d)
    return [groups[k] for k in order]


def _grid_volume(d) -> int:
    tpg = d.threads_per_grid()
    return int(tpg[0]) * int(tpg[1]) * int(tpg[2])


def analyze_recording(jsonl, index_dirs=(), kernel_re=None, sample=None, *,
                      max_launches: int = 32, **kw) -> list:
    """Analyse each distinct kernel of a recording; free-size SAT search runs once per distinct
    (kernel, code, function constants), and recorded-launch DEFINITE checks run across all
    distinct `(grid, tptg, recorded constant values)` launches (up to `max_launches` per kernel,
    prioritizing largest grids) so overflows triggered on 2nd+ dispatches are caught too."""
    from airlean.engine.pipeline import AirIndex, linked_ll_for_dispatch
    from airlean.errors import Unsupported
    from airlean.lean import airinfo
    index = AirIndex([Path(p) for p in index_dirs]) if index_dirs else None
    out = []
    groups = _grouped_dispatches(str(jsonl), kernel_re)
    if sample and len(groups) > sample:
        step = len(groups) / sample
        groups = [groups[int(i * step)] for i in range(sample)]
    cap = kw.get("cap", DEFAULT_CAP)
    for grp in groups:
        d0 = grp[0]
        try:
            ll, how = linked_ll_for_dispatch(d0, index)
        except Unsupported as e:
            out.append(KernelResult(d0.kernel, "", error=f"linked functions: {e}"))
            continue
        if ll is None:
            out.append(KernelResult(d0.kernel, "", error=f"no AIR: {how}"))
            continue
        try:
            info = airinfo.kernel(ll, d0.kernel)
        except Unsupported as e:
            out.append(KernelResult(d0.kernel, str(ll), error=f"parse: {e}"))
            continue
        fcv = _fc_values(d0, info)
        # Deduplicate distinct launches by (dispatch_kind, grid, tptg, recorded constant values);
        # keep first dispatch and prioritize largest grids within `max_launches`.
        distinct: list[tuple] = []
        seen_launch: set = set()
        for d in grp:
            rec = _recorded_values(d, info)
            lkey = (d.dispatch_kind, tuple(d.grid), tuple(d.threads_per_threadgroup), tuple(sorted(rec.items())))
            if lkey in seen_launch:
                continue
            seen_launch.add(lkey)
            distinct.append((d, rec))
        if len(distinct) > max_launches:
            head = distinct[0]
            tail = sorted(distinct[1:], key=lambda x: -_grid_volume(x[0]))[:max(0, max_launches - 1)]
            distinct = [head, *tail]
        d_primary, rec_primary = distinct[0]
        launch0 = {"rec": rec_primary, "tptg": d_primary.threads_per_threadgroup,
                   "tgpg": d_primary.threadgroups_per_grid(), "tpg": d_primary.threads_per_grid()}
        kr = analyze_kernel(ll, d_primary.kernel, info, recorded=rec_primary, fc_values=fcv,
                            launch=launch0, **kw)
        for item in kr.lean_definite:
            item.setdefault("dispatch_seq", d_primary.seq)
            item.setdefault("origin", d_primary.origin)
            item.setdefault("recorded_grid", list(d_primary.grid))
            item.setdefault("recorded_tptg", list(d_primary.threads_per_threadgroup))
        # Check remaining distinct recorded launches via fast recorded-mode overflowcheck calls
        # even when the primary symbolic SAT search timed out or hit budget.
        if len(distinct) > 1 and not kr.lean_error:
            extra_reqs = []
            extra_ds = []
            for d_i, rec_i in distinct[1:]:
                launch_i = {"rec": rec_i, "tptg": d_i.threads_per_threadgroup,
                            "tgpg": d_i.threadgroups_per_grid(), "tpg": d_i.threads_per_grid()}
                extra_reqs.append(lean_request(ll, d_i.kernel, info, cap=cap, fc_values=fcv, launch=launch_i))
                extra_ds.append(d_i)
            seen_def = {(x.get("line"), x.get("kind")) for x in kr.lean_definite}
            for d_i, ans in zip(extra_ds, lean_run(extra_reqs)):
                if "tool_error" in ans:
                    raise ToolError(f"overflowcheck failed: {ans['tool_error']}")
                if "error" in ans or "accesses" not in ans:
                    err = ans.get("error") or ans.get("lean_error") or "malformed answer"
                    kr.lean_error = kr.lean_error or str(err)
                    if not kr.error:
                        kr.error = f"overflowcheck: {err}"
                    continue
                for item in lean_definite(ans):
                    dk = (item.get("line"), item.get("kind"))
                    if dk in seen_def:
                        continue
                    seen_def.add(dk)
                    item = dict(item, dispatch_seq=d_i.seq, origin=d_i.origin,
                                recorded_grid=list(d_i.grid),
                                recorded_tptg=list(d_i.threads_per_threadgroup))
                    kr.lean_definite.append(item)
        for r in kr.reports:
            r["origin"] = d_primary.origin
            r["recorded_grid"] = list(d_primary.grid)
            r["recorded_tptg"] = list(d_primary.threads_per_threadgroup)
        out.append(kr)
    return out


# --------------------------------------------------------------------------- 64-bit siblings

def sibling64(name, names):
    """True if the library has a variant of `name` with 64-bit indexing (a token `int`/
    `int32` replaced by `long`/`int64`, or an added `large` token).  Such 32-bit kernels are
    usually only selected by the host for small sizes."""
    toks = name.split("_")
    for i, t in enumerate(toks):
        for a, b in (("int", "long"), ("int32", "int64"), ("uint", "ulong"), ("uint32", "uint64"),
                     ("i32", "i64")):
            if t == a:
                cand = "_".join(toks[:i] + [b] + toks[i + 1:])
                if cand in names:
                    return True
    if name + "_large" in names or "large_" + name in names:
        return True
    # MLX: g1_copy... -> g1large_copy..., gn4large_...
    m = re.match(r"^([a-z]+\d*)(_.*)$", name)
    if m and (m.group(1) + "large" + m.group(2)) in names:
        return True
    return False


# --------------------------------------------------------------------------- reporting


def summarize(results, names=None):
    reps = []
    for kr in results:
        for r in kr.reports:
            r = dict(r)
            r["ll"] = kr.ll
            if names is not None:
                r["sibling64"] = sibling64(kr.kernel, names)
            reps.append(r)
    reps.sort(key=lambda r: (r.get("sibling64", False), r["min_bytes"], r["kernel"]))
    return reps


def _fmt_bytes(n):
    for unit, s in (("GiB", 30), ("MiB", 20), ("KiB", 10)):
        if n >= (1 << s):
            return f"{n / (1 << s):.2f} {unit}"
    return f"{n} B"


def describe(r):
    c = r.get("culprit") or {}
    trig = ", ".join(f"{k}={v['value']}" + (f" (recorded {v['recorded']})" if "recorded" in v
                                             else "") for k, v in r["trigger"].items())
    tags = [t for t, on in (("data-dependent", r.get("data_dependent")),
                            ("mixed-width", r.get("mixed_width")),
                            ("16-bit only", r.get("narrow_only")),
                            ("64-bit sibling", r.get("sibling64"))) if on]
    where = c.get("src") or (f"AIR line {c['air_line']}" if c else "?")
    fl = " " + " ".join(c["flags"]) if c.get("flags") else ""
    return (f"SUSPECT overflow  {r['kernel']}  {r['access']} {r['arg']}: "
            f"{c.get('bits', '?')}-bit {c.get('op', '?')}{fl} at {where} wraps "
            f"(exact {c.get('exact')}); access at {r.get('src') or 'AIR line %d' % r['air_line']}; "
            f"needs a buffer of >= {_fmt_bytes(r['min_bytes'])}"
            + (f" (proved > {_fmt_bytes(r['min_bytes_lower'] - 1)})"
               if r.get("min_bytes_lower", 0) > 1 else "") + " "
            f"(>= {max(1, r['min_bytes'] // max(1, r['elem_size']))} elements of "
            f"{r['elem_size']} B); trigger: {trig}"
            + ("; also wraps: " + ", ".join(
                f"{a['op']} at {a.get('src') or 'AIR line %d' % a['air_line']}"
                f" (>= {_fmt_bytes(a['bytes'])})" for a in r["also"]) if r.get("also") else "")
            + (f"  [{', '.join(tags)}]" if tags else ""))


def _parse_size(s):
    m = re.fullmatch(r"(\d+)([KMGT]?)i?B?", s.strip(), re.I)
    if not m:
        raise argparse.ArgumentTypeError(f"bad size {s!r}")
    return int(m.group(1)) << {"": 0, "K": 10, "M": 20, "G": 30, "T": 40}[m.group(2).upper()]


def main(argv=None):
    ap = argparse.ArgumentParser(
        prog="python -m airlean.checks.overflow",
        description="Static 32-bit address-overflow analysis of AIR kernels (the search's "
                    "leads are SUSPECT; a wrap Lean finds in a recorded launch is DEFINITE).")
    ap.add_argument("inputs", nargs="+",
                    help=".ll files, directories of .ll files, .metallib files or .jsonl "
                         "recordings")
    ap.add_argument("--kernel", "-k", default=None, help="regex on kernel names")
    ap.add_argument("--sample", type=int, default=None,
                    help="analyse at most N kernels per input (evenly spaced)")
    ap.add_argument("--cap", type=_parse_size, default=DEFAULT_CAP,
                    help="largest buffer considered (default 64G)")
    ap.add_argument("--conflicts", type=int, default=DEFAULT_CONFLICTS,
                    help="CaDiCaL conflicts for the first query of an access (deterministic; "
                         f"default {DEFAULT_CONFLICTS})")
    ap.add_argument("--kernel-work", type=float, default=KERNEL_WORK / 1e9,
                    help="solver work per kernel, in estimated seconds: no access is started "
                         f"past it (deterministic; default {KERNEL_WORK / 1e9:.0f})")
    ap.add_argument("--budget", type=float, default=WALL_CAP_S,
                    help="seconds per kernel: a safety cap on the wall clock (depends on "
                         "machine load)")
    ap.add_argument("--jobs", "-j", type=int, default=1,
                    help="worker processes for the kernels of a .metallib (same results)")
    ap.add_argument("--index", action="append", default=[],
                    help="AIR .ll directory for recordings of AOT kernels (MLX)")
    ap.add_argument("--json", default=None, help="write every report as JSON lines here")
    ap.add_argument("--no-sibling-filter", action="store_true",
                    help="also print kernels that have a 64-bit sibling")
    ap.add_argument("--all", action="store_true",
                    help="print hidden reports too (64-bit siblings, wraps only of 16-bit "
                         "values)")
    a = ap.parse_args(argv)
    for inp in a.inputs:
        if not Path(inp).exists():
            ap.error(f"{inp}: no such file")     # exit code 2 (docs/usage.md#exit-codes)
    rx = re.compile(a.kernel) if a.kernel else None
    try:
        return _main(a, rx)
    except ToolError as e:
        print(f"error: {e}", file=sys.stderr)
        return 4


def _main(a, rx) -> int:
    kw = dict(cap=a.cap, conflicts=a.conflicts, kernel_work=int(a.kernel_work * 1e9),
              budget_s=a.budget)
    results, names = [], set()

    def pick(ks):
        ks = [k for k in ks if rx is None or rx.search(k)]
        if a.sample and len(ks) > a.sample:
            step = len(ks) / a.sample
            ks = [ks[int(i * step)] for i in range(a.sample)]
        return ks

    for inp in a.inputs:
        p = Path(inp)
        if p.suffix == ".jsonl":
            results += analyze_recording(p, a.index, kernel_re=rx, sample=a.sample, **kw)
        elif p.suffix == ".metallib":
            from airlean.air.compile import list_metallib_functions
            allk = list(list_metallib_functions(p))
            names |= set(allk)
            results += analyze_metallib(p, pick(allk), jobs=a.jobs, **kw)
        elif p.is_dir():
            from airlean.lean.airinfo import kernels as list_kernels
            for f in sorted(p.glob("*.ll")):
                allk = list_kernels(str(f))
                names |= set(allk)
                results += analyze_ll(f, pick(allk), **kw)
        else:
            from airlean.lean.airinfo import kernels as list_kernels
            allk = list_kernels(str(p))
            names |= set(allk)
            results += analyze_ll(p, pick(allk), **kw)
    reps = summarize(results, names or None)
    nk = len(results)
    nerr = sum(1 for r in results if r.error)
    flagged = {r["kernel"] for r in reps}
    shown = [r for r in reps if a.all or ((a.no_sibling_filter or not r.get("sibling64"))
                                          and not r.get("narrow_only"))]
    for kr in results:
        for x in kr.lean_definite:
            th = " ".join(f"{k}={v}" for k, v in sorted(x["wrap"]["thread"].items()))
            print(f"DEFINITE overflow  {kr.kernel}  {x['kind']} arg {x['arg']} at AIR line "
                  f"{x['line']}: the 64-bit offset is {x['wrap']['ir']}, exactly "
                  f"{x['wrap']['ex']}, in the recorded launch at {th} (Lean: run_sound)")
    for r in shown:
        print(describe(r))
    print(f"\n{nk} kernels, {sum(r.accesses for r in results)} accesses, {len(reps)} reports "
          f"in {len(flagged)} kernels ({len(reps) - len(shown)} hidden: 64-bit sibling or "
          f"16-bit only), "
          f"{sum(r.unknown for r in results)} undecided, {nerr} kernels with errors, "
          f"{sum(r.lean_clean for r in results)} accesses proved clean by Lean"
          + (f", {nlean} kernels Lean could not analyse" if (nlean := sum(bool(r.lean_error) for r in results))
             else ""), file=sys.stderr)
    if a.json:
        with open(a.json, "w", encoding="utf-8") as fh:
            for kr in results:
                fh.write(json.dumps({"kernel": kr.kernel, "ll": kr.ll, "error": kr.error,
                                     "accesses": kr.accesses,
                                     "narrow_accesses": kr.narrow_accesses,
                                     "unknown": kr.unknown,
                                     "lean_clean": kr.lean_clean,
                                     "lean_definite": kr.lean_definite,
                                     "lean_error": kr.lean_error,
                                     "seconds": round(kr.seconds, 3),
                                     "reports": [dict(r, sibling64=sibling64(kr.kernel, names))
                                                 for r in kr.reports]}) + "\n")
    return 1 if any(kr.lean_definite for kr in results) else 0


if __name__ == "__main__":
    sys.exit(main())
