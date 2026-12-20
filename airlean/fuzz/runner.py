"""Fuzz loop (worker process). The supervisor (airlean.fuzz.driver, `airlean dev fuzz`) restarts it
after crashes. A tool failure (ToolError: a Lean decider missing, stale or failing) ends the
worker with exit code 4, which the supervisor reports as a tool failure without restarting."""
from __future__ import annotations

import argparse
import gc
import json
import os
import time
import traceback

import numpy as np

from ..errors import TOOL, ToolError
from . import dtypes as D
from . import gen as G
from .core import evaluate
from .ops import registry
from .triage import Triage, candidate, versions

CASE_BYTES_CAP = 1 << 30


def select(lib, ops=None):
    """The specs of `lib` (sorted by name) whose name or family is in `ops` (all if empty)."""
    return [s for (l, n), s in sorted(registry().items()) if l == lib and (not ops or n in ops or s.family in ops)]


INTIFY_P = 0.25     # share of the cases of an intify op (sum, cumsum, matmul, addmm) given integer data


def make_case(spec, seed, lib, oracle="diff"):
    """The case of `seed`; oracle 'boundary': a size draw pinned to a boundary value
    (boundary.size_case). For ops whose float sums are exact on small integers (metamorphic
    class 'intify'), a quarter of the cases get such data and an exact reference (exact_ref).
    oracle 'special': the diff case with one special value at a structural position
    (gen.place_special; opt-in, so that the seeds of the other oracles keep their cases)."""
    if oracle == "boundary":
        from .boundary import size_case
        c = size_case(spec, seed)
    elif oracle == "views":
        ctx = G.Ctx(np.random.default_rng(seed), lib, extended=True)
        c = spec.gen(ctx)
        c.seed = int(seed)
        vrng = np.random.default_rng([int(seed), 4])
        if vrng.random() < 0.20:
            c = G.zero_size_case(c, vrng) or c
    else:
        ctx = G.Ctx(np.random.default_rng(seed), lib)
        c = spec.gen(ctx)
        c.seed = int(seed)
    if oracle == "special":
        return G.place_special(c, np.random.default_rng([int(seed), 3])) or c
    return _maybe_intify(spec, c, seed)


_INTIFY_OPS: dict = {}


def _maybe_intify(spec, c, seed):
    from .metamorphic import intify, relations_for
    key = (spec.lib, spec.name)
    if key not in _INTIFY_OPS:
        _INTIFY_OPS[key] = any(r.cls == "intify" for r in relations_for(spec))
    rng = np.random.default_rng([int(seed), 1])
    if not _INTIFY_OPS[key] or rng.random() >= INTIFY_P or not any(c.dt(n) in D.FLOATS for n in c.inputs):
        return c
    ci, exact = intify(spec, c, rng)
    if not exact:
        return c
    ci.exact_ref, ci.seed = True, c.seed
    return ci


def resume_key(r: dict) -> tuple:
    """The dedup key that Triage / MetaTriage gave a record of findings<tag>.jsonl or
    agree<tag>.jsonl (without the 'agree' prefix)."""
    lib, op = r["lib"], r["op"]
    if r.get("known"):
        return (lib, op, "known", r["known"])
    if r.get("relation") and r.get("kind_detail") in ("metamorphic", None):   # MetaTriage.run / round_note
        k = (lib, op, "meta", r["relation"], r["dtype"], r.get("relation_class"))
        return k if r.get("kind_detail") else k + ("round",)
    kind = (r.get("mismatch") or {}).get("kind")
    if kind in ("tie", "semantics"):
        return (lib, op, "*", kind)
    if "layout_bucket" in r and "size_bucket" in r:
        return (lib, op, r["dtype"], kind, r["layout_bucket"], r["size_bucket"])
    return (lib, op, r["dtype"], kind)


def load_seen(seen: dict, outdir: str, tag: str) -> None:
    """Fill a Triage.seen map with the records an earlier worker of this run wrote (the supervisor
    restarts a dead worker), so that they count as hits instead of being reported again."""
    for name, prefix in ((f"findings{tag}.jsonl", ()), (f"agree{tag}.jsonl", ("agree",))):
        path = os.path.join(outdir, name)
        if not os.path.exists(path):
            continue
        with open(path) as fh:
            for line in fh:
                try:
                    r = json.loads(line)
                    seen[prefix + resume_key(r)] = r
                except (ValueError, KeyError, TypeError, AttributeError):
                    pass


class Stats:
    def __init__(self):
        self.d = {}

    def add(self, op, key, n=1):
        self.d.setdefault(op, {}).setdefault(key, 0)
        self.d[op][key] += n


def finalize_fuzz_record(rec: dict, seal_log, *, source: str = "fuzz") -> None:
    """Apply Lean's hardware build gate (`verdictcheck` `hw_gate`) and verdict seal verification
    (`verdictcheck` `verify_seals`) to a fuzzer finding record before emitting it."""
    from airlean.engine import findings as FD
    from airlean.lean import seal
    if rec.get("call_order") or source == "call-order":
        seal_src = "call-order"
    elif rec.get("kind_detail") == "crash" or source == "gpu-error":
        seal_src = "gpu-error"
    elif rec.get("kind_detail") == "metamorphic" or source == "metamorphic":
        seal_src = "metamorphic"
    elif source == "boundary-rows":
        seal_src = "boundary-rows"
    else:
        seal_src = "fuzz"
    FD.cap_untested_dict(rec, source=seal_src, kind=seal_src)
    seal.verify_dict_records([rec], seal_log, source=seal_src, kind_fn=lambda _r: seal_src)


def _set_current(path, cur, phase):
    """The case being run and its phase, for the supervisor (driver: crash attribution, hang
    limits per phase)."""
    with open(path, "w") as f:
        json.dump(dict(cur, phase=phase, t=time.time()), f)


def run(lib, ops=None, budget_s=600.0, seed=0, outdir=None, tag="", log=print, oracle="diff", preview=False,
        max_gb=None):
    """The fuzz loop. oracle 'diff': ops drawn by weight, cases by their generators; 'boundary':
    every op in turn with one size draw pinned to a boundary value (boundary.size_plan), cases
    over the memory budget skipped; 'special': the ops of gen.PLACE_FAMILIES with one special
    value placed); 'determinism': 3 GPU runs compared bit for bit (SUSPECT). The first
    three are judged by evaluate + Triage."""
    if outdir is None:
        from airlean.paths import results
        outdir = str(results("fuzz"))
    os.makedirs(outdir, exist_ok=True)
    specs = select(lib, ops)
    if not specs:
        raise SystemExit(f"no ops selected for {lib}: {ops}")
    w = np.array([s.weight for s in specs], float)
    w /= w.sum()
    rng = np.random.default_rng(seed)
    tri = Triage(outdir, log=log)
    stats = Stats()
    fpath = os.path.join(outdir, f"findings{tag}.jsonl")
    cur_path = os.path.join(outdir, f"current{tag}.json")
    prog_path = os.path.join(outdir, f"progress{tag}.json")
    load_seen(tri.seen, outdir, tag)
    if oracle == "exhaustive":
        from . import exhaustive
        exhaustive.run(lib, specs, outdir=outdir, tag=tag, log=log, budget_s=budget_s)
        return
    if oracle == "call-order":
        from . import call_order
        call_order.run(lib, specs, outdir=outdir, seed=seed, budget_s=budget_s, tag=tag, log=log)
        return
    if oracle == "special":
        specs = [s for s in specs if s.family in G.PLACE_FAMILIES]
        if not specs:
            raise SystemExit(f"no ops of the special-value families selected for {lib}: {ops}")
        w = np.array([s.weight for s in specs], float)
        w /= w.sum()
    plan = budget = None
    if oracle == "boundary":
        from . import boundary
        plan, budget = boundary.size_plan(specs, seed), boundary.budget_bytes(max_gb)
    t_end = time.time() + budget_s
    n = 0
    last_prog = 0
    from airlean.lean import seal
    with seal.ensure_session() as (seal_log, _owned):
        while time.time() < t_end:
            if plan is not None:
                spec, cseed = next(plan)
            else:
                spec = specs[int(rng.choice(len(specs), p=w))]
                cseed = int(rng.integers(1 << 62))
            case_oracle = "views" if (oracle == "diff" and rng.random() < 0.15) else oracle
            try:
                case = make_case(spec, cseed, lib, case_oracle)
            except Exception as e:
                stats.add(spec.name, "gen_error")
                log(f"gen error {spec.name}: {e}")
                continue
            if case.nbytes() > CASE_BYTES_CAP or (budget is not None and boundary.case_bytes(case) > budget):
                stats.add(spec.name, "too_big")
                continue
            cur = {"lib": lib, "op": spec.name, "seed": cseed, "desc": case.describe()[:500], "oracle": case_oracle}
            _set_current(cur_path, cur, "eval")
            if oracle == "determinism":
                stats.add(spec.name, "cases")
                n += 1
                rec = _determinism_case(spec, case, tri, stats, log)
                if rec is not None:
                    with open(fpath, "a") as f:
                        f.write(json.dumps(rec, default=str) + "\n")
                continue
            try:
                res = evaluate(spec, case)
            except Exception:
                stats.add(spec.name, "eval_exception")
                log(f"eval exception {spec.name}: {traceback.format_exc()[-500:]}")
                continue
            n += 1
            stats.add(spec.name, "cases")
            if res.ref_error:
                stats.add(spec.name, "ref_error")
                if "check failed" in res.ref_error:
                    log(f"CHECK BUG {spec.name}: {res.ref_error}")
                continue
            if res.error:
                stats.add(spec.name, "gpu_error")
            if res.mismatches:
                stats.add(spec.name, "mismatch")
            c = candidate(res.mismatches) if not res.error else None
            if res.error or c is not None or any(m.kind in ("tie", "semantics") for m in res.mismatches):
                stats.add(spec.name, "candidates")
                _set_current(cur_path, cur, "triage")
                try:
                    rec = tri.run(spec, case, res)
                except ToolError:
                    raise
                except Exception:
                    log(f"triage exception {spec.name}: {traceback.format_exc()[-800:]}")
                    rec = None
                if rec is not None and rec["tier"] == "agree":
                    with open(os.path.join(outdir, f"agree{tag}.jsonl"), "a") as f:
                        f.write(json.dumps(rec, default=str) + "\n")
                    stats.add(spec.name, "agree")
                    rec = None
                if rec is not None:
                    finalize_fuzz_record(rec, seal_log, source="fuzz")
                    with open(fpath, "a") as f:
                        f.write(json.dumps(rec, default=str) + "\n")
                    stats.add(spec.name, rec["tier"])
                    kn = f" known: {rec['known']}" if rec.get("known") else ""
                    log(f"[{rec['tier'].upper()}{kn}] {rec['id']}: {rec['message'][:250]} ({rec['reason'][:150]})")
            tri.record_case(spec, case)
            if n % 50 == 0:
                gc.collect()
            if time.time() - last_prog > 20:
                last_prog = time.time()
                _write_progress(prog_path, lib, n, stats, t_end, tri)
    _write_progress(prog_path, lib, n, stats, t_end, tri)
    return stats, tri


DET_RUNS = 3


def nondeterminism(spec, case, k=DET_RUNS):
    """(output index, elements that differ, first differing flat index) between k GPU runs of
    `case`, compared bit for bit (NaN equals NaN whatever its payload), or None."""
    from .core import run_device
    runs = [run_device(spec, case, "gpu")[0] for _ in range(k)]
    for i, o in enumerate(runs[0]):
        a = np.ascontiguousarray(o)
        for r in runs[1:]:
            b = np.ascontiguousarray(r[i])
            if a.shape != b.shape:
                return i, int(a.size), 0
            if a.size == 0:
                continue
            if a.dtype.kind in "fc":
                av, bv = a.view(np.uint8).reshape(a.size, -1), b.view(np.uint8).reshape(b.size, -1)
                diff = (av != bv).any(axis=1) & ~(np.isnan(a) & np.isnan(b)).reshape(-1)
            else:
                diff = (a != b).reshape(-1)
            if diff.any():
                return i, int(diff.sum()), int(np.flatnonzero(diff)[0])
    return None


# backward passes PyTorch documents as nondeterministic (torch.use_deterministic_algorithms:
# embedding_bag, interpolate, grid_sample, avg / max_pool3d backward accumulate with atomics);
# 2.15 MPS runs of them differ bit for bit, measured
DET_DOCUMENTED = {("torch", n) for n in ("grad_embedding", "grad_embedding_bag", "grad_embedding_bag_psw",
                                          "grad_grid_sample", "grad_interpolate",
                                          "grad_avg_pool3d", "grad_max_pool3d")}


def _atomic(spec) -> bool:
    """Ops whose float results depend on the order of atomic updates (documented nondeterminism)."""
    from .metamorphic import W_ATOMIC, relations_for
    return (spec.lib, spec.name) in DET_DOCUMENTED or any(W_ATOMIC in r.why for r in relations_for(spec))


def _determinism_case(spec, case, tri, stats, log):
    """oracle 'determinism': a SUSPECT finding when DET_RUNS GPU runs of the case
    differ bit for bit. Never CONFIRMED here: a race needs the recorder (stage A / B)."""
    if _atomic(spec):
        stats.add(spec.name, "skipped_atomic")
        return None
    try:
        d = nondeterminism(spec, case)
    except Exception as e:  # noqa: BLE001  (GPU errors are the diff oracle's business)
        stats.add(spec.name, "gpu_error")
        log(f"determinism {spec.name}: {type(e).__name__}: {str(e)[:200]}")
        return None
    if d is None:
        return None
    k = (spec.lib, spec.name, case.dtype, "nondeterminism")   # the resume key of run()
    if k in tri.seen:
        tri.seen[k]["hits"] += 1
        return None
    out, nbad, first = d
    stats.add(spec.name, "suspect")
    rec = {"id": f"{spec.lib}-{spec.name}-{case.dtype}-nondeterminism-{case.seed:x}"[:120], "tier": "suspect",
           "kind": "nondeterminism", "lib": spec.lib, "op": spec.name, "dtype": case.dtype, "seed": case.seed,
           "case": case.describe()[:400], "mismatch": {"kind": "nondeterminism", "out": out, "n_bad": nbad,
                                                         "where": first},
           "message": f"{spec.lib}.{spec.name} ({case.dtype}): output {out} differs bit for bit between "
                      f"{DET_RUNS} GPU runs of the same inputs at {nbad} elements (first flat index {first})",
           "reason": "nondeterministic GPU output; SUSPECT until the recorder replays it (stage A / B)",
           "versions": versions(spec.lib), "hits": 1, "time": time.strftime("%Y-%m-%d %H:%M:%S")}
    tri.seen[k] = rec
    log(f"[SUSPECT] {rec['id']}: {rec['message'][:250]}")
    return rec


def _write_progress(path, lib, n, stats, t_end, tri):
    with open(path, "w") as f:
        json.dump({"lib": lib, "cases": n, "remaining_s": max(0, t_end - time.time()),
                   "stats": stats.d, "hits": {r["id"]: r["hits"] for r in tri.seen.values()},
                   "updated": time.strftime("%Y-%m-%d %H:%M:%S")}, f, indent=1, default=str)


def replay(lib, op, seed, dev="gpu", oracle="diff"):
    from .ops import registry
    spec = registry()[(lib, op)]
    case = make_case(spec, seed, lib, oracle)
    r = evaluate(spec, case, dev=dev, sentinel=(dev == "gpu"))
    c = candidate(r.mismatches)
    print(json.dumps({"error": r.error, "candidate": c.to_dict() if c else None}, default=str))


def known_dead(lib, op, seed, oracle, kind, version):
    """The id of the known bug that explains a worker that died (kind 'crash') or hung ('hang')
    on the case of (op, seed), or None. The signatures see the rebuilt case (each variant of a
    metamorphic case) and a mismatch of that kind without values."""
    from .metamorphic import meta_case
    from .tolerance import Mismatch
    from .triage import known_bug
    if oracle == "metamorphic":
        mc = meta_case(lib, op, seed)
        cases = [v.case for v in mc.variants] if mc else []
    else:
        cases = [make_case(registry()[(lib, op)], seed, lib, oracle)]
    kb = next((kb for kb in (known_bug(lib, op, c, Mismatch(kind), version) for c in cases) if kb), None)
    return kb.id if kb else None


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--ops", default="")
    ap.add_argument("--budget-seconds", type=float, default=600)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", default=None)
    ap.add_argument("--tag", default="")
    ap.add_argument("--replay", nargs=2, metavar=("OP", "SEED"))
    ap.add_argument("--dev", default="gpu")
    ap.add_argument("--known", choices=["crash", "hang"],
                    help="with --replay: print the known bug that explains a worker death of this kind on the case")
    ap.add_argument("--preview", action="store_true", help="allow preview oracles (e.g. boundary-rows) above SUSPECT")
    ap.add_argument("--max-gb", type=float, default=None, help="boundary oracle memory budget in GiB")
    ap.add_argument("--oracle", default="diff",
                    choices=["diff", "metamorphic", "boundary", "special", "determinism",
                             "views", "exhaustive", "call-order"],
                    help="diff: GPU vs float64 reference + CPU; metamorphic: GPU vs GPU relations; "
                         "boundary: diff on cases with a size pinned to a boundary value; "
                         "special: diff on cases with one NaN / inf / -0 / subnormal at a structural position; "
                         "determinism: the same case run 3 times on the GPU, compared bit for bit (SUSPECT)")
    a = ap.parse_args(argv)
    if a.replay and a.known:
        kid = known_dead(a.lib, a.replay[0], int(a.replay[1]), a.oracle, a.known, versions(a.lib).get(a.lib))
        print(json.dumps({"known": kid}))
        return
    if a.replay:
        if a.oracle == "metamorphic":
            from .metamorphic import replay as mreplay
            mreplay(a.lib, a.replay[0], int(a.replay[1]), a.dev)
        else:
            replay(a.lib, a.replay[0], int(a.replay[1]), a.dev, a.oracle)
        return
    ops = [o for o in a.ops.split(",") if o] or None
    if a.out is None:
        from airlean.paths import results
        a.out = str(results("fuzz"))
    os.makedirs(a.out, exist_ok=True)
    logf = open(os.path.join(a.out, f"log{a.tag}.txt"), "a")

    def log(s):
        line = time.strftime("%H:%M:%S ") + s
        print(line, flush=True)
        logf.write(line + "\n")
        logf.flush()
    try:
        if a.oracle == "metamorphic":
            from .metamorphic import run as mrun
            mrun(a.lib, ops, a.budget_seconds, a.seed, a.out, a.tag, log)
        else:
            run(a.lib, ops, a.budget_seconds, a.seed, a.out, a.tag, log, a.oracle, a.preview, a.max_gb)
    except ToolError as e:
        log(f"TOOL FAILURE: {e}")
        raise SystemExit(TOOL) from None


if __name__ == "__main__":
    main()
