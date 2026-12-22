"""Version differential (`airlean dev hunt diff OLD NEW`).

Replays one corpus of fuzz cases on two builds and reports what changed:
  load failure      the old build ran the case, the new one raises a library-internal error
                    (a kernel that no longer loads, a missing instantiation)
  value regression  the old build matched the float64 reference, the new one does not
  improved          the old build failed the case, the new one matches
  verdict change    any other difference (a different error class or mismatch kind, a process death)

The corpus: every fuzz op of the library with seeds 0..N-1 (the generator is deterministic for an
(op, seed)), plus the (op, seed) of each record of the findings files given. Each side runs in its
own venv, in a worker process that evaluates the cases one after the other; a worker that dies or
hangs is restarted after the case it was on, which is recorded as "died". A change that involves
a death, a hang, an unknown error or a GPU error the machine's state can cause is replayed on both
builds once the machine is idle; if the replay disagrees, the change is reported as flaky.

--bench PATTERN also runs the bench cases of the library whose id matches, on each build, and
compares their status and the fingerprints of their findings.

Every change is a lead for triage, not a finding. Results: out/results/hunt/diff-<old>-<new>.json
and the observation database.
"""
from __future__ import annotations

import argparse
import contextlib
import json
import os
import shutil
import signal
import subprocess
import time
from pathlib import Path

from airlean.errors import ToolError, UsageError
from airlean.hunt import builds as B
from airlean.hunt import gpu_lock, store, wait_idle
from airlean.paths import REPO, results

LOAD_FAILURE, VALUE_REGRESSION, IMPROVED, CHANGED, FLAKY = (
    "load failure", "value regression", "improved", "verdict change", "flaky")


def _key(c) -> str:
    return f"{c[0]}:{c[1]}:{c[2]}"


# --------------------------------------------------------------------------- the worker (in a build's venv)

def worker(spec_path: str, out_path: str) -> None:
    """Evaluate the cases of the spec not yet in `out_path` on the GPU, one JSON line each. The
    case being evaluated is in <out_path>.current, so a death can be attributed to it."""
    from airlean.fuzz.core import evaluate
    from airlean.fuzz.ops import registry
    from airlean.fuzz.runner import make_case
    from airlean.fuzz.triage import candidate, classify_gpu_error
    spec = json.loads(Path(spec_path).read_text())
    lib, reg = spec["lib"], registry()
    done = _read(Path(out_path))
    cur = Path(out_path + ".current")
    with open(out_path, "a") as out:
        for c in spec["cases"]:
            if _key(c) in done:
                continue
            tmp_cur = Path(out_path + ".current.tmp")
            tmp_cur.write_text(json.dumps(c))
            os.replace(tmp_cur, cur)
            rec = {"key": _key(c), "op": c[0], "seed": c[1], "oracle": c[2]}
            try:
                s = reg[(lib, c[0])]
                case = make_case(s, c[1], lib, c[2])
                r = evaluate(s, case, dev="gpu", sentinel=True)
                m = candidate(r.mismatches)
                rec.update(dtype=case.dtype, error=r.error, ref_error=r.ref_error, kind=m.kind if m else "",
                           cls=classify_gpu_error(r.error)[0] if r.error else "")
            except Exception as e:  # noqa: BLE001 - the case could not be built: no verdict
                rec.update(error=f"{type(e).__name__}: {e}"[:300], cls="tool")
            out.write(json.dumps(rec, default=str) + "\n")
            out.flush()
    cur.unlink(missing_ok=True)


# --------------------------------------------------------------------------- the supervisor

def corpus(lib: str, ops=None, seeds: int = 2, findings=()) -> list:
    from airlean.fuzz.runner import select
    specs = select(lib, ops)
    if ops and not specs:
        raise UsageError(f"no {lib} fuzz op matches {', '.join(ops)}")
    cases = [[s.name, seed, "diff"] for s in specs for seed in range(seeds)]
    for f in findings:
        for line in Path(f).read_text().splitlines():
            r = json.loads(line) if line.strip() else {}
            if r.get("lib") == lib and r.get("op") and r.get("original_seed") is not None:
                c = [r["op"], int(r["original_seed"]), r.get("oracle", "diff")]
                if c not in cases:
                    cases.append(c)
    return cases


def replay(venv: Path, lib: str, cases: list, out: Path, case_timeout: float = 300.0) -> dict:
    """{case key: record} of `cases` run in `venv`, resuming from `out` (JSONL)."""
    from airlean.fuzz.driver import child_env
    spec = out.with_suffix(".spec.json")
    spec.write_text(json.dumps({"lib": lib, "cases": cases}))
    log = out.with_suffix(".log")
    while True:
        done = _read(out)
        if all(_key(c) in done for c in cases):
            return done
        with open(log, "a") as lf:
            p = subprocess.Popen([str(venv / "bin" / "python"), "-m", "airlean.hunt.diff", "--worker", str(spec),
                                  str(out)], cwd=str(REPO), env=child_env(), stdout=lf, stderr=subprocess.STDOUT,
                                 start_new_session=True)
            last, size, hung = time.time(), -1, False
            while p.poll() is None:
                s = out.stat().st_size if out.exists() else 0
                if s != size:
                    last, size = time.time(), s
                elif time.time() - last > case_timeout:
                    with contextlib.suppress(ProcessLookupError, PermissionError):
                        os.killpg(p.pid, signal.SIGKILL)
                    p.wait()
                    hung = True
                time.sleep(0.5)
        cur = Path(str(out) + ".current")
        c = None
        if cur.exists():
            try:
                c = json.loads(cur.read_text())
            except ValueError:
                c = None
        if p.returncode == 0 or c is None or _key(c) in _read(out):
            if not all(_key(x) in _read(out) for x in cases):
                raise ToolError(f"the replay worker in {venv} stopped (exit {p.returncode}); see {log}")
            continue
        how = f"hang (no result in {case_timeout:g} s)" if hung else f"died (exit {p.returncode})"
        needs_nl = False
        if out.exists() and out.stat().st_size > 0:
            with open(out, "rb") as rf:
                rf.seek(-1, os.SEEK_END)
                needs_nl = rf.read(1) != b"\n"
        with open(out, "a") as f:
            if needs_nl:
                f.write("\n")           # end a line cut by the death
            f.write(json.dumps({"key": _key(c), "op": c[0], "seed": c[1], "oracle": c[2], "error": how,
                                "cls": "died"}) + "\n")
        cur.unlink(missing_ok=True)


def _read(out: Path) -> dict:
    if not out.exists():
        return {}
    recs = {}
    for line in out.read_text().splitlines():
        try:
            r = json.loads(line)
        except ValueError:
            continue                     # a line cut by a kill
        recs[r["key"]] = r
    return recs


def verdict(r: dict) -> str:
    if r.get("cls") == "tool":
        return "no case"
    if r.get("ref_error"):
        return "no reference"
    if r.get("cls") == "died":
        return r["error"]
    if r.get("error"):
        return f"error ({r['cls']})"
    return f"mismatch ({r['kind']})" if r.get("kind") else "ok"


def classify(old: dict, new: dict) -> str | None:
    """The kind of change from `old` to `new`, or None (same verdict, or nothing to compare)."""
    vo, vn = verdict(old), verdict(new)
    if vo == vn:
        return None
    if new.get("cls") == "died" and old.get("cls") != "died":
        return CHANGED
    if old.get("cls") == "died" and new.get("cls") != "died":
        return IMPROVED if vn == "ok" else CHANGED
    if {vo, vn} & {"no case", "no reference"}:
        return None
    if new.get("cls") == "internal" and (vo == "ok" or vo.startswith("mismatch")):
        return LOAD_FAILURE
    if vo == "ok" and vn.startswith("mismatch"):
        return VALUE_REGRESSION
    if vn == "ok":
        return IMPROVED
    return CHANGED


def _shaky(r: dict) -> bool:
    from airlean.hunt.verify import ENV_MARKERS
    text = (r.get("error") or "").lower()
    return r.get("cls") in ("died", "unknown") or any(m in text for m in ENV_MARKERS)


def resolve(arg: str) -> tuple:
    """(name, venv/build folder, library or None) of a hunt build id, a bench venv key,
    a Python venv folder, or a native ggml build directory."""
    b = B.find(arg)
    if b:
        if not B.intact(b):
            raise ToolError(f"build {b['id']} changed since it was fetched; delete it")
        return b["id"], B.venv(b), b["lib"]
    from airlean.dev import bench
    if arg in bench.VENVS and arg != "ggml":
        return arg, Path(bench.VENVS[arg]).parent.parent, bench.LIBVER[arg].split()[0]
    p = Path(arg)
    if (p / "bin" / "python").exists():
        return p.name, p, None
    if (p / "bin" / "test-backend-ops").exists() or (p / "bin" / "llama-completion").exists():
        return p.name, p, "ggml"
    if (p / "test-backend-ops").exists() or (p / "llama-completion").exists():
        return p.name, p, "ggml"
    raise UsageError(f"{arg}: not a hunt build (`airlean dev hunt list`), a bench venv name, a venv folder, or a ggml build")


def _bench_fp(lib: str, f: dict) -> str:
    """Fingerprint of a bench finding: a fuzz record (it names an op) or an analysis finding."""
    if f.get("op"):
        return store.fuzz_fingerprint(lib, {"op": f["op"], "dtype": f.get("dtype"), "known": f.get("known"),
                                            "kind": f.get("category") or f.get("kind")})
    return store.finding_fingerprints(lib, f)[0]


def _bench(lib: str, pattern: str, venvs: dict, timeout: float) -> dict:
    """{case id: {side: (status, sorted fine fingerprints)}} of the bench cases of `lib` matching
    `pattern`, each run with the side's interpreter in place of its own."""
    from airlean.dev import bench
    cases = [c for c in bench.select_cases(bench.registry(), pattern)
             if c.venv and bench.LIBVER.get(c.venv, "").startswith(lib)]
    out = {}
    for c in cases:
        out[c.id] = {}
        for side, v in venvs.items():
            saved = bench.VENVS[c.venv]
            bench.VENVS[c.venv] = str(v / "bin" / "python")
            try:
                r = bench.execute(c, timeout=timeout, workers=2)
            finally:
                bench.VENVS[c.venv] = saved
            out[c.id][side] = (r.status, sorted({_bench_fp(lib, f) for f in r.findings}))
    return out


TARGET_HARNESSES = ("inductor", "mlx_jit", "tinygrad", "ggml")


def _run_target_side(target: str, build_path: Path, out_dir: Path, *, only: str = "",
                     chunks: int = 1, timeout: float = 300.0) -> dict[str, dict]:
    """Run a target harness on one build and return {case_id: record}."""
    out_dir.mkdir(parents=True, exist_ok=True)
    if target == "ggml":
        from airlean.targets import ggml as ggml_t
        bin_dir = build_path / "bin" if (build_path / "bin").is_dir() else build_path
        tbo = bin_dir / "test-backend-ops"
        if not tbo.is_file():
            raise ToolError(f"ggml target diff needs test-backend-ops in {bin_dir}")
        runs = [n.strip() for n in only.split(",") if n.strip()] if only else ["tbo_mul_mat", "tbo_norm"]
        recs: dict[str, dict] = {}
        for rname in runs:
            if rname not in ggml_t.TBO_RUNS:
                raise UsageError(f"unknown ggml test-backend-ops run {rname!r}")
            ops, params = ggml_t.TBO_RUNS[rname]
            argv = [str(tbo), "test", "-b", "MTL0", "-o", ops] + (["-p", params] if params else [])
            try:
                p = subprocess.run(argv, capture_output=True, text=True, timeout=timeout)
            except subprocess.TimeoutExpired:
                recs[rname] = {"key": rname, "kind": "", "cls": "died",
                               "error": f"hang (no result in {timeout:g} s)"}
                continue
            fails = ggml_t.tbo_failures(p.stdout)
            if p.returncode == 0 and not fails:
                recs[rname] = {"key": rname, "kind": "", "cls": "", "error": None}
            elif fails:
                recs[rname] = {"key": rname, "kind": "value", "cls": "", "error": None,
                               "detail": "; ".join(fails[:3])[:300]}
            elif p.returncode < 0:
                recs[rname] = {"key": rname, "kind": "", "cls": "died",
                               "error": f"died (exit {p.returncode})"}
            else:
                recs[rname] = {"key": rname, "kind": "", "cls": "internal",
                               "error": (p.stderr or p.stdout or f"exit {p.returncode}")[-300:]}
        return recs

    from airlean.targets import driver as target_driver
    if target not in target_driver.MODULES:
        raise UsageError(f"unknown target harness {target!r} (expected one of {', '.join(TARGET_HARNESSES)})")
    py = str(build_path / "bin" / "python")
    recs = {}
    for i in range(max(1, chunks)):
        try:
            r = target_driver.record_chunk(
                target_driver.MODULES[target],
                py,
                out_dir,
                i,
                max(1, chunks),
                only,
                4 << 20,
                timeout,
                functional_only=True,
            )
        except subprocess.TimeoutExpired:
            r = {"chunk": i, "program_ok": False, "rc": -999,
                 "error": f"hang (no result in {timeout:g} s)"}
        func_path = target_driver.chunk_paths(out_dir, i)["func"]
        if func_path.is_file():
            for line in func_path.read_text(encoding="utf-8").splitlines():
                if not line.strip():
                    continue
                row = json.loads(line)
                cid = row.get("id") or row.get("case") or f"chunk{i}:{len(recs)}"
                st = row.get("status", "")
                if st == "ok":
                    recs[cid] = {"key": cid, "kind": "", "cls": "", "error": None}
                elif st == "skip":
                    recs[cid] = {"key": cid, "kind": "", "cls": "tool", "error": "skip"}
                elif st == "mismatch":
                    recs[cid] = {"key": cid, "kind": "value", "cls": "", "error": None}
                elif st == "tie":
                    recs[cid] = {"key": cid, "kind": "tie", "cls": "", "error": None}
                elif st == "gpu_worse":
                    recs[cid] = {"key": cid, "kind": "gpu_worse", "cls": "", "error": None}
                else:
                    recs[cid] = {"key": cid, "kind": "", "cls": "internal",
                                 "error": str(row.get("detail") or row.get("error") or st)[:300]}
        if not r.get("program_ok", True) or "error" in r:
            err = r.get("error") or f"died (exit {r.get('rc')})"
            recs[f"chunk{i}"] = {"key": f"chunk{i}", "kind": "", "cls": "died",
                                 "error": str(err)[:300]}
    return recs


def diff_target(target: str, old_arg: str, new_arg: str, *, only: str = "", chunks: int = 1,
                case_timeout: float = 300.0, db=None, runner=None) -> int:
    """Compare two builds using a target harness (`inductor`, `mlx_jit`, `tinygrad`, `ggml`)."""
    if target not in TARGET_HARNESSES:
        raise UsageError(f"unknown target harness {target!r} (expected one of {', '.join(TARGET_HARNESSES)})")
    (on, ov, ol), (nn, nv, nl) = resolve(old_arg), resolve(new_arg)
    lib = ol or nl or ("ggml" if target == "ggml" else "mlx" if target == "mlx_jit"
                       else "torch" if target == "inductor" else "tinygrad")
    work = results("hunt", f"target-diff-{target}-{on}-{nn}")
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    run_side = runner or _run_target_side
    with gpu_lock():
        old = run_side(target, ov, work / "old", only=only, chunks=chunks, timeout=case_timeout)
        new = run_side(target, nv, work / "new", only=only, chunks=chunks, timeout=case_timeout)
    keys = sorted(set(old) | set(new))
    changes = {}
    for k in keys:
        ro = old.get(k, {"cls": "tool", "error": "missing"})
        rn = new.get(k, {"cls": "tool", "error": "missing"})
        kind = classify(ro, rn)
        if kind:
            changes[k] = {
                "kind": kind,
                "old": verdict(ro),
                "new": verdict(rn),
                "errors": [(ro.get("error") or "")[:300], (rn.get("error") or "")[:300]],
            }
    con = store.connect(db)
    for b in (B.find(old_arg), B.find(new_arg)):
        if b:
            store.add_build(con, b)
    run = store.start_run(con, "target-diff", {"target": target, "old": on, "new": nn, "lib": lib,
                                               "cases": len(keys), "only": only})
    for k, ch in changes.items():
        store.observe(con, run, nn, f"{target}:{k}", ch["kind"], f"{on}: {ch['old']} -> {nn}: {ch['new']}", "")
    rep_path = work.parent / f"target-diff-{target}-{on}-{nn}.json"
    rep_path.write_text(json.dumps({
        "target": target, "old": on, "new": nn, "lib": lib, "cases": len(keys), "changes": changes,
    }, indent=1))
    shutil.rmtree(work, ignore_errors=True)
    counts: dict[str, int] = {}
    for ch in changes.values():
        counts[ch["kind"]] = counts.get(ch["kind"], 0) + 1
    print(f"target {target}: {len(keys)} cases: "
          + (", ".join(f"{n} {k}" for k, n in sorted(counts.items())) or "no changes"))
    for k, ch in sorted(changes.items(), key=lambda x: (x[1]["kind"], x[0])):
        print(f"  {ch['kind']:16s} {k:40s} {ch['old']} -> {ch['new']}")
    print(f"report: {rep_path}; every change is a lead for triage, not a finding")
    return 0


def diff(old_arg: str, new_arg: str, lib: str | None = None, ops=None, seeds: int = 2, findings=(),
         bench_pattern: str = "", case_timeout: float = 300.0, idle_timeout: float = 3600.0, db=None,
         *, target: str = "", only: str = "", chunks: int = 1) -> int:
    if target:
        return diff_target(target, old_arg, new_arg, only=only, chunks=chunks,
                           case_timeout=case_timeout, db=db)
    (on, ov, ol), (nn, nv, nl) = resolve(old_arg), resolve(new_arg)
    libs = {x for x in (lib, ol, nl) if x}
    if len(libs) != 1:
        raise UsageError(f"hunt diff: name the library with --lib (found {sorted(libs) or 'none'})")
    (lib,) = libs
    cases = corpus(lib, ops, seeds, findings)
    work = results("hunt", f"diff-{on}-{nn}")       # worker files, deleted when the diff is done
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    print(f"{len(cases)} {lib} cases on {on} and {nn}", flush=True)
    with gpu_lock():
        old = replay(ov, lib, cases, work / "old.jsonl", case_timeout)
        new = replay(nv, lib, cases, work / "new.jsonl", case_timeout)
    changes = {}
    for c in cases:
        k = _key(c)
        kind = classify(old[k], new[k])
        if kind:
            changes[k] = {"kind": kind, "old": verdict(old[k]), "new": verdict(new[k]),
                          "errors": [(old[k].get("error") or "")[:300], (new[k].get("error") or "")[:300]]}
    shaky = [k for k in changes if _shaky(old[k]) or _shaky(new[k])]
    if shaky:
        load = wait_idle(idle_timeout)
        again = [c for c in cases if _key(c) in shaky]
        if load is None:
            for k in shaky:
                changes[k]["note"] = "not repeated: the machine never became idle"
        else:
            with gpu_lock():
                o2 = replay(ov, lib, again, work / "old-idle.jsonl", case_timeout)
                n2 = replay(nv, lib, again, work / "new-idle.jsonl", case_timeout)
            for k in shaky:
                same = verdict(o2[k]) == changes[k]["old"] and verdict(n2[k]) == changes[k]["new"]
                changes[k]["note"] = "repeated on an idle machine" if same else (
                    f"idle replay: {verdict(o2[k])} -> {verdict(n2[k])}")
                if not same:
                    changes[k]["kind"] = FLAKY
    bench_rows = _bench(lib, bench_pattern, {"old": ov, "new": nv}, case_timeout * 4) if bench_pattern else {}
    for cid, sides in bench_rows.items():
        if sides["old"] != sides["new"]:
            changes[f"bench:{cid}"] = {"kind": CHANGED, "old": sides["old"][0], "new": sides["new"][0],
                                       "note": "findings differ" if sides["old"][0] == sides["new"][0] else ""}
    con = store.connect(db)
    for b in (B.find(old_arg), B.find(new_arg)):
        if b:
            store.add_build(con, b)
    run = store.start_run(con, "diff", {"old": on, "new": nn, "lib": lib, "cases": len(cases),
                                        "bench": bench_pattern, "ops": ops, "seeds": seeds})
    for k, ch in changes.items():
        fp = store.fuzz_fingerprint(lib, new[k]) if k in new else ""
        store.observe(con, run, nn, f"{lib}:{k}", ch["kind"], f"{on}: {ch['old']} -> {nn}: {ch['new']}"
                      + (f" ({ch['note']})" if ch.get("note") else ""), fp)
    report = {"old": on, "new": nn, "lib": lib, "cases": len(cases), "changes": changes,
              "bench": {k: {s: list(v) for s, v in sides.items()} for k, sides in bench_rows.items()}}
    (work.parent / f"diff-{on}-{nn}.json").write_text(json.dumps(report, indent=1))
    shutil.rmtree(work, ignore_errors=True)
    counts = {}
    for ch in changes.values():
        counts[ch["kind"]] = counts.get(ch["kind"], 0) + 1
    print(f"{len(cases)} cases, {len(bench_rows)} bench cases: "
          + (", ".join(f"{n} {k}" for k, n in sorted(counts.items())) or "no changes"))
    for k, ch in sorted(changes.items(), key=lambda x: (x[1]["kind"], x[0])):
        print(f"  {ch['kind']:16s} {k:40s} {ch['old']} -> {ch['new']}" + (f"  ({ch['note']})" if ch.get("note") else ""))
    print(f"report: {work.parent / f'diff-{on}-{nn}.json'}; every change is a lead for triage, not a finding")
    return 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--worker", nargs=2, metavar=("SPEC", "OUT"), required=True)
    worker(*ap.parse_args().worker)
