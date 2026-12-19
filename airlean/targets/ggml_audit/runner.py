"""Build the audit harness against a llama.cpp checkout + build, run the cases (crash-isolated,
at most `workers` harness processes at a time), classify, deduplicate, confirm and label.

    python -m airlean.targets.ggml audit --src <llama.cpp checkout> --build <build dir> \
        [--ops MUL_MAT,SUM] [--families boundary,...] [--max-cases N] [--workers 2] \
        [--debug-layer sample|all|none] [--no-confirm] [--out f.jsonl] [--work DIR] [--list]

One harness process runs many cases; when a case crashes or aborts the process dies, the case is
recorded with the phase it died in, and a new process continues after it. Every reported
finding carries a standalone repro command (`<harness> one '<spec>'`); with confirmation on
(the default) the representative case of every finding group is re-run on its own and must give
the same outcome kind again.

Exit status: 2 for an unknown op or family name, 1 when a finding is confirmed (or
not re-run), 4 when the checkout, the build, the compiler, the harness or Metal is missing, 3 when
no case ran on Metal, else 0.
"""
from __future__ import annotations

import argparse
import json
import os
import queue
import shlex
import subprocess
import sys
import threading
import time
from collections import Counter
from pathlib import Path

from airlean.lean import observed

from ...errors import FINDINGS, OK, TOOL, UNTRUSTED, ToolError, UsageError, check_names
from . import cases as C
from .classify import (
    REPORTED,
    ROWSET_OPS,
    Record,
    classify,
    cpu_reference_wrong,
    dedupe,
    parse_generic_tolerances,
    parse_stream,
    tolerance,
)
from .known import KNOWN, KNOWN_IDS, label

HERE = Path(__file__).resolve().parent
HARNESS_SRC = HERE / "harness.cpp"
LIBS = ("ggml", "ggml-base", "ggml-cpu")


def find_libdir(build: Path) -> Path:
    for d in (build / "bin", build / "ggml" / "src", build, build / "lib"):
        if (d / "libggml-base.dylib").exists() and (d / "libggml.dylib").exists():
            return d
    raise FileNotFoundError(f"no libggml / libggml-base dylibs under {build} (bin/, ggml/src/)")


def build_harness(src: Path, build: Path, out: Path) -> tuple:
    """Compile harness.cpp against the checkout's headers and the build's dylibs (rpath set).
    Returns (binary, the build command as a string)."""
    libdir = find_libdir(build)
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["clang++", "-O1", "-std=c++17", "-I", str(src / "ggml" / "include"), "-o", str(out),
           str(HARNESS_SRC), f"-L{libdir}"] + [f"-l{x}" for x in LIBS] + [f"-Wl,-rpath,{libdir}"]
    if not out.exists() or out.stat().st_mtime < HARNESS_SRC.stat().st_mtime:
        subprocess.run(cmd, check=True)
    return out, " ".join(shlex.quote(x) for x in cmd)


def repro_command(harness: Path, spec: str, debug_layer: bool = False) -> str:
    env = "MTL_DEBUG_LAYER=1 " if debug_layer else ""
    return f"{env}{shlex.quote(str(harness))} one {shlex.quote(spec)}"


# ------------------------------------------------------------------ running

def _run_range(harness: Path, cases_file: Path, a: int, b: int, env: dict, case_timeout: float,
               debug_layer: bool, log) -> list:
    """Run cases [a, b) of cases_file, restarting after every death; one Record per case reached."""
    recs = []
    start = a
    init_failures = 0
    while start < b:
        p = subprocess.Popen([str(harness), "run", str(cases_file), str(start), str(b)], stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, errors="replace", env=env, bufsize=1)
        lines: queue.Queue = queue.Queue()

        def pump():
            for ln in p.stdout:
                lines.put(ln)
            lines.put(None)

        th = threading.Thread(target=pump, daemon=True)
        th.start()
        buf, timed_out = [], False
        last = time.time()
        while True:
            try:
                ln = lines.get(timeout=5)
            except queue.Empty:
                if time.time() - last > case_timeout:
                    timed_out = True
                    p.kill()
                    break
                continue
            if ln is None:
                break
            buf.append(ln)
            if ln.startswith("BEGIN "):
                last = time.time()
        p.wait()
        th.join(timeout=10)
        if log:
            log.write("".join(buf))
        if any(ln.startswith("NO_METAL") for ln in buf):
            raise ToolError("the audit harness found no Metal device (MTL0)")
        got = parse_stream(buf, debug_layer=debug_layer)
        if not got:
            if any(ln.startswith("SPEC_ERROR") for ln in buf):   # this ggml cannot build the spec
                recs.append(Record(start, "", returncode=p.returncode, debug_layer=debug_layer))
                start += 1
                continue
            init_failures += 1
            if init_failures >= 2:     # it printed nothing twice: the harness itself cannot run
                raise ToolError(f"the audit harness did not start (exit {p.returncode}): "
                                f"{''.join(buf)[-400:].strip()}")
            continue
        init_failures = 0
        recs += got
        tail = got[-1]
        done = any(ln.startswith("DONE") for ln in buf[-3:])
        if done and tail.result is not None:
            break
        if tail.result is None:
            tail.returncode = p.returncode
            tail.timed_out = timed_out
        start = tail.index + 1
    return recs


def run_cases(harness: Path, specs: list, work: Path, name: str, workers: int = 2, chunk: int = 150,
              case_timeout: float = 300.0, debug_layer: bool = False) -> list:
    """Records for the specs (in order), run by at most `workers` harness processes."""
    work.mkdir(parents=True, exist_ok=True)
    cases_file = work / f"{name}.cases.txt"
    cases_file.write_text("\n".join(specs) + "\n")
    env = dict(os.environ)
    env.pop("MTL_DEBUG_LAYER", None)
    if debug_layer:
        env["MTL_DEBUG_LAYER"] = "1"
    jobs: queue.Queue = queue.Queue()
    for a in range(0, len(specs), chunk):
        jobs.put((a, min(a + chunk, len(specs))))
    results, lock, failures = [], threading.Lock(), []
    logf = open(work / f"{name}.log", "w")

    def worker():
        while not failures:
            try:
                a, b = jobs.get_nowait()
            except queue.Empty:
                return
            try:
                recs = _run_range(harness, cases_file, a, b, env, case_timeout, debug_layer, None)
            except Exception as e:  # noqa: BLE001 - re-raised by run_cases
                failures.append(e)
                return
            with lock:
                results.extend(recs)
                logf.write(f"chunk {a}-{b}: {len(recs)} records\n")
                logf.flush()
                done = len({r.index for r in results})
                print(f"  [{name}] {done}/{len(specs)} cases", file=sys.stderr, flush=True)

    ths = [threading.Thread(target=worker) for _ in range(max(1, min(workers, 2)))]
    for t in ths:
        t.start()
    for t in ths:
        t.join()
    logf.close()
    if failures:
        raise failures[0]
    byidx = {}
    for r in results:
        if r.spec == "" and 0 <= r.index < len(specs):
            r.spec = specs[r.index]
        byidx.setdefault(r.index, r)
    # exactly one record per spec, in order (a case never reached gets an empty record: no-result)
    return [byidx.get(i) or Record(i, specs[i], debug_layer=debug_layer) for i in range(len(specs))]


def run_one(harness: Path, spec: str, debug_layer: bool = False, timeout: float = 600.0) -> Record:
    env = dict(os.environ)
    env.pop("MTL_DEBUG_LAYER", None)
    if debug_layer:
        env["MTL_DEBUG_LAYER"] = "1"
    try:
        p = subprocess.run([str(harness), "one", spec], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, errors="replace", env=env, timeout=timeout)
        recs = parse_stream(p.stdout.splitlines(), debug_layer=debug_layer)
        rec = recs[0] if recs else Record(0, spec, debug_layer=debug_layer)
        if rec.result is None:
            rec.returncode = p.returncode
        return rec
    except subprocess.TimeoutExpired:
        return Record(0, spec, timed_out=True, debug_layer=debug_layer)


# ------------------------------------------------------------------ the audit

def debug_layer_sample(cases: list, outcomes: list, mode: str) -> list:
    """Cases to re-run under MTL_DEBUG_LAYER=1: every ok case ('all') or one ok case per
    (op, first param, src types, layout class) ('sample')."""
    if mode == "none":
        return []
    picked, seen = [], set()
    for c, o in zip(cases, outcomes):
        if o.kind != "ok":
            continue
        key = (c.op, c.params[:1], tuple(s.type if s else "-" for s in c.srcs), c.layout_class())
        if mode == "sample" and key in seen:
            continue
        seen.add(key)
        picked.append(c)
    return picked


def check_cpu_reference(harness: Path, cases: list, outcomes: list, generic) -> list:
    """Cross-check the CPU reference of 'wrong' outcomes whose op is reshape-invariant against
    the same case on 1-D inputs; outcomes where the CPU is the inconsistent side are turned into
    'cpu-inconsistent' (not reported). Returns their specs (CPU backend suspects)."""
    suspects, sib_cache = [], {}
    for i, (c, o) in enumerate(zip(cases, outcomes)):
        if o.kind != "wrong":
            continue
        sib = C.flat_sibling(c)
        if sib is None:
            continue
        key = sib.spec()
        if key not in sib_cache:
            sib_cache[key] = classify(run_one(harness, key), sib, generic)
        so = sib_cache[key]
        if cpu_reference_wrong(o, so):
            o.kind = "cpu-inconsistent"
            o.detail = (f"cpu-inconsistent, not reported: the CPU result changes when the inputs are "
                        f"reshaped to 1-D ({key}) and Metal equals the 1-D CPU result (CPU reference wrong)")
            suspects.append({"spec": c.spec(), "flat": key, "cpu_stat": o.metrics.get("cpu_stat"),
                             "mtl_stat": o.metrics.get("mtl_stat"), "flat_cpu_stat": so.metrics.get("cpu_stat")})
    return suspects


def _observations(case, generic, rec, rep, again, control) -> dict:
    """What a confirmed finding rests on (airlean/lean/observed.py, path "ggml"): the harness records of
    the representative case, its re-run and, for a large-offset case, its control below 2^31.
    Lean reads the locations and whether the case is a large-offset one from the records."""
    tol, rowset = tolerance(case, generic), case.op in ROWSET_OPS
    obs = {"main": observed.ggml_obs(rec, tol, rowset), "kind": rep.kind,
           "again": observed.ggml_obs(again, tol, rowset), "control": None}
    if control is not None:
        ctl = C.control_of(case)
        obs["control"] = observed.ggml_obs(control, tolerance(ctl, generic), ctl.op in ROWSET_OPS)
    return obs


def select(cases: list, max_cases: int) -> list:
    """At most max_cases cases, spread evenly over the list (keeps every family represented)."""
    if not max_cases or len(cases) <= max_cases:
        return cases
    step = len(cases) / max_cases
    return [cases[int(i * step)] for i in range(max_cases)]


def audit(src: Path, build: Path, work: Path, ops=None, families=None, max_cases: int = 0, workers: int = 2,
          debug_layer: str = "sample", confirm: bool = True, case_timeout: float = 300.0,
          out: Path | None = None, log=print) -> dict:
    t0 = time.time()
    bounds = C.bounds_from_checkout(src)
    tbo = src / "tests" / "test-backend-ops.cpp"
    generic = parse_generic_tolerances(tbo.read_text(errors="replace")) if tbo.exists() else {}
    generic = generic or None
    allc = C.generate(bounds, ops=ops, families=families, gaps=C.predicates_from_checkout(src))
    skipped = []
    keep = []
    for c in allc:
        if C.within_budget(c):
            keep.append(c)
        else:
            skipped.append({"spec": c.spec(), "why": "over the memory budget"})
    skipped += [{"bound": f"{b.file}:{b.line} {b.expr}", "why": why} for b, why in C.bound_gaps(bounds)]
    cases = select(keep, max_cases)
    if any(c.family == "large-offset" and C.resident_bytes(c) > (1 << 30) for c in cases):
        workers = 1                       # dense large-offset cases hold up to ~5.5 GB each
    harness, build_cmd = build_harness(src, build, work / "harness")
    log(f"harness: {harness}\n  build: {build_cmd}")
    log(f"{len(cases)} cases ({len(allc)} generated, {len(bounds)} assert bounds derived), workers={workers}")
    recs = run_cases(harness, [c.spec() for c in cases], work, "main", workers=workers, case_timeout=case_timeout)
    outcomes = [classify(r, c, generic) for r, c in zip(recs, cases)]
    cpu_ref_bugs = check_cpu_reference(harness, cases, outcomes, generic)
    dl_cases = debug_layer_sample(cases, outcomes, debug_layer)
    dl_outcomes, dl_recs = [], []
    if dl_cases:
        log(f"debug-layer pass (MTL_DEBUG_LAYER=1): {len(dl_cases)} cases")
        dl_recs = run_cases(harness, [c.spec() for c in dl_cases], work, "debug", workers=workers,
                            case_timeout=case_timeout, debug_layer=True)
        for r, c in zip(dl_recs, dl_cases):
            o = classify(r, c, generic)
            # the plain run already judged the values; the debug layer adds API-validation deaths
            if o.kind in ("crash", "abort", "compute-error"):
                dl_outcomes.append(o)
    rec_of = {(r.index, r.debug_layer): r for r in recs + dl_recs}
    logs_of = {k: " ".join(r.logs) for k, r in rec_of.items()}
    groups = dedupe(outcomes + dl_outcomes)
    findings = []
    for key, members in groups:
        rep = members[0]
        case = C.parse_spec(rep.spec)
        k = label(rep, case, logs_of.get((rep.index, rep.debug_layer), ""))
        f = {"type": "finding", "op": key[0], "kind": rep.kind, "location": rep.location,
             "layout_class": key[2], "debug_layer": rep.debug_layer, "cases": len(members),
             "cpu_consistent": rep.cpu_consistent,
             "detail": rep.detail, "spec": rep.spec, "repro": repro_command(harness, rep.spec, rep.debug_layer),
             "known": k.id if k else None, "known_title": k.title if k else None,
             "examples": [m.spec for m in members[:5]]}
        rr = cr = None
        if confirm:
            rr = run_one(harness, rep.spec, rep.debug_layer, timeout=max(case_timeout, 600))
            ro = classify(rr, case, generic)
            f["confirmed"] = ro.kind == rep.kind and (ro.location == rep.location or rep.kind == "crash")
            f["confirm_kind"] = ro.kind
            if ro.kind == "wrong":
                f["confirm_detail"] = ro.detail
        if C.is_large_offset_trigger(case):
            # a large-offset finding counts only if the same case below 2^31 is correct
            ctl = C.control_of(case)
            cr = run_one(harness, ctl.spec(), rep.debug_layer, timeout=max(case_timeout, 600))
            co = classify(cr, ctl, generic)
            f["control_spec"] = ctl.spec()
            f["control_kind"] = co.kind
            if co.kind != "ok":
                f["confirmed"] = False
                f["detail"] = f"control below 2^31 is not ok ({co.kind}): not a large-offset bug; " + f["detail"]
        if f.get("confirmed"):      # Lean decides it
            ok, f["lean"] = observed.decide("ggml", _observations(case, generic, rec_of[(rep.index, rep.debug_layer)],
                                                                  rep, rr, cr))
            if not ok:
                f["confirmed"] = None
        findings.append(f)
    counts = Counter(o.kind for o in outcomes)
    summary = {"type": "summary", "src": str(src), "build": str(build), "harness": str(harness),
               "harness_build": build_cmd, "cases": len(cases), "generated": len(allc), "counts": dict(counts),
               "debug_layer_cases": len(dl_cases), "debug_layer_counts": dict(Counter(o.kind for o in dl_outcomes)),
               "findings": len(findings), "known_found": sorted({f["known"] for f in findings if f["known"]}),
               "known_missing": known_missing(findings, cases),
               "new": sum(1 for f in findings if not f["known"]),
               "cpu_reference_suspects": cpu_ref_bugs,
               "skipped": skipped, "bounds": [f"{b.file}:{b.line} {b.var} <= {b.limit} ({b.op})" for b in bounds],
               "secs": round(time.time() - t0, 1)}
    if out:
        out.parent.mkdir(parents=True, exist_ok=True)
        with open(out, "w") as fh:
            for o in outcomes + dl_outcomes:
                if o.reported or o.kind in ("cpu-inconsistent", "cpu-failure", "alloc-failure", "killed",
                                            "timeout", "invalid", "no-result"):
                    fh.write(json.dumps({"type": "case", "index": o.index, "spec": o.spec, "kind": o.kind,
                                         "location": o.location, "detail": o.detail, "debug_layer": o.debug_layer,
                                         "cpu_consistent": o.cpu_consistent,
                                         "metrics": o.metrics}, default=str) + "\n")
            for f in findings:
                fh.write(json.dumps(f, default=str) + "\n")
            fh.write(json.dumps(summary, default=str) + "\n")
    return {"summary": summary, "findings": findings, "outcomes": outcomes, "debug_outcomes": dl_outcomes}


def known_missing(findings: list, cases: list) -> list:
    """Known bugs that a case that ran can show (op and case predicate of the signature) and no
    finding rediscovered (the others were not tested)."""
    found = {f["known"] for f in findings}
    return [i for i in KNOWN_IDS
            if i not in found and any(k.id == i and k.could_match(c) for k in KNOWN for c in cases)]


def _cpu_also_wrong(f: dict) -> bool:
    """A new finding on a layout the CPU backend mishandles too (its result there differs from
    its result on ggml_cont copies): listed, but no backend computes that layout."""
    return not f["known"] and f.get("cpu_consistent") is False


def exit_status(outcomes: list, findings: list) -> int:
    """1 with a confirmed (or not re-run) finding, 3 when no case ran on Metal (every one
    unsupported, timed out, ...: nothing was checked), else 0."""
    if any(f.get("confirmed", True) for f in findings):
        return FINDINGS
    if not any(o.kind in REPORTED or o.kind == "ok" for o in outcomes):
        return UNTRUSTED
    return OK


def format_summary(res: dict) -> str:
    s, fs = res["summary"], res["findings"]
    n_cpu = sum(1 for f in fs if _cpu_also_wrong(f))
    lines = [f"cases run: {s['cases']} (generated {s['generated']}); debug-layer re-runs: {s['debug_layer_cases']}",
             "outcomes: " + ", ".join(f"{k} {v}" for k, v in sorted(s["counts"].items(), key=lambda x: -x[1])),
             f"findings (deduplicated by op, location, layout class): {len(fs)}; "
             f"known rediscovered: {', '.join(s['known_found']) or '-'}; known not seen: "
             f"{', '.join(s['known_missing']) or '-'}; new: {s['new']}"
             + (f" ({n_cpu} on a layout the CPU also mishandles)" if n_cpu else ""), ""]
    for f in sorted(fs, key=lambda f: (f["known"] is None, _cpu_also_wrong(f), f["known"] or "", f["op"])):
        tag = f["known"] or ("NEW, CPU also mishandles this layout" if _cpu_also_wrong(f) else "NEW")
        conf = {True: "confirmed", False: "NOT confirmed", None: "unconfirmed"}[f.get("confirmed")]
        lines.append(f"[{tag}] {f['op']} {f['kind']}{' (debug layer)' if f['debug_layer'] else ''} at "
                     f"{f['location'] or '-'} [{f['layout_class']}] x{f['cases']} {conf}")
        lines.append(f"    {f['detail'][:240]}")
        lines.append(f"    repro: {f['repro']}")
        if "control_kind" in f:
            lines.append(f"    control (below 2^31): {f['control_kind']}: {f['control_spec']}")
    if s["skipped"]:
        why = Counter(x["why"] for x in s["skipped"])
        lines.append("")
        lines.append("skipped: " + ", ".join(f"{v} {k}" for k, v in why.items()))
    lines.append(f"time: {s['secs']} s")
    return "\n".join(lines)


def main(argv=None) -> int:
    from ...paths import OUT
    ap = argparse.ArgumentParser(prog="python -m airlean.targets.ggml audit",
                                 description="ggml Metal supports_op audit (crash / abort / wrong output)")
    ap.add_argument("--src", required=False, help="llama.cpp checkout (headers, Metal sources, tests)")
    ap.add_argument("--build", default="", help="build directory with the ggml dylibs (default <src>/build)")
    ap.add_argument("--ops", default="", help="comma-separated GGML op names (spec names), e.g. MUL_MAT,SUM")
    ap.add_argument("--families", default="", help="comma-separated case families (rowwise, unary, glu, misc, "
                    "cpy, binary, acc, softmax, rows, mul_mat, mul_mat_id, conv, fa, rope, ssm, rwkv, launch-limit, "
                    "large-offset, boundary, predicate)")
    ap.add_argument("--max-cases", type=int, default=0, help="run at most N cases (spread over the list)")
    ap.add_argument("--workers", type=int, default=2, help="harness processes in parallel (at most 2)")
    ap.add_argument("--debug-layer", choices=("sample", "all", "none"), default="sample",
                    help="re-run ok cases under MTL_DEBUG_LAYER=1 (Metal API validation)")
    ap.add_argument("--no-confirm", action="store_true", help="do not re-run finding representatives alone")
    ap.add_argument("--case-timeout", type=float, default=300.0)
    ap.add_argument("--work", default="", help="harness binary, case files and logs "
                    "(default out/targets/llamacpp/audit/<src name>)")
    ap.add_argument("--out", default="", help="JSONL: reported cases, findings and the summary")
    ap.add_argument("--list", action="store_true", help="print the generated case specs and exit")
    a = ap.parse_args(argv)
    ops = [x for x in a.ops.split(",") if x] or None
    fams = [x for x in a.families.split(",") if x] or None
    src = Path(a.src).resolve() if a.src else None
    if not src and not a.list:
        ap.error("--src is required")
    if src and not (src / "ggml" / "include" / "ggml.h").exists():
        print(f"error: {src} is not a llama.cpp checkout (no ggml/include/ggml.h)", file=sys.stderr)
        return TOOL
    bounds = C.bounds_from_checkout(src) if src else []
    gaps = C.predicates_from_checkout(src) if src else []
    every = C.generate(bounds, gaps=gaps)
    try:
        check_names("op", ops or (), {c.op for c in every})
        check_names("family", fams or (), {c.family for c in every})
    except UsageError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    if a.list:
        for c in select(C.generate(bounds, ops=ops, families=fams, gaps=gaps), a.max_cases):
            print(f"{c.family}\t{c.spec()}" + (f"\t# {c.note}" if c.note else ""))
        return 0
    build = Path(a.build).resolve() if a.build else src / "build"
    work = Path(a.work) if a.work else OUT / "targets" / "llamacpp" / "audit" / src.name
    out = Path(a.out) if a.out else work / "audit.jsonl"
    try:
        res = audit(src, build, work, ops=ops, families=fams, max_cases=a.max_cases, workers=min(a.workers, 2),
                    debug_layer=a.debug_layer, confirm=not a.no_confirm, case_timeout=a.case_timeout, out=out)
    except (ToolError, OSError, subprocess.CalledProcessError) as e:
        print(f"error: {e}", file=sys.stderr)
        return TOOL
    print(format_summary(res))
    print(f"results: {out}")
    code = exit_status(res["outcomes"] + res["debug_outcomes"], res["findings"])
    if code == UNTRUSTED:
        print("no case ran on Metal: nothing was checked", file=sys.stderr)
    return code
