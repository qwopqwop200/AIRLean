#!/usr/bin/env python3
"""Long airsmith runs (tests/airsmith.py): random kernels against
the GPU, the planted-defect table of docs/benchmark.md, and compiler differentials.

  python scripts/airsmith_run.py fuzz --minutes 10 --out DIR [--seed 0] [--ext] [--wide]
  python scripts/airsmith_run.py planted --seeds 20 [--stages ABCD]
  python scripts/airsmith_run.py diff --mode opt|fast|emi --seed S --count N --minutes 50 --out DIR

fuzz: both oracles of airsmith.check on each program; a program that fails one is reduced
(airsmith.reduce, keeping its mismatch or its first stage-B finding) and written to DIR next to
results.jsonl. planted: for each seed and defect kind, stages A to D on the mutant and
on its twin; prints the table. diff: each program (generate(more=True); fast: exact=True; odd
seeds with ext) built every way of airsmith.MODES[mode] must give the base's GPU output; each
difference is judged (airsmith.judge), and a miscompile or a GPU-compiler crash is reduced and
written as a triage draft (repro.py with the airlean/repro/contract.py exit codes, NOTES.md,
the two sources) to DIR/cand/<mode>-<seed>-<variant>/. All run the GPU for minutes: hold a GPU
slot, and keep one diff run under an hour (--minutes; it prints the next seed). Compiled code
goes to a temporary output root, so nothing accumulates under out/.
"""
from __future__ import annotations

import argparse
import base64
import collections
import difflib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]

from airlean import loadwait  # noqa: E402  (light: reads no AIRLEAN_OUT)


def _first_failure(r: dict):
    """A predicate that holds while a check() result still shows r's first failure. A
    mismatch counts at any tier (diffexec caps every mismatch of a program with atomics at
    SUSPECT, although airsmith's atomics are order-independent); stage B must stay clean."""
    if r.get("mismatch"):
        tier = "confirmed" if any(m[0] == "confirmed" for m in r["mismatch"]) else "suspect"
        return lambda x: not x.get("sem") and any(m[0] == tier for m in x.get("mismatch") or [])
    if r.get("sem"):
        tier, kind = r["sem"][0][:2]
        return lambda x: any(f[:2] == (tier, kind) for f in x.get("sem") or [])
    return None


def fuzz(a, tmp) -> int:
    import airsmith
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    end, seed, bad = time.time() + 60 * a.minutes, a.seed, 0
    with open(out / "results.jsonl", "a") as fh:
        while time.time() < end:
            loadwait.wait(poll=5, deadline=end)
            if time.time() >= end:
                break
            p = airsmith.generate(seed, ext=a.ext, wide=a.wide)
            try:
                r = airsmith.check(p, tmp)
            except Exception as e:  # noqa: BLE001 - a crash is a result too
                r = {"seed": seed, "error": f"{type(e).__name__}: {e}"[:300]}
            r["ext"], r["wide"] = a.ext, a.wide
            if r.get("sem") or r.get("mismatch") or r.get("error") or r.get("unsupported"):
                bad += 1
                (out / f"seed{seed}.metal").write_text(p.src)
                keep = _first_failure(r)
                if keep:
                    q = airsmith.reduce(p, keep, tmp)
                    (out / f"seed{seed}.min.metal").write_text(q.src)
                    r["reduced_lines"] = q.src.count("\n")
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            for f in Path(tmp).iterdir():       # one compiled module per program: keep none
                if f.is_file():
                    f.unlink()
            seed += 1
    print(f"{seed - a.seed} programs, {bad} with a finding, a mismatch, an error or unsupported")
    return 0


def planted(a, tmp) -> int:
    """For each stage: mutants whose planted defect it reports (CONFIRMED / DEFINITE, of the
    planted kind; at a planted source line where the stage gives one), mutants with any other
    CONFIRMED / DEFINITE finding, and twins with any."""
    import airsmith
    found = {k: {s: [0, 0, 0] for s in a.stages} for k in airsmith.KINDS}   # hit, other, twin
    n = dict.fromkeys(airsmith.KINDS, 0)
    errors = []
    for seed in range(a.seed, a.seed + a.seeds):
        p = airsmith.generate(seed, ext=seed % 2 == 1)
        for kind in airsmith.KINDS:
            pl = airsmith.plant(p, kind)
            if pl is None:
                continue
            n[kind] += 1
            rb, rt = airsmith.stages(pl.bug, tmp, a.stages), airsmith.stages(pl.twin, tmp, a.stages)
            for s in a.stages:
                for r in (rb[s], rt[s]):
                    if isinstance(r, str):
                        errors.append((seed, kind, s, r))
                if isinstance(rb[s], list):
                    hit = [x for x in rb[s] if x[1] == kind and (x[2] in pl.lines or s in "AD")]
                    found[kind][s][0] += bool(hit)
                    found[kind][s][1] += any(x not in hit for x in rb[s])
                found[kind][s][2] += isinstance(rt[s], list) and bool(rt[s])
                if a.verbose:
                    print(seed, kind, s, rb[s], rt[s], file=sys.stderr)
    print(f"| defect | mutants | {' | '.join(f'stage {s}' for s in a.stages)} |")
    print("|---|---|" + "---|" * len(a.stages))
    for k in airsmith.KINDS:
        print(f"| {k} | {n[k]} | " + " | ".join("{} / {} / {}".format(*found[k][s]) for s in a.stages) + " |")
    for e in errors:
        print("stage error:", *e)
    return 1 if errors else 0


def _variant(mode: str, name: str):
    import airsmith
    return next(v for v in airsmith.MODES[mode] if v.name == name)


def _clean(tmp: Path):
    """Delete the compiled code of the last program (work folder and the temporary out root)."""
    for d in (tmp, Path(os.environ["AIRLEAN_OUT"])):
        for f in d.iterdir():
            shutil.rmtree(f) if f.is_dir() else f.unlink()


def diff(a, tmp) -> int:
    import airsmith
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    end, n, verdicts, t_all = time.time() + 60 * a.minutes, 0, collections.Counter(), 0.0
    drafts = collections.Counter()
    with open(out / "results.jsonl", "a") as fh:
        for seed in range(a.seed, a.seed + a.count):
            if time.time() > end:
                break
            loadwait.wait(poll=5)
            p = airsmith.generate(seed, ext=seed % 2 == 1, more=True, exact=a.mode == "fast")
            t0 = time.time()
            dog = _watchdog(fh, a, seed, n, 240)
            try:
                m, res = airsmith.differ(p, a.mode, tmp)
            except Exception as e:  # noqa: BLE001 - the base itself fails
                m, res = p, {"base": f"{type(e).__name__}: {e}"[:500]}
            r = {"seed": seed, "mode": a.mode, "t": round(time.time() - t0, 2), "variants": len(res)}
            t_all += r["t"]
            for name, x in res.items():
                if x == 0:
                    continue
                v = _variant(a.mode, name)
                try:
                    if isinstance(x, str):
                        j = {"verdict": "crash", "error": x[:300]} if airsmith.crashes(m, v, tmp) else {"verdict": "error", "error": x[:300]}
                    else:
                        j = airsmith.judge(m, v, tmp)
                except Exception as e:  # noqa: BLE001 - judging failed: keep the program
                    j = {"verdict": "error", "error": f"{type(e).__name__}: {e}"[:300]}
                verdicts[j["verdict"]] += 1
                r.setdefault("found", {})[name] = {k: y for k, y in j.items() if k != "exact"}
                if j["verdict"] in ("miscompile", "crash") and drafts[j["verdict"], name] < a.max_drafts:
                    drafts[j["verdict"], name] += 1
                    dog.cancel()
                    dog = _watchdog(fh, a, seed, n, 120 + 120 * a.reduce_minutes)
                    r["found"][name]["draft"] = str(_draft(out / "cand", a.mode, m, v, j, tmp, a.reduce_minutes))
                elif j["verdict"] in ("error", "not-equivalent", "interp-disagrees", "unsupported", "ub"):
                    (out / f"{a.mode}-{seed}.metal").write_text(m.src)       # for a look by hand
            dog.cancel()
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            airsmith.forget_gpu_state()
            _clean(tmp)
            n += 1
    print(f"{a.mode}: {n} programs (seeds {a.seed}..{a.seed + n - 1}), {t_all / max(n, 1):.2f} s per program; "
          f"differences by verdict: {dict(verdicts) or 'none'}; next seed {a.seed + n}")
    return 0


def _watchdog(fh, a, seed: int, n: int, seconds: float):
    """Exit when one program (with its judging and reduction) takes far too long: building a
    pipeline cannot be interrupted, and a GPU compiler that hangs would hold the GPU slot."""
    import threading

    def fire():
        fh.write(json.dumps({"seed": seed, "mode": a.mode, "hang": True}) + "\n")
        fh.flush()
        print(f"{a.mode}: {n} programs, then seed {seed} hung (a GPU compiler hang?); next seed {seed + 1}", flush=True)
        os._exit(3)
    t = threading.Timer(seconds, fire)
    t.daemon = True
    t.start()
    return t


def _draft(root: Path, mode: str, m, v, j: dict, tmp: Path, minutes: float) -> Path:
    """Reduce a miscompile or crash of variant v of master program m and write its triage
    draft: base.metal, variant.metal, repro.py, NOTES.md."""
    import airsmith
    t0, lines0 = time.time(), m.src.count("\n")
    if j["verdict"] == "crash":
        end = time.time() + 60 * minutes
        q = airsmith.shrink(m, lambda q: time.time() < end and airsmith.crashes(q, v, tmp))
        small = airsmith.reshape(q, (32, 1, 32, 1)) if q.more else q
        q = small if q.more and airsmith.crashes(small, v, tmp) else q
        jj = {"verdict": "crash"} if all(airsmith.crashes(q, v, tmp) for _ in range(3)) else {"verdict": "crash-gone"}
    else:
        q = airsmith.reduce_diff(m, v, tmp, 60 * minutes)
        jj = airsmith.judge(q, v, tmp)
    d = root / f"{mode}-{m.seed}-{v.name}"
    d.mkdir(parents=True, exist_ok=True)
    base_src, var_src = airsmith.edit(q.src, ""), airsmith.edit(q.src, v.edit)
    (d / "base.metal").write_text(base_src)
    (d / "variant.metal").write_text(var_src)
    (d / "repro.py").write_text(_repro(q, v, jj))
    env = dict(os.environ, PYTHONPATH=str(ROOT))
    try:
        rp = subprocess.run([sys.executable, str(d / "repro.py")], capture_output=True, text=True, timeout=300, env=env)
        rcode, rout = rp.returncode, (rp.stdout + rp.stderr)[-1500:]
    except subprocess.TimeoutExpired:
        rcode, rout = "timeout", ""
    _notes(d, mode, m, q, v, j, jj, lines0, time.time() - t0, rcode, rout, base_src, var_src)
    return d


def _build(v) -> str:
    if v.runtime:
        return f"compiled at run time from source (MTLCompileOptions: MSL 4.1, fastMathEnabled={v.fast})"
    flags = " ".join(["-ffast-math" if v.fast else "-fno-fast-math", *v.flags])
    return f"`xcrun metal {flags}` offline, then the AIR through the GPU compiler" + (f"; source edit `{v.edit}`" if v.edit else "")


def _notes(d, mode, m, q, v, j, jj, lines0, secs, rcode, rout, base_src, var_src):
    import airsmith
    crash = j["verdict"] == "crash"
    what = ("the GPU compiler crashes building the variant (the base builds)" if jj["verdict"] == "crash" else
            f"the same kernel built two ways gives different GPU output; the {jj.get('wrong')} build is wrong"
            if jj["verdict"] == "miscompile" else f"no longer a {j['verdict']} after reduction: {jj['verdict']}")
    both = not (v.runtime or v.fast)
    checks = ("The crash repeated in three builds of the reduced kernel; a compiler must not crash on any input,\n"
              "so no check for undefined behaviour is needed." if crash else
              "Three GPU runs of each build are identical; stage B (the interpreter on every threadgroup)\n"
              f"reports nothing on the base{' and on the variant' if both else ''}; the differing bytes are exact in "
              f"the interpreter{' on both AIRs, which agree there' if both else ''}, and exactly one build matches it.")
    ver = subprocess.run(["xcrun", "-sdk", "macosx", "metal", "--version"], capture_output=True, text=True).stdout.split("\n")[0]
    ex = "".join(f"| {k} | {e} | {x} | {b} | {y} |\n" for k, e, x, b, y in jj.get("examples", []))
    delta = "\n".join(difflib.unified_diff(base_src.split("\n"), var_src.split("\n"), "base.metal", "variant.metal", lineterm="", n=1))
    text = f"""# Apple GPU compiler candidate: {mode} differential, seed {m.seed}, variant {v.name} (DRAFT)

Found by `scripts/airsmith_run.py diff --mode {mode}` on {time.strftime('%Y-%m-%d')},
{ver}. Not validated by hand yet; nothing here is in BUGS.md.

Claim: {what}.

- base: {_build(airsmith.BASE)}
- variant: {_build(v)}
- Verdict when found: {json.dumps({k: y for k, y in j.items() if k not in ("exact", "examples")})}
- After reduction ({lines0} to {q.src.count(chr(10))} lines, grid {q.shape or (q.n, 1, q.tg, 1)}, {secs:.0f} s):
  {json.dumps({k: y for k, y in jj.items() if k not in ("exact", "examples")})}
- Checks behind the verdict (airsmith.judge, airsmith.crashes): {checks}
- `repro.py` (standalone PyObjC; exit status per airlean/repro/contract.py) exited {rcode}:

```
{rout.strip()}
```

{'| binding | element | interpreter | base | variant |' + chr(10) + '|---|---|---|---|---|' + chr(10) + ex if ex else ''}
Function constants (fc0, fc1, fb0): {q.fc}. Inputs: `airsmith.dispatch` of the reduced program (in repro.py).

## base.metal

```metal
{base_src.strip()}
```

## variant.metal, as a diff

```diff
{delta}
```
"""
    (d / "NOTES.md").write_text(text)


def _repro(q, v, jj: dict) -> str:
    import airsmith
    d = airsmith.dispatch(q)
    case = {"grid": list(d.grid), "tg": list(d.threads_per_threadgroup), "outputs": airsmith.outputs(q),
            "bufs": {b.index: base64.b64encode(b.data).decode() for b in d.buffers},
            "fc": [[i, t, int(x)] for i, (t, x) in enumerate(zip(("uint", "uint", "bool"), q.fc))],
            "builds": {"base": {"file": "base.metal", "flags": [], "fast": False, "runtime": False, "fc": True},
                       "variant": {"file": "variant.metal", "flags": list(v.flags), "fast": v.fast,
                                   "runtime": v.runtime, "fc": v.edit != "fc"}},
            "crash": jj["verdict"].startswith("crash"), "fast": v.fast,
            "exact": {k: x for k, x in (jj.get("exact") or {}).items()}}
    blob = base64.b64encode(zlib.compress(json.dumps(case).encode(), 9)).decode()
    blob = "\n".join(blob[i:i + 100] for i in range(0, len(blob), 100))
    return REPRO.replace("@TITLE@", f"Apple GPU compiler: base.metal and variant.metal ({v.name}) must give the same output") \
        .replace("@BLOB@", blob)


REPRO = '''"""@TITLE@.
Draft from scripts/airsmith_run.py diff; see NOTES.md. Exit status:
airlean/repro/contract.py (1: the builds differ on bytes the interpreter computes exactly, or
the GPU compiler crashes)."""
import base64, ctypes, json, pathlib, struct, subprocess, sys, tempfile, zlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))   # the AIRLean checkout
from airlean.repro.contract import cannot_run, need, reproduced

Metal = need("Metal")
from Foundation import NSURL  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
CASE = json.loads(zlib.decompress(base64.b64decode("""
@BLOB@
""".replace("\\n", ""))))
dev = Metal.MTLCreateSystemDefaultDevice()


def library(b):
    src = (HERE / b["file"]).read_text()
    if b["runtime"]:
        o = Metal.MTLCompileOptions.new()
        o.setLanguageVersion_(0x40001)
        o.setFastMathEnabled_(b["fast"])
        lib, err = dev.newLibraryWithSource_options_error_(src, o, None)
    else:
        with tempfile.TemporaryDirectory() as td:
            air, ml = f"{td}/k.air", f"{td}/k.metallib"
            for cmd in (["xcrun", "-sdk", "macosx", "metal", "-x", "metal", "-c",
                         "-ffast-math" if b["fast"] else "-fno-fast-math", *b["flags"], str(HERE / b["file"]), "-o", air],
                        ["xcrun", "-sdk", "macosx", "metallib", air, "-o", ml]):
                r = subprocess.run(cmd, capture_output=True, text=True)
                if r.returncode:
                    cannot_run(f"{cmd[3]} failed: {r.stderr[-500:]}")
            lib, err = dev.newLibraryWithURL_error_(NSURL.fileURLWithPath_(ml), None)
    if lib is None:
        cannot_run(f"cannot load {b['file']}: {err}")
    return lib


def pipeline(b):
    lib, keep = library(b), []
    if b["fc"]:
        cv = Metal.MTLFunctionConstantValues.new()
        for i, t, x in CASE["fc"]:
            buf = ctypes.create_string_buffer(struct.pack("<I", x) if t == "uint" else bytes([x]))
            keep.append(buf)
            cv.setConstantValue_type_atIndex_(ctypes.addressof(buf), Metal.MTLDataTypeUInt if t == "uint" else Metal.MTLDataTypeBool, i)
        fn, err = lib.newFunctionWithName_constantValues_error_("k", cv, None)
    else:
        fn, err = lib.newFunctionWithName_("k"), None
    if fn is None:
        cannot_run(f"no function k in {b['file']}: {err}")
    return dev.newComputePipelineStateWithFunction_error_(fn, None)


def run(pso):
    cb = dev.newCommandQueue().commandBuffer()
    e = cb.computeCommandEncoder()
    e.setComputePipelineState_(pso)
    bufs = {}
    for k, b64 in CASE["bufs"].items():
        data = base64.b64decode(b64)
        bufs[int(k)] = dev.newBufferWithBytes_length_options_(data, len(data), 0)
        e.setBuffer_offset_atIndex_(bufs[int(k)], 0, int(k))
    e.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(*CASE["grid"]), Metal.MTLSizeMake(*CASE["tg"]))
    e.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    if cb.error() is not None:
        cannot_run(f"command buffer error: {cb.error()}")
    out = {}
    for k in CASE["outputs"]:
        raw = bytearray(bufs[k].contents().as_buffer(bufs[k].length()))
        if CASE["fast"] and k in (6, 7, 10, 13, 14):      # fast math: -0 counts as +0
            w = 2 if k in (7, 10) else 4
            for i in range(0, len(raw), w):
                if raw[i:i + w] == (b"\\x00\\x80" if w == 2 else b"\\x00\\x00\\x00\\x80"):
                    raw[i:i + w] = bytes(w)
        out[k] = bytes(raw)
    return out


if CASE["crash"]:
    base, err0 = pipeline(CASE["builds"]["base"])
    pso, err = pipeline(CASE["builds"]["variant"])
    print("base pipeline:", "ok" if base is not None else err0)
    print("variant pipeline:", "ok" if pso is not None else err)
    reproduced(pso is None and any(s in str(err) for s in ("XPC_ERROR", "internal error", "crashed", "Compiler encountered")),
               observed=f"variant: {'pipeline created' if pso is not None else str(err)[:300]}",
               expected="a pipeline from both builds (the compiler must not crash)")
outs = {}
for name, b in CASE["builds"].items():
    pso, err = pipeline(b)
    if pso is None:
        cannot_run(f"no pipeline for {name}: {err}")
    outs[name] = run(pso)
bad = []
for k, offs in CASE["exact"].items():
    for off, want in offs:
        x, y = outs["base"][int(k)][off], outs["variant"][int(k)][off]
        if x != y:
            bad.append((int(k), off, want, x, y))
for k, off, want, x, y in bad[:12]:
    print(f"buffer({k}) byte {off}: interpreter {want:#04x}, base {x:#04x}, variant {y:#04x}")
wrong = sorted({("base" if x != want else "variant") for k, off, want, x, y in bad})
reproduced(bool(bad), observed=f"{len(bad)} of {sum(map(len, CASE['exact'].values()))} checked bytes differ; wrong: {wrong}",
           expected="the same bytes from both builds (the interpreter's exact values)")
'''


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("fuzz", help="random kernels: stage B and interpreter vs GPU")
    f.add_argument("--minutes", type=float, default=10)
    f.add_argument("--seed", type=int, default=0, help="first seed; seeds run in order")
    f.add_argument("--ext", action="store_true", help="with communicating statements (generate(ext=True))")
    f.add_argument("--wide", action="store_true", help="with more functions and integer widths (generate(wide=True))")
    f.add_argument("--out", required=True, help="folder for the results and failing programs")
    f.add_argument("--max-load", type=float, help=loadwait.HELP)
    p = sub.add_parser("planted", help="planted defects and clean twins through stages A to D")
    p.add_argument("--seeds", type=int, default=20)
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--stages", default="ABCD")
    p.add_argument("-v", "--verbose", action="store_true", help="each result on stderr")
    d = sub.add_parser("diff", help="compiler differentials: -O levels, fast math, EMI")
    d.add_argument("--mode", choices=["opt", "fast", "emi"], required=True)
    d.add_argument("--seed", type=int, default=0)
    d.add_argument("--count", type=int, default=1000)
    d.add_argument("--minutes", type=float, default=50, help="start no program after this (keep a GPU slot < 1 h)")
    d.add_argument("--reduce-minutes", type=float, default=8, help="time limit of one reduction")
    d.add_argument("--max-drafts", type=int, default=3, help="drafts per verdict and variant (the rest: results only)")
    d.add_argument("--out", required=True)
    d.add_argument("--max-load", type=float, help=loadwait.HELP)
    a = ap.parse_args(argv)
    loadwait.set_limit(getattr(a, "max_load", None))     # planted has no --max-load
    with tempfile.TemporaryDirectory() as tmp:
        os.environ["AIRLEAN_OUT"] = str(Path(tmp) / "out")     # before airlean is imported
        work = Path(tmp) / "work"
        work.mkdir()
        return {"fuzz": fuzz, "planted": planted, "diff": diff}[a.cmd](a, work)


if __name__ == "__main__":
    raise SystemExit(main())
