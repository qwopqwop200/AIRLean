"""Held-out historical benchmark: upstream-fixed Metal bugs that AIRLean did not find.

    python -m airlean.dev.bench_hist [--cases GLOB] [--sides parent,fix] [--oracle-only]
                                 [--timeout 1800] [--out results.jsonl] [--list] [--clean]
    python -m airlean.dev.bench_hist --summary results.jsonl [--markdown]

The cases are the frozen rows of eval/bench/hist-cases.tsv: GPU-correctness bugs of llama.cpp's
Metal backend, MLX and PyTorch MPS, taken from a sample of upstream fix PRs (chosen before
AIRLean ran on any of them). Each case names the commit or wheel where the bug is present
(`parent`) and where it is fixed (`fix`), a trigger program taken from the PR's test or report,
and the kernels the fix touches. For each side the trigger runs twice:

  oracle   the trigger on its own; its exit status (test-backend-ops FAIL, a crash) says whether
           the bug shows without AIRLean.
  check    `airlean check` on the trigger with default settings.

A case is *detected* when `check` at the parent reports a CONFIRMED or DEFINITE finding on one of
the case's kernels whose (kind, kernel) is absent at the fix; *missed* when check analysed the
run and reported none; *not-analysed* when check could not analyse it (exit 3 or 4, time limit,
no launch). Every CONFIRMED/DEFINITE finding at the fix is a false-positive candidate. Recall is
detected / (detected + missed + not-analysed); rows with status `excluded` or `not-run` stay out
of it and are listed.

llama.cpp builds: one blobless clone at out/build/hist/llama.cpp, built incrementally per commit;
the binaries of each side (test-backend-ops or another target, the ggml dylibs, the audit
harness when a trigger uses it) are copied to out/build/hist/bin/<commit> with an @loader_path
rpath, least recently used first deleted above 10 GB. Python wheels: one venv at a time under
out/venvs/hist/ (cases sharing a wheel reuse it), deleted at the end. `--clean` deletes both
trees.
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from statistics import median

from airlean.dev.bench import _run, fp_bound, manifest, wilson
from airlean.engine import loadwait
from airlean.paths import OUT, REPO

CASES_FILE = REPO / "eval" / "bench" / "hist-cases.tsv"
NOTES_FILE = REPO / "eval" / "bench" / "hist-notes.tsv"
TRIGGERS = REPO / "eval" / "bench" / "hist"
BUILD = OUT / "build" / "hist"
VENVS = OUT / "venvs" / "hist"
SRC = BUILD / "llama.cpp"
LLAMA_URL = "https://github.com/ggml-org/llama.cpp"
BUDGET = 10 * 2 ** 30
COLUMNS = ("id", "repo", "pr", "parent", "fix", "cls", "cwe", "trigger", "kernels", "status")
DETECTED, MISSED, NOT_ANALYSED = "detected", "missed", "not-analysed"
TRUE_UNRELATED = "true-unrelated"   # fix side: real findings, adjudicated, not the case's bug


@dataclass
class HCase:
    id: str
    repo: str        # llama.cpp | mlx | torch
    pr: str
    parent: str      # commit (llama.cpp) or pip requirement (mlx==0.25.0) with the bug
    fix: str         # the same with the fix
    cls: str         # bug class (OOB, RACE, LAYOUT, ...)
    cwe: str
    trigger: str     # tbo:<test file from: fix|self|commit>:<op>:<params regex> | exe:<target>:<args>
                     # | harness:<spec> | py:<file under eval/bench/hist/>
    kernels: str     # comma-separated globs of the kernels the fix touches
    status: str      # run | excluded: <reason> | not-run: <reason>

    @property
    def runs(self) -> bool:
        return self.status == "run"


def load_cases(path: Path = CASES_FILE) -> list:
    cases = []
    for ln in path.read_text().splitlines():
        if not ln.strip() or ln.startswith("#") or ln.startswith("id\t"):
            continue
        f = ln.split("\t")
        if len(f) != len(COLUMNS):
            raise ValueError(f"{path.name}: {len(f)} columns, expected {len(COLUMNS)}: {ln[:80]}")
        cases.append(HCase(*f))
    return cases


def load_notes(path: Path = NOTES_FILE) -> dict:
    """{case id: (fix-side adjudication, note)}. The adjudication is `true` when the CONFIRMED or
    DEFINITE findings at the fix were checked by hand and are real and unrelated to the case's
    bug, else `-`; an unadjudicated finding at the fix counts as a false positive."""
    if not path.exists():
        return {}
    out = {}
    for ln in path.read_text().splitlines():
        if ln.strip() and not ln.startswith("#"):
            cid, adj, note = ln.split("\t", 2)
            out[cid] = (adj, note)
    return out


def parse_trigger(t: str) -> dict:
    kind, _, rest = t.partition(":")
    if kind == "tbo":
        src, op, regex = (rest.split(":", 2) + ["", ""])[:3]
        return {"kind": kind, "testsrc": src, "op": op, "regex": regex}
    if kind == "exe":
        target, _, args = rest.partition(":")
        return {"kind": kind, "target": target, "args": shlex.split(args)}
    if kind in ("harness", "py"):
        return {"kind": kind, "arg": rest}
    raise ValueError(f"unknown trigger {t!r}")


# ----------------------------------------------------------------------------- llama.cpp builds

def _git(*a) -> str:
    return subprocess.run(["git", "-C", str(SRC), *a], check=True, capture_output=True, text=True).stdout


def _dir_size(p: Path) -> int:
    return sum(f.stat().st_size for f in p.rglob("*") if f.is_file() and not f.is_symlink())


def trim(root: Path, budget: int = BUDGET, keep: Path | None = None) -> None:
    """Delete the least recently used subdirectories of root until it holds at most budget bytes."""
    if not root.is_dir():
        return
    dirs = sorted((d for d in root.iterdir() if d.is_dir()), key=lambda d: d.stat().st_mtime)
    total = sum(_dir_size(d) for d in dirs)
    for d in dirs:
        if total <= budget:
            break
        if d != keep:
            total -= _dir_size(d)
            shutil.rmtree(d, ignore_errors=True)


def _relocate(f: Path) -> None:
    """Point a Mach-O file's rpaths at its own folder and re-sign it (ad hoc)."""
    out = subprocess.run(["otool", "-l", str(f)], capture_output=True, text=True).stdout
    rpaths = re.findall(r"cmd LC_RPATH\n.*\n\s+path (\S+)", out)
    for rp in rpaths:
        subprocess.run(["install_name_tool", "-delete_rpath", rp, str(f)], capture_output=True)
    subprocess.run(["install_name_tool", "-add_rpath", "@loader_path", str(f)], capture_output=True)
    subprocess.run(["codesign", "-f", "-s", "-", str(f)], capture_output=True)


def _cmake_build(target: str, log: Path) -> bool:
    b = SRC / "build"
    conf = ["cmake", "-S", str(SRC), "-B", str(b), "-G", "Ninja", "-DCMAKE_BUILD_TYPE=Release",
            "-DGGML_METAL=ON", "-DLLAMA_METAL=ON", "-DLLAMA_BUILD_TESTS=ON", "-DLLAMA_CURL=OFF",
            "-DLLAMA_OPENSSL=OFF", "-DLLAMA_BUILD_SERVER=OFF", "-DGGML_BLAS=OFF", "-DLLAMA_BLAS=OFF"]
    for _ in range(2):
        loadwait.wait()
        with open(log, "a") as fh:
            ok = (subprocess.run(["nice", "-n", "20", *conf], stdout=fh, stderr=subprocess.STDOUT).returncode == 0
                  and subprocess.run(["nice", "-n", "20", "cmake", "--build", str(b), "-j", "4", "--target", target],
                                     stdout=fh, stderr=subprocess.STDOUT).returncode == 0)
        if ok:
            return True
        shutil.rmtree(b, ignore_errors=True)       # a cache from a far-away commit: start clean once
    return False


def ggml_bin(commit: str, trig: dict, log: Path) -> Path:
    """Folder with the trigger's binary and the ggml dylibs built at `commit` (cached)."""
    testsrc = commit if trig.get("testsrc", "self") == "self" else trig["testsrc"]
    target = {"tbo": "test-backend-ops", "exe": trig.get("target"), "harness": "ggml"}[trig["kind"]]
    key = commit[:12] + (f"-t{testsrc[:12]}" if testsrc[:12] != commit[:12] else "") + f"-{target}"
    dest = BUILD / "bin" / key
    if (dest / ".ok").exists():
        os.utime(dest)
        return dest
    if not (SRC / ".git").exists():
        SRC.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", "-q", "--filter=blob:none", "--no-checkout", LLAMA_URL, str(SRC)], check=True)
    _git("checkout", "-f", "-q", commit)
    if testsrc != commit:
        _git("checkout", testsrc, "--", "tests/test-backend-ops.cpp")
    built = SRC / "build" / "bin"
    if built.is_dir():          # libraries of other commits would be copied (or loaded) by mistake
        for f in built.iterdir():
            if f.is_file() or f.is_symlink():
                f.unlink()
    if not _cmake_build(target, log):
        raise RuntimeError(f"build of {target} at {commit[:12]} failed (log {log})")
    shutil.rmtree(dest, ignore_errors=True)
    dest.mkdir(parents=True)
    first = built / (target if target != "ggml" else "libggml.dylib")
    need = {first.name} | {f.name for f in built.glob("*.metal*")}
    if trig["kind"] == "harness":           # the harness links these by their plain names
        need |= {"libggml.dylib", "libggml-base.dylib", "libggml-cpu.dylib"}
    where = {n: built / n for n in need}
    todo = list(need)
    while todo:                             # the @rpath closure of the binary and those libraries
        out = subprocess.run(["otool", "-L", str(where[todo.pop()])], capture_output=True, text=True).stdout
        for n in re.findall(r"@rpath/(\S+)", out):
            # older trees put libllama in build/src, not build/bin
            p = built / n if (built / n).exists() else next((SRC / "build").rglob(n), None)
            if n not in need and p:
                need.add(n)
                where[n] = p
                todo.append(n)
    for n in sorted(need):
        shutil.copy2(where[n], dest / n, follow_symlinks=True)
        if not n.endswith((".metal", ".metallib")):
            _relocate(dest / n)
    if trig["kind"] == "harness":
        from airlean.targets.ggml_audit.runner import build_harness
        build_harness(SRC, dest, dest / "harness")
    if testsrc != commit:
        _git("checkout", "-f", "-q", commit)
    (dest / ".ok").write_text(f"{commit} tests {testsrc}\n")
    trim(BUILD / "bin", keep=dest)
    return dest


# ----------------------------------------------------------------------------- python wheels

def venv_python(spec: str, log: Path) -> Path:
    """A venv with `spec` (and numpy) under out/venvs/hist; other hist venvs are deleted first."""
    name = re.sub(r"[^A-Za-z0-9_.-]", "_", spec)
    vdir = VENVS / name
    py = vdir / "bin" / "python"
    ok = vdir / ".ok"
    if py.exists() and ok.exists():
        return py
    if VENVS.is_dir():
        for d in VENVS.iterdir():
            shutil.rmtree(d, ignore_errors=True)
    env = dict(os.environ, UV_CACHE_DIR=str(VENVS / ".uv-cache"))
    try:
        with open(log, "a") as fh:
            for argv in (["uv", "venv", "-q", "--python", "3.12", str(vdir)],
                         ["uv", "pip", "install", "-q", "--python", str(py), spec, "numpy"]):
                if subprocess.run(argv, stdout=fh, stderr=subprocess.STDOUT, env=env).returncode:
                    raise RuntimeError(f"venv for {spec} failed (log {log})")
        ok.write_text(f"{spec}\n")
    except BaseException:
        shutil.rmtree(vdir, ignore_errors=True)
        raise
    finally:
        shutil.rmtree(VENVS / ".uv-cache", ignore_errors=True)
    return py


# ----------------------------------------------------------------------------- running

def command(case: HCase, side: str, log: Path) -> list:
    trig = parse_trigger(case.trigger)
    ref = case.parent if side == "parent" else case.fix
    if trig["kind"] == "py":
        return [str(venv_python(ref, log)), str(TRIGGERS / trig["arg"])]
    if trig["kind"] == "tbo" and trig["testsrc"] == "fix":
        trig["testsrc"] = case.fix
    d = ggml_bin(ref, trig, log)
    if trig["kind"] == "tbo":
        # no -b: every non-CPU backend, i.e. Metal ("Metal" in older trees, "MTL0" in newer ones)
        return [str(d / "test-backend-ops"), "test", "-o", trig["op"]] + (
            ["-p", trig["regex"]] if trig["regex"] else [])
    if trig["kind"] == "exe":
        return [str(d / trig["target"]), *trig["args"]]
    return [str(d / "harness"), "one", trig["arg"]]


def oracle_outcome(rc: int, out: str) -> dict:
    """The trigger's own verdict: 'fail' (non-zero exit: a failed test, an abort, a crash) or 'pass'."""
    failed = re.findall(r"^\s+(\S+\(.*\))\s*$", out.split("Failing tests:")[-1], re.M) if "Failing tests:" in out else []
    tests = re.findall(r"(\d+)/(\d+) tests passed", out)       # test-backend-ops: how many cases ran
    bad = rc != 0
    m = re.search(r"^RESULT (\{.*\})$", out, re.M)            # the audit harness: Metal vs CPU, guard bytes
    if m:
        r = json.loads(m.group(1))
        cmp = r.get("mtl_vs_cpu") or {}
        bad = bad or r.get("status") != "ran" or bool(r.get("guard_mtl")) or (cmp.get("nmse") or 0) > 5e-4 \
            or bool(cmp.get("nan_mismatch")) or bool(cmp.get("inf_mismatch"))   # 5e-4: test-backend-ops' loosest NMSE
    return {"rc": rc, "verdict": "fail" if bad else "pass", "failed": failed[:5],
            "tests": sum(int(n) for _, n in tests) if tests else None, "tail": "" if rc == 0 else out[-600:]}


def _pairs(na) -> list:
    """`not_analysed` of a findings document ([{kernel, reason}, ...]) as [[kernel, reason], ...]."""
    if isinstance(na, dict):
        return [list(x) for x in na.items()]
    return [[x.get("kernel"), x.get("reason")] if isinstance(x, dict) else list(x) for x in na or []]


def check_summary(doc: dict) -> dict:
    """The parts of a findings document the judgement needs."""
    cd, seen = [], set()
    for f in doc.get("findings", []):
        if str(f.get("tier", "")).upper() in ("CONFIRMED", "DEFINITE") and (f.get("kind"), f.get("kernel")) not in seen:
            seen.add((f.get("kind"), f.get("kernel")))
            cd.append({"tier": f["tier"].upper(), "kind": f.get("kind"), "kernel": f.get("kernel"),
                       "message": (f.get("message") or "")[:240]})
    cov = doc.get("coverage") or {}
    return {"exit": doc.get("exit_code"), "cd": cd,
            "suspect": sum(1 for f in doc.get("findings", []) if str(f.get("tier", "")).upper() == "SUSPECT"),
            "suspect_kinds": sorted({f"{f.get('kind')}@{f.get('kernel')}" for f in doc.get("findings", [])
                                     if str(f.get("tier", "")).upper() == "SUSPECT"})[:6],
            "launches": cov.get("launches", 0), "full": cov.get("full", 0),
            "not_analysed": [[str(x)[:160] for x in na] for na in _pairs(doc.get("not_analysed"))[:8]],
            "notes": [str(n)[:200] for n in doc.get("notes", [])][:4]}


def run_side(case: HCase, side: str, timeout: float, oracle_only: bool) -> dict:
    work = BUILD / "runs" / case.id
    work.mkdir(parents=True, exist_ok=True)
    row = {"id": case.id, "side": side, "ref": case.parent if side == "parent" else case.fix}
    t0 = time.time()
    try:
        cmd = command(case, side, work / "build.log")
    except (RuntimeError, subprocess.CalledProcessError, OSError) as e:
        row["error"] = f"setup: {e}"[:400]
        return row
    row["setup_s"] = round(time.time() - t0, 1)
    t0 = time.time()
    rc, out = _run(cmd, timeout)
    row["oracle"] = dict(oracle_outcome(rc, out), seconds=round(time.time() - t0, 1))
    if oracle_only:
        return row
    jpath = work / f"{side}.json"
    jpath.unlink(missing_ok=True)
    t0 = time.time()
    rc, out = _run([sys.executable, "-m", "airlean.cli", "check", "-q", "--json", str(jpath),
                    "--timeout", str(int(timeout)), "--", *cmd], timeout + 1800)
    row["check_s"] = round(time.time() - t0, 1)
    try:
        row["check"] = check_summary(json.loads(jpath.read_text()))
    except (OSError, ValueError):
        row["check"] = {"exit": rc, "cd": [], "suspect": 0, "launches": 0, "full": 0, "not_analysed": [],
                        "notes": [out[-400:]]}
    return row


# ----------------------------------------------------------------------------- judgement

def _matches(kernel: str, globs: str) -> bool:
    return any(fnmatch.fnmatchcase(kernel or "", g.strip()) for g in globs.split(",") if g.strip())


_PROGRAM_FAILED = re.compile(r"run not trustworthy: the program (exited with status|was killed by signal)")


def analysed(c: dict) -> bool:
    """Whether a check summary is a completed analysis. Exit 3 counts when the only reasons are
    the program's own failure: on the parent side the trigger fails because the bug shows, and
    check still analyses every launch it recorded (findings take precedence over exit 3)."""
    if not c.get("launches"):
        return False
    if c.get("exit") in (0, 1):
        return True
    untrusted = [n for n in c.get("notes", []) if n.startswith("run not trustworthy:")]
    return c.get("exit") == 3 and bool(untrusted) and all(_PROGRAM_FAILED.match(n) for n in untrusted)


def judge(case: HCase, par: dict | None, fix: dict | None) -> dict:
    """Outcome of one case from its parent and fix rows (the last of each)."""
    if not case.runs:
        return {"status": case.status.split(":")[0], "reason": case.status.partition(":")[2].strip()}
    if not par or "error" in par or "check" not in par:
        return {"status": "not-run", "reason": (par or {}).get("error", "parent side not run")}
    fix_cd = {(f["kind"], f["kernel"]) for f in (fix or {}).get("check", {}).get("cd", [])}
    hits = [f for f in par["check"]["cd"] if _matches(f["kernel"], case.kernels)
            and (f["kind"], f["kernel"]) not in fix_cd]
    c = par["check"]
    if hits:
        status = DETECTED
    elif analysed(c):
        status = MISSED
    else:
        status = NOT_ANALYSED
    j = {"status": status, "hits": hits, "seconds": par.get("check_s"),
         "oracle_parent": par["oracle"]["verdict"], "suspect": c.get("suspect_kinds", [])}
    if fix and "check" in fix:
        fc = fix["check"]
        j["oracle_fix"] = fix["oracle"]["verdict"]
        j["fix"] = "fp" if fc["cd"] else "clean" if analysed(fc) else NOT_ANALYSED
        j["fix_findings"] = fc["cd"]
    return j


def summarize(cases: list, rows: list, notes: dict | None = None) -> dict:
    last = {(r["id"], r["side"]): r for r in rows}
    out, by_cls = {}, {}
    for c in cases:
        j = judge(c, last.get((c.id, "parent")), last.get((c.id, "fix")))
        if j.get("fix") == "fp" and (notes or {}).get(c.id, ("-",))[0] == "true":
            j["fix"] = TRUE_UNRELATED
        out[c.id] = j
        if j["status"] in (DETECTED, MISSED, NOT_ANALYSED):
            k = by_cls.setdefault(c.cls, [0, 0])
            k[0] += j["status"] == DETECTED
            k[1] += 1
    run = [j for j in out.values() if j["status"] in (DETECTED, MISSED, NOT_ANALYSED)]
    det = sum(j["status"] == DETECTED for j in run)
    fixes = {"clean": sum(j.get("fix") == "clean" for j in out.values()),
             "true": [i for i, j in out.items() if j.get("fix") == TRUE_UNRELATED],
             "fp_cases": [i for i, j in out.items() if j.get("fix") == "fp"]}
    times = [j["seconds"] for j in run if j["status"] == DETECTED and j.get("seconds")]
    return {"cases": out, "detected": det, "run": len(run), "ci": wilson(det, len(run)),
            "classes": {k: (v[0], v[1], wilson(*v)) for k, v in sorted(by_cls.items())},
            "fix": fixes, "fp_bound": fp_bound({"clean": fixes["clean"] + len(fixes["true"]),
                                                  "fp_cases": fixes["fp_cases"]}),
            "time_to_detect": (median(times), max(times)) if times else None}


def format_summary(s: dict) -> str:
    lo, hi = s["ci"]
    lines = [f"held-out historical bugs: {s['detected']}/{s['run']} detected, recall "
             f"{(s['detected'] / s['run']) if s['run'] else 0:.2f}, 95% CI {lo:.2f}-{hi:.2f}"]
    for k, (d, n, (a, b)) in s["classes"].items():
        lines.append(f"  {k:10s} {d}/{n}  95% CI {a:.2f}-{b:.2f}")
    other = {}
    for i, j in s["cases"].items():
        if j["status"] not in (DETECTED, MISSED, NOT_ANALYSED):
            other.setdefault(j["status"], []).append(i)
    for k, v in sorted(other.items()):
        lines.append(f"  {k}: {len(v)} ({', '.join(v)})")
    lines.append(f"fix side: {s['fix']['clean']} clean, {len(s['fix']['true'])} with real unrelated findings "
                 f"({', '.join(s['fix']['true']) or '-'}), false positives: {s['fix']['fp_cases'] or 'none'}; "
                 f"{s['fp_bound']}")
    if s["time_to_detect"]:
        lines.append(f"time to detect (check wall time at the parent): median {s['time_to_detect'][0]:.0f} s, "
                     f"max {s['time_to_detect'][1]:.0f} s")
    return "\n".join(lines)


def markdown_table(cases: list, s: dict, notes: dict) -> str:
    rows = ["| Case | PR | Class | CWE | Trigger | Oracle parent / fix | check at parent | check at fix | s | Note |",
            "|---|---|---|---|---|---|---|---|---|---|"]
    for c in cases:
        j = s["cases"][c.id]
        st = j["status"]
        if st == DETECTED:
            st = "detected: " + ", ".join(f"{h['tier']} {h['kind']} `{h['kernel']}`" for h in j["hits"][:2])
        elif st == MISSED and j.get("suspect"):
            st = "missed (SUSPECT only: " + ", ".join(f"`{x}`" for x in j["suspect"][:2]) + ")"
        elif st in ("excluded", "not-run"):
            st = f"{st}: {j.get('reason', '')}"
        fx = j.get("fix", "")
        if fx in ("fp", TRUE_UNRELATED):
            fx = ("false positive: " if fx == "fp" else "real, unrelated: ") + \
                ", ".join(f"{h['kind']} `{h['kernel']}`" for h in j["fix_findings"][:2])
        orc = f"{j.get('oracle_parent', '')} / {j.get('oracle_fix', '')}" if "oracle_parent" in j else ""
        trig = c.trigger.replace("|", "\\|")
        rows.append(f"| {c.id} | {c.repo}#{c.pr} | {c.cls} | {c.cwe} | `{trig}` | {orc} | {st} | {fx} | "
                    f"{j.get('seconds') or ''} | {notes.get(c.id, ('-', ''))[1]} |")
    return "\n".join(rows)


def read_rows(path: Path) -> list:
    return [json.loads(ln) for ln in path.read_text().splitlines() if ln.strip()]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m airlean.dev.bench_hist", description=__doc__.split("\n\n")[0])
    ap.add_argument("--cases", default="*", help="comma-separated id globs")
    ap.add_argument("--sides", default="parent,fix")
    ap.add_argument("--oracle-only", action="store_true", help="run the triggers without AIRLean")
    ap.add_argument("--timeout", type=float, default=1800.0, help="seconds per trigger run")
    ap.add_argument("--out", default=str(OUT / "results" / "bench_hist.jsonl"))
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--summary", metavar="FILE")
    ap.add_argument("--markdown", action="store_true")
    ap.add_argument("--clean", action="store_true", help="delete out/build/hist and out/venvs/hist")
    a = ap.parse_args(argv)
    cases = load_cases()
    if a.clean:
        shutil.rmtree(BUILD, ignore_errors=True)
        shutil.rmtree(VENVS, ignore_errors=True)
        return 0
    if a.summary:
        s = summarize(cases, read_rows(Path(a.summary)), load_notes())
        print(markdown_table(cases, s, load_notes()) if a.markdown else format_summary(s))
        return 0
    pats = [p.strip() for p in a.cases.split(",") if p.strip()]
    sel = [c for c in cases if any(fnmatch.fnmatchcase(c.id, p) for p in pats)]
    if a.list:
        for c in sel:
            print(f"{c.id:14s} {c.repo:9s} {c.cls:9s} {c.status if not c.runs else c.trigger}")
        return 0
    m = {k: v for k, v in manifest().items() if not k.startswith(("venv:", "llama.cpp"))}
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    jobs = [(c, side) for c in sel if c.runs for side in a.sides.split(",")]
    # wheels: run every side that needs one wheel together, so each venv is made once
    jobs.sort(key=lambda j: "" if j[0].repo == "llama.cpp" else j[0].parent if j[1] == "parent" else j[0].fix)
    for c, side in jobs:
        row = run_side(c, side, a.timeout, a.oracle_only)
        row["manifest"] = m
        with open(a.out, "a") as fh:
            fh.write(json.dumps(row) + "\n")
        o, k = row.get("oracle", {}), row.get("check", {})
        print(f"{c.id} {side}: {row.get('error') or ''}oracle {o.get('verdict')} {o.get('failed') or ''} "
              f"check {k.get('exit')} cd={[(f['kind'], f['kernel']) for f in k.get('cd', [])]}", flush=True)
    if any(c.repo != "llama.cpp" for c, _ in jobs):
        shutil.rmtree(VENVS, ignore_errors=True)  # one venv at a time, none kept
    return 0


if __name__ == "__main__":
    sys.exit(main())
