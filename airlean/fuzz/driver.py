"""Supervisor for the API-level differential fuzzer (`airlean fuzz`).

Runs the fuzz loop (airlean.fuzz.runner) in a worker subprocess and restarts it if the process
dies (GPU faults, aborts) or hangs (killed after CASE_LIMIT_S); a death is attributed to the case
recorded in current<tag>.json and re-checked by replaying that case in fresh processes (3x GPU,
1x CPU).  Writes, under --out
(default out/results/fuzz):
  findings<tag>.jsonl   CONFIRMED / SUSPECT findings, one JSON per line
  agree<tag>.jsonl      GPU == CPU but != our reference: reference-semantics notes
  summary<tag>.md       markdown summary
  repros/<id>.py        standalone repro scripts
run, run_large_stride and run_boundary return (summary path, RunStatus). A tool failure (exit 4): the worker
dies before its first case, exits with a Python error, dies more than 50 times, or a crash triage
or a large-stride probe cannot run. A worker that stops with a tool failure (exit code 4: a Lean
decider missing, stale or failing) ends the run, and a ToolError of the supervisor's own crash
triage propagates. Unknown --ops names are a usage error (exit 2).
"""
from __future__ import annotations

import json
import os
import signal
import subprocess
import sys
import time

from airlean import loadwait
from airlean.errors import TOOL, RunStatus, ToolError, check_names
from airlean.paths import REPO, results


# Environment variables that lower the libraries' float precision. The error
# bounds of the fuzz oracles (tolerance.py) assume default precision, so workers never inherit
# them: MLX TF32 matmul inputs (11 significant bits), PyTorch MPS fast-math shaders, and the
# PyTorch TF32 override (CUDA only; listed so that no setting of the shell can leak in).
PRECISION_ENV = ("MLX_ENABLE_TF32", "PYTORCH_MPS_FAST_MATH", "TORCH_ALLOW_TF32_CUBLAS_OVERRIDE")

# A case still current after this many seconds in its phase (current<tag>.json, written by the
# runner) is a hang: a GPU command buffer that never completes blocks the worker in
# waitUntilCompleted forever (torch 2.15 index_reduce_ with NaN in self and source). The triage
# phase includes the fresh-process repro (triage.run_repro_fresh, up to 900 s).
CASE_LIMIT_S = {"eval": 300.0, "triage": 1800.0}
POLL_S = 5.0


def child_env() -> dict:
    """Environment of a fuzz worker process: the parent's, without PRECISION_ENV, with the
    repository on PYTHONPATH."""
    e = {k: v for k, v in os.environ.items() if k not in PRECISION_ENV}
    e["PYTHONPATH"] = str(REPO) + os.pathsep + e.get("PYTHONPATH", "")
    return e


def result_child(cmd: list, *, timeout: float) -> tuple:
    """`cmd` (a `python -m module ...` run that prints one `RESULT <json>` line) in a fresh process
    at nice 20, once the 1-minute load is at most $AIRLEAN_MAX_LOAD (airlean.loadwait; waiting up
    to an hour). Returns (the RESULT dict or None, the return code or "timeout", the stderr tail)."""
    loadwait.wait(poll=15, deadline=time.time() + 3600)
    try:   # setpriority, not /usr/bin/nice: a SIP binary would drop a recorder's DYLD_INSERT_LIBRARIES
        cp = subprocess.run(cmd, cwd=str(REPO), env=child_env(), capture_output=True, text=True, timeout=timeout,
                            preexec_fn=lambda: os.setpriority(os.PRIO_PROCESS, 0, 20))
    except subprocess.TimeoutExpired:
        return None, "timeout", ""
    for line in cp.stdout.splitlines():
        if line.startswith("RESULT "):
            return json.loads(line[7:]), cp.returncode, ""
    return None, cp.returncode, (cp.stderr or "")[-600:]


def replay(py, lib, op, seed, dev, out, oracle="diff", timeout=600.0):
    try:
        r = subprocess.run([py, "-m", "airlean.fuzz.runner", "--lib", lib, "--replay", op, str(seed),
                            "--dev", dev, "--out", out, "--oracle", oracle], cwd=str(REPO), env=child_env(),
                           capture_output=True, text=True, timeout=timeout)
        return r.returncode, (r.stdout + r.stderr)[-2000:]
    except subprocess.TimeoutExpired:
        return -999, "timeout (hang)"


def _cpu_replay_clean(rc, tail) -> bool:
    """The CPU replay exited normally and its JSON line reports no exception (the proposal;
    Lean decides it from the same output, Verdict/Observed.lean `cpuReplayClean`)."""
    if rc != 0:
        return False
    for line in reversed((tail or "").strip().splitlines()):
        line = line.strip()
        if line.startswith("{"):
            try:
                return json.loads(line).get("error") is None
            except ValueError:
                return False
    return False


def _known_dead(py, lib, op, seed, oracle, kind):
    """The KnownBug that explains a worker death of `kind` ('crash' / 'hang') on this case, asked
    of the worker's Python (its library version), or None."""
    from airlean.fuzz.triage import KNOWN_BUGS
    try:
        r = subprocess.run([py, "-m", "airlean.fuzz.runner", "--lib", lib, "--replay", op, str(seed),
                            "--oracle", oracle, "--known", kind], cwd=str(REPO), env=child_env(),
                           capture_output=True, text=True, timeout=600.0)
        kid = json.loads(r.stdout.strip().splitlines()[-1]).get("known")
    except (subprocess.TimeoutExpired, ValueError, IndexError, AttributeError):
        return None
    return next((kb for kb in KNOWN_BUGS if kb.id == kid), None)


def crash_triage(py, cur, out, tag, preview=False, hung=0.0):
    """A dead worker is CONFIRMED only if all three fresh GPU replays die from the same
    library-internal signal (triage.INTERNAL_SIGNALS: SIGSEGV / SIGBUS / SIGABRT) without
    out-of-memory or other denylisted text in their output (triage.classify_gpu_error), and the
    CPU replay runs the case without raising. Hangs, SIGKILL (e.g. the OOM killer) and anything
    else stay SUSPECT. `hung`: the seconds after which the supervisor killed the worker on this
    case; the GPU replays then get the case limit and stop at the first one that hangs too.
    A known-bug signature that covers the kind ('crash' / 'hang') and matches the case labels it."""
    from airlean.fuzz.triage import INTERNAL, Triage, classify_gpu_error
    lib, op, seed = cur["lib"], cur["op"], cur["seed"]
    oracle = cur.get("oracle", "diff")
    gpu = []
    for _ in range(3):
        gpu.append(replay(py, lib, op, seed, "gpu", out, oracle, timeout=CASE_LIMIT_S["eval"] if hung else 600.0))
        if hung and gpu[-1][0] == -999:
            break
    cpu = replay(py, lib, op, seed, "cpu", out, oracle)
    died = sum(1 for rc, _ in gpu if rc != 0)
    cls = [classify_gpu_error(tail, signal=-rc) if rc < 0 and rc != -999 else ("unknown", "") for rc, tail in gpu]
    internal = died == 3 and all(c[0] == INTERNAL for c in cls) and len({c[1] for c in cls}) == 1
    cpu_ok = _cpu_replay_clean(*cpu)
    tier = "suspect"
    reason = (f"worker died on this case; replay GPU died {died}/{len(gpu)} ({', '.join(c[1] or 'other' for c in cls)}); "
              f"CPU rc={cpu[0]}{'' if cpu_ok else ' (raised or died)'}")
    if hung:
        reason = (f"worker hung {hung:.0f} s on this case ({cur.get('phase', 'eval')}) and was killed; "
                  f"replay GPU hung {sum(rc == -999 for rc, _ in gpu)}/{len(gpu)}; "
                  f"CPU rc={cpu[0]}{'' if cpu_ok else ' (raised, died or hung)'}")
    if internal and cpu_ok and not hung:
        tier = "confirmed"
    what = "hung" if hung else "died"
    rec = {"id": f"{lib}-{op}-{'hang' if hung else 'crash'}-{seed % 100000}", "tier": tier, "kind": "numeric",
           "lib": lib, "op": op,
           "category": "hang (GPU work never completed)" if hung else "crash (process abort / GPU fault)",
           "message": f"process {what} while running {cur.get('desc', '')[:300]}",
           "reason": reason, "original_seed": seed, "gpu_tail": gpu[0][1][-600:], "cpu_tail": cpu[1][-300:],
           "mismatch": {"kind": "crash"}, "dtype": "", "hits": 1, "time": time.strftime("%Y-%m-%d %H:%M:%S"),
           "repro": f"{py} -m airlean.fuzz.runner --lib {lib} --replay {op} {seed} --dev gpu --oracle {oracle}"}
    Triage._label_known(rec, _known_dead(py, lib, op, seed, oracle, "hang" if hung else "crash"))
    if oracle == "special":
        from airlean.fuzz.runner import gate_special
        gate_special(rec, preview)
    from airlean import observed
    observed.check(rec, "worker-crash", {"gpu": [list(g) for g in gpu], "hung": bool(hung),
                                         "cpu": {"rc": cpu[0], "tail": cpu[1]}})
    with open(os.path.join(out, f"findings{tag}.jsonl"), "a") as f:
        f.write(json.dumps(rec) + "\n")
    return rec


def _large_stride(lib: str):
    if lib == "mlx":
        from airlean.fuzz import large_stride as LS
    elif lib == "torch":
        from airlean.fuzz import large_stride_torch as LS
    else:
        raise SystemExit("--oracle large-stride is implemented for mlx and torch only")
    return LS


def check_ops(lib: str, ops: str, oracle: str = "diff") -> None:
    """UsageError for a comma-separated --ops entry that selects nothing for lib and oracle."""
    if oracle == "large-stride":
        LS = _large_stride(lib)
        valid = {p.name for p in LS.PROBES} | {p.op for p in LS.PROBES}
        check_names(f"large-stride probe for {lib}", [o for o in ops.split(",") if o], valid,
                    match=lambda o: bool(LS.select(o)))
        return
    if oracle == "metamorphic":
        from airlean.fuzz.metamorphic import select
    else:
        from airlean.fuzz.runner import select
    specs = select(lib)
    check_names(f"op for {lib} ({oracle})", [o for o in ops.split(",") if o],
                {s.name for s in specs} | {s.family for s in specs},
                match=lambda o: bool(select(lib, [o])))


def run_large_stride(lib: str, *, ops: str = "", out: str | None = None, tag: str | None = None,
                     python: str | None = None, max_gb: float = 4.5) -> tuple[str, RunStatus]:
    """The large-stride family (airlean/fuzz/large_stride.py for MLX, large_stride_torch.py for
    PyTorch MPS): every selected probe once, each run in a fresh process; findings<tag>.jsonl
    (CONFIRMED / SUSPECT only) and summary<tag>.md."""
    check_ops(lib, ops, "large-stride")
    LS = _large_stride(lib)
    out = str(out or results("fuzz"))
    tag = tag if tag is not None else f"_{lib}_largestride"
    os.makedirs(out, exist_ok=True)
    res = LS.run_family(python or sys.executable, ops, max_gb=max_gb, log=lambda s: print(s, flush=True))
    with open(os.path.join(out, f"findings{tag}.jsonl"), "a") as fh:
        for f in res:
            if f["tier"] in ("CONFIRMED", "SUSPECT"):
                fh.write(json.dumps(f, default=str) + "\n")
    path = os.path.join(out, f"summary{tag}.md")
    ver = next((f.get("version") for f in res if f.get("version")), "?")
    with open(path, "w") as fh:
        fh.write(f"# Large-stride family, {lib} {ver} ({time.strftime('%Y-%m-%d %H:%M')})\n\n")
        fh.write("\n".join(LS.summary_lines(res)) + "\n")
    status = RunStatus([f"large-stride probe {f.get('probe')} did not run: {str(f.get('reason'))[:200]}"
                        for f in res if f["tier"] == "error"])
    return path, status


def run_boundary(lib: str, *, ops: str = "", budget_minutes: float = 10, seed: int = 0, out: str | None = None,
                 tag: str | None = None, python: str | None = None, max_gb: float | None = None,
                 preview: bool = False) -> tuple[str, RunStatus]:
    """The boundary engine (airlean/fuzz/boundary.py): half the budget for its size source in
    the supervised fuzz loop, half for its rows source (each case in fresh processes). One
    findings<tag>.jsonl; summary<tag>.md gets a rows section."""
    from airlean.fuzz import boundary
    out = str(out or results("fuzz"))
    tag = tag if tag is not None else f"_{lib}_boundary"
    py = python or sys.executable
    path, status = run(lib, ops=ops, budget_minutes=budget_minutes / 2, seed=seed, out=out, tag=tag,
                       python=py, oracle="boundary")
    res = boundary.run_rows_sweep(py, lib, [o for o in ops.split(",") if o] or None,
                                  budget_s=budget_minutes * 30, seed=seed, max_gb=max_gb, preview=preview,
                                  log=lambda m: print(m, flush=True))
    with open(os.path.join(out, f"findings{tag}.jsonl"), "a") as fh:
        for r in res:
            if r["tier"] in ("confirmed", "suspect"):
                fh.write(json.dumps(boundary.finding(r, py), default=str) + "\n")
    status.tool_failures += [f"rows case {r['op']} seed {r['seed']} failed: {r['reason'][:200]}"
                             for r in res if r["tier"] == "error" and "timeout" not in r["reason"]]
    with open(path, "a") as fh:
        fh.write("\n".join([""] + boundary.rows_summary(res)) + "\n")
    return path, status


def _run_worker(cmd: list, cur_path: str, deadline: float) -> tuple[int, float]:
    """Run a fuzz worker in its own process group. Kill the group when the case in cur_path stays
    current longer than CASE_LIMIT_S allows for its phase, or when the worker still runs at
    `deadline` (it hangs outside a case). Returns (return code, seconds the killed case had run,
    or 0)."""
    p = subprocess.Popen(cmd, cwd=str(REPO), env=child_env(), start_new_session=True)
    try:
        while True:
            try:
                return p.wait(timeout=POLL_S), 0.0
            except subprocess.TimeoutExpired:
                pass
            try:
                with open(cur_path) as fh:
                    cur = json.load(fh)
            except (OSError, ValueError):
                cur = None
            ran = time.time() - cur.get("t", time.time()) if cur else 0.0
            if (cur and ran > CASE_LIMIT_S[cur.get("phase", "eval")]) or time.time() > deadline:
                os.killpg(p.pid, signal.SIGKILL)
                return p.wait(), ran
    except BaseException:
        os.killpg(p.pid, signal.SIGKILL)   # its own session: Ctrl-C no longer reaches it
        raise


def run(lib: str, *, ops: str = "", budget_minutes: float = 10, seed: int = 0,
        out: str | None = None, tag: str | None = None, python: str | None = None,
        oracle: str = "diff", preview: bool = False) -> tuple[str, RunStatus]:
    """Fuzz `lib` for `budget_minutes`; returns the summary path and the status. oracle: 'diff'
    (GPU vs float64 reference and CPU backend), 'metamorphic' (GPU vs GPU relations,
    airlean/fuzz/metamorphic.py), 'boundary' (diff on the boundary engine's size cases),
    'special' (diff with a special value placed; preview) or 'determinism' (SUSPECT only)."""
    from airlean.fuzz.summary import write_summary
    check_ops(lib, ops, oracle)
    status = RunStatus()
    out = str(out or results("fuzz"))
    tag = tag if tag is not None else {"diff": f"_{lib}", "metamorphic": f"_{lib}_meta"}.get(oracle, f"_{lib}_{oracle}")
    py = python or sys.executable
    os.makedirs(out, exist_ok=True)
    t_end = time.time() + budget_minutes * 60
    restarts = 0
    cur_path = os.path.join(out, f"current{tag}.json")
    while time.time() < t_end - 5:
        if os.path.exists(cur_path):    # a stale case must not take the blame for a new death
            os.remove(cur_path)
        remaining = t_end - time.time()
        cmd = [py, "-m", "airlean.fuzz.runner", "--lib", lib, "--budget-seconds", str(remaining),
               "--seed", str(seed), "--out", out, "--tag", tag, "--oracle", oracle]
        if ops:
            cmd += ["--ops", ops]
        if preview:
            cmd.append("--preview")
        # the last case may start at the end of the budget and then use both phase limits
        rc, hung = _run_worker(cmd, cur_path, t_end + sum(CASE_LIMIT_S.values()))
        if rc == 0:
            break
        if rc == TOOL and not hung:
            status.tool_failures.append(f"the fuzz worker stopped with a tool failure "
                                        f"(log{tag}.txt in {out} says which)")
            break
        restarts += 1
        try:
            with open(cur_path) as fh:
                cur = json.load(fh)
        except (OSError, ValueError):
            # it died (or hung) before its first case: it would do so again
            status.tool_failures.append(f"the fuzz worker exited with code {rc} "
                                        f"before its first case")
            break
        print(f"worker {f'hung {hung:.0f} s' if hung else f'died (rc={rc})'} on {cur['op']} seed {cur['seed']}; "
              f"triaging", flush=True)
        if rc > 0:
            # a Python error escaped the worker (GPU faults and aborts are signals)
            status.tool_failures.append(f"the fuzz worker failed with exit code {rc} "
                                        f"on {cur['op']} seed {cur['seed']}")
        try:
            crash_triage(py, cur, out, tag, preview, hung)
        except ToolError:
            raise
        except Exception as e:  # noqa: BLE001
            status.tool_failures.append(f"crash triage of {cur['op']} seed {cur['seed']} "
                                        f"failed: {type(e).__name__}: {e}")
        seed = seed * 7919 + restarts   # continue with a fresh case stream
        if restarts > 50:
            status.tool_failures.append(f"the fuzz worker died {restarts} times; stopped")
            break
    return write_summary(out, tag, lib), status
