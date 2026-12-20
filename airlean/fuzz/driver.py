"""Supervisor for the API-level differential fuzzer (`airlean dev fuzz`).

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

from airlean.engine import loadwait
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
    at nice 20, once the 1-minute load is at most $AIRLEAN_MAX_LOAD (airlean.engine.loadwait; waiting up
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
    from airlean.engine import findings as FD
    from airlean.lean import observed, seal
    with seal.ensure_session() as (seal_log, _owned):
        observed.check(rec, "worker-crash", {"gpu": [list(g) for g in gpu], "hung": bool(hung),
                                             "cpu": {"rc": cpu[0], "tail": cpu[1]}})
        FD.cap_untested_dict(rec, source="worker-crash", kind="worker-crash")
        seal.verify_dict_records([rec], seal_log, source="worker-crash",
                                 kind_fn=lambda _r: "worker-crash")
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
                       python=py, oracle="boundary", max_gb=max_gb)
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
        oracle: str = "diff", preview: bool = False, max_gb: float | None = None) -> tuple[str, RunStatus]:
    """Fuzz `lib` for `budget_minutes`; returns the summary path and the status. oracle: 'diff'
    (GPU vs float64 reference and CPU backend), 'metamorphic' (GPU vs GPU relations,
    airlean/fuzz/metamorphic.py), 'boundary' (diff on the boundary engine's size cases),
    'special' (diff with a special value placed) or 'determinism' (SUSPECT only)."""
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
        if max_gb is not None:
            cmd += ["--max-gb", str(max_gb)]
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


def run_directed_shapes(
    rec_path: str,
    *,
    cmd_template: list[str] | None = None,
    out: str | None = None,
    tag: str | None = None,
    max_proposals: int = 16,
) -> tuple[str, list, RunStatus]:
    """Synthesize boundary shapes from a recording's AIR constants (`airlean.fuzz.shapes`),
    optionally recording and analysing each shape with `cmd_template` (replacing `{shape}`)."""
    from pathlib import Path

    from airlean.fuzz import shapes as shmod

    status = RunStatus()
    out_dir = Path(out or results("fuzz"))
    out_dir.mkdir(parents=True, exist_ok=True)
    tag = tag if tag is not None else "_directed_shapes"
    consts_by_kernel = shmod.extract_recording_constants(Path(rec_path))
    proposals: list = []
    seen_shapes: set[tuple[int, ...]] = set()
    for kc in consts_by_kernel.values():
        for p in shmod.synthesize_shapes(kc):
            if p.shape not in seen_shapes:
                seen_shapes.add(p.shape)
                proposals.append(p)
                if len(proposals) >= max(1, max_proposals):
                    break
        if len(proposals) >= max(1, max_proposals):
            break
    findings: list = []
    rows = []
    if cmd_template:
        def _cmd(prop):
            s = ",".join(str(x) for x in prop.shape)
            parts = [w.replace("{shape}", s) for w in cmd_template]
            if not any("{shape}" in w for w in cmd_template):
                parts.append(s)
            return parts

        camp = shmod.run_directed_campaign(_cmd, proposals, out_dir / f"directed{tag}")
        for r in camp:
            findings.extend(r.findings)
            rows.append({
                "shape": list(r.proposal.shape),
                "reason": r.proposal.reason,
                "source_const": r.proposal.source_const,
                "dispatches": r.dispatches,
                "findings": len(r.findings),
                "recording": str(r.recording),
            })
    else:
        rows = [
            {"shape": list(p.shape), "reason": p.reason, "source_const": p.source_const}
            for p in proposals
        ]
    summary = out_dir / f"directed_shapes{tag}.json"
    summary.write_text(json.dumps({
        "recording": str(rec_path),
        "kernels": {
            k: {
                "tile_candidates": list(kc.tile_candidates()),
                "divisors": list(kc.divisors),
                "masks": list(kc.masks),
                "thresholds": list(kc.thresholds),
            }
            for k, kc in consts_by_kernel.items()
        },
        "proposals": rows,
        "findings": len(findings),
    }, indent=2) + "\n")
    return str(summary), findings, status


def run_fused_optim(
    lib: str,
    *,
    ops: str = "",
    seed: int = 0,
    out: str | None = None,
    tag: str | None = None,
) -> tuple[str, list, RunStatus]:
    """Run fused vs unfused optimizer differential checks (`airlean.fuzz.fused_optim`)."""
    from pathlib import Path

    from airlean.dispatch import SUSPECT, Finding
    from airlean.errors import UsageError
    from airlean.fuzz import fused_optim

    if lib != "torch":
        raise UsageError("--oracle fused-optim supports --lib torch")
    status = RunStatus()
    out_dir = Path(out or results("fuzz"))
    out_dir.mkdir(parents=True, exist_ok=True)
    tag = tag if tag is not None else f"_{lib}_fused_optim"
    kinds = [k.strip() for k in ops.split(",") if k.strip()] if ops else ["adam", "adamw", "sgd"]
    rows = []
    findings: list[Finding] = []
    for kind in kinds:
        for dtype in ("float32", "float16"):
            res = fused_optim.run_torch_optimizer(kind, dtype=dtype, steps=3, seed=seed)
            rows.append({
                "kind": kind, "dtype": dtype, "ok": res.ok, "tier": res.tier,
                "max_err": res.max_err, "max_ratio": res.max_ratio, "detail": res.detail,
            })
            if not res.ok:
                findings.append(Finding(
                    kind="fused-optimizer-mismatch",
                    tier=SUSPECT,
                    kernel=f"torch.optim.{kind}",
                    message=f"fused {kind} ({dtype}) diverged from unfused reference "
                            f"(max_err={res.max_err:.3g}, max_ratio={res.max_ratio:.3g}): {res.detail}",
                    details={"source": "fused-optim", "optimizer": kind, "dtype": dtype,
                             "max_err": res.max_err, "max_ratio": res.max_ratio},
                ))
    summary = out_dir / f"fused_optim{tag}.json"
    summary.write_text(json.dumps({"lib": lib, "seed": seed, "results": rows}, indent=2) + "\n")
    return str(summary), findings, status


def run_random_ops(
    lib: str,
    *,
    seed: int = 0,
    out: str | None = None,
    tag: str | None = None,
    fresh: bool = True,
) -> tuple[str, list, RunStatus]:
    """Run invariant checks for GPU random-number ops (`airlean.fuzz.random_ops`)."""
    from pathlib import Path

    from airlean.dispatch import CONFIRMED, SUSPECT, Finding
    from airlean.engine import findings as FD
    from airlean.fuzz import random_ops
    from airlean.lean import seal

    status = RunStatus()
    out_dir = Path(out or results("fuzz"))
    out_dir.mkdir(parents=True, exist_ok=True)
    tag = tag if tag is not None else f"_{lib}_random_ops"
    checks = random_ops.checks_for(lib)
    with seal.ensure_session() as (seal_log, _owned):
        rows = random_ops.run_suite(lib, seed=seed, fresh=fresh)
        for r in rows:
            FD.cap_untested_dict(r, source="random-invariant")
        seal.verify_dict_records(rows, seal_log, source="random-invariant",
                                 kind_fn=lambda _r: "random-invariant")
    findings: list[Finding] = []
    for r in rows:
        tier = CONFIRMED if r.get("tier") == CONFIRMED else SUSPECT
        findings.append(Finding(
            kind="random-invariant",
            tier=tier,
            kernel=f"{lib}.{r['check']}",
            message=f"random op invariant {r['invariant']} failed: {r.get('message') or r.get('lean')}",
            details={"source": "random-invariant", **r},
        ))
    summary = out_dir / f"random_ops{tag}.json"
    summary.write_text(json.dumps({
        "lib": lib, "seed": seed, "checks": len(checks), "violations": rows,
    }, indent=2) + "\n")
    return str(summary), findings, status


def run_layout_mismatch(
    lib: str,
    *,
    ops: str = "",
    seed: int = 0,
    out: str | None = None,
    tag: str | None = None,
) -> tuple[str, list, RunStatus]:
    """Run outside-view non-interference and contiguous-copy layout checks via
    `airlean.gpu.noninterference.check_recorded_op` on non-contiguous GPU views."""
    from pathlib import Path

    import numpy as np

    from airlean.engine import findings as FD
    from airlean.gpu.noninterference import RecordedOp, RecordedTensor, check_recorded_op
    from airlean.lean import seal

    status = RunStatus()
    out_dir = Path(out or results("fuzz"))
    out_dir.mkdir(parents=True, exist_ok=True)
    tag = tag if tag is not None else f"_{lib}_layout_mismatch"
    rng = np.random.default_rng(seed)

    # 3x4 view inside a 6x8 backing buffer (non-zero byte offset + non-contiguous row stride + padding)
    base = rng.standard_normal((6, 8)).astype(np.float32)
    rt = RecordedTensor(
        storage=base.tobytes(),
        offset_bytes=9 * 4,
        shape=(3, 4),
        strides_bytes=(8 * 4, 4),
        dtype="float32",
        itemsize=4,
    )

    want = {k.strip() for k in ops.split(",") if k.strip()} if ops else {"neg", "abs", "relu"}
    findings: list = []
    checked = []

    with seal.ensure_session() as (seal_log, _owned):
        if lib == "mlx":
            import mlx.core as mx

            def _to_mlx_view(t: RecordedTensor):
                arr = mx.array(np.frombuffer(t.storage, dtype=np.dtype(t.dtype)))
                elem_strides = tuple(s // t.itemsize for s in t.strides_bytes)
                return mx.as_strided(arr, shape=t.shape, strides=elem_strides, offset=t.offset_bytes // t.itemsize)

            op_fns = {
                "neg": (lambda x: -x, True),
                "abs": (lambda x: mx.abs(x), True),
                "relu": (lambda x: mx.maximum(x, 0), True),
            }
            for name, (fn, exact) in op_fns.items():
                if name not in want:
                    continue

                def _run(ts, fn=fn):
                    y = fn(_to_mlx_view(ts[0]))
                    mx.eval(y)
                    return [np.array(y)]

                fs = check_recorded_op(RecordedOp(lib="mlx", op=name, inputs=[rt], run=_run, exact=exact))
                findings.extend(fs)
                checked.append({"op": name, "findings": len(fs)})
        else:
            import torch

            dev = "mps" if torch.backends.mps.is_available() else "cpu"

            def _to_torch_view(t: RecordedTensor):
                arr = torch.from_numpy(np.frombuffer(t.storage, dtype=np.dtype(t.dtype)).copy()).to(dev)
                elem_strides = tuple(s // t.itemsize for s in t.strides_bytes)
                return torch.as_strided(arr, size=t.shape, stride=elem_strides,
                                        storage_offset=t.offset_bytes // t.itemsize)

            op_fns = {
                "neg": (lambda x: -x, True),
                "abs": (lambda x: torch.abs(x), True),
                "relu": (lambda x: torch.relu(x), True),
            }
            for name, (fn, exact) in op_fns.items():
                if name not in want:
                    continue

                def _run(ts, fn=fn):
                    y = fn(_to_torch_view(ts[0]))
                    if dev == "mps":
                        torch.mps.synchronize()
                    return [y.detach().cpu().numpy()]

                fs = check_recorded_op(RecordedOp(lib="torch", op=name, inputs=[rt], run=_run, exact=exact))
                findings.extend(fs)
                checked.append({"op": name, "findings": len(fs)})
        FD.cap_untested(findings)
        findings = FD.guard_tiers(findings)
        seal.verify_seals(findings, seal_log)

    summary = out_dir / f"layout_mismatch{tag}.json"
    summary.write_text(json.dumps({
        "lib": lib, "seed": seed, "checked": checked, "findings": len(findings),
    }, indent=2) + "\n")
    return str(summary), findings, status


def run_cross_framework(ops=None, *, seed: int = 0, out: str | None = None,
                        tag: str = "", cases_per_op: int = 3) -> tuple[str, list, RunStatus]:
    """Run the 3-way MLX-vs-PyTorch-vs-Lean cross-framework differential oracle."""
    from airlean.dispatch import SUSPECT, Finding

    from .cross_framework import run_cross_framework as _run_cf

    op_list = [x.strip() for x in ops.split(",") if x.strip()] if isinstance(ops, str) else ops
    out_path, rows, _summary = _run_cf(ops=op_list, seed=seed, cases_per_op=cases_per_op, out=out, tag=tag)
    findings = [
        Finding(
            kind="numeric",
            tier=str(r.get("tier") or SUSPECT),
            kernel=f"{r['lib']}.{r['op']}",
            message=f"{r['lib']}.{r['op']} ({r['dtype']}) vs {r['other_lib']}: "
                    f"got {r.get('got')!r} vs {r.get('other_got')!r} at {r.get('where')}",
            details=dict(r.get("details") or {}),
        )
        for r in rows
    ]
    return out_path, findings, RunStatus()


def run_fused_dag(lib: str = "mlx", *, seeds: int = 10, dtypes: tuple[str, ...] = ("float32", "bfloat16"),
                  exact_int: bool = False, out: str | None = None, tag: str = "") -> tuple[str, list[dict], RunStatus]:
    """Run random fused elementwise DAGs (`mx.compile` / `torch.compile`) decided by Lean
    `fuzzcheck` (`kDag`) and gated through `verdictcheck` `observed` `"fused-dag"`."""
    from pathlib import Path

    from airlean.engine import findings as FD
    from airlean.lean import observed, seal

    from .fused_dag import generate_dag, run_mlx_dag, run_torch_dag

    if lib not in ("mlx", "torch"):
        raise ValueError(f"unsupported lib {lib!r}")
    out_dir = Path(out or results("fuzz"))
    out_dir.mkdir(parents=True, exist_ok=True)
    runner_fn = run_mlx_dag if lib == "mlx" else run_torch_dag
    findings: list[dict] = []
    checked = 0
    with seal.ensure_session() as (seal_log, _owned):
        for dt in dtypes:
            for s in range(int(seeds)):
                dag = generate_dag(s, exact_int=exact_int)
                res = runner_fn(dag, dtype=dt)
                checked += 1
                if res.get("status") != "mismatch":
                    continue
                # Reproduce 2 more times in-process (total 3) + fresh-process verification
                reps = 1
                for _ in range(2):
                    r2 = runner_fn(dag, dtype=dt)
                    if (
                        r2.get("status") == "mismatch"
                        and r2.get("fuzzcheck") == "confirmed"
                        and r2.get("eager") == "within"
                    ):
                        reps += 1
                fresh_cmd = [
                    sys.executable, "-m", "airlean.fuzz.fused_dag",
                    "--lib", lib, "--dtype", dt, "--seed", str(s), "--count", "1",
                    *(["--exact-int"] if exact_int else []),
                ]
                fresh = "NOT_REPRODUCED"
                try:
                    cp = subprocess.run(fresh_cmd, cwd=str(REPO), env=child_env(),
                                        capture_output=True, text=True, timeout=180)
                except subprocess.TimeoutExpired:
                    cp = None
                if cp is not None and cp.returncode == 1:
                    try:
                        payload = json.loads(cp.stdout)
                    except ValueError:
                        payload = None
                    if isinstance(payload, dict):
                        rows = payload.get("results") or []
                        if any(
                            isinstance(row, dict)
                            and row.get("seed") == s
                            and row.get("status") == "mismatch"
                            and row.get("fuzzcheck") == "confirmed"
                            and row.get("eager") == "within"
                            for row in rows
                        ):
                            fresh = "REPRODUCED"
                rec = {
                    "id": f"{lib}-fused-dag-{dt}-{s}",
                    "tier": "confirmed",
                    "kind": "numeric",
                    "lib": lib,
                    "op": "fused_dag",
                    "dtype": dt,
                    "seed": s,
                    "exact_int": exact_int,
                    "message": res.get("detail", "fused DAG mismatch"),
                    "fuzzcheck": res.get("fuzzcheck", "unchecked"),
                    "eager": res.get("eager", "unchecked"),
                    "reps": reps,
                    "fresh": fresh,
                }
                observed.check(rec, "fused-dag", {
                    "fuzzcheck": rec["fuzzcheck"],
                    "eager": rec["eager"],
                    "specials": bool(res.get("specials", False)),
                    "reps": reps,
                    "fresh": fresh,
                })
                FD.cap_untested_dict(rec, source="fused-dag", kind="fused-dag")
                findings.append(rec)
        seal.verify_dict_records(findings, seal_log, source="fused-dag",
                                 kind_fn=lambda _r: "fused-dag")
    summary = out_dir / f"fused_dag{tag}.json"
    summary.write_text(json.dumps({
        "lib": lib, "checked": checked, "findings": findings,
    }, indent=2) + "\n")
    return str(summary), findings, RunStatus()
