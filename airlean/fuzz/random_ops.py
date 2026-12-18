"""Exact non-statistical invariants for GPU random ops (#59 / C7).

Checks four exact invariant classes on MLX and PyTorch MPS random ops (never statistical or
distribution tests):

* `range`: every drawn element is finite and within the exact interval (`[lo, hi]` for float
  `uniform` / `truncated_normal`, `[lo, hi)` for integer `randint`, `{0, 1}` for `bernoulli`).
* `permutation`: `randperm(n)` / `permutation(n)` sorts to `0..n-1`; `permutation(arr, axis)`
  preserves the multiset along `axis`.
* `zero-support`: zero-probability entries (`p=0`, `logit=-inf`) are never drawn, `p=1` entries
  are always `1`, `replacement=False` draws strictly unique indices per row, and `dropout(p=0)` /
  `dropout(p=1)` act as exact identity / zero.
* `same-seed`: repeating the same op with the same explicit seed/key produces bit-identical output.

Confirmation is decided by Lean (`verdictcheck` `observed` `"random-invariant"`,
`AIRLean.Verdict.Observed.randomInvariant`): an invariant outside the four exact classes can
never be `CONFIRMED`.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from dataclasses import dataclass
from typing import Callable, Optional

import numpy as np

from .. import observed

EXACT_INVARIANTS = ("range", "permutation", "zero-support", "same-seed")


# --------------------------------------------------------------------------- pure exact checkers

def check_range(arr: np.ndarray, lo: float, hi: float, *, hi_exclusive: bool = False) -> Optional[str]:
    """Return a violation description if any element is non-finite or outside `[lo, hi]` / `[lo, hi)`."""
    a = np.asarray(arr)
    if a.size == 0:
        return None
    if a.dtype.kind == "f":
        a64 = a.astype(np.float64)
        if not np.all(np.isfinite(a64)):
            bad = int(np.sum(~np.isfinite(a64)))
            return f"{bad}/{a64.size} non-finite element(s)"
        hi_ok = (a64 < hi) if hi_exclusive else (a64 <= hi)
        ok = (a64 >= lo) & hi_ok
        if not np.all(ok):
            bad = int(np.sum(~ok))
            op = "<" if hi_exclusive else "<="
            return f"{bad}/{a64.size} element(s) outside [{lo}, {hi}{')' if hi_exclusive else ']'} (min={float(a64.min())}, max={float(a64.max())}, want {lo} <= x {op} {hi})"
        return None
    a64 = a.astype(np.int64)
    hi_ok = (a64 < hi) if hi_exclusive else (a64 <= hi)
    ok = (a64 >= lo) & hi_ok
    if not np.all(ok):
        bad = int(np.sum(~ok))
        return f"{bad}/{a64.size} integer element(s) outside [{lo}, {hi}{')' if hi_exclusive else ']'} (min={int(a64.min())}, max={int(a64.max())})"
    return None


def check_permutation(arr: np.ndarray, expected: Optional[np.ndarray] = None, *,
                      axis: int = -1) -> Optional[str]:
    """Return a violation description if `arr` is not an exact permutation of `0..n-1` (when
    `expected` is None) or of `expected` along `axis`."""
    a = np.asarray(arr)
    if expected is None:
        flat = a.reshape(-1)
        want = np.arange(flat.size, dtype=flat.dtype)
        if not np.array_equal(np.sort(flat), want):
            return f"not a permutation of 0..{flat.size - 1} (unique={np.unique(flat).size}, min={flat.min()}, max={flat.max()})"
        return None
    exp = np.asarray(expected)
    if a.shape != exp.shape:
        return f"shape mismatch: got {a.shape}, expected {exp.shape}"
    if not np.array_equal(np.sort(a, axis=axis), np.sort(exp, axis=axis)):
        return f"permuted array along axis {axis} does not preserve the multiset"
    return None


def check_zero_support(drawn: np.ndarray, allowed_indices: list[int] | np.ndarray, *,
                       no_replacement: bool = False) -> Optional[str]:
    """Return a violation description if any drawn index lies outside `allowed_indices` (i.e. came
    from a zero-probability category) or repeats in a row when `no_replacement=True`."""
    a = np.asarray(drawn, dtype=np.int64)
    allowed = np.asarray(allowed_indices, dtype=np.int64)
    in_supp = np.isin(a, allowed)
    if not np.all(in_supp):
        bad = np.unique(a[~in_supp]).tolist()[:8]
        return f"drew zero-probability category index(es) {bad} (allowed: {allowed.tolist()})"
    if no_replacement and a.size > 0:
        rows = a.reshape(-1, a.shape[-1]) if a.ndim >= 1 else a.reshape(1, -1)
        for r_idx, row in enumerate(rows):
            if np.unique(row).size != row.size:
                return f"duplicate index in replacement=False draw at row {r_idx}: {row.tolist()[:12]}"
    return None


def check_same_seed(out1: np.ndarray, out2: np.ndarray) -> Optional[str]:
    """Return a violation description if two same-seed runs are not bit-identical."""
    a, b = np.asarray(out1), np.asarray(out2)
    if a.shape != b.shape or a.dtype != b.dtype:
        return f"shape/dtype mismatch between same-seed runs: {(a.shape, a.dtype)} vs {(b.shape, b.dtype)}"
    if a.size == 0:
        return None
    ab = np.ascontiguousarray(a).view(np.uint8)
    bb = np.ascontiguousarray(b).view(np.uint8)
    if not np.array_equal(ab, bb):
        diff = int(np.sum(a != b))
        return f"same-seed runs differ in {diff}/{a.size} element(s)"
    return None


# --------------------------------------------------------------------------- live probe suite

@dataclass(frozen=True)
class RandomCheck:
    name: str
    lib: str
    invariant: str          # one of EXACT_INVARIANTS
    run: Callable[[str, int], Optional[str]]  # (device: 'gpu'|'cpu', seed: int) -> violation or None


def _torch_checks() -> list[RandomCheck]:
    def _dev(device: str) -> str:
        return "mps" if device == "gpu" else "cpu"

    def _uniform(dt_name: str, lo: float, hi: float):
        def fn(device: str, seed: int) -> Optional[str]:
            import torch
            d = _dev(device)
            dt = getattr(torch, dt_name)
            g = torch.Generator(device=d).manual_seed(seed)
            x = torch.empty((32, 64), device=d, dtype=dt).uniform_(lo, hi, generator=g)
            if d == "mps":
                torch.mps.synchronize()
            return check_range(x.float().cpu().numpy(), lo, hi, hi_exclusive=False)
        return fn

    def _randint(lo: int, hi: int):
        def fn(device: str, seed: int) -> Optional[str]:
            import torch
            d = _dev(device)
            g = torch.Generator(device=d).manual_seed(seed)
            x = torch.randint(lo, hi, (32, 64), device=d, generator=g)
            if d == "mps":
                torch.mps.synchronize()
            return check_range(x.cpu().numpy(), lo, hi, hi_exclusive=True)
        return fn

    def _randperm(n: int):
        def fn(device: str, seed: int) -> Optional[str]:
            import torch
            d = _dev(device)
            g = torch.Generator(device=d).manual_seed(seed)
            x = torch.randperm(n, device=d, generator=g)
            if d == "mps":
                torch.mps.synchronize()
            return check_permutation(x.cpu().numpy())
        return fn

    def _multinomial(replacement: bool):
        def fn(device: str, seed: int) -> Optional[str]:
            import torch
            d = _dev(device)
            g = torch.Generator(device=d).manual_seed(seed)
            probs = torch.tensor([[0.0, 0.25, 0.0, 0.25, 0.5, 0.0]] * 8, device=d, dtype=torch.float32)
            k = 3 if not replacement else 64
            x = torch.multinomial(probs, k, replacement=replacement, generator=g)
            if d == "mps":
                torch.mps.synchronize()
            return check_zero_support(x.cpu().numpy(), [1, 3, 4], no_replacement=not replacement)
        return fn

    def _bernoulli_det(device: str, seed: int) -> Optional[str]:
        import torch
        d = _dev(device)
        g = torch.Generator(device=d).manual_seed(seed)
        p = torch.tensor([0.0, 1.0] * 128, device=d, dtype=torch.float32)
        x = torch.bernoulli(p, generator=g)
        if d == "mps":
            torch.mps.synchronize()
        got = x.cpu().numpy()
        want = np.array([0.0, 1.0] * 128, dtype=np.float32)
        if not np.array_equal(got, want):
            return f"bernoulli(0/1) violated deterministic support ({int(np.sum(got != want))} bad)"
        return None

    def _dropout_extremes(device: str, seed: int) -> Optional[str]:
        import torch
        import torch.nn.functional as F
        d = _dev(device)
        x = torch.arange(256, device=d, dtype=torch.float32) - 100.0
        y0 = F.dropout(x, p=0.0, training=True)
        y1 = F.dropout(x, p=1.0, training=True)
        if d == "mps":
            torch.mps.synchronize()
        if not np.array_equal(y0.cpu().numpy(), x.cpu().numpy()):
            return "dropout(p=0.0) altered input values"
        if not np.all(y1.cpu().numpy() == 0.0):
            return "dropout(p=1.0) produced non-zero elements"
        return None

    def _same_seed(op: str):
        def fn(device: str, seed: int) -> Optional[str]:
            import torch
            d = _dev(device)

            def draw():
                g = torch.Generator(device=d).manual_seed(seed)
                if op == "normal":
                    t = torch.randn((32, 64), device=d, dtype=torch.float32, generator=g)
                elif op == "uniform":
                    t = torch.empty((32, 64), device=d, dtype=torch.float32).uniform_(-1.0, 1.0, generator=g)
                else:
                    t = torch.randperm(513, device=d, generator=g)
                if d == "mps":
                    torch.mps.synchronize()
                return t.cpu().numpy()
            return check_same_seed(draw(), draw())
        return fn

    return [
        RandomCheck("uniform_f32", "torch", "range", _uniform("float32", -3.5, 4.25)),
        RandomCheck("uniform_f16", "torch", "range", _uniform("float16", -2.0, 5.0)),
        RandomCheck("uniform_bf16", "torch", "range", _uniform("bfloat16", -2.0, 5.0)),
        RandomCheck("randint", "torch", "range", _randint(-17, 29)),
        RandomCheck("randperm_513", "torch", "permutation", _randperm(513)),
        RandomCheck("multinomial_replace", "torch", "zero-support", _multinomial(True)),
        RandomCheck("multinomial_noreplace", "torch", "zero-support", _multinomial(False)),
        RandomCheck("bernoulli_01", "torch", "zero-support", _bernoulli_det),
        RandomCheck("dropout_01", "torch", "zero-support", _dropout_extremes),
        RandomCheck("same_seed_normal", "torch", "same-seed", _same_seed("normal")),
        RandomCheck("same_seed_uniform", "torch", "same-seed", _same_seed("uniform")),
        RandomCheck("same_seed_randperm", "torch", "same-seed", _same_seed("randperm")),
    ]


def _mlx_checks() -> list[RandomCheck]:
    def _stream(mx, device: str):
        return mx.gpu if device == "gpu" else mx.cpu

    def _uniform(dt_name: str, lo: float, hi: float):
        def fn(device: str, seed: int) -> Optional[str]:
            import mlx.core as mx
            with mx.stream(_stream(mx, device)):
                x = mx.random.uniform(lo, hi, shape=(32, 64), dtype=getattr(mx, dt_name), key=mx.random.key(seed))
                mx.eval(x)
                return check_range(np.array(x.astype(mx.float32)), lo, hi, hi_exclusive=False)
        return fn

    def _randint(lo: int, hi: int):
        def fn(device: str, seed: int) -> Optional[str]:
            import mlx.core as mx
            with mx.stream(_stream(mx, device)):
                x = mx.random.randint(lo, hi, shape=(32, 64), key=mx.random.key(seed))
                mx.eval(x)
                return check_range(np.array(x), lo, hi, hi_exclusive=True)
        return fn

    def _trunc_normal(lo: float, hi: float):
        def fn(device: str, seed: int) -> Optional[str]:
            import mlx.core as mx
            with mx.stream(_stream(mx, device)):
                x = mx.random.truncated_normal(lo, hi, shape=(32, 64), dtype=mx.float32, key=mx.random.key(seed))
                mx.eval(x)
                return check_range(np.array(x), lo, hi, hi_exclusive=False)
        return fn

    def _perm_n(n: int):
        def fn(device: str, seed: int) -> Optional[str]:
            import mlx.core as mx
            with mx.stream(_stream(mx, device)):
                x = mx.random.permutation(n, key=mx.random.key(seed))
                mx.eval(x)
                return check_permutation(np.array(x))
        return fn

    def _perm_arr(device: str, seed: int) -> Optional[str]:
        import mlx.core as mx
        base = np.arange(4 * 33, dtype=np.int32).reshape(4, 33)
        with mx.stream(_stream(mx, device)):
            x = mx.random.permutation(mx.array(base), axis=1, key=mx.random.key(seed))
            mx.eval(x)
            return check_permutation(np.array(x), base, axis=1)

    def _categorical(device: str, seed: int) -> Optional[str]:
        import mlx.core as mx
        with mx.stream(_stream(mx, device)):
            logits = mx.array([[-float("inf"), 0.0, -float("inf"), 0.5, -float("inf")]] * 8, dtype=mx.float32)
            x = mx.random.categorical(logits, num_samples=64, key=mx.random.key(seed))
            mx.eval(x)
            return check_zero_support(np.array(x), [1, 3])

    def _bernoulli_det(device: str, seed: int) -> Optional[str]:
        import mlx.core as mx
        with mx.stream(_stream(mx, device)):
            p = mx.array([0.0, 1.0] * 128, dtype=mx.float32)
            x = mx.random.bernoulli(p, key=mx.random.key(seed))
            mx.eval(x)
            got = np.array(x)
            want = np.array([False, True] * 128)
            if not np.array_equal(got, want):
                return f"bernoulli(0/1) violated deterministic support ({int(np.sum(got != want))} bad)"
            return None

    def _same_seed(op: str):
        def fn(device: str, seed: int) -> Optional[str]:
            import mlx.core as mx

            def draw():
                with mx.stream(_stream(mx, device)):
                    k = mx.random.key(seed)
                    if op == "normal":
                        t = mx.random.normal((32, 64), dtype=mx.float32, key=k)
                    elif op == "uniform":
                        t = mx.random.uniform(-1.0, 1.0, shape=(32, 64), dtype=mx.float32, key=k)
                    else:
                        t = mx.random.permutation(513, key=k)
                    mx.eval(t)
                    return np.array(t)
            return check_same_seed(draw(), draw())
        return fn

    return [
        RandomCheck("uniform_f32", "mlx", "range", _uniform("float32", -3.5, 4.25)),
        RandomCheck("uniform_f16", "mlx", "range", _uniform("float16", -2.0, 5.0)),
        RandomCheck("uniform_bf16", "mlx", "range", _uniform("bfloat16", -2.0, 5.0)),
        RandomCheck("randint", "mlx", "range", _randint(-17, 29)),
        RandomCheck("truncated_normal", "mlx", "range", _trunc_normal(-1.5, 2.5)),
        RandomCheck("permutation_513", "mlx", "permutation", _perm_n(513)),
        RandomCheck("permutation_arr", "mlx", "permutation", _perm_arr),
        RandomCheck("categorical_zero_support", "mlx", "zero-support", _categorical),
        RandomCheck("bernoulli_01", "mlx", "zero-support", _bernoulli_det),
        RandomCheck("same_seed_normal", "mlx", "same-seed", _same_seed("normal")),
        RandomCheck("same_seed_uniform", "mlx", "same-seed", _same_seed("uniform")),
        RandomCheck("same_seed_permutation", "mlx", "same-seed", _same_seed("permutation")),
    ]


def checks_for(lib: str) -> list[RandomCheck]:
    if lib == "torch":
        return _torch_checks()
    if lib == "mlx":
        return _mlx_checks()
    raise ValueError(f"unknown library: {lib}")


def _fresh_reproduce(lib: str, check_name: str, seed: int) -> str:
    code = (
        "import json, sys; from airlean.fuzz.random_ops import checks_for; "
        "c = {x.name: x for x in checks_for(sys.argv[1])}[sys.argv[2]]; "
        "v = c.run('gpu', int(sys.argv[3])); "
        "print('FRESH ' + json.dumps({'violated': v is not None, 'why': v}))"
    )
    try:
        r = subprocess.run([sys.executable, "-c", code, lib, check_name, str(seed)],
                           capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    except OSError as e:
        return f"ERROR({type(e).__name__})"
    for ln in r.stdout.splitlines():
        if ln.startswith("FRESH "):
            try:
                d = json.loads(ln[6:])
            except ValueError:
                return "ERROR(bad-json)"
            return "REPRODUCED" if d.get("violated") else "CLEAN"
    return f"ERROR(rc={r.returncode})"


def judge_violation(invariant: str, violated: bool, reps: int, cpu_ok: bool, fresh: str) -> tuple[str, str]:
    """Ask Lean (`verdictcheck` `observed` `random-invariant`) whether a random-op invariant
    violation is CONFIRMED or SUSPECT."""
    ok, note = observed.decide("random-invariant", {
        "invariant": invariant,
        "violated": bool(violated),
        "reps": int(reps),
        "cpu_ok": bool(cpu_ok),
        "fresh": fresh,
    })
    return ("confirmed" if ok else "suspect"), note


def run_suite(lib: str, *, seed: int = 0, fresh: bool = True) -> list[dict]:
    """Run all exact random-op invariant checks for `lib`; return finding records for any violations."""
    findings: list[dict] = []
    for chk in checks_for(lib):
        try:
            why = chk.run("gpu", seed)
            if why is None:
                continue
            reps = 1
            for _ in range(2):
                if chk.run("gpu", seed) is not None:
                    reps += 1
            cpu_why = chk.run("cpu", seed)
            cpu_ok = cpu_why is None
            fr = _fresh_reproduce(lib, chk.name, seed) if fresh else "SKIPPED"
            tier, note = judge_violation(chk.invariant, True, reps, cpu_ok, fr)
            findings.append({
                "lib": lib,
                "check": chk.name,
                "invariant": chk.invariant,
                "tier": tier,
                "reps": reps,
                "cpu_ok": cpu_ok,
                "fresh": fr,
                "message": why,
                "lean": note,
            })
        except Exception as exc:  # noqa: BLE001 - one failing check must not abort the suite
            findings.append({
                "lib": lib,
                "check": chk.name,
                "invariant": chk.invariant,
                "tier": "suspect",
                "reps": 0,
                "cpu_ok": False,
                "fresh": f"ERROR({type(exc).__name__})",
                "message": f"check error: {type(exc).__name__}: {exc}",
                "lean": "unchecked: check raised an exception",
            })
    return findings


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m airlean.fuzz.random_ops")
    ap.add_argument("--lib", choices=("torch", "mlx"), required=True)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    fs = run_suite(a.lib, seed=a.seed)
    print(json.dumps({"lib": a.lib, "seed": a.seed, "checks": len(checks_for(a.lib)), "findings": fs}, indent=2))
    return 1 if any(f["tier"] == "confirmed" for f in fs) else 0


if __name__ == "__main__":
    raise SystemExit(main())
