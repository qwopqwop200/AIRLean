"""Fused vs non-fused optimizer differential checker (class `round`, #61 / C14).

Compares PyTorch MPS fused optimizers (`Adam`, `AdamW`, `SGD` with `fused=True`) against
their non-fused reference implementation (`fused=False, foreach=False`) over multi-tensor
parameter lists of varied shapes. Because fused and unfused updates reassociate float
arithmetic and may contract FMAs, mismatches are classified as `round` (`SUSPECT` when the
difference exceeds the `round` bound, never promoted to `CONFIRMED` on float rounding alone).
"""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass

import numpy as np

from . import dtypes as D


@dataclass(frozen=True)
class OptimResult:
    ok: bool
    cls: str          # always "round"
    tier: str         # "pass" | "suspect"
    max_err: float
    max_ratio: float
    detail: str = ""


def round_bound(dtype: str, p_ref: np.ndarray, p_fused: np.ndarray, *,
                lr: float, steps: int, tol_scale: float = 64.0) -> np.ndarray:
    """Per-element `round`-class tolerance for `steps` optimizer updates at learning rate `lr`."""
    u = float(D.u(dtype))
    mag = np.maximum(np.maximum(np.abs(p_ref), np.abs(p_fused)), 1.0)
    return tol_scale * u * (mag + max(steps, 1) * abs(float(lr)) * 4.0)


def compare_steps(fused_arrays: list[np.ndarray], ref_arrays: list[np.ndarray], *,
                  dtype: str, lr: float, steps: int, tol_scale: float = 64.0) -> OptimResult:
    """Compare parameter arrays produced by fused vs non-fused optimizer steps under class `round`."""
    if len(fused_arrays) != len(ref_arrays):
        return OptimResult(False, "round", "suspect", float("inf"), float("inf"),
                           f"parameter count differs: {len(fused_arrays)} vs {len(ref_arrays)}")
    worst_err = 0.0
    worst_ratio = 0.0
    for idx, (fa, ra) in enumerate(zip(fused_arrays, ref_arrays)):
        f64 = np.asarray(fa, dtype=np.float64)
        r64 = np.asarray(ra, dtype=np.float64)
        if f64.shape != r64.shape:
            return OptimResult(False, "round", "suspect", float("inf"), float("inf"),
                               f"param[{idx}] shape differs: {f64.shape} vs {r64.shape}")
        if not np.array_equal(np.isfinite(f64), np.isfinite(r64)):
            return OptimResult(False, "round", "suspect", float("inf"), float("inf"),
                               f"param[{idx}] finite/non-finite mismatch")
        if f64.size == 0:
            continue
        fin = np.isfinite(f64) & np.isfinite(r64)
        if not np.any(fin):
            continue
        err = np.abs(f64[fin] - r64[fin])
        bnd = round_bound(dtype, r64[fin], f64[fin], lr=lr, steps=steps, tol_scale=tol_scale)
        ratio = err / np.maximum(bnd, 1e-38)
        me = float(np.max(err))
        mr = float(np.max(ratio))
        if me > worst_err:
            worst_err = me
        if mr > worst_ratio:
            worst_ratio = mr
        if mr > 1.0:
            pos = int(np.argmax(ratio))
            return OptimResult(
                False, "round", "suspect", worst_err, worst_ratio,
                f"param[{idx}] exceeded round bound (err={me:.3e}, ratio={mr:.2f}x, "
                f"fused={float(f64[fin][pos]):.6g}, ref={float(r64[fin][pos]):.6g})",
            )
    return OptimResult(True, "round", "pass", worst_err, worst_ratio)


def _make_torch_optimizer(torch, kind: str, params, *, fused: bool, lr: float,
                          weight_decay: float, momentum: float, amsgrad: bool, maximize: bool):
    kw = dict(lr=lr, weight_decay=weight_decay, maximize=maximize, fused=fused)
    if not fused:
        kw["foreach"] = False
    if kind == "adam":
        return torch.optim.Adam(params, betas=(0.9, 0.999), eps=1e-8, amsgrad=amsgrad, **kw)
    if kind == "adamw":
        return torch.optim.AdamW(params, betas=(0.9, 0.999), eps=1e-8, amsgrad=amsgrad, **kw)
    if kind == "sgd":
        return torch.optim.SGD(params, momentum=momentum, nesterov=(momentum > 0 and not maximize), **kw)
    raise ValueError(f"unknown optimizer kind: {kind}")


def run_torch_optimizer(kind: str, *, dtype: str = "float32", steps: int = 3, seed: int = 0,
                        lr: float = 1e-2, weight_decay: float = 1e-2, momentum: float = 0.9,
                        amsgrad: bool = False, maximize: bool = False,
                        shapes: tuple[tuple[int, ...], ...] = ((33,), (4, 17), (2, 3, 31)),
                        device: str = "mps") -> OptimResult:
    """Run `steps` updates of `kind` (`adam`, `adamw`, `sgd`) with `fused=True` vs `fused=False`
    on identical initial parameters and gradients."""
    import torch

    rng = np.random.default_rng(int(seed))
    tdt = getattr(torch, dtype)
    p_fused = []
    p_ref = []
    for sh in shapes:
        init = rng.standard_normal(sh).astype(np.float32)
        t1 = torch.tensor(init, device=device, dtype=tdt, requires_grad=True)
        t2 = t1.detach().clone().requires_grad_(True)
        p_fused.append(t1)
        p_ref.append(t2)

    opt_f = _make_torch_optimizer(torch, kind, p_fused, fused=True, lr=lr,
                                  weight_decay=weight_decay, momentum=momentum,
                                  amsgrad=amsgrad, maximize=maximize)
    opt_r = _make_torch_optimizer(torch, kind, p_ref, fused=False, lr=lr,
                                  weight_decay=weight_decay, momentum=momentum,
                                  amsgrad=amsgrad, maximize=maximize)

    for _ in range(steps):
        for t1, t2, sh in zip(p_fused, p_ref, shapes):
            g = torch.tensor(rng.standard_normal(sh).astype(np.float32), device=device, dtype=tdt)
            t1.grad = g
            t2.grad = g.clone()
        opt_f.step()
        opt_r.step()
    if device == "mps":
        torch.mps.synchronize()

    fused_np = [t.detach().float().cpu().numpy() for t in p_fused]
    ref_np = [t.detach().float().cpu().numpy() for t in p_ref]
    return compare_steps(fused_np, ref_np, dtype=dtype, lr=lr, steps=steps)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m airlean.fuzz.fused_optim")
    ap.add_argument("--steps", type=int, default=3)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    rows = []
    for kind in ("adam", "adamw", "sgd"):
        for dt in ("float32", "float16", "bfloat16"):
            r = run_torch_optimizer(kind, dtype=dt, steps=a.steps, seed=a.seed)
            rows.append({"kind": kind, "dtype": dt, "ok": r.ok, "tier": r.tier,
                         "max_err": r.max_err, "max_ratio": r.max_ratio, "detail": r.detail})
    print(json.dumps({"results": rows}, indent=2))
    return 1 if any(not r["ok"] for r in rows) else 0


if __name__ == "__main__":
    raise SystemExit(main())
