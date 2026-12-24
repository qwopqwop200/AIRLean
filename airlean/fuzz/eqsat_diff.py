"""Dev-only certified e-graph differential fuzzer backed by `airlean-bin proveCheck --verify-rewrite`."""
from __future__ import annotations

import json
import subprocess
import tempfile
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import numpy as np

from airlean.lean import exe as leanexe


@dataclass(frozen=True)
class BvExpr:
    op: str
    width: int
    args: tuple[Any, ...] = ()

    var = staticmethod(lambda name, w=32: BvExpr("var", w, (name,)))
    const = staticmethod(lambda val, w=32: BvExpr("const", w, (val & ((1 << w) - 1),)))
    add = staticmethod(lambda a, b, w=32: BvExpr("add", w, (a, b)))
    sub = staticmethod(lambda a, b, w=32: BvExpr("sub", w, (a, b)))
    mul = staticmethod(lambda a, b, w=32: BvExpr("mul", w, (a, b)))
    udiv = staticmethod(lambda a, b, w=32: BvExpr("udiv", w, (a, b)))
    urem = staticmethod(lambda a, b, w=32: BvExpr("urem", w, (a, b)))
    shl = staticmethod(lambda a, k, w=32: BvExpr("shl", w, (a, k)))
    lshr = staticmethod(lambda a, k, w=32: BvExpr("lshr", w, (a, k)))
    band = staticmethod(lambda a, b, w=32: BvExpr("band", w, (a, b)))
    zext = staticmethod(lambda a, src_w, dst_w: BvExpr("zext", dst_w, (src_w, dst_w, a)))
    trunc = staticmethod(lambda a, src_w, dst_w: BvExpr("trunc", dst_w, (src_w, dst_w, a)))

    def to_json(self) -> dict[str, Any]:
        op, w = self.op, self.width
        if op == "var":
            return {"op": "var", "name": str(self.args[0]), "w": w}
        if op == "const":
            return {"op": "const", "w": w, "val": int(self.args[0])}
        if op in ("add", "sub", "mul", "udiv", "urem", "band"):
            return {"op": op, "w": w, "a": self.args[0].to_json(), "b": self.args[1].to_json()}
        if op in ("shl", "lshr"):
            return {"op": op, "w": w, "a": self.args[0].to_json(), "shift": int(self.args[1])}
        if op in ("zext", "trunc"):
            return {"op": op, "srcW": int(self.args[0]), "dstW": int(self.args[1]), "a": self.args[2].to_json()}
        raise ValueError(f"Unsupported BvExpr op: {op}")


@dataclass(frozen=True)
class RewriteStepSpec:
    rule: str
    witness: tuple[Any, ...]
    src: BvExpr
    dst: BvExpr


@dataclass(frozen=True)
class MiscompileFinding:
    variant_index: int
    rules_used: tuple[str, ...]
    mismatch_count: int
    first_index: int
    expected_val: int
    actual_val: int
    original_msl: str
    variant_msl: str


@dataclass
class EqSatDiffReport:
    original: BvExpr
    egraph_nodes: int
    candidates_generated: int
    certified_count: int
    rejected_uncertified: int
    findings: list[MiscompileFinding] = field(default_factory=list)


def _exact_pow2(n: int, width: int) -> int | None:
    return (n.bit_length() - 1) if (n > 0 and (n & (n - 1)) == 0 and n.bit_length() - 1 < width) else None


def compute_fast_udiv32_magic(d: int) -> tuple[int, int] | None:
    if d <= 1 or d >= (1 << 32):
        return None
    for s in range(32):
        tp = 1 << (32 + s)
        m = (tp + d - 1) // d
        if m < (1 << 32) and 0 <= (rem := m * d - tp) and rem * ((1 << 32) - 1) < tp:
            return m, s
    return None


def eval_bv_expr(expr: BvExpr, env: dict[str, int]) -> int:
    mask, op = (1 << expr.width) - 1, expr.op
    if op == "var":
        return env.get(expr.args[0], 0) & mask
    if op == "const":
        return int(expr.args[0]) & mask
    if op in ("zext", "trunc"):
        sw, dw, inner = expr.args
        return (eval_bv_expr(inner, env) & ((1 << sw) - 1)) & ((1 << dw) - 1)
    if op in ("shl", "lshr"):
        v, k = eval_bv_expr(expr.args[0], env), int(expr.args[1])
        return ((v << k) if op == "shl" else (v >> k)) & mask
    a, b = eval_bv_expr(expr.args[0], env), eval_bv_expr(expr.args[1], env)
    if op == "udiv":
        return 0 if b == 0 else (a // b) & mask
    if op == "urem":
        return a if b == 0 else (a % b) & mask
    return {"add": a + b, "sub": a - b, "mul": a * b, "band": a & b}[op] & mask


def bv_expr_to_msl(expr: BvExpr) -> str:
    op = expr.op
    if op == "var":
        return str(expr.args[0])
    if op == "const":
        return f"{expr.args[0]}{'UL' if expr.width > 32 else 'u'}"
    if op in ("add", "sub", "mul", "udiv", "urem", "band"):
        sym = {"add": "+", "sub": "-", "mul": "*", "udiv": "/", "urem": "%", "band": "&"}[op]
        return f"({bv_expr_to_msl(expr.args[0])} {sym} {bv_expr_to_msl(expr.args[1])})"
    if op in ("shl", "lshr"):
        return f"({bv_expr_to_msl(expr.args[0])} {'<<' if op == 'shl' else '>>'} {expr.args[1]}u)"
    if op in ("zext", "trunc"):
        return f"static_cast<{'ulong' if expr.args[1] == 64 else 'uint'}>({bv_expr_to_msl(expr.args[2])})"
    raise ValueError(f"Unsupported BvExpr op: {op}")


def render_msl_kernel(expr: BvExpr, *, kernel_name: str = "eqsat_k") -> str:
    return (f"#include <metal_stdlib>\nusing namespace metal;\nkernel void {kernel_name}(\n"
            "    device const uint* in_x [[buffer(0)]], device const uint* in_y [[buffer(1)]],\n"
            "    device uint* out [[buffer(2)]], uint gid [[thread_position_in_grid]]) {\n"
            f"  uint x = in_x[gid]; uint y = in_y[gid]; out[gid] = {bv_expr_to_msl(expr)};\n}}\n")


def _single_step_rewrites(expr: BvExpr) -> list[RewriteStepSpec]:
    out: list[RewriteStepSpec] = []
    w, op = expr.width, expr.op
    if op == "mul" and expr.args[1].op == "const" and (k := _exact_pow2(expr.args[1].args[0], w)) is not None:
        out.append(RewriteStepSpec("mulPow2ToShl", ("shiftPow2", k), expr, BvExpr.shl(expr.args[0], k, w)))
    elif op == "shl" and 0 <= (k := int(expr.args[1])) < w:
        out.append(RewriteStepSpec("mulPow2ToShl", ("shiftPow2", k), expr, BvExpr.mul(expr.args[0], BvExpr.const(1 << k, w), w)))
    elif op == "udiv" and expr.args[1].op == "const":
        d = int(expr.args[1].args[0])
        if (k := _exact_pow2(d, w)) is not None:
            out.append(RewriteStepSpec("udivPow2ToLshr", ("shiftPow2", k), expr, BvExpr.lshr(expr.args[0], k, w)))
        elif w == 32 and (magic := compute_fast_udiv32_magic(d)) is not None:
            m, s = magic
            dst = BvExpr.trunc(BvExpr.lshr(BvExpr.mul(BvExpr.zext(expr.args[0], 32, 64), BvExpr.const(m, 64), 64), 32 + s, 64), 64, 32)
            out.append(RewriteStepSpec("fastDivmod32", ("fastDiv32", d, m, s), expr, dst))
    elif op == "lshr" and 0 <= (k := int(expr.args[1])) < w:
        out.append(RewriteStepSpec("udivPow2ToLshr", ("shiftPow2", k), expr, BvExpr.udiv(expr.args[0], BvExpr.const(1 << k, w), w)))
    elif op == "urem" and expr.args[1].op == "const" and (k := _exact_pow2(expr.args[1].args[0], w)) is not None:
        out.append(RewriteStepSpec("uremPow2ToAnd", ("shiftPow2", k), expr, BvExpr.band(expr.args[0], BvExpr.const((1 << k) - 1, w), w)))
    elif op == "band" and expr.args[1].op == "const" and (k := _exact_pow2(int(expr.args[1].args[0]) + 1, w)) is not None:
        out.append(RewriteStepSpec("uremPow2ToAnd", ("shiftPow2", k), expr, BvExpr.urem(expr.args[0], BvExpr.const(1 << k, w), w)))
    if op in ("add", "sub", "mul", "udiv", "urem", "band"):
        lhs, rhs = expr.args
        out.extend(RewriteStepSpec(s.rule, s.witness, expr, BvExpr(op, w, (s.dst, rhs))) for s in _single_step_rewrites(lhs))
        out.extend(RewriteStepSpec(s.rule, s.witness, expr, BvExpr(op, w, (lhs, s.dst))) for s in _single_step_rewrites(rhs))
    elif op in ("shl", "lshr"):
        out.extend(RewriteStepSpec(s.rule, s.witness, expr, BvExpr(op, w, (s.dst, expr.args[1]))) for s in _single_step_rewrites(expr.args[0]))
    elif op in ("zext", "trunc"):
        sw, dw, inner = expr.args
        out.extend(RewriteStepSpec(s.rule, s.witness, expr, BvExpr(op, dw, (sw, dw, s.dst))) for s in _single_step_rewrites(inner))
    return out


class CertifiedEGraph:
    def __init__(self, root: BvExpr) -> None:
        self.root = root
        self.paths: dict[BvExpr, tuple[RewriteStepSpec, ...]] = {root: ()}

    def saturate(self, *, max_depth: int = 2, max_nodes: int = 32) -> int:
        frontier = [self.root]
        for _ in range(max_depth):
            nxt = []
            for e in frontier:
                for st in _single_step_rewrites(e):
                    if st.dst not in self.paths and len(self.paths) < max_nodes:
                        self.paths[st.dst] = self.paths[e] + (st,)
                        nxt.append(st.dst)
            if not nxt or len(self.paths) >= max_nodes:
                break
            frontier = nxt
        return len(self.paths)

    def candidate_variants(self, *, limit: int = 16) -> list[tuple[BvExpr, tuple[RewriteStepSpec, ...]]]:
        return [(e, p) for e, p in self.paths.items() if e != self.root and p][:limit]


def _wit_json(wit: tuple[Any, ...]) -> dict[str, Any]:
    if not wit:
        return {"kind": "none"}
    if wit[0] == "shiftPow2":
        return {"kind": "shiftPow2", "k": int(wit[1])}
    if wit[0] == "fastDiv32":
        return {"kind": "fastDiv32", "d": int(wit[1]), "m": int(wit[2]), "s": int(wit[3])}
    raise ValueError(f"Unsupported witness tag: {wit[0]}")


def certify_steps_in_lean(
    original: BvExpr, variant: BvExpr, steps: tuple[RewriteStepSpec, ...], *, timeout: int = 120, **_kw: object,
) -> tuple[bool, str]:
    stmt = lambda e: {"op": "bvAssign", "dst": "out", "w": e.width, "expr": e.to_json()}  # noqa: E731
    cert = {
        "fpBounds": [], "src": stmt(original), "dst": stmt(variant),
        "steps": [{"rule": st.rule, "witness": _wit_json(st.witness), "src": stmt(st.src), "dst": stmt(st.dst)} for st in steps],
    }
    exe_path = leanexe.require("proveCheck", "VerifiedRewrites certificate check")
    with tempfile.TemporaryDirectory(prefix="airlean_rwcert_") as td:
        p = Path(td) / "cert.json"
        p.write_text(json.dumps(cert), encoding="utf-8")
        proc = subprocess.run([str(exe_path), "--verify-rewrite", str(p)], capture_output=True, text=True, timeout=timeout)
    out = (proc.stdout or "").strip()
    if proc.returncode != 0 or not out:
        return False, (out + "\n" + (proc.stderr or "")).strip()
    try:
        return json.loads(out.splitlines()[-1]).get("status") == "proved", out
    except json.JSONDecodeError:
        return False, out


def run_eqsat_differential(
    original: BvExpr, *, inputs: tuple[np.ndarray, np.ndarray],
    runner: Callable[[str, tuple[np.ndarray, np.ndarray]], np.ndarray],
    certify_fn: Callable[[BvExpr, BvExpr, tuple[RewriteStepSpec, ...]], tuple[bool, str]] | None = None,
    max_depth: int = 2, max_variants: int = 8, **_kw: object,
) -> EqSatDiffReport:
    certifier = certify_fn or (lambda o, v, s: certify_steps_in_lean(o, v, s))
    eg = CertifiedEGraph(original)
    nodes = eg.saturate(max_depth=max_depth, max_nodes=max(16, max_variants * 4))
    cands = eg.candidate_variants(limit=max_variants)
    orig_msl = render_msl_kernel(original, kernel_name="eqsat_orig")
    orig_out = np.asarray(runner(orig_msl, inputs), dtype=np.uint32)
    cert_cnt = rej_cnt = 0
    findings: list[MiscompileFinding] = []
    for idx, (var_e, steps) in enumerate(cands):
        ok, _ = certifier(original, var_e, steps)
        if not ok:
            rej_cnt += 1
            continue
        cert_cnt += 1
        var_msl = render_msl_kernel(var_e, kernel_name=f"eqsat_var_{idx}")
        var_out = np.asarray(runner(var_msl, inputs), dtype=np.uint32)
        if not np.array_equal(orig_out, var_out):
            di = np.flatnonzero(orig_out != var_out)
            first = int(di[0])
            findings.append(MiscompileFinding(idx, tuple(s.rule for s in steps), int(di.size), first,
                                              int(orig_out.flat[first]), int(var_out.flat[first]), orig_msl, var_msl))
    return EqSatDiffReport(original, nodes, len(cands), cert_cnt, rej_cnt, findings)
