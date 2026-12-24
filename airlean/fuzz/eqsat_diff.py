"""Dev-only PolyJuice-style certified e-graph differential fuzzer (`airlean.fuzz.eqsat_diff`).

Generates semantically equivalent Metal GPU kernel variants via equality saturation, emitting a
candidate ONLY when its rewrite sequence is certified by Lean `AIRLean.Prove.VerifiedRewrites`
(`checkRewriteCertB`). Any bit-level divergence between the original kernel and a Lean-certified
equivalent variant on Apple AGX hardware flags a genuine compiler/backend miscompile with zero
spurious diffs from unsound transformations.

Dev-only module (excluded from shipped wheels).
"""
from __future__ import annotations

import subprocess
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import numpy as np


@dataclass(frozen=True)
class BvExpr:
    """Bitvector expression mirroring `AIRLean.Prove.VerifiedRewrites.OptBvExpr`."""

    op: str
    width: int
    args: tuple[Any, ...] = ()

    @staticmethod
    def var(name: str, w: int = 32) -> BvExpr:
        return BvExpr("var", w, (name,))

    @staticmethod
    def const(val: int, w: int = 32) -> BvExpr:
        return BvExpr("const", w, (val & ((1 << w) - 1),))

    @staticmethod
    def add(a: BvExpr, b: BvExpr, w: int = 32) -> BvExpr:
        return BvExpr("add", w, (a, b))

    @staticmethod
    def sub(a: BvExpr, b: BvExpr, w: int = 32) -> BvExpr:
        return BvExpr("sub", w, (a, b))

    @staticmethod
    def mul(a: BvExpr, b: BvExpr, w: int = 32) -> BvExpr:
        return BvExpr("mul", w, (a, b))

    @staticmethod
    def udiv(a: BvExpr, b: BvExpr, w: int = 32) -> BvExpr:
        return BvExpr("udiv", w, (a, b))

    @staticmethod
    def urem(a: BvExpr, b: BvExpr, w: int = 32) -> BvExpr:
        return BvExpr("urem", w, (a, b))

    @staticmethod
    def shl(a: BvExpr, k: int, w: int = 32) -> BvExpr:
        return BvExpr("shl", w, (a, k))

    @staticmethod
    def lshr(a: BvExpr, k: int, w: int = 32) -> BvExpr:
        return BvExpr("lshr", w, (a, k))

    @staticmethod
    def band(a: BvExpr, b: BvExpr, w: int = 32) -> BvExpr:
        return BvExpr("band", w, (a, b))

    @staticmethod
    def zext(a: BvExpr, src_w: int, dst_w: int) -> BvExpr:
        return BvExpr("zext", dst_w, (src_w, dst_w, a))

    @staticmethod
    def trunc(a: BvExpr, src_w: int, dst_w: int) -> BvExpr:
        return BvExpr("trunc", dst_w, (src_w, dst_w, a))


@dataclass(frozen=True)
class RewriteStepSpec:
    """Single certified rewrite step matching `VerifiedRewrites.RewriteStep`."""

    rule: str
    witness: tuple[Any, ...]
    src: BvExpr
    dst: BvExpr


@dataclass(frozen=True)
class CertifiedVariant:
    """An e-graph-extracted equivalent variant backed by an explicit Lean rewrite certificate."""

    original: BvExpr
    variant: BvExpr
    steps: tuple[RewriteStepSpec, ...]
    certified: bool
    cert_note: str = ""


@dataclass(frozen=True)
class MiscompileFinding:
    """Bit-level divergence between original kernel and a Lean-certified equivalent variant."""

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
    """Summary of a certified e-graph differential fuzzing run."""

    original: BvExpr
    egraph_nodes: int
    candidates_generated: int
    certified_count: int
    rejected_uncertified: int
    findings: list[MiscompileFinding] = field(default_factory=list)


def _exact_pow2(n: int, width: int) -> int | None:
    if n <= 0 or (n & (n - 1)) != 0:
        return None
    k = n.bit_length() - 1
    return k if k < width else None


def compute_fast_udiv32_magic(d: int) -> tuple[int, int] | None:
    """Compute `(m, s)` such that `((uint64(x) * m) >> (32 + s)) == x // d` for all uint32 `x`."""
    if d <= 1 or d >= (1 << 32):
        return None
    for s in range(0, 32):
        two_pow = 1 << (32 + s)
        m = (two_pow + d - 1) // d
        if m >= (1 << 32):
            continue
        rem = m * d - two_pow
        if 0 <= rem and rem * ((1 << 32) - 1) < two_pow:
            return m, s
    return None


def eval_bv_expr(expr: BvExpr, env: dict[str, int]) -> int:
    """Reference exact modular bitvector evaluator for `BvExpr`."""
    mask = (1 << expr.width) - 1
    op = expr.op
    if op == "var":
        return env.get(expr.args[0], 0) & mask
    if op == "const":
        return int(expr.args[0]) & mask
    if op == "add":
        return (eval_bv_expr(expr.args[0], env) + eval_bv_expr(expr.args[1], env)) & mask
    if op == "sub":
        return (eval_bv_expr(expr.args[0], env) - eval_bv_expr(expr.args[1], env)) & mask
    if op == "mul":
        return (eval_bv_expr(expr.args[0], env) * eval_bv_expr(expr.args[1], env)) & mask
    if op == "udiv":
        a = eval_bv_expr(expr.args[0], env)
        b = eval_bv_expr(expr.args[1], env)
        return 0 if b == 0 else (a // b) & mask
    if op == "urem":
        a = eval_bv_expr(expr.args[0], env)
        b = eval_bv_expr(expr.args[1], env)
        return a if b == 0 else (a % b) & mask
    if op == "shl":
        return (eval_bv_expr(expr.args[0], env) << int(expr.args[1])) & mask
    if op == "lshr":
        return (eval_bv_expr(expr.args[0], env) >> int(expr.args[1])) & mask
    if op == "band":
        return (eval_bv_expr(expr.args[0], env) & eval_bv_expr(expr.args[1], env)) & mask
    if op == "zext":
        src_w, dst_w, inner = expr.args
        return (eval_bv_expr(inner, env) & ((1 << src_w) - 1)) & ((1 << dst_w) - 1)
    if op == "trunc":
        src_w, dst_w, inner = expr.args
        return (eval_bv_expr(inner, env) & ((1 << src_w) - 1)) & ((1 << dst_w) - 1)
    raise ValueError(f"Unsupported BvExpr op: {op}")


def bv_expr_to_lean(expr: BvExpr) -> str:
    """Serialize `BvExpr` to Lean `AIRLean.Prove.VerifiedRewrites.OptBvExpr` syntax."""
    op = expr.op
    w = expr.width
    if op == "var":
        return f'OptBvExpr.var "{expr.args[0]}" {w}'
    if op == "const":
        return f"OptBvExpr.const {w} {expr.args[0]}"
    if op in ("add", "sub", "mul", "udiv", "urem", "band"):
        return f"OptBvExpr.{op} {w} ({bv_expr_to_lean(expr.args[0])}) ({bv_expr_to_lean(expr.args[1])})"
    if op in ("shl", "lshr"):
        return f"OptBvExpr.{op} {w} ({bv_expr_to_lean(expr.args[0])}) {expr.args[1]}"
    if op in ("zext", "trunc"):
        src_w, dst_w, inner = expr.args
        return f"OptBvExpr.{op} {src_w} {dst_w} ({bv_expr_to_lean(inner)})"
    raise ValueError(f"Unsupported BvExpr op: {op}")


def bv_expr_to_msl(expr: BvExpr) -> str:
    """Render `BvExpr` into a Metal Shading Language (MSL) unsigned expression."""
    op = expr.op
    if op == "var":
        return str(expr.args[0])
    if op == "const":
        suffix = "UL" if expr.width > 32 else "u"
        return f"{expr.args[0]}{suffix}"
    if op == "add":
        return f"({bv_expr_to_msl(expr.args[0])} + {bv_expr_to_msl(expr.args[1])})"
    if op == "sub":
        return f"({bv_expr_to_msl(expr.args[0])} - {bv_expr_to_msl(expr.args[1])})"
    if op == "mul":
        return f"({bv_expr_to_msl(expr.args[0])} * {bv_expr_to_msl(expr.args[1])})"
    if op == "udiv":
        return f"({bv_expr_to_msl(expr.args[0])} / {bv_expr_to_msl(expr.args[1])})"
    if op == "urem":
        return f"({bv_expr_to_msl(expr.args[0])} % {bv_expr_to_msl(expr.args[1])})"
    if op == "shl":
        return f"({bv_expr_to_msl(expr.args[0])} << {expr.args[1]}u)"
    if op == "lshr":
        return f"({bv_expr_to_msl(expr.args[0])} >> {expr.args[1]}u)"
    if op == "band":
        return f"({bv_expr_to_msl(expr.args[0])} & {bv_expr_to_msl(expr.args[1])})"
    if op == "zext":
        _, dst_w, inner = expr.args
        ctype = "ulong" if dst_w == 64 else "uint"
        return f"static_cast<{ctype}>({bv_expr_to_msl(inner)})"
    if op == "trunc":
        _, dst_w, inner = expr.args
        ctype = "uint" if dst_w == 32 else "ulong"
        return f"static_cast<{ctype}>({bv_expr_to_msl(inner)})"
    raise ValueError(f"Unsupported BvExpr op: {op}")


def render_msl_kernel(expr: BvExpr, *, kernel_name: str = "eqsat_k") -> str:
    """Wrap `expr` (using variables `x`, `y`) in a complete Metal compute kernel."""
    body_expr = bv_expr_to_msl(expr)
    return (
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        f"kernel void {kernel_name}(\n"
        "    device const uint* in_x [[buffer(0)]],\n"
        "    device const uint* in_y [[buffer(1)]],\n"
        "    device uint* out [[buffer(2)]],\n"
        "    uint gid [[thread_position_in_grid]]) {\n"
        "  uint x = in_x[gid];\n"
        "  uint y = in_y[gid];\n"
        f"  out[gid] = {body_expr};\n"
        "}\n"
    )


def _single_step_rewrites(expr: BvExpr) -> list[RewriteStepSpec]:
    """Generate all single-step candidate rewrites matching `VerifiedRewrites` rules (root + congruent)."""
    out: list[RewriteStepSpec] = []
    w = expr.width
    op = expr.op

    # Root rules matching AIRLean.Prove.VerifiedRewrites.checkBvRewriteRootB
    if op == "mul" and expr.args[1].op == "const":
        k = _exact_pow2(expr.args[1].args[0], w)
        if k is not None:
            dst = BvExpr.shl(expr.args[0], k, w)
            out.append(RewriteStepSpec("mulPow2ToShl", ("shiftPow2", k), expr, dst))
    elif op == "shl":
        k = int(expr.args[1])
        if 0 <= k < w:
            dst = BvExpr.mul(expr.args[0], BvExpr.const(1 << k, w), w)
            out.append(RewriteStepSpec("mulPow2ToShl", ("shiftPow2", k), expr, dst))
    elif op == "udiv" and expr.args[1].op == "const":
        d = int(expr.args[1].args[0])
        k = _exact_pow2(d, w)
        if k is not None:
            dst = BvExpr.lshr(expr.args[0], k, w)
            out.append(RewriteStepSpec("udivPow2ToLshr", ("shiftPow2", k), expr, dst))
        elif w == 32:
            magic = compute_fast_udiv32_magic(d)
            if magic is not None:
                m, s = magic
                z = BvExpr.zext(expr.args[0], 32, 64)
                prod = BvExpr.mul(z, BvExpr.const(m, 64), 64)
                shifted = BvExpr.lshr(prod, 32 + s, 64)
                dst = BvExpr.trunc(shifted, 64, 32)
                out.append(RewriteStepSpec("fastDivmod32", ("fastDiv32", d, m, s), expr, dst))
    elif op == "lshr":
        k = int(expr.args[1])
        if 0 <= k < w:
            dst = BvExpr.udiv(expr.args[0], BvExpr.const(1 << k, w), w)
            out.append(RewriteStepSpec("udivPow2ToLshr", ("shiftPow2", k), expr, dst))
    elif op == "urem" and expr.args[1].op == "const":
        k = _exact_pow2(expr.args[1].args[0], w)
        if k is not None:
            dst = BvExpr.band(expr.args[0], BvExpr.const((1 << k) - 1, w), w)
            out.append(RewriteStepSpec("uremPow2ToAnd", ("shiftPow2", k), expr, dst))
    elif op == "band" and expr.args[1].op == "const":
        mask_val = int(expr.args[1].args[0])
        k = _exact_pow2(mask_val + 1, w)
        if k is not None:
            dst = BvExpr.urem(expr.args[0], BvExpr.const(1 << k, w), w)
            out.append(RewriteStepSpec("uremPow2ToAnd", ("shiftPow2", k), expr, dst))

    # Congruent single-subexpression rewrites
    if op in ("add", "sub", "mul", "udiv", "urem", "band"):
        lhs, rhs = expr.args
        for step in _single_step_rewrites(lhs):
            dst = BvExpr(op, w, (step.dst, rhs))
            out.append(RewriteStepSpec(step.rule, step.witness, expr, dst))
        for step in _single_step_rewrites(rhs):
            dst = BvExpr(op, w, (lhs, step.dst))
            out.append(RewriteStepSpec(step.rule, step.witness, expr, dst))
    elif op in ("shl", "lshr"):
        inner, shift = expr.args
        for step in _single_step_rewrites(inner):
            dst = BvExpr(op, w, (step.dst, shift))
            out.append(RewriteStepSpec(step.rule, step.witness, expr, dst))
    elif op in ("zext", "trunc"):
        src_w, dst_w, inner = expr.args
        for step in _single_step_rewrites(inner):
            dst = BvExpr(op, dst_w, (src_w, dst_w, step.dst))
            out.append(RewriteStepSpec(step.rule, step.witness, expr, dst))

    return out


class CertifiedEGraph:
    """Lightweight equality-saturation e-graph recording explicit rewrite provenance chains."""

    def __init__(self, root: BvExpr) -> None:
        self.root = root
        self.paths: dict[BvExpr, tuple[RewriteStepSpec, ...]] = {root: ()}

    def saturate(self, *, max_depth: int = 2, max_nodes: int = 32) -> int:
        """Expand the e-graph up to `max_depth` rewrite rounds / `max_nodes` equivalent terms."""
        frontier = [self.root]
        for _ in range(max_depth):
            next_frontier: list[BvExpr] = []
            for expr in frontier:
                cur_path = self.paths[expr]
                for step in _single_step_rewrites(expr):
                    if step.dst not in self.paths and len(self.paths) < max_nodes:
                        self.paths[step.dst] = cur_path + (step,)
                        next_frontier.append(step.dst)
            if not next_frontier or len(self.paths) >= max_nodes:
                break
            frontier = next_frontier
        return len(self.paths)

    def candidate_variants(self, *, limit: int = 16) -> list[tuple[BvExpr, tuple[RewriteStepSpec, ...]]]:
        """Return non-trivial candidate variants with their rewrite chains."""
        items = [(e, p) for e, p in self.paths.items() if e != self.root and p]
        return items[:limit]


def _witness_to_lean(wit: tuple[Any, ...]) -> str:
    if not wit:
        return "RewriteWitness.none"
    tag = wit[0]
    if tag == "shiftPow2":
        return f"RewriteWitness.shiftPow2 {wit[1]}"
    if tag == "fastDiv32":
        return f"RewriteWitness.fastDiv32 {wit[1]} {wit[2]} {wit[3]}"
    raise ValueError(f"Unsupported witness tag: {tag}")


def certify_steps_in_lean(
    original: BvExpr,
    variant: BvExpr,
    steps: tuple[RewriteStepSpec, ...],
    *,
    lean_dir: Path | None = None,
    timeout: int = 120,
) -> tuple[bool, str]:
    """Verify a rewrite chain using Lean `AIRLean.Prove.VerifiedRewrites.checkRewriteCertB`."""
    root = lean_dir or (Path(__file__).resolve().parents[2] / "lean")
    if not (root / "AIRLean" / "Prove" / "VerifiedRewrites.lean").exists():
        return False, "VerifiedRewrites.lean not found"

    step_strs: list[str] = []
    for st in steps:
        src_stmt = f'OptStmt.bvAssign "out" {st.src.width} ({bv_expr_to_lean(st.src)})'
        dst_stmt = f'OptStmt.bvAssign "out" {st.dst.width} ({bv_expr_to_lean(st.dst)})'
        step_strs.append(
            f"{{ rule := RewriteRuleId.{st.rule}, witness := {_witness_to_lean(st.witness)}, "
            f"src := {src_stmt}, dst := {dst_stmt} }}"
        )

    src_top = f'OptStmt.bvAssign "out" {original.width} ({bv_expr_to_lean(original)})'
    dst_top = f'OptStmt.bvAssign "out" {variant.width} ({bv_expr_to_lean(variant)})'
    snippet = (
        "import AIRLean.Prove.VerifiedRewrites\n"
        "open AIRLean.Prove.VerifiedRewrites\n"
        "def _cert : RewriteCert := {\n"
        f"  src := {src_top},\n"
        f"  dst := {dst_top},\n"
        f"  steps := [{', '.join(step_strs)}]\n"
        "}\n"
        '#eval IO.println s!"CERT_OK:{checkRewriteCertB _cert}"\n'
    )
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=snippet,
            cwd=root,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return False, str(exc)

    out = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        return False, out.strip()
    return "CERT_OK:true" in out, out.strip()


def run_eqsat_differential(
    original: BvExpr,
    *,
    inputs: tuple[np.ndarray, np.ndarray],
    runner: Callable[[str, tuple[np.ndarray, np.ndarray]], np.ndarray],
    certify_fn: Callable[[BvExpr, BvExpr, tuple[RewriteStepSpec, ...]], tuple[bool, str]] | None = None,
    max_depth: int = 2,
    max_variants: int = 8,
    lean_dir: Path | None = None,
) -> EqSatDiffReport:
    """Run PolyJuice-style certified e-graph differential fuzzing.

    Only variants certified by `certify_fn` (default: Lean `VerifiedRewrites.checkRewriteCertB`)
    are executed against `original`; uncertified variants are strictly rejected.
    """
    certifier = certify_fn or (
        lambda orig, var, st: certify_steps_in_lean(orig, var, st, lean_dir=lean_dir)
    )
    eg = CertifiedEGraph(original)
    total_nodes = eg.saturate(max_depth=max_depth, max_nodes=max(16, max_variants * 4))
    cands = eg.candidate_variants(limit=max_variants)

    orig_msl = render_msl_kernel(original, kernel_name="eqsat_orig")
    orig_out = np.asarray(runner(orig_msl, inputs), dtype=np.uint32)

    certified_count = 0
    rejected = 0
    findings: list[MiscompileFinding] = []

    for idx, (var_expr, steps) in enumerate(cands):
        ok, _note = certifier(original, var_expr, steps)
        if not ok:
            rejected += 1
            continue
        certified_count += 1
        var_msl = render_msl_kernel(var_expr, kernel_name=f"eqsat_var_{idx}")
        var_out = np.asarray(runner(var_msl, inputs), dtype=np.uint32)
        if not np.array_equal(orig_out, var_out):
            diff_idx = np.flatnonzero(orig_out != var_out)
            first = int(diff_idx[0])
            findings.append(
                MiscompileFinding(
                    variant_index=idx,
                    rules_used=tuple(s.rule for s in steps),
                    mismatch_count=int(diff_idx.size),
                    first_index=first,
                    expected_val=int(orig_out.flat[first]),
                    actual_val=int(var_out.flat[first]),
                    original_msl=orig_msl,
                    variant_msl=var_msl,
                )
            )

    return EqSatDiffReport(
        original=original,
        egraph_nodes=total_nodes,
        candidates_generated=len(cands),
        certified_count=certified_count,
        rejected_uncertified=rejected,
        findings=findings,
    )
