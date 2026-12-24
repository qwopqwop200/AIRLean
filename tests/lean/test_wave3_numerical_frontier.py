"""Wave 3 Numerical Frontier tests:
1. Pure Lean 4 modules (`FpExtract`, `DualAd`, `CancelCert`, `FastMathDiv`, `BlameCert`,
   `CrossFrameworkGate`): compilation, `#print axioms` audit (standard 3 axioms only),
   `lean_forbidden.py`, and `#eval` behavioral coverage.
2. Python drivers & searchers (`airlean/fuzz/adv_num.py`, `airlean/checks/dual_ad.py`,
   `airlean/checks/auto_blame.py`): evolutionary cancellation/absorption fuzzing, buggy vs fixed
   backward-kernel Dual-AD verification (FD + Lean), and counterfactual 1-minimal promotion
   auto-blame (`ddmin` + Lean `BlameCert`), plus shipped-vs-dev import hygiene.
"""
from __future__ import annotations

import ast
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from airlean.checks import auto_blame, dual_ad
from airlean.fuzz import adv_num

REPO = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO / "lean"

NEW_LEAN_MODULES = [
    "AIRLean.Prove.FpExtract",
    "AIRLean.Prove.DualAd",
    "AIRLean.Nan.CancelCert",
    "AIRLean.Nan.FastMathDiv",
    "AIRLean.Nan.BlameCert",
    "AIRLean.Verdict.CrossFrameworkGate",
]

NEW_LEAN_FILES = [
    LEAN_DIR / "AIRLean/Prove/FpExtract.lean",
    LEAN_DIR / "AIRLean/Prove/DualAd.lean",
    LEAN_DIR / "AIRLean/Nan/CancelCert.lean",
    LEAN_DIR / "AIRLean/Nan/FastMathDiv.lean",
    LEAN_DIR / "AIRLean/Nan/BlameCert.lean",
    LEAN_DIR / "AIRLean/Verdict/CrossFrameworkGate.lean",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

_BUILT_MODULES = False


def _ensure_wave3_lean_built() -> None:
    global _BUILT_MODULES
    if _BUILT_MODULES:
        return
    cp = subprocess.run(
        ["lake", "build", *NEW_LEAN_MODULES],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert cp.returncode == 0, cp.stdout + "\n" + cp.stderr
    _BUILT_MODULES = True


def _run_lean_stdin(snippet: str) -> str:
    _ensure_wave3_lean_built()
    cp = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert cp.returncode == 0, cp.stdout + "\n" + cp.stderr
    return cp.stdout


@pytest.mark.lean
def test_wave3_lean_forbidden_and_zero_partial_defs():
    """All 6 new Lean modules pass `scripts/lean_forbidden.py` and contain zero `partial def`."""
    cp = subprocess.run(
        [sys.executable, str(REPO / "scripts/lean_forbidden.py"), str(LEAN_DIR)],
        cwd=REPO,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert cp.returncode == 0, cp.stdout + "\n" + cp.stderr
    for path in NEW_LEAN_FILES:
        src = path.read_text(encoding="utf-8")
        assert "partial def " not in src, f"forbidden partial def in {path}"


@pytest.mark.lean
def test_wave3_lean_modules_standard_axioms_only():
    """Every headline theorem across all 6 new Lean modules depends ONLY on standard axioms
    (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, `ofReduceBool`, or custom axioms."""
    theorems = [
        "AIRLean.Prove.FpExtract.extractFpExpr_deterministic",
        "AIRLean.Prove.FpExtract.extractFpExpr_rejects_unsummarized_cycle",
        "AIRLean.Prove.FpExtract.fpext_widening_exact",
        "AIRLean.Prove.FpExtract.reduceSum_bound_sound",
        "AIRLean.Prove.DualAd.dualAd_tier_ne_bitExact",
        "AIRLean.Prove.DualAd.dExpr_linear",
        "AIRLean.Prove.DualAd.dExpr_product_rule",
        "AIRLean.Prove.DualAd.dExpr_chain_exp",
        "AIRLean.Prove.DualAd.dExpr_chain_inv",
        "AIRLean.Prove.DualAd.checkAdjointEquiv_sound",
        "AIRLean.Prove.DualAd.linear_adjoint_verified",
        "AIRLean.Prove.DualAd.quadratic_adjoint_verified",
        "AIRLean.Prove.DualAd.rmsnorm_adjoint_verified",
        "AIRLean.Prove.DualAd.rmsnorm_buggy_refuted",
        "AIRLean.Prove.DualAd.swiglu_adjoint_verified",
        "AIRLean.Prove.DualAd.softmax_adjoint_verified",
        "AIRLean.Nan.CancelCert.cancelWitness_sound",
        "AIRLean.Nan.CancelCert.absorptionWitness_sound",
        "AIRLean.Nan.CancelCert.exactVariance_nonneg",
        "AIRLean.Nan.CancelCert.exactVariance_eq_secondMoment_sub_sq",
        "AIRLean.Nan.CancelCert.negativeVariance_refutes_exact",
        "AIRLean.Nan.CancelCert.checkVarianceRefutation_sound",
        "AIRLean.Nan.FastMathDiv.identical_outputs_never_flagged",
        "AIRLean.Nan.FastMathDiv.fastMathDiv_definite_sound",
        "AIRLean.Nan.FastMathDiv.tainted_or_nondet_never_definite",
        "AIRLean.Nan.BlameCert.blameCert_sufficient",
        "AIRLean.Nan.BlameCert.blameCert_minimal_necessary",
        "AIRLean.Nan.BlameCert.blameCert_nonempty_of_failing",
        "AIRLean.Nan.BlameCert.checkBlameCertWithOracle_iff_isMinimalBlame",
        "AIRLean.Verdict.CrossFrameworkGate.crossFramework_confirmed_sound",
        "AIRLean.Verdict.CrossFrameworkGate.crossFramework_no_peer_stays_suspect",
        "AIRLean.Verdict.CrossFrameworkGate.crossFramework_self_peer_rejected",
        "AIRLean.Verdict.CrossFrameworkGate.crossFramework_soft_kind_stays_suspect",
    ]
    imports = "\n".join(f"import {m}" for m in NEW_LEAN_MODULES)
    prints = "\n".join(f"#print axioms {t}" for t in theorems)
    out = _run_lean_stdin(imports + "\n\n" + prints + "\n")

    for thm in theorems:
        matched = [line for line in out.splitlines() if line.startswith(f"'{thm}'")]
        assert matched, f"missing #print axioms output for {thm}:\n{out}"
        line = matched[0]
        if "does not depend on any axioms" in line:
            continue
        assert "depends on axioms:" in line, line
        raw_axioms = line.split("[", 1)[1].rsplit("]", 1)[0]
        used = {tok.strip() for tok in raw_axioms.split(",") if tok.strip()}
        assert used <= ALLOWED_AXIOMS, f"{thm} uses forbidden axioms: {used - ALLOWED_AXIOMS}"


@pytest.mark.lean
def test_fp_extract_lean_eval():
    """Test `AIRLean.Prove.FpExtract`: mixed-precision `fpext`+`fma`+`fptrunc` lifting, DAG sharing,
    reduction summary lifting, fail-closed cyclic CFG rejection, and permutation-invariant bounds."""
    snippet = """
import AIRLean.Prove.FpExtract

open AIRLean.IR AIRLean.Prove AIRLean.Prove.FpCert AIRLean.Prove.FpExtract

#eval do
  -- Acyclic mixed-precision kernel: %xh (half) -> fpext float %xf -> fma(%xf, %xf, %yf) -> fptrunc half %out
  let blk : Block := {
    label := "entry"
    instrs := #[
      { res := some "xf", ty := .float .float,
        op := .cast .fpext (.local "x" (.float .half)) (.float .float), line := 1 },
      { res := some "sq", ty := .float .float,
        op := .call "llvm.fma.f32" (.float .float)
          [.local "xf" (.float .float), .local "xf" (.float .float), .local "y" (.float .float)] [],
        line := 2 },
      { res := some "out", ty := .float .half,
        op := .cast .fptrunc (.local "sq" (.float .float)) (.float .half), line := 3 },
      { res := none, ty := .void, op := .ret none, line := 4 }
    ]
  }
  let fn : Function := {
    name := "mixed_fma"
    ret := .void
    params := [{ ty := .float .half, name := "x" }, { ty := .float .float, name := "y" }]
    blocks := #[blk]
  }
  let dagOk := match extractFpDag fn "out" .half with
    | .ok d => d.nodes.size == 5  -- shared %xf node!
    | .error _ => false
  let estOk := match extractFpExpr fn "out" .half with
    | .ok e =>
      let box : InputBox := [("x", { lo := Dy.ofInt 1, hi := Dy.ofInt 2 }),
                             ("y", { lo := Dy.ofInt 0, hi := Dy.ofInt 1 })]
      (evalEstExt? true box e).isSome
    | .error _ => false

  -- Cyclic CFG without summary must fail closed
  let cycBlk : Block := {
    label := "loop"
    instrs := #[{ res := none, ty := .void, op := .br "loop", line := 1 }]
  }
  let cycFn : Function := { name := "cyc", ret := .void, params := [], blocks := #[cycBlk] }
  let cycRejected := match extractFpExpr cycFn "acc" .float [] with
    | .error _ => true
    | .ok _ => false

  -- Loop reduction summary lifts cyclic accumulator cleanly
  let summary : ReductionSummary := {
    resName := "acc", fk := .float, initVal := some "init", termNames := ["a", "b", "c"], isLoop := true
  }
  let sumOk := match extractFpExpr cycFn "acc" .float [summary] with
    | .ok (.loopAccum .float (.var "init" .float) [_, _, _]) => true
    | _ => false

  -- Widening check: half -> float exact, half -> bfloat NOT exact
  let widenOk := fpWidens .half .float && fpWidens .bfloat .float && !fpWidens .half .bfloat && !fpWidens .bfloat .half

  -- Permutation-invariant reduceSumBound gives identical envelope under reordering
  let e1 := DyEst.var (Dy.ofInt 1) (Dy.ofInt 2)
  let e2 := DyEst.var (Dy.ofInt 3) (Dy.ofInt 5)
  let e3 := DyEst.var (Dy.ofInt (-1)) (Dy.ofInt 1)
  let permOk := reduceSumBound [e1, e2, e3] .float true == reduceSumBound [e3, e1, e2] .float true

  IO.println s!"FP_EXTRACT:{dagOk},{estOk},{cycRejected},{sumOk},{widenOk},{permOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "FP_EXTRACT:true,true,true,true,true,true" in out, out


@pytest.mark.lean
def test_dual_ad_lean_eval():
    """Executable `checkAdjointEquiv` accepts linear/quadratic/rmsnorm/swiglu/softmax and rejects
    buggy RMSNorm backward."""
    snippet = """
import AIRLean.Prove.DualAd

open AIRLean.Prove.DualAd

#eval do
  let r1 := checkAdjointEquiv linearFwd linearBwd
  let r2 := checkAdjointEquiv quadraticFwd quadraticBwd
  let r3 := checkAdjointEquiv rmsnormFwd rmsnormBwd
  let r4 := !checkAdjointEquiv rmsnormFwd rmsnormBwdBuggy
  let r5 := checkAdjointEquiv swigluFwd swigluBwd
  let r6 := checkAdjointEquiv softmaxFwd softmaxBwd
  IO.println s!"DUAL_AD:{r1},{r2},{r3},{r4},{r5},{r6}"
"""
    out = _run_lean_stdin(snippet)
    assert "DUAL_AD:true,true,true,true,true,true" in out, out


@pytest.mark.lean
def test_cancel_fastmath_blame_cross_lean_eval():
    """Executable `#eval` tests across `CancelCert`, `FastMathDiv`, `BlameCert`, and `CrossFrameworkGate`."""
    snippet = """
import AIRLean.Nan.CancelCert
import AIRLean.Nan.FastMathDiv
import AIRLean.Nan.BlameCert
import AIRLean.Verdict.CrossFrameworkGate

open AIRLean.IR
open AIRLean.Nan.CancelCert
open AIRLean.Nan.FastMathDiv
open AIRLean.Nan.BlameCert
open AIRLean.Verdict.CrossFrameworkGate

#eval do
  -- 1. CancelCert: catastrophic cancellation (losing >= 16 bits) vs non-cancelling sum
  let cBad : CancelWitness := { format := .float, a := 100000, b := -99999, k := 16 }
  let cGood : CancelWitness := { format := .float, a := 100, b := 200, k := 4 }
  let cancelOk := checkCancelWitness cBad && !checkCancelWitness cGood

  -- Absorption: FP16 weight 1024 + 0.01 == 1024 (half-ULP of 1024 in fp16 is 0.5)
  let aBad : AbsorptionWitness := { format := .half, a := 1024, b := (1 : Rat) / 100, got := 1024 }
  let aGood : AbsorptionWitness := { format := .half, a := 1, b := 1, got := 2 }
  let absorbOk := checkAbsorptionWitness aBad && !checkAbsorptionWitness aGood

  -- Negative variance refutes exact variance on shifted samples
  let varOk := checkVarianceRefutation [10000, 10001, 10002] (-(1 : Rat) / 4) 0 &&
               !checkVarianceRefutation [0, 2] 1 0

  -- 2. FastMathDiv: finiteVsNan definite vs identical clean vs tainted suspect
  let fmDef : FastMathObs := {
    format := .float, inputsFinite := true, taintFree := true,
    safeDeterministic := true, fastDeterministic := true, safeReps := 3, fastReps := 3,
    safeLane := { cls := .fin, neg := false, val := some 1 },
    fastLane := { cls := .nan },
    maxUlp := 4
  }
  let fmClean : FastMathObs := { fmDef with fastLane := fmDef.safeLane }
  let fmTainted : FastMathObs := { fmDef with taintFree := false }
  let fmOk :=
    decideFastMathDiv fmDef == (FastMathTier.definite, DivKind.finiteVsNan) &&
    decideFastMathDiv fmClean == (FastMathTier.clean, DivKind.none) &&
    decideFastMathDiv fmTainted == (FastMathTier.suspect, DivKind.finiteVsNan)

  -- 3. BlameCert: 1-minimal accepted vs redundant rejected
  let bcGood : BlameCert := {
    tol := (1 : Rat) / 1000, baseErr := 5, blameSet := [12, 27],
    promotedErr := (1 : Rat) / 10000,
    dropEvals := [(12, (1 : Rat) / 2), (27, (1 : Rat) / 4)]
  }
  let bcRedundant : BlameCert := {
    bcGood with dropEvals := [(12, (1 : Rat) / 2), (27, (1 : Rat) / 5000)]
  }
  let blameOk := checkBlameCert bcGood && !checkBlameCert bcRedundant

  -- 4. CrossFrameworkGate: 4-way peer arbitration (MLX blamed, Candle passes within)
  let cfConfirmed : CrossFrameworkObs := {
    blamed := .mlx, kind := .value, reps := 3, freshReproduced := true,
    blamedStatus := .confirmed, ownCpuStatus := .unchecked,
    peers := [{ framework := .candle, status := .within }]
  }
  let cfNoPeer : CrossFrameworkObs := { cfConfirmed with peers := [] }
  let cfSelfPeer : CrossFrameworkObs := {
    cfConfirmed with peers := [{ framework := .mlx, status := .within }]
  }
  let cfSoft : CrossFrameworkObs := { cfConfirmed with kind := .semantics }
  let crossOk :=
    decideTier cfConfirmed == "confirmed" &&
    decideTier cfNoPeer == "suspect" &&
    decideTier cfSelfPeer == "suspect" &&
    decideTier cfSoft == "suspect"

  IO.println s!"WAVE3_EVAL:{cancelOk},{absorbOk},{varOk},{fmOk},{blameOk},{crossOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "WAVE3_EVAL:true,true,true,true,true,true" in out, out


def test_adv_num_cancellation_absorption_and_evolution():
    """`adv_num.py` generates finite bit-mutated inputs, exposes catastrophic cancellation in
    naive variance `E[x^2] - E[x]^2`, triggers absorption in FP16 updates, and climbs FPCC
    condition-number fitness during evolutionary search."""
    rng = np.random.default_rng(42)

    # 1. IEEE-754 bit mutation preserves finiteness across float32, float16, bfloat16
    for dt in ("float32", "float16", "bfloat16"):
        base = np.array([1.0, -2.5, 0.125, 16.0], dtype=np.float64)
        mut = adv_num.mutate_ieee_bits(base, dt, rng, mantissa_flips=3, exp_delta=2, rate=1.0)
        assert mut.shape == base.shape
        assert np.all(np.isfinite(mut.astype(np.float64)))
        assert not np.array_equal(mut.astype(np.float64), base)

    # 2. Constant-shifted cancellation vectors break naive float32 variance E[x^2] - E[x]^2
    def naive_var_f32(x: np.ndarray) -> np.ndarray:
        x32 = x.astype(np.float32)
        mean = np.mean(x32, dtype=np.float32)
        mean_sq = np.mean(x32 * x32, dtype=np.float32)
        return np.array([mean_sq - mean * mean], dtype=np.float32)

    def exact_var_f64(x: np.ndarray) -> np.ndarray:
        x64 = x.astype(np.float64)
        return np.array([np.var(x64)], dtype=np.float64)

    canc_vecs = adv_num.make_cancellation_vectors((16,), "float32", rng, count=6)
    max_rel_errs = [
        abs(float(naive_var_f32(v)[0]) - float(exact_var_f64(v)[0]))
        / max(abs(float(exact_var_f64(v)[0])), 1e-12)
        for v in canc_vecs
    ]
    assert max(max_rel_errs) > 0.5, f"expected severe cancellation error, got {max_rel_errs}"

    # 3. Absorption vectors trigger exact `a + b == a` while `b != 0` in float16
    abs_vecs = adv_num.make_absorption_vectors((8,), "float16", rng, count=4)
    absorbed_any = False
    for v in abs_vecs:
        a = np.float16(v[0])
        b = np.float16(v[1])
        if float(b) != 0.0 and np.float16(a + b) == a:
            absorbed_any = True
            break
    assert absorbed_any, "expected at least one exact float16 absorption witness"

    # 4. Condition number estimator distinguishes ill-conditioned shifted variance from identity
    x_shifted = np.array([1e5 + 0.1, 1e5 - 0.1, 1e5 + 0.2, 1e5 - 0.2], dtype=np.float64)
    cond_var = adv_num.estimate_condition_number(exact_var_f64, x_shifted)
    cond_id = adv_num.estimate_condition_number(lambda z: z, x_shifted)
    assert cond_var > 1e3 * cond_id

    # 5. Evolutionary fuzzer discovers high-ULP witness on naive variance
    cands = adv_num.evolve_numerical_witness(
        naive_var_f32, exact_var_f64, (8,), "float32", pop_size=12, generations=4, seed=7, top_k=3
    )
    assert len(cands) >= 1
    assert cands[0].max_ulp_err > 1e3
    assert cands[0].fitness >= cands[-1].fitness


@pytest.mark.lean
def test_dual_ad_python_buggy_vs_fixed_backward():
    """`airlean/checks/dual_ad.py` pairs forward + backward `.ll` IR and symbolic expressions,
    accepting fixed RMSNorm / SwiGLU backward kernels and rejecting a buggy backward kernel via
    both float64 finite differences AND Lean `AIRLean.Prove.DualAd`."""
    _ensure_wave3_lean_built()

    # 1. AIR `.ll` extraction for linear + quadratic forward/backward pairs
    fwd_ll = """
    define float @quad_fwd(float %x, float %a, float %b, float %c) {
    entry:
      %x2 = fmul float %x, %x
      %ax2 = fmul float %a, %x2
      %bx = fmul float %b, %x
      %t = fadd float %ax2, %bx
      %y = fadd float %t, %c
      ret float %y
    }
    """
    bwd_fixed_ll = """
    define float @quad_bwd_fixed(float %x, float %a, float %b, float %c, float %dy) {
    entry:
      %two_a = fmul float 2.0, %a
      %two_ax = fmul float %two_a, %x
      %slope = fadd float %two_ax, %b
      %dx = fmul float %slope, %dy
      ret float %dx
    }
    """
    bwd_buggy_ll = """
    define float @quad_bwd_buggy(float %x, float %a, float %b, float %c, float %dy) {
    entry:
      ; Bug: missing factor of 2 on derivative of a*x^2
      %ax = fmul float %a, %x
      %slope = fadd float %ax, %b
      %dx = fmul float %slope, %dy
      ret float %dx
    }
    """
    fwd_e, bwd_fixed_e = dual_ad.pair_ll_forward_backward(
        fwd_ll,
        bwd_fixed_ll,
        primal_names=["x"],
        param_names=["a", "b", "c"],
        cotan_names=["dy"],
        fwd_outputs=["y"],
        bwd_outputs=["dx"],
    )
    _, bwd_buggy_e = dual_ad.pair_ll_forward_backward(
        fwd_ll,
        bwd_buggy_ll,
        primal_names=["x"],
        param_names=["a", "b", "c"],
        cotan_names=["dy"],
        fwd_outputs=["y"],
        bwd_outputs=["dx"],
    )

    res_fixed = dual_ad.verify_adjoint_pair(fwd_e, bwd_fixed_e, n_inputs=1, n_params=3, lean_dir=LEAN_DIR)
    assert res_fixed.equiv_tier == dual_ad.EQUIV_TIER_IDEAL_REAL
    assert res_fixed.fd_passed is True
    assert res_fixed.lean_verified is True

    res_buggy = dual_ad.verify_adjoint_pair(fwd_e, bwd_buggy_e, n_inputs=1, n_params=3, lean_dir=LEAN_DIR)
    assert res_buggy.equiv_tier == dual_ad.EQUIV_TIER_IDEAL_REAL
    assert res_buggy.fd_passed is False
    assert res_buggy.lean_verified is False

    # 2. Symbolic SwiGLU forward + fixed vs buggy backward verified in Lean
    x, z, dy = dual_ad.AdExpr.var(0), dual_ad.AdExpr.var(1), dual_ad.AdExpr.cotan(0)
    sig = dual_ad.AdExpr.inv(dual_ad.AdExpr.add(dual_ad.AdExpr.const(1), dual_ad.AdExpr.exp(dual_ad.AdExpr.neg(x))))
    swiglu_fwd = [dual_ad.AdExpr.mul(dual_ad.AdExpr.mul(x, sig), z)]
    dsilu = dual_ad.AdExpr.add(
        sig, dual_ad.AdExpr.mul(x, dual_ad.AdExpr.mul(sig, dual_ad.AdExpr.sub(dual_ad.AdExpr.const(1), sig)))
    )
    swiglu_bwd_fixed = [
        dual_ad.AdExpr.mul(dual_ad.AdExpr.mul(dsilu, z), dy),
        dual_ad.AdExpr.mul(dual_ad.AdExpr.mul(x, sig), dy),
    ]
    swiglu_bwd_buggy = [
        dual_ad.AdExpr.mul(dual_ad.AdExpr.mul(sig, z), dy),  # dropped x * sig * (1 - sig)
        dual_ad.AdExpr.mul(dual_ad.AdExpr.mul(x, sig), dy),
    ]
    sw_ok = dual_ad.verify_adjoint_pair(swiglu_fwd, swiglu_bwd_fixed, n_inputs=2, lean_dir=LEAN_DIR)
    sw_bad = dual_ad.verify_adjoint_pair(swiglu_fwd, swiglu_bwd_buggy, n_inputs=2, lean_dir=LEAN_DIR)
    assert sw_ok.fd_passed and sw_ok.lean_verified
    assert not sw_bad.fd_passed and not sw_bad.lean_verified


@pytest.mark.lean
def test_auto_blame_ddmin_and_lean_blame_cert():
    """`airlean/checks/auto_blame.py` finds exact 1-minimal promotion sets `S*` via `ddmin`
    and certifies them in Lean via `AIRLean.Nan.BlameCert.checkBlameCert`."""
    _ensure_wave3_lean_built()

    # 1. Synthetic multi-site kernel where ONLY {12, 27} jointly eliminate the error
    sites = [10, 11, 12, 14, 15, 19, 22, 27, 30, 35]

    def oracle(promoted: tuple[int, ...]) -> Fraction:
        s = set(promoted)
        if 12 in s and 27 in s:
            return Fraction(1, 10000)
        if 12 in s or 27 in s:
            return Fraction(1, 5)
        return Fraction(5, 1)

    cert = auto_blame.build_blame_certificate(
        sites, oracle, Fraction(1, 1000), verify_lean=True, lean_dir=LEAN_DIR
    )
    assert cert.blame_set == (12, 27)
    assert cert.promoted_err <= cert.tol
    assert all(err > cert.tol for _, err in cert.drop_evals)
    assert cert.lean_verified is True

    # 2. Realistic FP16 -> FP32 counterfactual promotion on shifted naive variance
    x_in = np.array([100.0, 101.0, 102.0, 103.0], dtype=np.float16)
    exact_var = float(np.var(x_in.astype(np.float64)))

    # 5 SSA sites: only promoting the squaring/mean-sq/sub sites (sites 20, 30, 40) fixes
    # float16 catastrophic cancellation (100^2 = 10000 rounds to 8-step spacing in fp16)
    ops = [
        (10, "mean_x", lambda env, cast: cast(np.mean(cast(env["x"]), dtype=cast(0).dtype))),
        (20, "x_sq", lambda env, cast: cast(cast(env["x"]) * cast(env["x"]))),
        (30, "mean_x2", lambda env, cast: cast(np.mean(cast(env["x_sq"]), dtype=cast(0).dtype))),
        (40, "mean_sq", lambda env, cast: cast(cast(env["mean_x"]) * cast(env["mean_x"]))),
        (50, "var", lambda env, cast: cast(cast(env["mean_x2"]) - cast(env["mean_sq"]))),
    ]

    def var_err(promoted: tuple[int, ...]) -> float:
        out = auto_blame.simulate_mixed_precision_sites(ops, {"x": x_in}, promoted)
        return abs(float(out["var"]) - exact_var)

    # Confirm baseline FP16 fails severely
    assert var_err(()) > 0.5
    cert_var = auto_blame.build_blame_certificate(
        [10, 20, 30, 40, 50], var_err, tol=0.05, verify_lean=True, lean_dir=LEAN_DIR
    )
    assert len(cert_var.blame_set) >= 1
    assert cert_var.promoted_err <= cert_var.tol
    assert cert_var.lean_verified is True


def test_shipped_checks_do_not_import_dev_packages():
    """Shipped modules under `airlean/checks/` must never import `airlean.fuzz`, `airlean.dev`,
    `airlean.hunt`, or `airlean.targets`."""
    forbidden = ("airlean.fuzz", "airlean.dev", "airlean.hunt", "airlean.targets")
    for path in (REPO / "airlean/checks/dual_ad.py", REPO / "airlean/checks/auto_blame.py"):
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not alias.name.startswith(forbidden), f"{path} imports {alias.name}"
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                assert not mod.startswith(forbidden), f"{path} imports from {mod}"
