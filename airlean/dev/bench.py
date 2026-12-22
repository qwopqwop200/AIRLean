"""Re-detection and false-positive benchmark over the bug ledger (BUGS.md).

    python -m airlean.dev.bench [--cases K1,N11/lint,C-*] [--max-mem-gb 8] [--timeout 1800]
                            [--out results.jsonl] [--workers 1] [--list] [--summary results.jsonl]

Every row of BUGS.md section A, and every section B row with a reproducible detection path, is one
or more *cases* below; a bug kept in a bug folder (airlean/engine/bugdb.py) has its cases in that folder's
bench.py (CASES, each with the id of the case it follows, so the registry order does not depend on
where a case is kept). A case names a detection path that exists in the tool today:

  fuzz      the API fuzzer (`airlean.fuzz`): fixed case seeds that an earlier unaided fuzz
            campaign generated for this op, and/or a short deterministic campaign (`search` cases
            drawn like `airlean dev fuzz` draws them from a campaign seed). Each failing case goes
            through the tool's own triage (3/3 reproduction, CPU cross-check, minimisation,
            fresh-process repro, KnownBug labelling) in the library's venv.
  san       a short program recorded with the dispatch recorder and analysed by stage A (GPU
            validation replay / nondeterminism), stage B (the Lean finder) and the AIR lint.
  fixture   stage B on the committed regression fixtures (tests/fixtures/regress): recorded
            dispatch + shipped kernel AIR.
  target    a target harness of airlean/targets (Inductor), functional check and/or recorder +
            sanitizer stages on the generated kernels.
  large     a large-tensor test of airlean/fuzz/large.py (3x GPU + CPU backend).
  large_stride  probes of the large-stride family (airlean/fuzz/large_stride.py): a view whose
            stride puts one offset just past INT32_MAX / UINT32_MAX, its control below the limit,
            CPU / contiguous-copy reference, a fresh-process repro and (in-buffer landings) the
            flip/same proof; detected when a probe is CONFIRMED with the bug's KnownBug label.
  boundary  a rows case of the boundary engine (airlean/fuzz/boundary.py): a small case replicated
            by stride-0 broadcasting past a 2^31 / 2^32 / grid limit, judged against the float64
            reference, with a control below, the CPU backend and a fresh-process repeat. The oracle
            is in preview; the benchmark runs it with --preview (docs/findings.md, Preview gate).
  diffexec  stage D (interpreter vs GPU on the same AIR).
  ggml_audit  the ggml Metal supports_op audit (`python -m airlean.targets.ggml audit`), one shared
            run over the ops of all ggml cases; a finding re-run alone with the same outcome
            ("confirmed" in the audit output) and labelled with the audit's own signature.
  none      no detection path in the tool today; the reason says why.

A case is *detected* only if the tool itself produced a CONFIRMED or DEFINITE finding in this run
that is attributed to the bug: either the fuzzer's own KnownBug label, or (for bugs without a
signature) a stated predicate on the case/finding that the benchmark checks (`attr`). SUSPECT-only
results are reported as `suspect` and do not count as detections. Functional mismatches of a
target harness are reported as `candidate` (they have no tier) and do not count either.

Control cases (id `C-...`) run the same paths on library versions where the bug is fixed, the
regress negative controls and the fixed kernels of the regression fixtures: every
CONFIRMED/DEFINITE finding on a control is a false positive (`fp`) and is listed. A control is
`clean` only when it has none and everything it ran was analysed: every launch signature by stage
B, every fuzz case, every probe, every harness case. Otherwise it is `not-analysed`. A functional
mismatch of a target harness on a control has no tier and is reported as `candidate`.

Results: one JSON line per case (--out), each with the environment manifest of the run (AIRLean
commit, Python, macOS build, GPU, the Python and library versions of every venv, the llama.cpp
commit). The summary (re-detection rate per bug class with Wilson 95% intervals, FP count and its
bound) is printed and can be recomputed from a results file with --summary, which refuses lines
whose manifests differ; --summary FILE --markdown also prints the per-case tables of
docs/benchmark.md. The committed run is eval/bench/results.jsonl plus the bench_results.jsonl of
every bug folder (the lines of the same run for that folder's cases). Every bug in the ledger
was found by AIRLean itself, so the rate measures re-detection, not recall on unseen bugs.

Running cases needs a source checkout (tests/fixtures/, the repository's .venv); an installed
package can only --list cases and print a --summary.

Exit code: 1 (airlean.errors.FINDINGS) when a control has a false positive, 2 when --summary
refuses mixed manifests or --cases matches no case, 4 without a source checkout or on a tool
failure (ToolError, e.g. a Lean decider missing, stale or failing, in any case process), else 0.
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import math
import os
import platform
import re
import signal
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field
from pathlib import Path

from airlean.engine import loadwait
from airlean.errors import FINDINGS, OK, TOOL, USAGE, ToolError
from airlean.paths import CHECKOUT, MAIN, REPO, ggml_src
from airlean.paths import VENVS as VENV_DIR

# per-case working files (recordings are deleted after analysis); outside the repo by default
SCRATCH = Path(os.environ.get("AIRLEAN_BENCH_DIR",
                              str(Path(tempfile.gettempdir()) / "airlean-bench")))
RESULTS = REPO / "eval" / "bench" / "results.jsonl"     # the committed run (docs/benchmark.md)

# interpreters (library versions); a case whose interpreter is missing is skipped. A git worktree
# uses the main checkout's .venv and out/venvs (paths.MAIN, paths.VENVS; $AIRLEAN_VENVS)
VENVS = {
    "mlx0324": str(MAIN / ".venv" / "bin" / "python"),         # MLX 0.32.4 + torch 2.9.1
    "torch291": str(MAIN / ".venv" / "bin" / "python"),
    "ggml": sys.executable,
    "mlx0325": str(VENV_DIR / "mlx0325" / "bin" / "python"),
    "torch215": str(VENV_DIR / "torch215" / "bin" / "python"),
    "torchnightly": str(VENV_DIR / "torchnightly" / "bin" / "python"),
    "tinygrad": str(VENV_DIR / "tinygrad" / "bin" / "python"),
    "candle": os.environ.get("AIRLEAN_CANDLE_BIN",
                             str(MAIN / "out" / "build" / "candle" / "target" / "release" / "candle-airlean")),
    # MLX main b38ebf4 builds (out/venvs, built from out/build/mlx-main): plain, and with the
    # fix of BUGS N32. A bug folder's bench.py may add VENVS and LIBVER entries.
    "mlxmain": os.environ.get("AIRLEAN_BENCH_MLXMAIN", str(VENV_DIR / "mlxmain" / "bin" / "python")),
    "mlxmain_irfftfix": os.environ.get("AIRLEAN_BENCH_MLXIRFFTFIX",
                                       str(VENV_DIR / "mlxmain_irfftfix" / "bin" / "python")),
}
LIBVER = {"mlx0324": "mlx 0.32.4", "torch291": "torch 2.9.1", "mlx0325": "mlx 0.32.5",
          "torch215": "torch 2.15.0", "torchnightly": "torch 2.17.0.dev20261209",
          "tinygrad": "tinygrad 0.14.0", "candle": "candle 0.11.1", "mlxmain": "mlx main b38ebf4",
          "mlxmain_irfftfix": "mlx main b38ebf4 + N32 patch", "ggml": "llama.cpp/ggml b13115"}

CLASSES = ("memory", "race", "numeric", "abort", "compiler")
DETECTED, SUSPECT_ONLY, CANDIDATE, MISSED = "detected", "suspect", "candidate", "missed"
SKIP_MEM, SKIP_NONE, SKIP_UNAVAIL, ERROR = "skipped-memory", "skipped-path-none", "skipped-unavailable", "error"
CLEAN, FP, NOT_ANALYSED = "clean", "fp", "not-analysed"   # NOT_ANALYSED: controls only


@dataclass
class Case:
    id: str
    bug: str                      # BUGS.md id (N11, K1, O1, ..., or B-<name>); "" for controls
    section: str                  # "A", "B" or "control"
    cls: str                      # bug class (CLASSES)
    venv: str = ""                # key of VENVS
    path: str = "none"            # fuzz | san | fixture | target | large | large_stride | boundary | diffexec | ggml_audit | none
    params: dict = field(default_factory=dict)
    reason: str = ""              # for path none / notes
    mem_gb: float = 1.0
    input_origin: str = "auto"    # auto: generated by the tool (fuzzer, harness, test list);
                                  # targeted: a hand-written program aimed at the bug's code path

    @property
    def control(self) -> bool:
        return self.section == "control"


# ----------------------------------------------------------------------------- attribution
# Fallback predicates of the benchmark (a case with `known` counts a finding with that KnownBug
# label; `attr` additionally attributes an unlabelled CONFIRMED finding whose regenerated original
# case satisfies the predicate, reported with "labelled known: no"). Every BUGS.md bug the fuzzer
# reaches now has a KnownBug signature in airlean/fuzz/triage.py; the predicates stay as a check
# on those signatures (a predicate hit without the label means the signature missed it). A bug
# folder's bench.py may add ATTRS entries.

def _attr_o1(case, rec):        # torch shifts by >= the bit width
    import numpy as np
    bits = {"int8": 8, "uint8": 8, "int16": 16, "int32": 32, "int64": 64}.get(case.dtype, 0)
    y = case.inputs.get("y")
    return bool(bits and y is not None and np.any(np.asarray(case.logical("y")) >= bits))


def _attr_op(*ops):
    def f(case, rec):
        return case.op in ops
    f.__name__ = "op in " + ",".join(ops)
    return f


ATTRS = {
    "o1": _attr_o1,
    "expm1": _attr_op("expm1"), "logaddexp": _attr_op("logaddexp"), "int_abs": _attr_op("int_abs"),
    "shift": _attr_op("left_shift", "right_shift"), "any_int8": lambda c, r: c.op == "any" and c.dtype in ("int8", "uint8"),
    "quantize": _attr_op("quantize"),
}


# ----------------------------------------------------------------------------- registry

def _fz(id, bug, section, cls, venv, op, seeds=(), known=None, attr=None, search=0, campaign=1,
        reason="", ops=None, mem_gb=1.0, oracle="diff"):
    return Case(id, bug, section, cls, venv, "fuzz",
                dict(op=op, ops=ops or [op], seeds=[int(s) for s in seeds], known=known, attr=attr,
                     search=search, campaign=campaign, **({"oracle": oracle} if oracle != "diff" else {})),
                reason=reason, mem_gb=mem_gb)


def _none(bug, section, cls, reason):
    return Case(bug, bug, section, cls, "", "none", reason=reason)


def _san(id, bug, section, cls, venv, code, kinds, kernel="", sources=None, reason="",
         mem_gb=1.0, origin="targeted"):
    return Case(id, bug, section, cls, venv, "san",
                dict(code=code, kinds=list(kinds), kernel=kernel, sources=sources),
                reason=reason, mem_gb=mem_gb, input_origin=origin)


def _tgt(id, bug, section, cls, venv, only, mode, kinds=(), reason="", target="inductor"):
    """mode: functional (status mismatch/error of the harness) | sanitize (record + stages A/B on
    the generated kernels) | diffexec (record + stage D on the generated kernels)."""
    return Case(id, bug, section, cls, venv, "target",
                dict(target=target, only=only, mode=mode, kinds=list(kinds)), reason=reason)


GGML_SRC = os.environ.get("AIRLEAN_BENCH_GGML_SRC", str(ggml_src()))


def _audit(id, bug, section, cls, known=None, op=None, kinds=(), reason="", ops=""):
    """One shared `airlean.targets.ggml audit` run (llama.cpp b13115) over the ops of every ggml
    case; each case looks for its finding in that run's output. `ops`: the ggml ops this case
    needs; registry() gives every audit case the union, in registry order."""
    return Case(id, bug, section, cls, "ggml", "ggml_audit",
                dict(src=GGML_SRC, ops=ops, known=known, op=op, kinds=list(kinds)),
                reason=reason, mem_gb=4.0)


def _large(id, bug, cls, venv, lib, test, mem_gb, reason=""):
    return Case(id, bug, "A", cls, venv, "large", dict(lib=lib, test=test), reason=reason, mem_gb=mem_gb)


def _ls_module(venv: str):
    """The large-stride probe module of a venv: PyTorch MPS probes (large_stride_torch.py) for
    torch venvs, MLX probes (large_stride.py) otherwise."""
    if venv.startswith("torch"):
        from airlean.fuzz import large_stride_torch as M
    else:
        from airlean.fuzz import large_stride as M
    return M


def _lstride(id, bug, cls, venv, probes, known, reason="", section="A"):
    """Probes of airlean/fuzz/large_stride.py (MLX) or large_stride_torch.py (torch venvs) run in
    the venv; detected when one of them is CONFIRMED with KnownBug label `known` (controls: any
    CONFIRMED probe is a false positive)."""
    M = _ls_module(venv)
    mem = max(M.geometry(M.PROBE_BY_NAME[p], "trigger").nbytes for p in probes) / 2 ** 30
    return Case(id, bug, section, cls, venv, "large_stride", dict(probes=list(probes), known=known),
                reason=reason, mem_gb=round(mem, 2))


def _bnd(id, bug, cls, venv, lib, op, seed, known, mem_gb, reason="", section="A"):
    """A rows case of the boundary engine (airlean/fuzz/boundary.py), detected when it is
    CONFIRMED (with --preview) with label `known` (controls: any CONFIRMED is a false positive)."""
    return Case(id, bug, section, cls, venv, "boundary", dict(lib=lib, op=op, seed=seed, known=known),
                reason=reason, mem_gb=mem_gb)


# programs for the `san` path (small inputs that reach the buggy code path)
_MLX = "import mlx.core as mx\nimport numpy as np\nmx.set_default_device(mx.gpu)\n" \
       "def ready(*a):\n    mx.eval(*a); mx.synchronize()\n"
_TORCH = "import torch\ntorch.manual_seed(0)\ndev = 'mps'\ndef ready(*a):\n    torch.mps.synchronize()\n"

SNIP_MLX5079 = _MLX + """
rng = np.random.default_rng(0)
x = mx.array(rng.standard_normal((1, 5, 6, 6, 16)).astype(np.float32))
w = mx.array(rng.standard_normal((16, 1, 3, 3, 16)).astype(np.float32)); ready(x, w)
y = mx.conv_general(x, w, padding=([0, 0, 0], [1, 0, 0])); ready(y)
"""
SNIP_N81 = _MLX + """
x = mx.random.normal((40, 64)).astype(mx.float16); w = mx.random.normal((64, 16)).astype(mx.float16)
wq, s = mx.quantize(w, mode="nvfp4")[:2]; ready(x, wq, s)
y = mx.quantized_matmul(x, wq, s, transpose=False, mode="nvfp4"); ready(y)
"""
SNIP_N11 = _TORCH + """
n = 64
idx = torch.zeros(2 * n, dtype=torch.int64)
idx[1::2] = 0
src = torch.empty(2 * n); src[0::2] = -0.0; src[1::2] = -1.0
x = torch.zeros(n, 1, device=dev)
y = x.index_reduce(0, idx.to(dev).clamp(max=n - 1), src.view(-1, 1).to(dev), 'amin'); ready()
z = torch.zeros(n, device=dev).scatter_reduce(0, torch.arange(2 * n, device=dev) % n, src.to(dev), 'amin'); ready()
"""

SNIP_K1 = _TORCH + """
import torch.nn.functional as F
w = torch.zeros(37, 8, device=dev); off = torch.tensor([0], device=dev); ready()
r = F.embedding_bag(torch.tensor([1, 37], device=dev), w, off, mode='sum'); ready()
"""

SNIP_TORCH201745 = _TORCH + """
import torch.nn.functional as F
q = torch.randn(1, 2, 1, 64, device=dev, dtype=torch.float32)
k = torch.randn(1, 2, 1024, 64, device=dev, dtype=torch.float32)
v = torch.randn(1, 2, 1024, 64, device=dev, dtype=torch.float32)
m = torch.zeros(1, 2, 1, 1024, device=dev, dtype=torch.float32); ready()
r = F.scaled_dot_product_attention(q, k, v, attn_mask=m); ready()
"""


def _regress(lib):
    mod = __import__(f"airlean.dev.workloads_{lib}", fromlist=["script"])
    return mod


def _bugdb_cases() -> list:
    """(after, case) pairs of every bug folder's bench.py, in folder order; also adds the folders'
    ATTRS, VENVS and LIBVER entries."""
    from airlean.engine import bugdb
    out = []
    for _, mod in bugdb.modules("bench"):
        for name, table in (("ATTRS", ATTRS), ("VENVS", VENVS), ("LIBVER", LIBVER)):
            table.update(getattr(mod, name, {}))
        out.extend(getattr(mod, "CASES", []))
    return out


def _place(cases: list, extra: list) -> list:
    """`cases` with every (after, case) of `extra` put right after the case whose id is `after`
    ("" = first). A case whose anchor is absent (a public bug folder that follows a private case,
    without the private root) goes last."""
    nxt: dict = {}
    for after, c in extra:
        nxt.setdefault(after, []).append(c)
    out: list = []

    def chain(after):
        for c in nxt.pop(after, []):
            out.append(c)
            chain(c.id)
    chain("")
    for c in cases:
        out.append(c)
        chain(c.id)
    while nxt:
        chain(next(iter(nxt)))
    return out


def registry() -> list:
    C = []
    # ---------------------------------------------------------------- section A
    C.append(_fz("N11/fuzz", "N11", "A", "race", "torch215", "scatter_reduce", [1277994531230580322],
                 known="N11"))
    C.append(_san("N11/lint", "N11", "A", "race", "torch215", SNIP_N11, ["float-cas-compare"], "",
                  sources=["lint"]))
    C.append(_fz("N32", "N32", "A", "numeric", "mlx0325", "irfft_cdc", [1192083053198909153],
                 known="mlx-irfft-bluestein-dc-imag"))
    C.append(_fz("N33", "N33", "A", "numeric", "torch215", "grad_max_pool2d", [2698587748396766855],
                 known="torch-maxpool-bwd-restrides-indices"))
    C.append(_san("K1", "K1", "A", "memory", "torch215", SNIP_K1, ["oob-tensor", "oob-read"], "embedding_bag"))
    C.append(_fz("N56", "N56", "A", "numeric", "torch215", "grad_hardtanh", [2, 3], known="N56",
                 ops=["grad_hardtanh", "grad_relu6"], search=20,
                 reason="found by a hand-written activation-backward sweep; reached by the grad_act family "
                        "(inputs exactly at min / max)"))
    C.append(_none("N80", "A", "numeric", "found by `airlean dev fuzz` (fp_gather_qmm and gather_qmm, x broadcast "
                   "against sorted rhs_indices; labelled N80); no fixed fuzz seeds recorded yet"))
    C.append(_san("N81", "N81", "A", "memory", "mlx0325", SNIP_N81, ["oob-read"], "nvfp4_qmm_n"))
    C.append(_fz("O1", "O1", "A", "numeric", "torch215", "right_shift", [1075842275885904613, 1072733274317159829],
                 known="O1", attr="o1", ops=["right_shift", "left_shift"], search=20))

    # ---------------------------------------------------------------- section B
    mk = {n: c for n, _, c in _regress("mlx").WORKLOADS}
    tk = {n: c for n, _, c in _regress("torch").WORKLOADS}
    mp, tp = _regress("mlx").PRELUDE, _regress("torch").PRELUDE

    def regress(id, cls, lib, name, kinds, kernel=""):
        code = (mp if lib == "mlx" else tp) + (mk if lib == "mlx" else tk)[name]
        return _san(id, id, "B", cls, "mlx0324" if lib == "mlx" else "torch291", code, kinds, kernel,
                    reason=f"regress workload {lib}:{name}")

    C.append(regress("B-mlx4740", "memory", "mlx", "fft_partial_threadgroup", ["oob-read", "oob-write"], "fft"))
    C.append(regress("B-mlx4430", "memory", "mlx", "cumsum_sliced_axis", ["oob-read", "oob-write"], "scan"))
    C.append(regress("B-mlx4750", "memory", "mlx", "conv1d_large_filter_input_grad", ["oob-read"], ""))
    C.append(regress("B-mlx4653", "memory", "mlx", "conv2d_partial_out_channels", ["oob-read"], ""))
    C.append(regress("B-mlx4807", "race", "mlx", "sort_multiblock_rows", ["race", "oob-read", "oob-write"], "sort"))
    C.append(regress("B-mlx4772", "memory", "mlx", "layer_norm_short_rows", ["oob-write"], "layer_norm"))
    C.append(regress("B-mlx4717", "memory", "mlx", "softmax_many_rows", ["launch-limit"], "softmax"))
    C.append(_bnd("B-mlx4717/rows", "B-mlx4717", "memory", "mlx0324", "mlx", "softmax", 1, "mlx#4717", 4.5,
                  section="B"))
    for fx, bug, cls in (("mlx4772_layer_norm", "B-mlx4772", "memory"), ("mlx4740_fft", "B-mlx4740", "memory"),
                         ("mlx4430_strided_scan", "B-mlx4430", "memory"),
                         ("mlx4750_conv1d_flip", "B-mlx4750", "memory"),
                         ("mlx4653_conv2d_out_channels", "B-mlx4653", "memory"),
                         ("mlx4807_sort_partition", "B-mlx4807", "race"),
                         ("mlx4717_grid_limit", "B-mlx4717", "memory"),
                         ("torch207900_int8pack_race", "B-torch207900", "race")):
        C.append(Case(f"{bug}/fixture", bug, "B", cls, "torch291" if fx.startswith("torch") else "mlx0324", "fixture",
                      dict(fixture=fx, which="buggy"),
                      input_origin="targeted"))
    C.append(_fz("B-mlx4780", "B-mlx4780", "B", "numeric", "mlx0324", "expm1", [2160680981896200463, 1528043031722395530],
                 known="mlx#4780", attr="expm1"))
    C.append(Case("B-torch201745", "B-torch201745", "B", "numeric", "torch215", "sentinel_variant",
                  dict(code=SNIP_TORCH201745, known="pytorch#201745"), input_origin="auto"))
    C.append(_tgt("B-tinygrad18701", "B-tinygrad18701", "B", "abort", "tinygrad",
                  "dtype=bfloat16/kind=un/op=floor", "functional", target="tinygrad"))
    C.append(_fz("B-mlx4605", "B-mlx4605", "B", "memory", "mlx0325", "rms_norm_wview", [2552555999798518307],
                 known="mlx#4605", ops=["rms_norm_wview", "layer_norm_wview"]))
    C.append(_tgt("B-torch207536", "B-torch207536", "B", "memory", "torch215",
                  "dtype=int32/kind=red/layout=c/n=33/op=prod", "sanitize", kinds=["inactive-lane-read"]))
    C.append(_fz("B-mlx4966-vjp", "B-mlx4966-vjp", "B", "memory", "mlx0325", "cumsum_vjp", [1327436517981362253],
                 known="mlx#4966-vjp"))
    C.append(_none("B-torch187089", "B", "abort", "found by a hand-written backward sweep; the fuzzer's "
                   "ctc_loss is float32 only, and the error (\"tensor_cpu\" not implemented for 'Half') is on "
                   "the exception denylist, so it would stay SUSPECT"))
    C.append(_none("B-torch175190", "B", "numeric", "found by a hand-written backward sweep"))
    C.append(_fz("B-torch203356", "B-torch203356", "B", "race", "torch215", "grad_ctc_loss", [2351438590091894118],
                 known="pytorch#203356"))
    C.append(_fz("B-torch193577", "B-torch193577", "B", "numeric", "torch215", "grad_conv1d", [2746507024190917160],
                 known="pytorch-pr193577"))
    C.append(_tgt("B-inductor-argtie", "B-inductor-argtie", "B", "numeric", "torch215",
                  "dtype=float32/kind=argtie/n=1/op=argmax", "functional"))
    C.append(_audit("B-ggml34211", "B-ggml34211", "B", "memory", known="DIAG", ops="DIAG"))
    for b, case_name in (("B-candle3863", "kquant_mul_mv"),
                         ("B-candle3852", "sdpa_causal_bd128"),
                         ("B-candle4033", "matmul_strided_batch")):
        C.append(_tgt(b, b, "B", "memory", "candle", case_name, "sanitize", kinds=["oob-read"], target="candle"))
    C.append(_fz("B-mlx4694", "B-mlx4694", "B", "numeric", "mlx0324", "right_shift", [602501263645224980, 1334298556553981564],
                 known="mlx#4694", attr="shift", ops=["right_shift", "left_shift"]))
    C.append(_fz("B-mlx4755", "B-mlx4755", "B", "numeric", "mlx0324", "any", [2630177851789611741, 2077668636280098687],
                 known="mlx#4755", attr="any_int8"))
    C.append(_fz("B-mlx4775", "B-mlx4775", "B", "numeric", "mlx0324", "quantize", [3106119080775152982],
                 known="mlx#4775", attr="quantize"))
    C.append(_fz("B-mlx4966", "B-mlx4966", "B", "memory", "mlx0325", "cumsum", [2551370253935593239], known="mlx#4966",
                 ops=["cumsum", "cummax"]))
    C.append(_fz("B-mlx4962", "B-mlx4962", "B", "memory", "mlx0325", "conv1d", [3530135664818548767], known="mlx#4962"))
    C.append(_fz("B-torch200266", "B-torch200266", "B", "numeric", "torch215", "remainder",
                 [736708724684628836, 2067807562114428886], known="pytorch#200266"))
    C.append(_fz("B-torch202600", "B-torch202600", "B", "memory", "torch215", "cummax", [2978771982752791947],
                 known="pytorch#202600"))
    C.append(_fz("B-mlx5079", "B-mlx5079", "B", "memory", "mlx0325", "conv_general3d", [3313870049519856220],
                 known="mlx#5079"))
    C.append(_san("B-mlx5079/san", "B-mlx5079", "B", "memory", "mlx0325", SNIP_MLX5079, ["oob-read"], "conv",
                  reason="example from PR #4965's description"))
    C.append(_tgt("B-torch208128", "B-torch208128", "B", "race", "torch215", "kind=misc/n=1/op=bn_train",
                  "sanitize", kinds=["race"]))
    C.append(_tgt("B-inductor-misc", "B-inductor-misc", "B", "numeric", "torch215", "op=const_sum_big",
                  "functional", reason="ones_like(x).sum() over 4000 elements (#207478)"))
    C.append(regress("B-torch207900", "race", "torch", "int8pack_mm_large_m", ["race"], "int8pack"))
    C.append(_fz("B-torch291-expm1", "B-torch291", "B", "numeric", "torch291", "expm1", [1932646287762069555],
                 known="torch291-expm1", attr="expm1"))
    C.append(_fz("B-torch291-logaddexp", "B-torch291", "B", "numeric", "torch291", "logaddexp", [4429657057034705746],
                 known="torch291-logaddexp", attr="logaddexp"))
    C.append(_fz("B-torch291-int_abs", "B-torch291", "B", "numeric", "torch291", "int_abs", [3086588994007336181],
                 known="torch291-int-abs", attr="int_abs"))

    # ---------------------------------------------------------------- negative controls
    for name, _, code in _regress("mlx").CONTROLS:
        C.append(_san(f"C-regress-mlx-{name}", "", "control", "", "mlx0324", mp + code, [], reason="regress control",
                      origin="auto"))
    for name, _, code in _regress("torch").CONTROLS:
        C.append(_san(f"C-regress-torch-{name}", "", "control", "", "torch291", tp + code, [], reason="regress control",
                      origin="auto"))
    for fx in ("mlx4772_layer_norm", "mlx4740_fft", "mlx4750_conv1d_flip", "mlx4653_conv2d_out_channels",
               "mlx4807_sort_partition", "mlx4717_grid_limit", "torch207900_int8pack_race"):
        C.append(Case(f"C-fixture-{fx}", "", "control", "", "torch291" if fx.startswith("torch") else "mlx0324",
                      "fixture", dict(fixture=fx, which="fixed"),
                      reason="fixed kernel / fixed launch of the regression fixture"))

    def fctl(id, venv, op, seeds, why, ops=None, search=0, campaign=1):
        c = _fz(id, "", "control", "", venv, op, seeds, ops=ops, search=search, campaign=campaign, reason=why)
        return c
    C.append(fctl("C-N11-nightly", "torchnightly", "scatter_reduce", [1277994531230580322], "N11 fixed on main (#202890)"))
    C.append(fctl("C-mlx4966-main", "mlxmain", "cumsum", [2551370253935593239], "mlx#4966 fixed on main",
                  ops=["cumsum", "cummax"]))
    C.append(fctl("C-mlx4966vjp-main", "mlxmain", "cumsum_vjp", [1327436517981362253], "mlx#4966 fixed on main"))
    C.append(fctl("C-mlx4962-main", "mlxmain", "conv1d", [3530135664818548767], "mlx#4962 fixed on main"))
    C.append(fctl("C-mlx5079-main", "mlxmain", "conv_general3d", [3313870049519856220], "mlx PR #5079 merged on main"))
    C.append(fctl("C-N32-patched", "mlxmain_irfftfix", "irfft_cdc", [1192083053198909153], "N32 patch applied"))
    C.append(fctl("C-N33-nightly", "torchnightly", "grad_max_pool2d", [2698587748396766855], "N33 fixed on main (#206683)"))
    C.append(fctl("C-torch193577-nightly", "torchnightly", "grad_conv1d", [2746507024190917160], "PR #193577 on main"))
    C.append(fctl("C-torch200266-nightly", "torchnightly", "remainder", [736708724684628836, 2067807562114428886],
                  "#200267 merged on main"))
    C.append(Case("C-torch208128-nightly", "", "control", "", "torchnightly", "target",
                  dict(target="inductor", only="kind=misc/n=1/op=bn_train", mode="sanitize", kinds=[]),
                  reason="#208128 fixed on main"))
    C.append(Case("C-torch207536-nightly", "", "control", "", "torchnightly", "target",
                  dict(target="inductor", only="dtype=int32/kind=red/layout=c/n=33/op=prod", mode="sanitize", kinds=[]),
                  reason="#207536 fixed on main"))
    C.append(fctl("C-fuzz-nightly-reduce", "torchnightly", "sum", [], "short campaign, torch nightly reduce family",
                  ops=["sum", "mean", "max", "argmax", "logsumexp", "softmax"], search=30, campaign=11))
    C.append(_bnd("C-boundary-rows-mlx0325", "", "", "mlx0325", "mlx", "softmax", 1, "", 4.5, section="control",
                  reason="the B-mlx4717/rows case on MLX 0.32.5, where the grid limit is fixed"))
    C.append(_lstride("C-largestride-64bit", "", "", "mlx0325", ["matmul_gemv_t", "qmm_t_affine_m1", "gather_qmm_sorted",
                                                           "sdpa_full_mask_q"], "", section="control",
                      reason="large-stride probes whose kernels index in 64 bits (gemv_t size_t rows, qmv, "
                             "gather_qmm_rhs y_col_long, steel attention int64 mask offsets)"))
    C.append(_lstride("C-largestride-torch-64bit", "", "", "torch215",
                      ["sdpa_prefill_mask_q", "intmm_uchar_a", "mm_int8_a", "gather_rows", "sum_rows"], "",
                      section="control",
                      reason="PyTorch MPS large-stride probes on paths that index in 64 bits or are guarded "
                             "(int64 SDPA mask strides, ulong integer-matmul strides, long gather offsets, "
                             "canUse32BitIndexMath before the strided reduction)"))
    C.append(fctl("C-fuzz-main-reduce", "mlxmain", "sum", [], "short campaign, MLX main reduce/softmax families",
                  ops=["sum", "max", "argmax", "logsumexp", "softmax"], search=30, campaign=12))
    C = _place(C, _bugdb_cases())
    audit = [c for c in C if c.path == "ggml_audit"]
    ops = ",".join(dict.fromkeys(o for c in audit for o in c.params["ops"].split(",") if o))
    for c in audit:
        c.params["ops"] = ops
    return C


# ----------------------------------------------------------------------------- results

@dataclass
class Result:
    id: str
    bug: str
    section: str
    cls: str
    lib: str
    path: str
    status: str
    stage: str = ""
    tier: str = ""
    labelled_known: bool | None = None
    known: str = ""
    input_origin: str = ""
    detail: str = ""
    findings: list = field(default_factory=list)   # CONFIRMED/DEFINITE (and attributed SUSPECT) summaries
    seconds: float = 0.0
    manifest: dict = field(default_factory=dict)   # environment of the run (manifest())


def _stage_of(f: dict) -> str:
    src = (f.get("details") or {}).get("source", "")
    if src.startswith("gpu"):
        return "A"
    if src == "lint":
        return "lint"
    if src == "symb":
        return "C"
    if src.startswith("hazard"):
        return "hazard"
    if f.get("kind") == "launch-limit":
        return "launch"
    if f.get("kind") == "gpu-interp-mismatch":
        return "D"
    return "B"


def _fsum(f: dict) -> dict:
    return {"tier": f.get("tier"), "kind": f.get("kind"), "kernel": (f.get("kernel") or "")[:80],
            "stage": _stage_of(f), "message": (f.get("message") or "")[:220]}


def control_status(bad: bool, analysed: bool) -> str:
    """A finding on a control is a false positive even when not everything was analysed."""
    return FP if bad else CLEAN if analysed else NOT_ANALYSED


def _all_analysed(stats: dict) -> tuple:
    """(every launch signature analysed by stage B, "k of n" text) from run_pipeline stats."""
    k = stats.get("sem:analyzed", 0)
    n = k + stats.get("sem:unsupported", 0) + stats.get("sem:error", 0)
    return 0 < k == n, f"stage B analysed {k} of {n} launch signature(s)"


def judge_findings(case: Case, findings: list, *, analysed: bool) -> tuple:
    """(status, stage, tier, matched) for sanitizer findings (dicts) of a bug or control case.
    `analysed`: everything the case ran was analysed (decides clean vs not-analysed on a control)."""
    bugs = [f for f in findings if f.get("tier") in ("confirmed", "definite")]
    if case.control:
        return control_status(bool(bugs), analysed), "", "", bugs
    p = case.params

    def match(f):
        if p.get("kinds") and f.get("kind") not in p["kinds"]:
            return False
        if p.get("kernel") and p["kernel"] not in (f.get("kernel") or ""):
            return False
        if p.get("sources") and _stage_of(f) not in p["sources"]:
            return False
        return True
    hit = [f for f in bugs if match(f)]
    if hit:
        rank = {"confirmed": 0, "definite": 1}
        hit.sort(key=lambda f: rank[f["tier"]])
        stages = sorted({_stage_of(f) for f in hit})
        return DETECTED, "+".join(stages), hit[0]["tier"].upper(), hit
    sus = [f for f in findings if f.get("tier") == "suspect" and match(f)]
    if sus:
        return SUSPECT_ONLY, "+".join(sorted({_stage_of(f) for f in sus})), "SUSPECT", sus
    return MISSED, "", "", bugs


def summarize(results: list) -> dict:
    """Re-detection rate per class over bugs (a bug is detected if any of its cases is), FP count on controls."""
    by_bug: dict = {}
    for r in results:
        if r["section"] == "control":
            continue
        by_bug.setdefault(r["bug"], []).append(r)
    order = {DETECTED: 0, SUSPECT_ONLY: 1, CANDIDATE: 2, MISSED: 3, ERROR: 4, SKIP_MEM: 5, SKIP_UNAVAIL: 6,
             SKIP_NONE: 7}
    bugs = {}
    for b, rs in by_bug.items():
        best = min(rs, key=lambda r: order.get(r["status"], 9))
        bugs[b] = {"status": best["status"], "cls": best["cls"], "section": best["section"],
                   "labelled_known": any(r.get("labelled_known") for r in rs if r["status"] == DETECTED),
                   "unaided": any(r["status"] == DETECTED and r.get("input_origin") == "auto" for r in rs)}
    out = {"classes": {}, "total": {}}
    for sec in ("A", "B", "all"):
        for cls in CLASSES + ("all",):
            sel = [v for v in bugs.values() if (sec == "all" or v["section"] == sec)
                   and (cls == "all" or v["cls"] == cls)]
            if not sel:
                continue
            n = len(sel)
            d = sum(v["status"] == DETECTED for v in sel)
            out["classes"][f"{sec}/{cls}"] = {
                "bugs": n, "detected": d, "detected_unaided": sum(v["unaided"] for v in sel),
                "suspect_only": sum(v["status"] == SUSPECT_ONLY for v in sel),
                "candidate": sum(v["status"] == CANDIDATE for v in sel),
                "missed": sum(v["status"] == MISSED for v in sel),
                "skipped_memory": sum(v["status"] == SKIP_MEM for v in sel),
                "no_path": sum(v["status"] == SKIP_NONE for v in sel),
                "error_or_unavailable": sum(v["status"] in (ERROR, SKIP_UNAVAIL) for v in sel),
                "labelled_known": sum(v["labelled_known"] for v in sel),
                "rate": round(d / n, 3), "ci": tuple(round(x, 2) for x in wilson(d, n))}
    ctl = [r for r in results if r["section"] == "control"]
    out["controls"] = {"cases": len(ctl), "clean": sum(r["status"] == CLEAN for r in ctl),
                       "fp_cases": [r["id"] for r in ctl if r["status"] == FP],
                       "fp_findings": sum(len(r.get("findings") or []) for r in ctl if r["status"] == FP),
                       "suspect": [r["id"] for r in ctl if r["status"] == SUSPECT_ONLY],
                       "not_analysed": [r["id"] for r in ctl if r["status"] == NOT_ANALYSED],
                       "candidate": [r["id"] for r in ctl if r["status"] == CANDIDATE],
                       "not_run": [r["id"] for r in ctl
                                   if r["status"] not in (CLEAN, FP, SUSPECT_ONLY, NOT_ANALYSED, CANDIDATE)]}
    out["bugs"] = bugs
    return out


def exit_code(s: dict) -> int:
    """FINDINGS when a control has a CONFIRMED/DEFINITE finding (a false positive of the tool)."""
    return FINDINGS if s["controls"]["fp_cases"] else OK


def _out(argv) -> str:
    """Stripped stdout of a short command; "" when it cannot run."""
    try:
        return subprocess.run(argv, capture_output=True, text=True, timeout=60).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return ""


_VENV_VERSIONS = ("import importlib.metadata as m, platform\n"
                  "def v(p):\n"
                  "    try:\n        return f' {p} {m.version(p)}'\n"
                  "    except m.PackageNotFoundError:\n        return ''\n"
                  "print('python ' + platform.python_version() + ''.join(v(p) for p in ('mlx', 'torch', 'numpy')))")


def manifest() -> dict:
    """Environment of a run, put on every result line; one flat dict so that --summary can name
    the fields that differ. About one second: one short process per venv, no library imported."""
    commit = _out(["git", "-C", str(REPO), "rev-parse", "--short=12", "HEAD"]) or "unknown"
    if _out(["git", "-C", str(REPO), "status", "--porcelain", "--untracked-files=no"]):
        commit += "+dirty"
    gpu = dict(re.findall(r'"(model|gpu-core-count)" = "?([^"\n]+?)"?$',
                          _out(["ioreg", "-rc", "AGXAccelerator", "-d1"]), re.M))
    m = {"airlean": commit, "python": platform.python_version(),
         "macos": f"{platform.mac_ver()[0]} ({_out(['sw_vers', '-buildVersion'])})",
         "gpu": f"{gpu.get('model', 'unknown')}, {gpu.get('gpu-core-count', '?')} GPU cores",
         "llama.cpp": _out(["git", "-C", GGML_SRC, "rev-parse", "--short=12", "HEAD"]) or "missing"}
    by_python: dict = {}
    for name, py in sorted(VENVS.items()):
        if py not in by_python:
            by_python[py] = _out([py, "-I", "-c", _VENV_VERSIONS]) if os.path.exists(py) else "missing"
        m[f"venv:{name}"] = by_python[py]
    return m


def manifest_conflicts(rows: list) -> list:
    """Manifest fields whose values differ between result lines; [] when all agree."""
    ms = [r.get("manifest") or {} for r in rows]
    return [k for k in sorted(set().union(*ms)) if len({m.get(k) for m in ms}) > 1]


def wilson(k: int, n: int, z: float = 1.96) -> tuple:
    """Wilson score interval (95% by default) of k successes in n trials; (0, 1) when n == 0."""
    if n == 0:
        return 0.0, 1.0
    p = k / n
    c = p + z * z / (2 * n)
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    d = 1 + z * z / n
    return max(0.0, (c - h) / d), min(1.0, (c + h) / d)


def fp_bound(c: dict) -> str:
    """95% upper bound of the false-positive rate per control, from the controls that were judged
    (clean or fp; not-analysed ones are no evidence): rule of three when none had a false positive."""
    n = c["clean"] + len(c["fp_cases"])
    if not n:
        return "no control judged"
    if not c["fp_cases"]:
        return f"false-positive rate per control <= {3 / n:.3f} (rule of three, 3/{n}, 95%)"
    lo, hi = wilson(len(c["fp_cases"]), n)
    return f"false-positive rate per control {len(c['fp_cases'])}/{n}, 95% CI {lo:.2f}-{hi:.2f}"


def format_summary(s: dict) -> str:
    """Re-detection rate per section/class (bugs AIRLean found itself, so not recall) with Wilson
    95% intervals, and the controls with their false-positive bound."""
    lines = ["section/class        bugs  det  (unaided)  suspect  cand  missed  no-path  >mem  err  "
             "re-detected  95% CI"]
    for k, v in s["classes"].items():
        lines.append(f"{k:20s} {v['bugs']:5d} {v['detected']:4d} {v['detected_unaided']:9d} {v['suspect_only']:8d} "
                     f"{v['candidate']:5d} {v['missed']:7d} {v['no_path']:8d} {v['skipped_memory']:5d} "
                     f"{v['error_or_unavailable']:4d}  {v['rate']:11.2f}  {v['ci'][0]:.2f}-{v['ci'][1]:.2f}")
    c = s["controls"]
    lines.append(f"controls: {c['cases']} cases, {c['clean']} clean, false-positive cases: {c['fp_cases'] or 'none'} "
                 f"({c['fp_findings']} CONFIRMED/DEFINITE findings); suspect: {c.get('suspect') or 'none'}; "
                 f"not analysed: {c['not_analysed'] or 'none'}; "
                 f"functional candidates: {c['candidate'] or 'none'}; not run: {c['not_run'] or 'none'}")
    lines.append(f"controls: {fp_bound(c)}")
    return "\n".join(lines)


def _path_text(c: Case) -> str:
    """Short description of a case's detection path for the per-case tables."""
    p = c.params
    if c.path == "fuzz":
        n = len(p["seeds"])
        s = f"fuzz `{','.join(p['ops'])}`" + (f" ({n} seed{'s' * (n > 1)})" if n else "")
        s += f" + {p['search']}-case campaign" if p.get("search") else ""
        s += f", {p['oracle']} oracle" if p.get("oracle") else ""
        return s + (f", sig `{p['known']}`" if p.get("known") else "")
    if c.path == "san":
        return "record + A/B" + (" (regress workload)" if c.reason.startswith("regress workload") else "")
    if c.path == "fixture":
        return f"fixture `{p['fixture']}` ({p['which']})"
    if c.path == "target":
        label = "Inductor" if p["target"] == "inductor" else p["target"]
        return f"{label} `{p['only']}` ({p['mode']})"
    if c.path in ("ggml_audit", "large_stride"):
        what = "ggml audit" if c.path == "ggml_audit" else f"large-stride `{','.join(p['probes'])}`"
        return what + (f", sig `{p['known']}`" if p.get("known") else "")
    if c.path == "large":
        return f"large `{p['test']}`"
    return c.path


def markdown_tables(rows: list, cases: list) -> str:
    """Per-case Markdown tables (section A, section B, controls) of a results file, in registry
    order; cases without a result line are left out."""
    by_id = {r["id"]: r for r in rows}
    out = []
    for title, sec in (("Section A", "A"), ("Section B", "B"), ("Controls", "control")):
        out += [f"### {title}", "",
                "| case | bug | class | library | detection path | input | stage | tier | labelled known | status | s |",
                "|---|---|---|---|---|---|---|---|---|---|---|"]
        for c in cases:
            r = by_id.get(c.id)
            if c.section != sec or r is None:
                continue
            known = {True: "yes", False: "no"}.get(r.get("labelled_known"), "")
            out.append(f"| {c.id} | {c.bug} | {c.cls} | {LIBVER.get(c.venv, c.venv)} | {_path_text(c)} | "
                       f"{c.input_origin} | {r.get('stage', '')} | {r.get('tier', '')} | {known} | {r['status']} | "
                       f"{round(r.get('seconds') or 0)} |")
        out.append("")
    return "\n".join(out)


# ----------------------------------------------------------------------------- case execution

def _env():
    from airlean.fuzz.driver import child_env  # without precision-changing variables
    return child_env()


def _workdir(case_id: str) -> Path:
    d = SCRATCH / "runs" / re.sub(r"[^A-Za-z0-9_.-]", "_", case_id)
    d.mkdir(parents=True, exist_ok=True)
    return d


# -- fuzz (runs inside the library's venv) --

def fuzz_worker(spec: dict) -> dict:
    """Evaluate fixed case seeds and/or a short campaign of one op family with the fuzzer's own
    evaluation + triage. Stops at the first CONFIRMED record attributed to the expected bug."""
    import numpy as np

    from airlean.fuzz.core import evaluate
    from airlean.fuzz.runner import make_case, select
    from airlean.fuzz.triage import Triage, candidate
    lib, out = spec["lib"], spec["outdir"]
    os.makedirs(out, exist_ok=True)
    tri = Triage(out, log=lambda s: None)
    meta = spec.get("oracle") == "metamorphic"
    if meta:   # GPU-vs-GPU relations (airlean/fuzz/metamorphic.py), drawn like `airlean dev fuzz --oracle metamorphic`
        from airlean.fuzz import metamorphic as MM
        mtri = MM.MetaTriage(out, log=lambda s: None, tri=tri)
        specs = MM.select(lib, spec["ops"])
    else:
        specs = select(lib, spec["ops"])
    by_name = {s.name: s for s in specs}
    if spec.get("attr") and spec["attr"] not in ATTRS:
        _bugdb_cases()                  # the predicate is a bug folder's
    attr = ATTRS.get(spec.get("attr") or "")
    recs, n_cases, n_eval = [], 0, 0   # n_eval: cases whose evaluation (and triage) finished
    stop = False

    def attributed(rec, case):
        if spec.get("known") and rec.get("known") == spec["known"]:
            return True
        if attr is not None:
            try:
                return bool(attr(case, rec))
            except Exception:
                return False
        return False

    def one_meta(s, cseed):
        nonlocal n_cases
        try:
            mc = MM.make_meta_case(s, cseed, lib)
        except Exception:  # noqa: BLE001
            return None, None
        if mc is None or sum(v.case.nbytes() for v in mc.variants) > (1 << 30):
            return None, None
        n_cases += 1
        try:
            rec = MM.evaluate_meta(mc, mtri)
        except ToolError:
            raise
        except Exception as e:  # noqa: BLE001
            rec = {"tier": "error", "op": s.name, "message": f"triage exception {type(e).__name__}: {e}"[:300]}
        return mc.variants[-1].case, rec

    def one(s, cseed):
        nonlocal n_cases, n_eval, stop
        if meta:
            case, rec = one_meta(s, cseed)
            if case is None:
                return
        else:
            try:
                case = make_case(s, cseed, lib, "boundary" if spec.get("oracle") == "boundary" else "diff")
            except Exception:  # noqa: BLE001
                return
            if case.nbytes() > (1 << 30):
                return
            n_cases += 1
            try:
                res = evaluate(s, case)
            except Exception:  # noqa: BLE001
                return
            if res.ref_error:
                return
            c = candidate(res.mismatches) if not res.error else None
            if not (res.error or c is not None or any(m.kind in ("tie", "semantics") for m in res.mismatches)):
                n_eval += 1
                return
            try:
                rec = tri.run(s, case, res)
            except ToolError:
                raise
            except Exception as e:  # noqa: BLE001
                rec = {"tier": "error", "op": s.name, "message": f"triage exception {type(e).__name__}: {e}"[:300]}
        if rec is None or rec.get("tier") != "error":
            n_eval += 1
        if rec is None or rec.get("tier") == "agree":
            if rec is not None:
                recs.append({"tier": "agree", "op": s.name, "seed": cseed, "known": rec.get("known"),
                             "message": str(rec.get("reason", ""))[:200], "attributed": False})
            return
        a = attributed(rec, case) if rec.get("tier") != "error" else False
        recs.append({"tier": rec.get("tier"), "op": s.name, "seed": cseed, "known": rec.get("known"),
                     "kind": (rec.get("mismatch") or {}).get("kind"), "attributed": a,
                     "message": str(rec.get("message", ""))[:240], "reason": str(rec.get("reason", ""))[:240],
                     "case": case.describe()[:240], "reproductions": rec.get("reproductions"),
                     "fresh_process": rec.get("fresh_process"), "cpu": str(rec.get("cpu", ""))[:120],
                     "triage_seconds": rec.get("triage_seconds"),
                     "lean": (rec.get("details") or {}).get("lean")})
        if a and rec.get("tier") == "confirmed" and not spec.get("control"):
            stop = True

    seeds = spec.get("seeds") or []
    for op in spec["ops"]:
        s = by_name.get(op)
        if s is None:
            continue
        for sd in seeds:
            one(s, sd)
            if stop:
                break
        if stop:
            break
    if not stop and spec.get("search") and specs:
        w = np.array([s.weight for s in specs], float)
        if meta:   # same draw weights as metamorphic.run
            w = np.array([s.weight * (2.0 if any(r.cls != "round" for r in s.metamorphic) else 0.5) for s in specs], float)
        w /= w.sum()
        rng = np.random.default_rng(spec.get("campaign", 1))
        for _ in range(int(spec["search"])):
            s = specs[int(rng.choice(len(specs), p=w))]
            one(s, int(rng.integers(1 << 62)))
            if stop:
                break
    try:
        from airlean.fuzz.triage import versions
        ver = versions(lib).get(lib)
    except Exception:  # noqa: BLE001
        ver = None
    return {"records": recs, "cases": n_cases, "evaluated": n_eval, "version": ver}


def run_fuzz(case: Case, timeout: float) -> Result:
    p = case.params
    lib = "mlx" if case.venv.startswith("mlx") else "torch"
    wd = _workdir(case.id)
    spec = dict(p, lib=lib, outdir=str(wd / "fuzz"), control=case.control)
    spec_path = wd / "spec.json"
    spec_path.write_text(json.dumps(spec))
    res_path = wd / "fuzz_result.json"
    res_path.unlink(missing_ok=True)
    rc, tail = _run([VENVS[case.venv], "-m", "airlean.dev.bench", "--fuzz-worker", str(spec_path),
                     "--result-file", str(res_path)], timeout)
    r = _result(case)
    if rc == TOOL:
        raise ToolError(f"{case.id}: the fuzz worker stopped with a tool failure: {tail[-400:]}")
    if not res_path.exists():
        r.status, r.detail = ERROR, f"fuzz worker rc={rc}: {tail[-400:]}"
        return r
    out = json.loads(res_path.read_text())
    recs = out["records"]
    r.detail = f"{out['evaluated']} of {out['cases']} case(s) evaluated on {lib} {out.get('version')}"
    if case.control:
        bad = [x for x in recs if x["tier"] == "confirmed"]
        r.status = control_status(bool(bad), 0 < out["evaluated"] == out["cases"])
        r.findings = recs
        return r
    hit = [x for x in recs if x.get("attributed") and x["tier"] == "confirmed"]
    sus = [x for x in recs if x.get("attributed") and x["tier"] == "suspect"]
    other = [x for x in recs if not x.get("attributed") and x["tier"] == "confirmed"]
    r.findings = (hit or sus) + other[:3]
    if hit:
        r.status, r.stage, r.tier = DETECTED, "fuzz", "CONFIRMED"
        r.labelled_known = bool(p.get("known")) and hit[0].get("known") == p["known"]
        r.known = hit[0].get("known") or ""
    elif sus:
        r.status, r.stage, r.tier = SUSPECT_ONLY, "fuzz", "SUSPECT"
        r.labelled_known = bool(p.get("known")) and sus[0].get("known") == p["known"]
        r.known = sus[0].get("known") or ""
    else:
        r.status = MISSED
        if other:
            r.detail += f"; {len(other)} unattributed CONFIRMED finding(s)"
    return r


# -- san / target sanitize (runs in the tool's venv; records the library venv) --

def _analyze(ds, workers: int, rec=None, only=None) -> list:
    """run_pipeline on the recording; only: Dispatch.key() of the launches to analyse (None: all)."""
    from airlean.analyze import Options, run_pipeline
    a = run_pipeline(ds, rec, Options(sem_time_limit=120, workers=workers, gpu_workers=workers, only=only))
    return [f.to_dict() for f in a.findings], dict(a.stats), [list(x) for x in a.not_analysed[:10]]


def run_san(case: Case, timeout: float, workers: int) -> Result:
    from airlean.record.recorder import record
    wd = _workdir(case.id)
    rec = wd / "rec.jsonl"
    r = _result(case)
    try:
        ds = record(case.params["code"], str(rec), snapshot=True, python=VENVS[case.venv],
                    timeout=timeout, check=False)
    except Exception as e:  # noqa: BLE001
        r.status, r.detail = ERROR, f"record: {type(e).__name__}: {str(e)[-300:]}"
        return r
    if not ds:
        r.status, r.detail = ERROR, "no dispatches recorded"
        return r
    fs, stats, na = _analyze(ds, workers, rec)
    analysed, how = _all_analysed(stats)
    st, stage, tier, hit = judge_findings(case, fs, analysed=analysed)
    r.status, r.stage, r.tier = st, stage, tier
    r.findings = [_fsum(f) for f in hit][:8]
    r.detail = f"{len(ds)} dispatches; {how}; stats {stats}" + (f"; not analysed {na[:3]}" if na else "")
    return r


def _target_argv(case: Case, func: Path) -> list[str]:
    p = case.params
    if p["target"] == "candle":
        from airlean.targets.candle import CANDLE_CASES
        c = CANDLE_CASES.get(p["only"])
        filt = c.test_filter if c else p["only"]
        return [VENVS[case.venv], filt] if filt else [VENVS[case.venv]]
    return [VENVS[case.venv], "-m", f"airlean.targets.{p['target']}", "--only", p["only"], "--out", str(func)]


def run_target(case: Case, timeout: float, workers: int) -> Result:
    p = case.params
    wd = _workdir(case.id)
    func = wd / "func.jsonl"
    argv = _target_argv(case, func)
    r = _result(case)
    if p["mode"] == "functional":
        func.unlink(missing_ok=True)
        rc, tail = _run(argv, timeout)
        rows = [json.loads(x) for x in func.read_text().splitlines() if x.strip()] if func.exists() else []
        if not rows:
            r.status, r.detail = ERROR, f"harness rc={rc}: {tail[-300:]}"
            return r
        bad = [x for x in rows if x.get("status") in ("mismatch", "error")]
        if bad:
            from airlean.targets.triage import triage_rows
            bad = triage_rows(f"airlean.targets.{p['target']}", VENVS[case.venv], bad,
                              timeout=min(timeout, 180.0))
        r.findings = [{"case": x.get("case"), "status": x.get("status"),
                       "tier": x.get("tier", ""),
                       "lean": (x.get("triage") or {}).get("lean", ""),
                       "detail": str(x.get("detail") or x.get("error"))[:240]} for x in bad][:6]
        r.detail = f"{len(rows)} harness case(s), {len(bad)} mismatch/error"
        confirmed = [x for x in bad if x.get("tier") == "confirmed"]
        suspect = [x for x in bad if x.get("tier") == "suspect"]
        if case.control:
            compared = all(x.get("status") in ("ok", "tie") for x in rows)
            if confirmed:
                r.status, r.stage, r.tier = FP, "functional+triage", "confirmed"
            elif suspect:
                r.status, r.stage, r.tier = SUSPECT_ONLY, "functional+triage", "suspect"
            else:
                r.status = control_status(False, compared)
        else:
            if confirmed:
                r.status, r.stage, r.tier = DETECTED, "functional+triage", "confirmed"
            elif suspect:
                r.status, r.stage, r.tier = SUSPECT_ONLY, "functional+triage", "suspect"
            elif bad:
                r.status, r.stage, r.tier = CANDIDATE, "functional", "none (no tier)"
            else:
                r.status, r.stage, r.tier = MISSED, "", ""
        return r
    from airlean.dispatch import load_jsonl
    from airlean.record.recorder import record
    rec = wd / "rec.jsonl"
    try:
        record(argv, str(rec), snapshot=True, snapshot_max=8 << 20, timeout=timeout, check=False)
        ds = load_jsonl(str(rec))
    except Exception as e:  # noqa: BLE001
        r.status, r.detail = ERROR, f"record: {type(e).__name__}: {str(e)[-300:]}"
        return r
    sel = [d for d in ds if d.source or (p["target"] == "candle" and d.library_path)]
    from airlean.targets.driver import uniquify_kernel_names
    uniquify_kernel_names(sel)
    if not sel:
        r.status, r.detail = ERROR, f"no analysable dispatches ({len(ds)} recorded)"
        return r
    if p["mode"] == "diffexec":
        from airlean.gpu.diffexec import diff_dispatches
        out = diff_dispatches(sel, max_n=20, per_kernel=1)
        fs = [f.to_dict() for x in out for f in x.findings]
        analysed = bool(out) and all(x.status == "compared" for x in out)
        r.detail = f"{len(sel)} generated dispatches, {sum(x.status == 'compared' for x in out)} of {len(out)} compared"
    else:
        fs, stats, na = _analyze(ds, workers, rec, {d.key() for d in sel})
        analysed, how = _all_analysed(stats)
        r.detail = f"{len(sel)} generated dispatches of {len(ds)}; {how}; stats {stats}"
    st, stage, tier, hit = judge_findings(case, fs, analysed=analysed)
    r.status, r.stage, r.tier = st, stage, tier
    r.findings = [_fsum(f) for f in hit][:8]
    return r


def run_fixture(case: Case, timeout: float) -> Result:
    """The findings pass the tier guards; the stage-B findings are replayed in Lean first, as
    analyze.analyze_dispatches does."""
    import gzip
    from collections import Counter

    from airlean.dispatch import Dispatch
    from airlean.engine import verify
    from airlean.engine.findings import guard_tiers
    from airlean.engine.pipeline import check_launch
    from airlean.lean import monitor as monitorlean
    from airlean.lean import seal
    fx = REPO / "tests" / "fixtures" / "regress"
    man = {c["id"]: c for c in json.loads((fx / "manifest.json").read_text())}
    c = man[case.params["fixture"]]
    which = case.params["which"]
    r = _result(case)

    def load(name):
        with gzip.open(fx / name, "rt") as f:
            return [Dispatch.from_json(x) for x in f if x.strip()]
    with seal.session() as seal_log:
        if "launch-limit" in c["expect"]:
            name = c["dispatch"] if which == "buggy" else c["dispatch"].replace(".dispatch.", ".fixed.dispatch.")
            guarded = guard_tiers([f for d in load(name) for f in check_launch(d)])
            seal.verify_seals(guarded, seal_log)
            fs = [f.to_dict() for f in guarded]
            analysed = True
        else:
            key = "buggy_ll" if which == "buggy" else "fixed_ll"
            if key not in c:
                r.status, r.detail = SKIP_UNAVAIL, f"fixture has no {key}"
                return r
            from airlean.engine.runopts import SemOptions
            from airlean.lean import stageb as leanstageb
            (d,) = load(c["dispatch"])
            tmp = Path(tempfile.mkdtemp(dir=_workdir(case.id)))
            ll = tmp / c[key][:-3]
            ll.write_bytes(gzip.decompress((fx / c[key]).read_bytes()))
            tg = c.get("tg_sample", "auto")
            if tg != "auto":
                tg = [tuple(x) for x in tg]
            opt = SemOptions(time_limit=min(600, timeout))
            res = leanstageb.run_dispatch(str(ll), d, tg_sample=tg, options=opt)
            if leanstageb.monitor_covers(res, d):           # as pipeline.analyze_dispatch
                leanstageb.monitor_said(res)
            else:
                monitorlean.check(str(ll), d, res, options=opt)
            reps = [f for f in res.findings if verify.replayed(f)]
            if reps:
                rec = tmp / "fixture.jsonl"
                rec.write_bytes(gzip.decompress((fx / c["dispatch"]).read_bytes()))
                line = verify.dispatch_lines(rec, {d.key()}).get(d.key())
                verify.lean_replay(reps, [(f, verify.certificate(f, d, d, ll, rec, line)) for f in reps
                                          if verify.certifiable(f)], Counter())
            guarded = guard_tiers(res.findings)
            seal.verify_seals(guarded, seal_log)
            fs = [f.to_dict() for f in guarded]
            analysed = not res.unsupported
    if not case.control:
        case.params.setdefault("kinds", c["expect"])
    st, stage, tier, hit = judge_findings(case, fs, analysed=analysed)
    r.status, r.stage, r.tier = st, stage, tier
    r.findings = [_fsum(f) for f in hit][:6]
    r.detail = f"fixture {c['id']} ({which}): {len(fs)} finding(s)" + ("" if analysed else f"; unsupported: {res.unsupported}")
    return r


def run_large(case: Case, timeout: float) -> Result:
    p = case.params
    r = _result(case)
    code = ("import sys, json; sys.path.insert(0, %r); from airlean.fuzz.large import run_test; "
            "ok, d, t = run_test(%r, %r, %r); print('RESULT ' + json.dumps([ok, d, t]))")

    def one(dev):
        rc, tail = _run([VENVS[case.venv], "-c", code % (str(REPO), p["lib"], p["test"], dev)], timeout)
        for line in tail.splitlines():
            if line.startswith("RESULT "):
                ok, d, _ = json.loads(line[7:])
                return ok, d
        return None, f"process died rc={rc}: {tail[-300:]}"
    gpu = [one("gpu")]
    if gpu[0][0] is False:
        gpu += [one("gpu") for _ in range(2)]
    cpu = one("cpu") if gpu[0][0] is False else (None, "not run")
    fails = sum(1 for g in gpu if g[0] is False)
    r.findings = [{"gpu": [list(g) for g in gpu], "cpu": list(cpu)}]
    from airlean.lean import observed, seal
    ok = fails == 3 and cpu[0] is True
    with seal.ensure_session() as (seal_log, _owned):
        if ok:      # Lean decides it
            ok, r.findings[0]["lean"] = observed.decide("large-tensor", {"gpu": [g[0] for g in gpu], "cpu": cpu[0]})
        if ok:
            r.status, r.stage, r.tier = DETECTED, "large", "CONFIRMED"
            r.findings[0]["tier"] = r.tier.lower()
            seal.verify_dict_records(r.findings, seal_log, source="large-tensor",
                                     kind_fn=lambda _r: "large-tensor")
        elif fails or any(g[0] is None for g in gpu):
            r.findings[0]["tier"] = "suspect"
            r.status, r.stage, r.tier = SUSPECT_ONLY, "large", "SUSPECT"
        else:
            r.status = MISSED
    r.detail = f"GPU failures {fails}/{len(gpu)}; CPU {cpu[0]}"
    return r


def run_large_stride(case: Case, timeout: float) -> Result:
    """Each probe tiered by large_stride(_torch).check_probe (every GPU run in a fresh
    process of the case's venv, one at a time, after the load check)."""
    M = _ls_module(case.venv)
    p = case.params
    r = _result(case)
    fs = []
    for name in p["probes"]:
        f = M.check_probe(M.PROBE_BY_NAME[name], VENVS[case.venv], max_gb=max(4.5, case.mem_gb + 0.1),
                          timeout=min(timeout, 900))
        fs.append(f)
    summ = [{"tier": f["tier"], "kind": f["op"], "kernel": f["probe"], "stage": "large_stride",
             "message": f"known={f.get('known') or '-'}: {f.get('reason', '')}"[:220],
             "lean": (f.get("details") or {}).get("lean")} for f in fs]
    conf = [f for f in fs if f["tier"] == "CONFIRMED"]
    if case.control:
        r.status = control_status(bool(conf), all(f["tier"] not in ("skipped", "error") for f in fs))
        r.findings = [s for s, f in zip(summ, fs) if f["tier"] == "CONFIRMED"]
        r.detail = ", ".join(f"{f['probe']}: {f['tier']}" for f in fs)
        return r
    hit = [f for f in conf if f.get("known") == p["known"]]
    r.findings = summ
    if hit:
        r.status, r.stage, r.tier, r.labelled_known, r.known = DETECTED, "large_stride", "CONFIRMED", True, p["known"]
    elif any(f["tier"] in ("CONFIRMED", "SUSPECT") for f in fs):
        r.status, r.stage, r.tier = SUSPECT_ONLY, "large_stride", "SUSPECT"
    else:
        r.status = MISSED
    r.detail = "; ".join(f"{f['probe']}: {f['tier']} known={f.get('known') or '-'} ({f.get('reason', '')[:90]})"
                         for f in fs)
    return r


def run_boundary(case: Case, timeout: float) -> Result:
    """boundary.check_rows on the case's seed, every GPU run in a fresh process of the venv."""
    from airlean.fuzz import boundary
    p = case.params
    r = _result(case)
    f = boundary.check_rows(VENVS[case.venv], p["lib"], p["op"], p["seed"], max_gb=case.mem_gb + 0.5,
                            preview=True, timeout=min(timeout, 900))
    conf = f["tier"] == "confirmed"
    r.findings = [{"tier": f["tier"], "kind": boundary.PREVIEW_KIND, "kernel": f"{p['lib']}.{p['op']}",
                   "stage": "boundary", "message": f"known={f.get('known') or '-'}: {f.get('what', '')} "
                                                   f"({f.get('reason', '')})"[:220],
                   "lean": (f.get("details") or {}).get("lean")}]
    r.detail = f"{f['tier']} R={f.get('R')} control R={f.get('control_R')} known={f.get('known') or '-'}: " \
               f"{str(f.get('reason', ''))[:200]}"
    if case.control:
        r.status = control_status(conf, f["tier"] in ("pass", "confirmed", "suspect", "rejected-at-limit"))
        return r
    if conf and f.get("known") == p["known"]:
        r.status, r.stage, r.tier, r.labelled_known, r.known = DETECTED, "boundary", "CONFIRMED", True, p["known"]
    elif f["tier"] in ("confirmed", "suspect"):
        r.status, r.stage, r.tier = SUSPECT_ONLY, "boundary", "SUSPECT"
    else:
        r.status = MISSED
    return r


def _ggml_audit_output(case: Case, timeout: float) -> tuple:
    """Run the shared audit once per benchmark invocation (AIRLEAN_BENCH_T0) and return its
    (findings, summary)."""
    p = case.params
    work = SCRATCH / "runs" / "_ggml_audit"
    out = work / "audit.jsonl"
    t0 = float(os.environ.get("AIRLEAN_BENCH_T0", "0"))
    lock = work / "lock"
    work.mkdir(parents=True, exist_ok=True)
    if not (out.exists() and out.stat().st_mtime >= t0):
        import fcntl
        with open(lock, "w") as lk:
            fcntl.flock(lk, fcntl.LOCK_EX)
            if not (out.exists() and out.stat().st_mtime >= t0):
                out.unlink(missing_ok=True)
                rc, tail = _run([sys.executable, "-m", "airlean.targets.ggml", "audit", "--src", p["src"],
                                 "--work", str(work), "--ops", p["ops"], "--workers", "1", "--out", str(out)],
                                timeout)
                (work / "audit.log").write_text(tail)
                if rc == TOOL:      # the audit could not run, or a Lean decider failed
                    raise ToolError(f"the ggml audit stopped with a tool failure: {tail[-400:]}")
    rows = [json.loads(x) for x in out.read_text().splitlines() if x.strip()] if out.exists() else []
    fs = [r for r in rows if r.get("type") == "finding"]
    summ = next((r for r in rows if r.get("type") == "summary"), None)
    return fs, summ


def run_ggml_audit(case: Case, timeout: float) -> Result:
    p = case.params
    r = _result(case)
    if not os.path.isdir(p["src"]):
        r.status, r.detail = SKIP_UNAVAIL, f"llama.cpp checkout not found: {p['src']}"
        return r
    fs, summ = _ggml_audit_output(case, timeout)
    if summ is None:
        r.status, r.detail = ERROR, "audit produced no summary"
        return r

    def mine(f):
        if p.get("known"):
            return f.get("known") == p["known"]
        return f.get("known") is None and f.get("op") == p["op"] and (not p["kinds"] or f.get("kind") in p["kinds"])
    hit = [f for f in fs if mine(f)]
    conf = [f for f in hit if f.get("confirmed")]
    r.findings = [{k: f.get(k) for k in ("op", "kind", "location", "layout_class", "known", "confirmed",
                                         "cpu_consistent", "debug_layer", "cases", "lean")} | {"detail": str(f.get("detail"))[:200]}
                  for f in (conf or hit)][:4]
    r.detail = (f"audit: {summ.get('cases')} cases, {summ.get('findings')} findings, known found "
                f"{summ.get('known_found')}")
    if conf:
        r.status, r.stage, r.tier = DETECTED, "ggml-audit", "CONFIRMED"
        r.labelled_known = bool(p.get("known"))
        r.known = conf[0].get("known") or ""
    elif hit:
        r.status, r.stage, r.tier = SUSPECT_ONLY, "ggml-audit", "SUSPECT"
    else:
        r.status = MISSED
    return r


def run_diffexec_probe(case: Case, timeout: float) -> Result:
    """Compare a hand-written Metal probe's GPU results with the evaluator (stage D) for the
    dispatches ``case.params["dispatches"]()`` builds (a list of airlean.dispatch.Dispatch)."""
    from airlean.air.compile import compile_metal
    from airlean.gpu.diffexec import DiffOptions, diff_dispatch
    r = _result(case)
    ll = compile_metal(REPO / case.params["probe"], std="metal3.1")
    res = [diff_dispatch(d, DiffOptions(), ll=ll) for d in case.params["dispatches"]()]
    fs = [f.to_dict() for x in res for f in x.findings]
    case.params["kinds"] = ["gpu-interp-mismatch"]
    st, stage, tier, hit = judge_findings(case, fs, analysed=all(x.status == "compared" for x in res))
    r.status, r.stage, r.tier = st, stage, tier
    r.findings = [_fsum(f) for f in hit][:4]
    return r


def run_sentinel_variant(case: Case, timeout: float) -> Result:
    """Record a clean program, scan its AIR with Lean `sentinel-leads` (SUSPECT leads only), and
    run the derived beyond-sentinel variant queries through the fuzz Triage gate in the case venv."""
    from airlean.fuzz.sentinel_variant import leads_from_dispatches
    from airlean.record.recorder import record

    p = case.params
    lib = "mlx" if case.venv.startswith("mlx") else "torch"
    wd = _workdir(case.id)
    rec_path = wd / "rec.jsonl"
    r = _result(case)
    try:
        ds = record(p["code"], str(rec_path), snapshot=True, python=VENVS[case.venv],
                    timeout=timeout, check=False)
    except Exception as e:  # noqa: BLE001
        r.status, r.detail = ERROR, f"record: {type(e).__name__}: {str(e)[-300:]}"
        return r
    if not ds:
        r.status, r.detail = ERROR, "no dispatches recorded"
        return r
    leads = leads_from_dispatches(ds)
    if not leads:
        r.detail = f"{len(ds)} dispatches; 0 sentinel leads"
        r.status = CLEAN if case.control else MISSED
        return r
    leads_file = wd / "leads.json"
    out_file = wd / "variant_result.json"
    leads_file.write_text(json.dumps([l.to_dict() for l in leads]))
    out_file.unlink(missing_ok=True)
    worker = (
        "import json, sys; from airlean.dispatch import Finding; "
        "from airlean.fuzz import ops; "
        "from airlean.fuzz.sentinel_variant import cases_for_lead, run_variant_cases; "
        "leads = [Finding(**d) for d in json.loads(open(sys.argv[1]).read())]; "
        "cases = [c for l in leads for c in cases_for_lead(l, lib=sys.argv[2])]; "
        "reg = ops.registry(); "
        "supported = sum(1 for c in cases if (sys.argv[2], c.op) in reg); "
        "recs = run_variant_cases(cases, sys.argv[2], sys.argv[3]); "
        "open(sys.argv[4], 'w').write(json.dumps({'cases': len(cases), 'supported': supported, "
        "'records': recs}, default=str))"
    )
    rc, tail = _run([VENVS[case.venv], "-c", worker, str(leads_file), lib, str(wd / "fuzz"), str(out_file)], timeout)
    if rc == TOOL:
        raise ToolError(f"{case.id}: sentinel variant worker stopped with a tool failure: {tail[-400:]}")
    if not out_file.exists():
        r.status, r.detail = ERROR, f"sentinel variant worker rc={rc}: {tail[-400:]}"
        return r
    out = json.loads(out_file.read_text())
    recs = out.get("records") or []
    n_cases = out.get("cases", 0)
    n_supported = out.get("supported", n_cases)
    r.detail = f"{len(leads)} sentinel lead(s), {n_cases} variant case(s), {len(recs)} triage record(s)"
    conf = [x for x in recs if x.get("tier") == "confirmed"]
    if case.control:
        analysed = rc == 0 and 0 < n_supported == n_cases
        r.status = control_status(bool(conf), analysed)
        r.findings = conf
        return r
    if conf:
        r.status, r.stage, r.tier = DETECTED, "sentinel-lint+fuzz", "CONFIRMED"
        r.known = conf[0].get("known") or ""
        r.labelled_known = bool(p.get("known")) and r.known == p["known"]
        r.findings = conf[:4]
    else:
        r.status, r.stage, r.tier = SUSPECT_ONLY, "sentinel-lint", "SUSPECT"
        r.findings = [_fsum(l.to_dict()) for l in leads[:4]]
    return r


def _result(case: Case) -> Result:
    return Result(case.id, case.bug, case.section, case.cls, LIBVER.get(case.venv, case.venv), case.path,
                  status=MISSED, input_origin=case.input_origin, detail=case.reason)


def _run(argv, timeout):
    """Run a child in its own process group (killed as a whole on timeout); (rc, output tail)."""
    p = subprocess.Popen(argv, cwd=str(REPO), env=_env(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, _ = p.communicate()
        return -999, (out or "")[-4000:] + "\nTIMEOUT"
    return p.returncode, (out or "")[-4000:]


def execute(case: Case, *, timeout: float, workers: int) -> Result:
    """Run one case in this process (the tool's venv)."""
    t0 = time.time()
    try:
        if case.path == "fuzz":
            r = run_fuzz(case, timeout)
        elif case.path == "san":
            r = run_san(case, timeout, workers)
        elif case.path == "target":
            r = run_target(case, timeout, workers)
        elif case.path == "fixture":
            r = run_fixture(case, timeout)
        elif case.path == "large":
            r = run_large(case, timeout)
        elif case.path == "large_stride":
            r = run_large_stride(case, timeout)
        elif case.path == "boundary":
            r = run_boundary(case, timeout)
        elif case.path == "diffexec":
            r = run_diffexec_probe(case, timeout)
        elif case.path == "ggml_audit":
            r = run_ggml_audit(case, timeout)
        elif case.path == "sentinel_variant":
            r = run_sentinel_variant(case, timeout)
        else:
            r = _result(case)
            r.status = SKIP_NONE
    except ToolError:
        raise
    except Exception as e:  # noqa: BLE001
        import traceback
        r = _result(case)
        r.status, r.detail = ERROR, f"{type(e).__name__}: {e} | {traceback.format_exc()[-600:]}"
    r.seconds = round(time.time() - t0, 1)
    return r


def precheck(case: Case, max_mem_gb: float) -> Result | None:
    """Skips decided without running anything."""
    if case.path == "none":
        r = _result(case)
        r.status = SKIP_NONE
        return r
    if case.mem_gb > max_mem_gb:
        r = _result(case)
        r.status, r.detail = SKIP_MEM, f"needs ~{case.mem_gb} GB > --max-mem-gb {max_mem_gb}"
        return r
    if case.venv and not os.path.exists(VENVS.get(case.venv, "")):
        r = _result(case)
        r.status, r.detail = SKIP_UNAVAIL, f"interpreter {case.venv} not found: {VENVS.get(case.venv)}"
        return r
    return None


def run_case_isolated(case: Case, *, timeout: float, workers: int) -> Result:
    """Run one case in a fresh child process of the tool's interpreter (crash/timeout isolation)."""
    wd = _workdir(case.id)
    rf = wd / "result.json"
    rf.unlink(missing_ok=True)
    rc, tail = _run([sys.executable, "-m", "airlean.dev.bench", "--run-one", case.id, "--result-file", str(rf),
                     "--timeout", str(timeout), "--workers", str(workers)], timeout + 600)
    if rc == TOOL:
        raise ToolError(f"{case.id}: {tail[-500:]}")
    if rf.exists():
        return Result(**json.loads(rf.read_text()))
    r = _result(case)
    r.status, r.detail = ERROR, f"case process rc={rc}: {tail[-500:]}"
    return r


def read_results(path, cases: list) -> list:
    """The last line per case id of a results file, in registry order (ids not in `cases` last,
    in file order). The committed results (RESULTS) also take every bug folder's
    bench_results.jsonl, the lines of the same run for that folder's cases."""
    files = [Path(path)]
    if Path(path).resolve() == RESULTS.resolve():
        from airlean.engine import bugdb
        files += bugdb.paths("bench_results.jsonl")
    last: dict = {}
    for f in files:
        for x in f.read_text().splitlines():
            if x.strip():
                r = json.loads(x)
                last[r["id"]] = r
    pos = {c.id: i for i, c in enumerate(cases)}
    return sorted(last.values(), key=lambda r: pos.get(r["id"], len(pos)))


def select_cases(cases: list, pattern: str) -> list:
    if not pattern:
        return cases
    pats = [p for p in pattern.split(",") if p]
    return [c for c in cases if any(fnmatch.fnmatchcase(c.id, p) or c.bug == p for p in pats)]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--cases", default="", help="comma-separated case ids / bug ids / globs (C-*, B-mlx47*)")
    ap.add_argument("--max-mem-gb", type=float, default=8.0)
    ap.add_argument("--timeout", type=float, default=1800, help="per case (s)")
    ap.add_argument("--out", default="", help="results JSONL (appended)")
    ap.add_argument("--workers", type=int, default=1, help="cases run in parallel; also the analysis workers per case")
    ap.add_argument("--max-load", type=float, help=loadwait.HELP)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--summary", default="", help="print the summary of an existing results file and exit")
    ap.add_argument("--markdown", action="store_true", help="with --summary: also print the per-case tables")
    ap.add_argument("--run-one", default="", help=argparse.SUPPRESS)
    ap.add_argument("--fuzz-worker", default="", help=argparse.SUPPRESS)
    ap.add_argument("--result-file", default="", help=argparse.SUPPRESS)
    a = ap.parse_args(argv)
    loadwait.set_limit(a.max_load)

    if a.fuzz_worker:
        out = fuzz_worker(json.loads(Path(a.fuzz_worker).read_text()))
        Path(a.result_file).write_text(json.dumps(out, default=str))
        return 0
    cases = registry()
    if a.run_one:
        (case,) = [c for c in cases if c.id == a.run_one]
        r = execute(case, timeout=a.timeout, workers=max(1, min(2, a.workers)))
        Path(a.result_file).write_text(json.dumps(asdict(r), default=str))
        return 0
    if a.summary:
        rows = read_results(a.summary, cases)
        diff = manifest_conflicts(rows)
        if diff:
            print(f"refusing to summarise results from different environments; manifest fields that differ: "
                  f"{', '.join(diff)}", file=sys.stderr)
            return USAGE
        s = summarize(rows)
        print(format_summary(s))
        if a.markdown:
            print("\n" + markdown_tables(rows, cases))
        return exit_code(s)
    sel = select_cases(cases, a.cases)
    if a.cases and not sel:
        ap.error(f"no case matches --cases {a.cases}; see --list")
    if a.list:
        for c in sel:
            print(f"{c.id:24s} {c.bug:16s} {c.section:7s} {c.cls:8s} {c.path:8s} {LIBVER.get(c.venv, c.venv):28s} "
                  f"{c.reason[:70]}")
        print(f"{len(sel)} case(s)")
        return 0
    if not CHECKOUT:
        print(f"the bench runs from a source checkout (tests/fixtures/, .venv); {REPO} is an installed "
              f"package", file=sys.stderr)
        return TOOL
    os.environ.setdefault("AIRLEAN_BENCH_T0", str(time.time()))
    env = manifest()
    out = Path(a.out) if a.out else None
    results = []
    workers = max(1, min(2, a.workers))
    # at most two analysis processes in total: one case with 2 workers, or 2 cases with 1 each
    per_case = 2 if workers == 1 else 1

    def go(c):
        pre = precheck(c, a.max_mem_gb)
        if pre is not None:
            return pre
        loadwait.wait()
        return run_case_isolated(c, timeout=a.timeout, workers=per_case)

    def emit(r):
        r.manifest = env
        results.append(asdict(r))
        line = f"{r.id:24s} {r.status:18s} {r.stage:10s} {r.tier:10s} known={r.labelled_known} {r.seconds}s  {r.detail[:120]}"
        print(line, flush=True)
        if out:
            with open(out, "a") as fh:
                fh.write(json.dumps(asdict(r), default=str) + "\n")
    if workers == 1:
        for c in sel:
            emit(go(c))
    else:
        with ThreadPoolExecutor(workers) as ex:
            for r in ex.map(go, sel):
                emit(r)
    s = summarize(results)
    print(format_summary(s))
    return exit_code(s)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ToolError as e:     # exit 4; a parent bench process raises it again (run_case_isolated)
        print(f"TOOL FAILURE: {e}", file=sys.stderr)
        sys.exit(TOOL)
