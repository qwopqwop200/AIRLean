"""Python copies of tables of Lean's verdict rules (lean/AIRLean/Verdict/Guards.lean), kept as
test data: tests/test_lean_verdict.py pins Lean's `tables` answer to them and builds its random
known-bug requests from KNOWN_BUGS (and known_bugs(), with the bug folders' entries); the fuzz
tests check their preview kinds against PREVIEW. AIRLean does not use them: Lean's tables decide
(verdictcheck). A new entry is made in Guards.lean and here, or in a bug folder's
known_bugs.json (airlean/bugdb.py)."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

# Preview checkers (docs/findings.md "Preview gate"): a finding kind, producer (details["source"]),
# rule (details["rule"]) or path (details["via"]) -> the AIRLean version that added it. Its
# findings stay at most SUSPECT without --preview until it has shipped one minor release with no
# CONFIRMED/DEFINITE on the controls and a library suite; then it leaves this table.
# Checkers that promote a finding (details["observed"]) are listed too.
PREVIEW: dict = {
    "tensor-op": "0.2.0",          # Metal 4 matmul2d / convolution2d models, launch contract
    "boundary-rows": "0.2.0",      # row-replication oracle of the boundary engine (airlean/fuzz/boundary.py)
    "hazard-sem": "0.2.0",         # races of the all-threadgroup access-set runs (airlean/hazard/)
    "dispatch-race-war-waw": "0.2.0",  # dispatch races whose differing bytes are WAR/WAW only
    "neighbour-fill": "0.2.0",     # OOB promoted to CONFIRMED by a sentinel-fill GPU replay
    "host-race": "0.4.0",          # CPU access to a buffer of an in-flight command buffer (airlean/hazard/host.py)
    "hazard-unwritten": "0.4.0",   # reads of MLX custom kernel output bytes never written (airlean/hazard/unwritten.py)
    "oob-annotated": "0.3.0",      # reads outside a range the program declared (airlean.client.extent)
    "api-lifetime": "0.2.0",       # buffer freed under a pending command buffer (airlean/apicheck.py)
    "api-concurrent": "0.2.0",     # one encoder used by two threads at once (airlean/apicheck.py)
    "api-validation": "0.2.0",     # curated Metal API-validation messages (airlean/apicheck.py)
    "special-values": "0.2.0",     # fuzz oracle 'special': special values at structural positions (airlean/fuzz/gen.py)
    "precision": "0.2.0",          # shadow-precision mode, SUSPECT only (airlean/precision.py)
    "infinite-loop": "0.2.0",      # proven non-termination (tests/sem_ref/loops.py)
    "non-resident": "0.2.0",       # a buffer reached by GPU address without residency (airlean/apicheck.py)
    "linked-pipeline": "0.2.0",    # pipelines rebuilt or AIR joined with linked functions (gpu/runner.py, pipeline.link_visible)
    "live-validation": "0.2.0",    # shader validation of a second run of the program (airlean/live.py)
}


@dataclass(frozen=True)
class KnownBug:
    """A known bug at the level of one kernel family and finding kind. A finding
    that matches is labelled (details.known_bugs, a line in the report); never hidden or
    downgraded."""
    id: str                     # BUGS.md id or upstream issue
    lib: str                    # "mlx", "torch", or "apple" (Apple's compiler; any owner)
    kernels: tuple              # fnmatch globs of the kernel name
    kinds: tuple                # finding kinds
    title: str
    upstream: str
    order: int = 0              # the place in the merged table (Lean's knownTable sorts by it)
    last_affected: Optional[str] = None  # newest release seen affected (first_fixed gives the fix)
    fixed: tuple = ()           # or: first fixed release per release line (affected()); neither: open
    macos: tuple = ()           # Apple: (first macOS seen affected, first fixed or None)
    when: object = "always"     # the extra condition on the finding (Lean's When.ofJson form)
    documented: bool = False    # documented library behaviour for the caller's inputs, not a bug


I207536 = ("emulated 64-bit simd reductions shuffle from the inactive lanes of a partial simdgroup "
           "(0 on Apple GPUs: sum stays right, prod/amax/amin can return 0)")

KNOWN_BUGS = (
    KnownBug("N81", "mlx", ("nvfp4_qmm_t_float_*", "nvfp4_qmm_n_*", "nvfp4_gather_qmm_t_float_*",
                            "nvfp4_gather_qmm_t_bfloat16_*", "nvfp4_gather_qmm_n_*", "nvfp4_gather_qmm_rhs_*"),
             ("oob-read",),
             "nvfp4 (gather_)qmm loader checks rows only: a K (transpose) or N tail of 16 reads past w and scales",
             "BUGS.md N81", order=10, when={"named_or_gpu": ["'w'", "'scales'"]}),
    KnownBug("mlx#4740", "mlx", ("rader_fft_mem_*",), ("oob-read", "oob-write"),
             "FFT reads and writes past the buffer in a partial threadgroup", "ml-explore/mlx#4740",
             order=20, last_affected="0.32.4"),
    KnownBug("mlx#4430", "mlx", ("strided_scan_*",), ("oob-read", "oob-write"),
             "strided scan reads and writes out of bounds on a sliced axis", "ml-explore/mlx#4430",
             order=30, last_affected="0.32.4"),
    KnownBug("mlx#4653", "mlx", ("implicit_gemm_conv_2d_*",), ("oob-read",),
             "conv2d partial output-channel tiles read past the weights", "ml-explore/mlx#4653",
             order=40, last_affected="0.32.4"),
    KnownBug("mlx#4750", "mlx", ("implicit_gemm_conv_2d_*",), ("oob-read",),
             "flipped bounds check in the large-filter conv loader (input VJP)", "ml-explore/mlx#4750",
             order=50, last_affected="0.32.4"),
    KnownBug("mlx#5079", "mlx", ("implicit_gemm_conv_2d_*",), ("oob-read",),
             "3-D conv per-frame path ignores high-only depth padding", "ml-explore/mlx PR #5079",
             order=60, last_affected="0.32.5"),
    KnownBug("mlx#4962", "mlx", ("depthwise_conv_1d_*",), ("oob-read",),
             "depthwise conv1d fast path ignores high-only padding and reads past the sequence",
             "ml-explore/mlx#4962 (PR #4965)", order=70, last_affected="0.32.5"),
    KnownBug("mlx#4807", "mlx", ("partition_mbsort_*", "merge_mbsort_*"), ("race", "oob-read"),
             "multi-block sort: partition row stride differs from merge row stride", "ml-explore/mlx#4807",
             order=80, last_affected="0.32.4"),
    KnownBug("mlx#4772", "mlx", ("layer_norm*",), ("oob-write",),
             "layer_norm fill loop writes past a thread-local array", "ml-explore/mlx#4772",
             order=90, last_affected="0.32.4"),
    KnownBug("mlx#4717", "mlx", ("*softmax_*",), ("launch-limit",),
             "grids over 2^32 threads past 2^27 rows are silently truncated", "ml-explore/mlx#4717",
             order=100, fixed=("0.32.5",)),
    KnownBug("N11", "torch", ("scatter_amin_*", "scatter_amax_*", "index_reduce_amin_*", "index_reduce_amax_*",
                              "scatter_prod_*", "index_reduce_prod_*", "scatter_mean_*", "index_reduce_mean_*"),
             ("float-cas-compare",), "float32 atomic CAS loop decided by a float compare loses updates at +-0",
             "BUGS.md N11; pytorch/pytorch#202890", order=110, last_affected="2.15.0"),
    KnownBug("pytorch#207536", "torch", ("*_reduction_*_long",), ("inactive-lane-read",), I207536,
             "BUGS.md; pytorch/pytorch#207536", order=120, last_affected="2.15.0"),
    # the same c10::metal code inlined into torch.compile's kernels (threadgroup_sum<long> and
    # friends): only the emulated 64-bit shuffle, two 32-bit halves
    KnownBug("pytorch#207536", "torch", ("generated_kernel*",), ("inactive-lane-read",), I207536,
             "BUGS.md; pytorch/pytorch#207536", order=130, last_affected="2.15.0", when={"named": [".v2i32 "]}),
    KnownBug("pytorch#207900", "torch", ("large_m_int8pack_mm_*",), ("race",),
             "_weight_int8pack_mm large-M kernel misses two threadgroup barriers (wrong results)",
             "pytorch/pytorch#207900", order=140, last_affected="2.15.0"),
    KnownBug("K1", "torch", ("embedding_bag_*",), ("oob-tensor", "oob-read"),
             "embedding_bag bounds check is > num_weights instead of >=", "BUGS.md K1", order=150),
    KnownBug("torch", "torch", ("index_put_[0-9]*bit", "scatter_set_*", "index_copy_*"), ("race",),
             "duplicate indices: index_put_ with accumulate=False, scatter_ and index_copy_ write them in "
             "an unspecified order; deduplicate the indices, or accumulate (index_put_(accumulate=True), "
             "scatter_reduce_, index_add_)", "PyTorch docs of torch.Tensor.index_put_, scatter_, index_copy_",
             order=160, documented=True),
)


def entry(e: dict) -> KnownBug:
    """A bug folder's known_bugs.json entry (Lean's KnownBug.ofJson)."""
    return KnownBug(e["id"], e["lib"], tuple(e["kernels"]), tuple(e["kinds"]), e["title"], e["upstream"],
                    order=e["order"], last_affected=e.get("last_affected"), fixed=tuple(e.get("fixed", ())),
                    macos=tuple(e.get("macos", ())), when=e.get("when", "always"),
                    documented=e.get("documented", False))


def known_bugs() -> tuple:
    """KNOWN_BUGS and the bug folders' entries (airlean.bugdb), in Lean's knownTable order."""
    from airlean import bugdb
    return tuple(sorted(KNOWN_BUGS + tuple(map(entry, bugdb.json_items("known_bugs.json"))),
                        key=lambda kb: kb.order))


PACKAGES = ("mlx", "torch")       # libraries whose code ships in the Python package of that name


# stage D's caps that also block the format-confusion signature from CONFIRMED (sampling and
# tainted control do not: they cannot turn a value into the other format's encoding)
SIG_CAPS = ("interpreter findings", "atomics", "pointer fixups", "tensor operations")
