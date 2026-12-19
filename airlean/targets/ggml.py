"""llama.cpp / ggml Metal backend: record ggml Metal dispatches and analyse them.

Two kinds of runs:

* llama-completion runs (`RUNS`): real inference of tiny GGUF models (stories260K / stories15M).
* test-backend-ops runs (`TBO_RUNS`, names `tbo_*`): ggml's own op test suite
  (`test-backend-ops test -b MTL0 -o <ops>`), which runs every op over many types and odd shapes
  (all quantisation types in mul_mat / mul_mat_id / get_rows, flash_attn_ext with masks, ALiBi,
  softcap and sinks, rope variants, conv / im2col / pool, ssm, rwkv, ...) and compares Metal
  with the CPU backend. Its stdout (the API-level differential check) is saved next to the
  recording as `<run>.stdout.txt`.

Building llama.cpp (any tag; the results here are from `b13115`, the latest release on
2026-12-12 is `b13235`). The benchmark, the coverage report and the triage scripts look for the
build at $AIRLEAN_GGML_SRC, default out/build/llama.cpp-b13115 (`airlean.paths.ggml_src()`):

    src=out/build/llama.cpp-b13115
    git clone --branch b13115 --depth 1 https://github.com/ggml-org/llama.cpp $src
    cmake -S $src -B $src/build -G Ninja -DCMAKE_BUILD_TYPE=Release -DGGML_METAL=ON \
        -DLLAMA_BUILD_TESTS=ON -DLLAMA_OPENSSL=OFF -DLLAMA_BUILD_SERVER=OFF
    cmake --build $src/build --target test-backend-ops llama-completion

    python -m airlean.targets.ggml --tag b13115 --bin <src>/build/bin \
        [--runs NAME,...] [--no-record] [--no-analyze] [--max-per-kernel 6] \
        [--sem-time-limit 60 --snapshot-max 2097152]

`--bin` is a directory holding `llama-completion` and/or `test-backend-ops` (a source build's
build/bin, or an unpacked GitHub release, which has no test-backend-ops). The binaries must not be
hardened-runtime signed (`codesign -dv`: local builds and the GitHub macOS arm64 release are
ad-hoc / linker-signed).

ggml embeds its Metal source and compiles it at runtime with MTLMathModeFast and fast fp32
functions (recorded in Dispatch.compile_options; airlean.engine.pipeline.compile_flags_for_options
maps them to -ffast-math -fmetal-math-mode=fast -fmetal-math-fp32-functions=fast). Numerical
results of fast-math kernels are therefore not bugs; memory-safety findings (out-of-bounds,
races, uninitialised reads reaching memory) still are.

test-backend-ops records thousands of launches per op group. `--max-per-kernel N` analyses at
most N launches per (kernel, function constants), chosen to cover distinct launch shapes and
argument sizes (the recording keeps everything). Findings therefore hold only for the analysed
launches; the run summary prints how many were selected.

Results: out/targets/llamacpp/<tag>/{rec,findings}/<run>.jsonl and driver.log. Exit status as
in airlean/targets/driver.py: 1 with a CONFIRMED/DEFINITE finding, 4 when a run could not be
recorded (e.g. a missing binary or model) or analysed, 3 when a recorded program failed (a
test-backend-ops run with failing tests exits non-zero too), else 0.

`audit` mode (no recording; a supports_op audit of the Metal backend, see
airlean/targets/ggml_audit/): builds a small C harness against a llama.cpp checkout and build,
enumerates ops x dtypes x layouts (contiguous, offset, padded rows, permuted, strided, transposed)
x odd and boundary sizes (2^15, 2^16, 2^20 and limits derived from the GGML_ASSERTs of
ggml-metal-ops.cpp / ggml-metal-device.cpp), and runs every case that MTL0 supports_op accepts
on CPU and Metal in crash-isolated processes. Crashes, GGML_ASSERT aborts (file:line), compute
errors, wrong outputs (test-backend-ops tolerance; only when the CPU result on the strided layout
equals the CPU result on ggml_cont copies) and stray writes past the output (guard tensor) are
reported, deduplicated by (op, location, layout class), re-run alone for confirmation, and
labelled with known-bug signatures (ggml_audit/known.py). An abort on a layout whose CPU result
also differs from the CPU result on ggml_cont copies (no backend computes it, e.g. a transposed
ARGMAX) is tagged 'NEW, CPU also mishandles this layout'. Ok cases are also re-run under
MTL_DEBUG_LAYER=1 (one per op/type/layout class by default).

    python -m airlean.targets.ggml audit --src <llama.cpp checkout> [--build <src>/build] \
        [--ops MUL_MAT,SUM] [--families boundary] [--max-cases N] [--workers 2] \
        [--debug-layer sample|all|none] [--no-confirm] [--out f.jsonl] [--list]
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

from ..paths import OUT, ggml_src
from .driver import exit_status, log_row

PROMPT_SHORT = "Once upon a time"
PROMPT_LONG = ("Once upon a time, there was a little girl named Lily. She loved to play outside "
               "with her dog, Max. One day, Lily and Max went to the park. They saw a big tree "
               "with red apples. Lily wanted to pick an apple, but the tree was too tall. ") * 3

DEFAULT_TAG = "b13115"

# name -> (model file, extra args). The s15m long runs pass `-b 64`: in b13115 llama-completion
# aborts in common_batch::get_sub_batch when the prompt (188 tokens) is longer than the context's
# batch capacity, on any backend. Different batch sizes / flash attention / quantisations make
# ggml pick different kernels (mul_mv vs mul_mm, q4_0 / q8_0 / f16 / f32, flash_attn_ext ...).
RUNS = {
    "s260k_f32": ("stories260K.gguf", ["-p", PROMPT_SHORT, "-n", "8"]),
    "s260k_f32_long_fa": ("stories260K.gguf", ["-p", PROMPT_LONG, "-n", "4", "-fa", "on"]),
    "s260k_f32_long_nofa": ("stories260K.gguf", ["-p", PROMPT_LONG, "-n", "4", "-fa", "off"]),
    "s15m_q4_0": ("stories15M-q4_0.gguf", ["-p", PROMPT_SHORT, "-n", "8"]),
    "s15m_q4_0_long": ("stories15M-q4_0.gguf", ["-p", PROMPT_LONG, "-n", "4", "-b", "64", "-ub", "37"]),
    "s15m_q8_0": ("stories15M-q8_0.gguf", ["-p", PROMPT_SHORT, "-n", "8"]),
    "s15m_q8_0_long_fa": ("stories15M-q8_0.gguf", ["-p", PROMPT_LONG, "-n", "4", "-b", "64", "-fa", "on",
                                                    "-ub", "61"]),
    # A q8_0 KV cache cannot be used here (head size 48 is not a multiple of the block size 32).
    "s15m_q8_0_ctk_bf16": ("stories15M-q8_0.gguf", ["-p", PROMPT_LONG, "-n", "4", "-b", "64", "-fa", "on",
                                                     "-ctk", "bf16", "-ctv", "bf16"]),
}

# Extended quantization and precision inference presets (selectable via `--runs quant` or by name).
QUANT_RUNS = {
    "s15m_q4_k": ("stories15M-q4_K_M.gguf", ["-p", PROMPT_SHORT, "-n", "8"]),
    "s15m_q5_k": ("stories15M-q5_K_M.gguf", ["-p", PROMPT_SHORT, "-n", "8"]),
    "s15m_q6_k": ("stories15M-q6_K.gguf", ["-p", PROMPT_SHORT, "-n", "8"]),
    "s15m_f16": ("stories15M-f16.gguf", ["-p", PROMPT_SHORT, "-n", "8"]),
    "s15m_bf16": ("stories15M-bf16.gguf", ["-p", PROMPT_SHORT, "-n", "8"]),
}

ALL_LLAMA_RUNS = {**RUNS, **QUANT_RUNS}

# name -> test-backend-ops `-o` argument (comma-separated exact op names), optional `-p` filter.
TBO_RUNS = {
    "tbo_mul_mat": ("MUL_MAT", ""),
    "tbo_mul_mat_kquant": ("MUL_MAT", "type_a=q4_K"),
    "tbo_mul_mat_iq": ("MUL_MAT", "type_a=iq4_xs"),
    "tbo_mul_mat_id": ("MUL_MAT_ID", ""),
    "tbo_get_set_rows": ("GET_ROWS,GET_ROWS_BACK,SET_ROWS", ""),
    "tbo_flash_attn": ("FLASH_ATTN_EXT", ""),
    "tbo_flash_attn_quant": ("FLASH_ATTN_EXT", "type_k=q8_0"),
    "tbo_soft_max": ("SOFT_MAX,SOFT_MAX_BACK", ""),
    "tbo_diag_mask": ("DIAG_MASK_INF,CONT,CPY", ""),
    "tbo_rope": ("ROPE,ROPE_BACK", ""),
    "tbo_conv_pool": ("IM2COL,IM2COL_3D,CONV_2D,CONV_3D,CONV_2D_DW,CONV_TRANSPOSE_1D,"
                      "CONV_TRANSPOSE_2D,POOL_1D,POOL_2D,COL2IM_1D", ""),
    "tbo_upscale_pad": ("UPSCALE,PAD,PAD_REFLECT_1D,ROLL,CONCAT,REPEAT,REPEAT_BACK", ""),
    "tbo_sort": ("ARGSORT,TOP_K,TOP_K_MASK,ARGMAX", ""),
    "tbo_ssm": ("SSM_CONV,SSM_SCAN,RWKV_WKV6,RWKV_WKV7,GATED_LINEAR_ATTN,GATED_DELTA_NET,SOLVE_TRI", ""),
    "tbo_cumsum_cpy": ("CUMSUM,CPY,DUP,CONT,SUM,SUM_ROWS,MEAN,TRI,FILL,DIAG", ""),
    "tbo_norm": ("NORM,RMS_NORM,RMS_NORM_BACK,GROUP_NORM,L2_NORM", ""),
    "tbo_binary_unary": ("ADD,ADD_ID,SUB,MUL,DIV,SCALE,CLAMP,GLU,REGLU,GEGLU,SWIGLU,SWIGLU_OAI,"
                         "GEGLU_ERF,GEGLU_QUICK,UNARY,ABS,SGN,NEG,STEP,TANH,ELU,RELU,SIGMOID,GELU,"
                         "GELU_QUICK,SILU,HARDSWISH,HARDSIGMOID,EXP,EXPM1,SOFTPLUS,GELU_ERF,XIELU,"
                         "FLOOR,CEIL,ROUND,TRUNC,SQR,SQRT,LOG,SIN,COS,LEAKY_RELU,SILU_BACK,ARANGE,"
                         "TIMESTEP_EMBEDDING,COUNT_EQUAL,OUT_PROD,OPT_STEP_ADAMW,OPT_STEP_SGD,"
                         "CROSS_ENTROPY_LOSS,CROSS_ENTROPY_LOSS_BACK,ACC,SET,WIN_PART,WIN_UNPART,"
                         "GET_REL_POS,ADD_REL_POS,LIGHTNING_INDEXER", ""),
}


def _cmd(binary: Path, models: Path, name: str, *, custom_model: Path | None = None) -> list:
    if name in TBO_RUNS:
        ops, params = TBO_RUNS[name]
        argv = [str(binary / "test-backend-ops"), "test", "-b", "MTL0", "-o", ops]
        return argv + (["-p", params] if params else [])
    if custom_model is not None:
        return [str(binary / "llama-completion"), "-m", str(custom_model), "-ngl", "99",
                "-no-cnv", "--no-warmup", "-t", "1", "--seed", "1", "--temp", "0",
                "-p", PROMPT_SHORT, "-n", "8"]
    model, extra = ALL_LLAMA_RUNS[name]
    return [str(binary / "llama-completion"), "-m", str(models / model), "-ngl", "99",
            "-no-cnv", "--no-warmup", "-t", "1", "--seed", "1", "--temp", "0"] + extra


def tbo_failures(text: str) -> list:
    """Test-case lines of test-backend-ops output that did not pass (FAIL / error)."""
    import re
    clean = re.sub(r"\x1b\[[0-9;]*m", "", text)
    return [ln.strip() for ln in clean.splitlines()
            if re.search(r"\):\s*(FAIL|ERROR)|NMSE = .*> |\bFAIL\b", ln) and "tests passed" not in ln]


def run(binary: Path, models: Path, name: str, root: Path, snapshot_max: int,
        timeout: float, *, custom_model: Path | None = None) -> dict:
    from ..record.recorder import record
    argv = _cmd(binary, models, name, custom_model=custom_model)
    exe = Path(argv[0])
    if not exe.exists():
        raise FileNotFoundError(f"ggml executable not found: {exe}")
    out = root / "rec" / f"{name}.jsonl"
    t0 = time.time()
    if (name in ALL_LLAMA_RUNS or custom_model is not None) and not Path(argv[2]).exists():
        raise FileNotFoundError(f"model not found: {argv[2]}")
    ds = record(argv, out, snapshot=True, dedupe_n=2, snapshot_max=snapshot_max, check=False,
                timeout=timeout)
    text, err, st = record.last_stdout, record.last_stderr, record.last_status
    r = {"run": name, "dispatches": len(ds), "kernels": len({d.kernel for d in ds}),
         "program_ok": st.ok(), "program": st.describe(), "secs": time.time() - t0}
    # ggml-metal logs failed command buffers ("command buffer N failed with status S") on stderr;
    # after one, every later graph_compute fails, so the test-backend-ops FAILs that follow are
    # not kernel bugs.
    (root / "rec" / f"{name}.stderr.txt").write_text(err)
    cb_fail = [ln for ln in err.splitlines() if "failed with status" in ln]
    if cb_fail:
        r["command_buffer_failures"] = cb_fail[:5]
    if name in TBO_RUNS:
        (root / "rec" / f"{name}.stdout.txt").write_text(text)
        fails = tbo_failures(text)
        r["tbo_failures"] = len(fails)
        r["tbo_failures_head"] = fails[:10]
        r["stdout_tail"] = text[-300:]
    else:
        r["stdout_tail"] = text[-200:]
    return r


def _launch_sig(d) -> tuple:
    return (tuple(d.grid), tuple(d.threads_per_threadgroup),
            tuple(sorted((b.index, b.length) for b in d.buffers)),
            tuple(sorted((b.index, bytes(b.data)) for b in d.bytes_args)))


def select_per_kernel(ds: list, n: int) -> list:
    """At most n launches per (kernel, function constants): distinct launch signatures first,
    spread over the recording (early, late, and in between), smallest grids preferred among
    otherwise equal candidates. n <= 0 keeps everything."""
    if n <= 0:
        return ds
    groups = defaultdict(list)
    for d in ds:
        groups[(d.kernel, json.dumps(d.function_constants, sort_keys=True))].append(d)
    keep = []
    for g in groups.values():
        uniq = {}
        for d in g:
            uniq.setdefault(_launch_sig(d), d)
        cand = list(uniq.values())
        if len(cand) <= n:
            keep += cand
            continue
        # evenly spaced picks over the recording order: covers small and large / odd shapes
        step = (len(cand) - 1) / (n - 1) if n > 1 else 0
        idx = sorted({round(i * step) for i in range(n)})
        keep += [cand[i] for i in idx]
    keep.sort(key=lambda d: d.seq)
    return keep


def analyze(root: Path, name: str, workers: int, sem_time_limit: float,
            max_per_kernel: int, *, gpu: bool = True) -> dict:
    from ..analyze import Options, run_pipeline
    from ..dispatch import CONFIRMED, DEFINITE, load_jsonl
    from .driver import uniquify_kernel_names
    p = root / "rec" / f"{name}.jsonl"
    if not p.exists():
        return {"run": name, "error": "no recording", "bugs": 0}
    ds = load_jsonl(str(p))
    if not ds:
        return {"run": name, "dispatches": 0, "analysed": 0, "kernels": 0, "bugs": 0,
                "stats": {}, "tiers": {}, "not_analysed": [], "coverage": {}, "secs": 0.0}
    for d in ds:
        d.origin = f"{name} {d.kernel} #{d.seq}"
    uniquify_kernel_names(ds)
    sel = select_per_kernel(ds, max_per_kernel)
    t0 = time.time()
    a = run_pipeline(ds, p, Options(gpu=gpu, workers=workers, sem_time_limit=sem_time_limit,
                                    only=None if sel is ds else {d.key() for d in sel}))
    f = root / "findings" / f"{name}.jsonl"
    f.parent.mkdir(parents=True, exist_ok=True)
    with open(f, "w", encoding="utf-8") as fh:
        for x in a.findings:
            fh.write(json.dumps(x.to_dict(), default=str) + "\n")
    summary = {"run": name, "dispatches": len(ds), "analysed": len(sel),
               "kernels": len({d.kernel for d in ds}),
               "bugs": sum(x.tier in (CONFIRMED, DEFINITE) for x in a.findings),
               "stats": dict(a.stats), "tiers": dict(Counter(x.tier for x in a.findings)),
               "not_analysed": Counter(r for _, r in a.not_analysed).most_common(6),
               "coverage": a.coverage.to_dict(),
               "secs": time.time() - t0}
    (root / "findings" / f"{name}.summary.json").write_text(
        json.dumps(summary, indent=2, default=str) + "\n", encoding="utf-8"
    )
    return summary


def main(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else list(argv)
    if argv and argv[0] == "audit":
        from .ggml_audit.runner import main as audit_main
        return audit_main(argv[1:])
    if argv and argv[0] == "bisect":
        from .ggml_bisect import main as bisect_main
        return bisect_main(argv[1:])
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", default=DEFAULT_TAG)
    ap.add_argument("--bin", default="", help="directory with llama-completion / test-backend-ops "
                    "(default <$AIRLEAN_GGML_SRC>/build/bin)")
    ap.add_argument("--models", default=str(OUT / "targets" / "llamacpp" / "models"))
    ap.add_argument("--model", default="", help="ad-hoc GGUF model path to record with llama-completion")
    ap.add_argument("--runs", default=",".join(list(RUNS) + list(TBO_RUNS)),
                    help="comma-separated run names; 'llama' = default llama-completion runs, "
                         "'quant' = extended K-quant/f16/bf16 runs, 'tbo' = all test-backend-ops runs")
    ap.add_argument("--list", action="store_true", help="list all available ggml run presets and exit")
    ap.add_argument("--no-record", action="store_true")
    ap.add_argument("--no-analyze", action="store_true")
    ap.add_argument("--no-gpu", action="store_true", help="skip Stage A GPU replay during analysis")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--sem-time-limit", type=float, default=120)
    ap.add_argument("--snapshot-max", type=int, default=8 << 20)
    ap.add_argument("--max-per-kernel", type=int, default=0,
                    help="analyse at most N launches per kernel variant (0 = all)")
    ap.add_argument("--timeout", type=float, default=3600)
    a = ap.parse_args(argv)
    if a.list:
        for name in list(RUNS) + list(QUANT_RUNS) + list(TBO_RUNS):
            print(name)
        return 0
    root = OUT / "targets" / "llamacpp" / a.tag
    root.mkdir(parents=True, exist_ok=True)
    binary = Path(a.bin) if a.bin else ggml_src() / "build" / "bin"
    custom_model = Path(a.model) if a.model else None
    names = []
    if custom_model is not None:
        names = [f"custom_{custom_model.stem}"]
    else:
        for n in a.runs.split(","):
            if n == "llama":
                names += list(RUNS)
            elif n == "quant":
                names += list(QUANT_RUNS)
            elif n == "tbo":
                names += list(TBO_RUNS)
            elif n == "all":
                names += list(ALL_LLAMA_RUNS) + list(TBO_RUNS)
            elif n:
                if n not in ALL_LLAMA_RUNS and n not in TBO_RUNS:
                    ap.error(f"unknown run {n!r}")
                names.append(n)
    log = root / "driver.log"
    rows = []
    steps = [k for k, skip in (("record", a.no_record), ("analyze", a.no_analyze)) if not skip]
    for n in names:
        for kind in steps:
            try:
                r = (run(binary, Path(a.models), n, root, a.snapshot_max, a.timeout,
                         custom_model=custom_model) if kind == "record"
                     else analyze(root, n, a.workers, a.sem_time_limit, a.max_per_kernel,
                                  gpu=not a.no_gpu))
            except Exception as e:  # noqa: BLE001 - reported; the other runs go on
                r = {"run": n, "error": f"{kind}: {type(e).__name__}: {e}"[:2000]}
            rows.append(r)
            log_row(log, kind, r, 100000)
            if "error" in r:
                break
    return exit_status(rows, sum(r.get("bugs", 0) for r in rows))


if __name__ == "__main__":
    sys.exit(main())
