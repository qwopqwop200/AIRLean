"""Lean bridge for `ggml_audit`.

Connects `ggml_audit` findings to BOTH Lean deciders:
1. `lake exe verdictcheck` (`observed` `"ggml"` and `"ggml-exact"`), and
2. `lake exe fuzzcheck` (`lean/AIRLean/Fuzz/`) for element-level numeric checks of ggml ops
   (`ADD`, `SUB`, `MUL`, `DIV`, `SQR`, `SQRT`, `EXP`, `LOG`, `SIN`, `COS`, `TANH`, `SILU`,
   `SIGMOID`, `RELU`, `SUM`, `MEAN`, `MUL_MAT`, `SOFT_MAX`, `RMS_NORM`, `CUMSUM`, etc.).
"""
from __future__ import annotations

from typing import Any

import numpy as np

from airlean.lean import observed

from ...fuzz import leanfuzz as LF

#: Map ggml op names to Lean `fuzzcheck` op identifiers (`mlx.<op>` / `torch.<op>`).
GGML_TO_FUZZCHECK: dict[str, str] = {
    "ADD": "mlx.add",
    "SUB": "mlx.subtract",
    "MUL": "mlx.multiply",
    "DIV": "mlx.divide",
    "SQR": "mlx.square",
    "SQRT": "mlx.sqrt",
    "ABS": "mlx.abs",
    "NEG": "mlx.negative",
    "EXP": "mlx.exp",
    "LOG": "mlx.log",
    "SIN": "mlx.sin",
    "COS": "mlx.cos",
    "TANH": "mlx.tanh",
    "SILU": "mlx.silu",
    "SIGMOID": "mlx.sigmoid",
    "RELU": "mlx.relu",
    "SUM": "mlx.sum",
    "SUM_ROWS": "mlx.sum",
    "MEAN": "mlx.mean",
    "CUMSUM": "mlx.cumsum",
    "MUL_MAT": "mlx.matmul",
    "SOFT_MAX": "mlx.softmax",
    "RMS_NORM": "mlx.rms_norm",
    "NORM": "mlx.layer_norm",
}

#: Map ggml type tags (`f32`, `f16`, `bf16`) to `fuzzcheck` dtype names.
GGML_DTYPES: dict[str, str] = {
    "f32": "float32",
    "f16": "float16",
    "bf16": "bfloat16",
}


def build_fuzzcheck_request(
    ggml_op: str,
    ggml_dtype: str,
    gpu_val: float,
    *,
    inputs: dict[str, Any],
    ref_val: float | None = None,
    cpu_val: float | None = None,
    req_id: str = "0",
) -> str | None:
    """Build a single `lake exe fuzzcheck` request line for a failing `ggml_audit` element.

    Returns `None` if `ggml_op` or `ggml_dtype` is not modelled by `fuzzcheck`.
    """
    op_key = GGML_TO_FUZZCHECK.get(ggml_op.upper())
    dt = GGML_DTYPES.get(ggml_dtype.lower(), ggml_dtype.lower())
    if op_key is None or dt not in ("float32", "float16", "bfloat16"):
        return None
    tok: dict[str, str] = {
        "id": str(req_id),
        "op": op_key,
        "dt": dt,
        "odt": dt,
        "gpu": LF.hx(gpu_val),
    }
    if ref_val is not None:
        tok["ref"] = LF.hx(ref_val)
    if cpu_val is not None:
        tok["cpu"] = LF.hx(cpu_val)
    for k, v in inputs.items():
        if isinstance(v, (list, tuple, np.ndarray)):
            tok[k] = LF.hxs(v)
        elif isinstance(v, (int, np.integer)) and k in ("j", "ddof"):
            tok[k] = str(int(v))
        elif isinstance(v, str):
            tok[k] = v
        else:
            tok[k] = LF.hx(float(v))
    return " ".join(f"{k}={v}" for k, v in tok.items())


def judge_element_with_fuzzcheck(
    ggml_op: str,
    ggml_dtype: str,
    gpu_val: float,
    *,
    inputs: dict[str, Any],
    ref_val: float | None = None,
    cpu_val: float | None = None,
) -> dict[str, Any]:
    """Ask `lake exe fuzzcheck` to judge a failing `ggml_audit` numeric element."""
    line = build_fuzzcheck_request(
        ggml_op, ggml_dtype, gpu_val, inputs=inputs, ref_val=ref_val, cpu_val=cpu_val
    )
    if line is None:
        return {"verdict": "unchecked", "why": f"ggml op {ggml_op} ({ggml_dtype}) not modelled by fuzzcheck"}
    return LF.run([line])[0]


def confirm_ggml_finding(
    finding: dict[str, Any],
    *,
    obs: dict[str, Any] | None = None,
    exact_obs: dict[str, Any] | None = None,
    element_sample: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Attach Lean confirmation (`verdictcheck` `ggml` / `ggml-exact` + optional `fuzzcheck`
    element verification) to a `ggml_audit` finding record and assign a standard AIRLean tier."""
    from airlean.engine import findings as FD
    from airlean.lean import seal
    rec = dict(finding)
    details = dict(rec.get("details") or {})
    lean_notes: list[str] = []
    confirmed = False
    ok_obs = False
    ok_ex = False

    with seal.ensure_session() as (seal_log, _owned):
        if obs is not None:
            ok_obs, note = observed.decide("ggml", obs)
            lean_notes.append(note)
            details["verdictcheck_ggml"] = {"confirmed": ok_obs, "note": note}
            confirmed = ok_obs

        if exact_obs is not None:
            ok_ex, note_ex = observed.decide("ggml-exact", exact_obs)
            lean_notes.append(note_ex)
            details["verdictcheck_ggml_exact"] = {"confirmed": ok_ex, "note": note_ex}
            confirmed = confirmed or ok_ex

        if element_sample is not None:
            fc = judge_element_with_fuzzcheck(
                element_sample["op"],
                element_sample["dtype"],
                element_sample["gpu"],
                inputs=element_sample["inputs"],
                ref_val=element_sample.get("ref"),
                cpu_val=element_sample.get("cpu"),
            )
            details["fuzzcheck"] = fc
            if fc["verdict"] == "within":
                # Lean proved the element is within the op's error bound -> refute CONFIRMED.
                confirmed = False
                lean_notes.append(f"refuted by fuzzcheck: {fc['why']}")
            elif fc["verdict"] == "confirmed":
                lean_notes.append(f"fuzzcheck confirmed: {fc['why']}")

        rec["tier"] = "CONFIRMED" if confirmed else "SUSPECT"
        rec["confirmed"] = confirmed
        rec["lean"] = "; ".join(lean_notes) if lean_notes else "unchecked"
        details["lean"] = rec["lean"]
        rec["details"] = details
        seal_src = "ggml-exact" if ok_ex else "ggml"
        FD.cap_untested_dict(rec, source=seal_src, measured=bool(ok_obs and not ok_ex))
        seal.verify_dict_records([rec], seal_log, source=seal_src,
                                 kind_fn=lambda _r: seal_src)
    return rec
