"""Auto launch-spec & [[function_constant]] matrix synthesizer backed by Lean `hazardextcmd`."""
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path
from typing import Any

from airlean.errors import ToolError, UsageError
from airlean.lean import corecmd

_DTYPE_BYTES = {
    "bool": 1, "int8": 1, "uint8": 1, "int16": 2, "uint16": 2, "float16": 2, "bfloat16": 2,
    "int32": 4, "uint32": 4, "float32": 4, "int64": 8, "uint64": 8,
}

def infer_buffer_dtype(arg: dict[str, Any]) -> tuple[str, int, int]:
    probe = {**arg, "kind": "buffer", "location_index": 0, "address_space": 1, "unused": False}
    buf = corecmd.ask("hazardextcmd", "auto_harness", file="", kernel="", grid=[1, 1, 1],
                      threadgroup=[1, 1, 1], default_elems=1, kernel_info={"args": [probe]})["spec"]["buffers"][0]
    dtype = str(buf["dtype"])
    return dtype, _DTYPE_BYTES.get(dtype, 1), int(buf["shape"][0])

def build_fc_matrix(
    function_constants: Sequence[dict[str, Any]], *,
    custom_values: dict[int, Sequence[Any]] | None = None, max_combinations: int = 64,
) -> list[dict[str, dict[str, Any]]]:
    req: dict[str, Any] = {"function_constants": list(function_constants), "max_combinations": max_combinations}
    if custom_values:
        req["custom_values"] = {str(k): list(v) for k, v in custom_values.items()}
    try:
        return list(corecmd.ask("hazardextcmd", "fc_matrix", **req)["matrix"])
    except ToolError as exc:
        raise UsageError(str(exc)) from exc

def _resolve_kernel_info(source_path: Path, kernel: str, *, fast_math: bool, std: str | None) -> dict[str, Any]:
    from airlean.air.compile import compile_metal, ll_from_metallib
    from airlean.lean import airinfo

    ll = (ll_from_metallib(source_path, kernel) if source_path.suffix == ".metallib"
          else source_path if source_path.suffix == ".ll"
          else compile_metal(source_path, fast_math=fast_math, std=std))
    return airinfo.kernel(ll, kernel)

def synthesize_auto_spec(
    source_path: str | Path, kernel: str, *, kernel_info: dict[str, Any] | None = None,
    grid: tuple[int, int, int] = (64, 1, 1), threadgroup: tuple[int, int, int] = (32, 1, 1),
    dispatch_kind: str = "threads", default_elems: int = 256, fill: str = "arange",
    fast_math: bool = True, std: str | None = None,
    function_constants: dict[str, dict[str, Any]] | None = None, validate: bool = True,
) -> dict[str, Any]:
    src = Path(source_path)
    info = kernel_info if kernel_info is not None else _resolve_kernel_info(src, kernel, fast_math=fast_math, std=std)
    spec = corecmd.ask(
        "hazardextcmd", "auto_harness", file=str(src), kernel=kernel, kernel_info=info, grid=list(grid),
        threadgroup=list(threadgroup), dispatch_kind=dispatch_kind, default_elems=int(default_elems),
        fill=fill, fast_math=bool(fast_math), std=std,
    )["spec"]
    if function_constants is not None:
        if function_constants:
            spec["function_constants"] = dict(function_constants)
        else:
            spec.pop("function_constants", None)
    if validate:
        from airlean.checks.kernel import validate_launch_spec
        validate_launch_spec(spec)
    return spec

def synthesize_spec_matrix(
    source_path: str | Path, kernel: str, *, kernel_info: dict[str, Any] | None = None,
    custom_fc_values: dict[int, Sequence[Any]] | None = None, max_combinations: int = 64, **spec_kwargs: Any,
) -> list[dict[str, Any]]:
    src = Path(source_path)
    fm, std = bool(spec_kwargs.get("fast_math", True)), spec_kwargs.get("std")
    info = kernel_info if kernel_info is not None else _resolve_kernel_info(src, kernel, fast_math=fm, std=std)
    req: dict[str, Any] = {
        "file": str(src), "kernel": kernel, "kernel_info": info, "max_combinations": max_combinations,
        "grid": list(spec_kwargs.get("grid", (64, 1, 1))),
        "threadgroup": list(spec_kwargs.get("threadgroup", (32, 1, 1))),
        "dispatch_kind": spec_kwargs.get("dispatch_kind", "threads"),
        "default_elems": int(spec_kwargs.get("default_elems", 256)),
        "fill": spec_kwargs.get("fill", "arange"), "fast_math": fm, "std": std,
        **({"custom_values": {str(k): list(v) for k, v in custom_fc_values.items()}} if custom_fc_values else {}),
    }
    try:
        specs = list(corecmd.ask("hazardextcmd", "fc_matrix", **req)["specs"])
    except ToolError as exc:
        raise UsageError(str(exc)) from exc
    if spec_kwargs.get("validate", True):
        from airlean.checks.kernel import validate_launch_spec
        for s in specs:
            validate_launch_spec(s)
    return specs
