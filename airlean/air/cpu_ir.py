"""Shipped scalar CPU LLVM-IR normalizer into AIRLean LLVM 14 typed-pointer IR.

Pure IR normalization delegates to compiled Lean 4 (`airlean-bin explainperfcmd` op
`normalize_cpu_ir`, `lean/AIRLean/IR/CpuIrNorm.lean`).
"""
from __future__ import annotations

import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from airlean.lean import corecmd

SourceLang = Literal["c", "cpp", "swift", "rust"]


@dataclass(frozen=True)
class NormalizedFunction:
    name: str
    ret_type: str
    params: list[tuple[str, str]]
    ir_text: str


@dataclass(frozen=True)
class NormalizedModule:
    ir_text: str
    functions: list[NormalizedFunction]


def normalize_cpu_ir(
    ir_text: str, *, promote_device_addrspace: bool = True, emit_kernel_metadata: bool = True
) -> NormalizedModule:
    ans = corecmd.ask(
        "explainperfcmd", "normalize_cpu_ir", ir_text=ir_text,
        promote_device_addrspace=promote_device_addrspace, emit_kernel_metadata=emit_kernel_metadata,
    )
    fns = [
        NormalizedFunction(
            name=str(f["name"]), ret_type=str(f["ret_type"]),
            params=[(str(p[0]), str(p[1])) for p in f.get("params", ())], ir_text=str(f["ir_text"]),
        )
        for f in ans.get("functions", ())
    ]
    return NormalizedModule(ir_text=str(ans["ir_text"]), functions=fns)


def compile_to_air_ir(
    source_path: str | Path, *, lang: SourceLang = "c", opt_level: str = "-O1",
    promote_device_addrspace: bool = True, emit_kernel_metadata: bool = True, timeout_s: float = 30.0,
) -> NormalizedModule:
    src = Path(source_path).resolve()
    with tempfile.TemporaryDirectory(prefix="airlean_cpuir_") as td:
        ll = Path(td) / "out.ll"
        cmds: dict[str, tuple[str, list[str]]] = {
            "c": ("clang", ["-S", "-emit-llvm", opt_level, str(src), "-o", str(ll)]),
            "cpp": ("clang++", ["-S", "-emit-llvm", opt_level, str(src), "-o", str(ll)]),
            "swift": ("swiftc", ["-emit-ir", "-O", str(src), "-o", str(ll)]),
            "rust": ("rustc", ["--crate-type=lib", "--emit=llvm-ir", "-C", "opt-level=1", str(src), "-o", str(ll)]),
        }
        if lang not in cmds:
            raise ValueError(f"Unsupported language: {lang}")
        bin_name, argv = cmds[lang]
        if (compiler := shutil.which(bin_name)) is None:
            raise FileNotFoundError(f"Compiler for `{lang}` not found on PATH")
        proc = subprocess.run([compiler, *argv], capture_output=True, text=True, timeout=timeout_s)
        if proc.returncode != 0:
            raise RuntimeError(f"Compiler failed ({lang}):\n{proc.stderr}")
        return normalize_cpu_ir(
            ll.read_text(encoding="utf-8"),
            promote_device_addrspace=promote_device_addrspace, emit_kernel_metadata=emit_kernel_metadata,
        )
