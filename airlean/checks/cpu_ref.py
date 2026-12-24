"""Shipped sandboxed flat-buffer CLI / dylib `--cpu-ref` differential runner.

Executes arbitrary user-supplied CPU reference implementations (compiled C/C++/Swift/Rust
executables or shared libraries `.dylib`/`.so`) in an isolated subprocess with flat binary
input/output buffers, collects 3/3 GPU repeatability runs, applies optional IEEE 754 quiet-NaN
canonicalization, and delegates the final differential verdict to Lean (`AIRLean.Verdict.CpuRefGate`).

CLI contract (`mode="cli"`):
    `<ref_binary> <input_bin> <output_bin> <output_bytes>`
    or with `--manifest <manifest.json>` when `use_manifest=True`.

Dylib contract (`mode="dylib"`):
    Loaded strictly inside a fresh child subprocess (never inside the host AIRLean process):
    `int <symbol>(const uint8_t *in_buf, size_t in_len, uint8_t *out_buf, size_t out_len)`
    returning `0` on success.
"""
from __future__ import annotations

import json
import os
import resource
import shutil
import struct
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

from airlean.dispatch import CONFIRMED, SUSPECT, Finding

ElemKindName = Literal["bytes", "u32", "i32", "f16", "bf16", "f32", "f64"]

_ELEM_WIDTH: dict[str, int] = {
    "bytes": 1,
    "u32": 4,
    "i32": 4,
    "f16": 2,
    "bf16": 2,
    "f32": 4,
    "f64": 8,
}


@dataclass(frozen=True)
class CpuRefExecResult:
    """Raw execution result of one sandboxed `--cpu-ref` invocation."""

    exit_ok: bool
    sandbox_clean: bool
    output_bytes: bytes
    returncode: int
    stderr: str = ""
    timed_out: bool = False


@dataclass(frozen=True)
class CpuRefDiffResult:
    """Differential verdict returned by Lean's `CpuRefGate.gateCpuRef`."""

    status: Literal["pass", "confirmed", "suspect"]
    lean_verified: bool
    witness: str | None = None
    finding: Finding | None = None
    details: dict[str, Any] = field(default_factory=dict)


def canonicalize_qnan(data: bytes, dtype: ElemKindName) -> bytes:
    """Canonicalize IEEE 754 quiet-NaN bit patterns to match `CpuRefGate.canonicalizeBytes`."""
    if dtype in ("bytes", "u32", "i32"):
        return data
    width = _ELEM_WIDTH[dtype]
    if len(data) < width:
        return data
    out = bytearray(data)
    n_elems = len(data) // width
    for i in range(n_elems):
        off = i * width
        chunk = data[off : off + width]
        if dtype == "f16":
            bits = struct.unpack("<H", chunk)[0]
            if (bits & 0x7E00) == 0x7E00:
                out[off : off + 2] = struct.pack("<H", 0x7E00)
        elif dtype == "bf16":
            bits = struct.unpack("<H", chunk)[0]
            if (bits & 0x7FC0) == 0x7FC0:
                out[off : off + 2] = struct.pack("<H", 0x7FC0)
        elif dtype == "f32":
            bits = struct.unpack("<I", chunk)[0]
            if (bits & 0x7FC00000) == 0x7FC00000:
                out[off : off + 4] = struct.pack("<I", 0x7FC00000)
        elif dtype == "f64":
            bits = struct.unpack("<Q", chunk)[0]
            if (bits & 0x7FF8000000000000) == 0x7FF8000000000000:
                out[off : off + 8] = struct.pack("<Q", 0x7FF8000000000000)
    return bytes(out)


def _apply_rlimits(cpu_seconds: int, max_fsize_bytes: int) -> None:
    """Best-effort POSIX rlimit hardening inside the sandboxed child process."""
    for lim, val in (
        (resource.RLIMIT_CPU, cpu_seconds),
        (resource.RLIMIT_FSIZE, max_fsize_bytes),
    ):
        try:
            soft, hard = resource.getrlimit(lim)
            if hard != resource.RLIM_INFINITY:
                val = min(val, hard)
            resource.setrlimit(lim, (val, hard))
        except (OSError, ValueError):
            pass


def _minimal_env(workdir: Path) -> dict[str, str]:
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "TMPDIR": str(workdir),
        "HOME": str(workdir),
    }
    return env


def _seatbelt_profile(workdir: Path) -> str:
    wd = str(workdir.resolve()).replace("\\", "\\\\").replace('"', '\\"')
    return (
        "(version 1)\n"
        "(allow default)\n"
        "(deny network*)\n"
        "(deny file-write*)\n"
        f'(allow file-write* (subpath "{wd}") (literal "/dev/null"))\n'
    )


def _wrap_sandbox(cmd: list[str], workdir: Path, use_seatbelt: bool) -> tuple[list[str], bool]:
    """Wrap command with macOS `sandbox-exec` (no-network, write-confined to workdir) if requested."""
    if use_seatbelt and sys.platform == "darwin" and Path("/usr/bin/sandbox-exec").exists():
        profile = _seatbelt_profile(workdir)
        return ["/usr/bin/sandbox-exec", "-p", profile, *cmd], True
    return cmd, True


def run_cpu_ref_cli(
    ref_cmd: Sequence[str],
    input_bytes: bytes,
    output_size: int,
    *,
    timeout_s: float = 15.0,
    use_manifest: bool = False,
    dtype: ElemKindName = "bytes",
    use_seatbelt: bool = False,
) -> CpuRefExecResult:
    """Execute a `--cpu-ref` CLI binary in a sandboxed temporary directory on flat buffers."""
    if not ref_cmd:
        return CpuRefExecResult(False, False, b"", -1, stderr="empty ref_cmd")
    with tempfile.TemporaryDirectory(prefix="airlean_cpuref_") as td:
        workdir = Path(td)
        in_path = workdir / "input.bin"
        out_path = workdir / "output.bin"
        in_path.write_bytes(input_bytes)
        if use_manifest:
            manifest_path = workdir / "manifest.json"
            manifest_path.write_text(
                json.dumps(
                    {
                        "input_path": str(in_path),
                        "output_path": str(out_path),
                        "input_bytes": len(input_bytes),
                        "output_bytes": int(output_size),
                        "dtype": dtype,
                    }
                ),
                encoding="utf-8",
            )
            raw_cmd = [*map(str, ref_cmd), "--manifest", str(manifest_path)]
        else:
            raw_cmd = [*map(str, ref_cmd), str(in_path), str(out_path), str(int(output_size))]

        cmd, sb_ok = _wrap_sandbox(raw_cmd, workdir, use_seatbelt)
        cpu_lim = max(2, int(timeout_s) + 1)
        fsize_lim = max(64 * 1024 * 1024, output_size * 4 + 1024 * 1024)
        try:
            proc = subprocess.run(
                cmd,
                cwd=workdir,
                env=_minimal_env(workdir),
                capture_output=True,
                timeout=timeout_s,
                preexec_fn=lambda: _apply_rlimits(cpu_lim, fsize_lim),
            )
        except subprocess.TimeoutExpired:
            return CpuRefExecResult(False, False, b"", -1, stderr="timeout", timed_out=True)
        except OSError as exc:
            return CpuRefExecResult(False, False, b"", -1, stderr=str(exc))

        if proc.returncode != 0 or not out_path.exists():
            return CpuRefExecResult(
                exit_ok=False,
                sandbox_clean=sb_ok,
                output_bytes=b"",
                returncode=proc.returncode,
                stderr=proc.stderr.decode("utf-8", errors="replace"),
            )
        return CpuRefExecResult(
            exit_ok=True,
            sandbox_clean=sb_ok,
            output_bytes=out_path.read_bytes(),
            returncode=0,
            stderr=proc.stderr.decode("utf-8", errors="replace"),
        )


_DYLIB_HELPER = r"""
import ctypes
import sys
from pathlib import Path

lib_path, sym, in_path, out_path, out_size_s = sys.argv[1:6]
out_size = int(out_size_s)
in_data = Path(in_path).read_bytes()
lib = ctypes.CDLL(lib_path)
fn = getattr(lib, sym)
fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_size_t]
fn.restype = ctypes.c_int
out_buf = ctypes.create_string_buffer(out_size)
rc = int(fn(in_data, len(in_data), out_buf, out_size))
if rc != 0:
    sys.exit(rc)
Path(out_path).write_bytes(out_buf.raw[:out_size])
"""


def run_cpu_ref_dylib(
    dylib_path: str | Path,
    symbol: str,
    input_bytes: bytes,
    output_size: int,
    *,
    timeout_s: float = 15.0,
    use_seatbelt: bool = False,
) -> CpuRefExecResult:
    """Execute a C/C++/Swift/Rust shared library symbol inside a sandboxed child subprocess."""
    lib_resolved = str(Path(dylib_path).resolve())
    with tempfile.TemporaryDirectory(prefix="airlean_cpuref_dylib_") as td:
        workdir = Path(td)
        in_path = workdir / "input.bin"
        out_path = workdir / "output.bin"
        in_path.write_bytes(input_bytes)
        raw_cmd = [
            sys.executable,
            "-I",
            "-c",
            _DYLIB_HELPER,
            lib_resolved,
            symbol,
            str(in_path),
            str(out_path),
            str(int(output_size)),
        ]
        cmd, sb_ok = _wrap_sandbox(raw_cmd, workdir, use_seatbelt)
        cpu_lim = max(2, int(timeout_s) + 1)
        fsize_lim = max(64 * 1024 * 1024, output_size * 4 + 1024 * 1024)
        try:
            proc = subprocess.run(
                cmd,
                cwd=workdir,
                env=_minimal_env(workdir),
                capture_output=True,
                timeout=timeout_s,
                preexec_fn=lambda: _apply_rlimits(cpu_lim, fsize_lim),
            )
        except subprocess.TimeoutExpired:
            return CpuRefExecResult(False, False, b"", -1, stderr="timeout", timed_out=True)
        except OSError as exc:
            return CpuRefExecResult(False, False, b"", -1, stderr=str(exc))

        if proc.returncode != 0 or not out_path.exists():
            return CpuRefExecResult(
                exit_ok=False,
                sandbox_clean=sb_ok,
                output_bytes=b"",
                returncode=proc.returncode,
                stderr=proc.stderr.decode("utf-8", errors="replace"),
            )
        return CpuRefExecResult(
            exit_ok=True,
            sandbox_clean=sb_ok,
            output_bytes=out_path.read_bytes(),
            returncode=0,
            stderr=proc.stderr.decode("utf-8", errors="replace"),
        )


def _lean_u8_list(bs: bytes) -> str:
    return "[" + ", ".join(f"({b} : UInt8)" for b in bs) + "]"


def _lean_dir() -> Path:
    return Path(__file__).resolve().parents[2] / "lean"


def decide_cpu_ref_with_lean(
    gpu_runs: Sequence[bytes],
    cpu_result: CpuRefExecResult,
    *,
    dtype: ElemKindName = "bytes",
    canonicalize_qnan_flag: bool = True,
    has_kernel_ub: bool = False,
    kernel: str = "kernel",
    lean_dir: Path | None = None,
    timeout_s: float = 120.0,
) -> CpuRefDiffResult:
    """Delegate `--cpu-ref` differential gating directly to `AIRLean.Verdict.CpuRefGate.gateCpuRef`."""
    cwd = lean_dir or _lean_dir()
    if shutil.which("lake") is None:
        raise RuntimeError("lake executable not found on PATH")

    gpu_runs_s = "[" + ", ".join(_lean_u8_list(r) for r in gpu_runs) + "]"
    cpu_out_s = _lean_u8_list(cpu_result.output_bytes)
    b_str = lambda v: "true" if v else "false"  # noqa: E731
    snippet = (
        "import AIRLean.Verdict.CpuRefGate\n"
        "open AIRLean.Verdict.CpuRefGate\n"
        "def _obs : CpuRefObs := {\n"
        f"  dtype := .{dtype},\n"
        f"  canonicalizeQNaN := {b_str(canonicalize_qnan_flag)},\n"
        f"  cpuExitOk := {b_str(cpu_result.exit_ok)},\n"
        f"  sandboxClean := {b_str(cpu_result.sandbox_clean)},\n"
        f"  hasKernelUB := {b_str(has_kernel_ub)},\n"
        f"  gpuRuns := {gpu_runs_s},\n"
        f"  cpuOut := {cpu_out_s}\n"
        "}\n"
        "#eval do\n"
        "  match gateCpuRef _obs with\n"
        "  | .pass => IO.println \"VERDICT:PASS\"\n"
        "  | .confirmed w => IO.println s!\"VERDICT:CONFIRMED:{reprStr w}\"\n"
        "  | .suspect r => IO.println s!\"VERDICT:SUSPECT:{r}\"\n"
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=cwd,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean CpuRefGate failed:\n{proc.stdout}\n{proc.stderr}")

    verdict_line = ""
    for line in proc.stdout.splitlines():
        if line.startswith("VERDICT:"):
            verdict_line = line[len("VERDICT:"):].strip()
            break
    if not verdict_line:
        raise RuntimeError(f"Missing VERDICT line from Lean CpuRefGate:\n{proc.stdout}")

    if verdict_line == "PASS":
        return CpuRefDiffResult("pass", True, None, None, {"dtype": dtype, "gpu_runs": len(gpu_runs)})
    if verdict_line.startswith("CONFIRMED:"):
        wit = verdict_line[len("CONFIRMED:"):]
        finding = Finding(
            kind="cpu-ref-mismatch",
            tier=CONFIRMED,
            kernel=kernel,
            message=f"Lean CpuRefGate confirmed 3/3 deterministic GPU vs --cpu-ref mismatch ({dtype}): {wit}",
            details={
                "dtype": dtype,
                "witness": wit,
                "gpu_runs": len(gpu_runs),
                "lean": "CpuRefGate.gateCpuRef",
            },
        )
        return CpuRefDiffResult("confirmed", True, wit, finding, {"dtype": dtype})
    reason = verdict_line.removeprefix("SUSPECT:")
    finding = Finding(
        kind="cpu-ref-mismatch",
        tier=SUSPECT,
        kernel=kernel,
        message=f"Lean CpuRefGate held --cpu-ref differential at SUSPECT: {reason}",
        details={"dtype": dtype, "reason": reason, "lean": "CpuRefGate.gateCpuRef"},
    )
    return CpuRefDiffResult("suspect", True, reason, finding, {"dtype": dtype, "reason": reason})
