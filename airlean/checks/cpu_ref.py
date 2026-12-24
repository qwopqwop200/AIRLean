"""Sandboxed flat-buffer CLI / dylib `--cpu-ref` differential runner gated by `wavecheck cpu_ref_gate`."""
from __future__ import annotations

import json
import os
import resource
import struct
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

from airlean.dispatch import CONFIRMED, SUSPECT, Finding
from airlean.lean import wavecheck

ElemKindName = Literal["bytes", "u32", "i32", "f16", "bf16", "f32", "f64"]
_QNAN_SPEC: dict[str, tuple[int, str, int]] = {
    "f16": (2, "<H", 0x7E00), "bf16": (2, "<H", 0x7FC0),
    "f32": (4, "<I", 0x7FC00000), "f64": (8, "<Q", 0x7FF8000000000000),
}
_DYLIB_HELPER = (
    "import ctypes, sys; from pathlib import Path\n"
    "lp, sym, ip, op, sz = sys.argv[1:6]; sz = int(sz); inp = Path(ip).read_bytes()\n"
    "fn = getattr(ctypes.CDLL(lp), sym)\n"
    "fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_size_t]\n"
    "fn.restype = ctypes.c_int; out = ctypes.create_string_buffer(sz)\n"
    "rc = int(fn(inp, len(inp), out, sz)); sys.exit(rc) if rc else Path(op).write_bytes(out.raw[:sz])\n"
)


@dataclass(frozen=True)
class CpuRefExecResult:
    exit_ok: bool
    sandbox_clean: bool
    output_bytes: bytes
    returncode: int
    stderr: str = ""
    timed_out: bool = False


@dataclass(frozen=True)
class CpuRefDiffResult:
    status: Literal["pass", "confirmed", "suspect"]
    lean_verified: bool
    witness: str | None = None
    finding: Finding | None = None
    details: dict[str, Any] = field(default_factory=dict)


def canonicalize_qnan(data: bytes, dtype: ElemKindName) -> bytes:
    spec = _QNAN_SPEC.get(dtype)
    if spec is None or len(data) < spec[0]:
        return data
    w, fmt, mask = spec
    out = bytearray(data)
    for off in range(0, (len(data) // w) * w, w):
        if (struct.unpack(fmt, data[off : off + w])[0] & mask) == mask:
            out[off : off + w] = struct.pack(fmt, mask)
    return bytes(out)


def _apply_rlimits(cpu_seconds: int, max_fsize: int) -> None:
    for lim, val in ((resource.RLIMIT_CPU, cpu_seconds), (resource.RLIMIT_FSIZE, max_fsize)):
        try:
            _, hard = resource.getrlimit(lim)
            resource.setrlimit(lim, (min(val, hard) if hard != resource.RLIM_INFINITY else val, hard))
        except (OSError, ValueError):
            pass


def _exec_sandboxed(cmd: list[str], workdir: Path, out_path: Path, output_size: int,
                    timeout_s: float, use_seatbelt: bool) -> CpuRefExecResult:
    if use_seatbelt and sys.platform == "darwin" and Path("/usr/bin/sandbox-exec").exists():
        wd = str(workdir.resolve()).replace("\\", "\\\\").replace('"', '\\"')
        prof = f'(version 1)\n(allow default)\n(deny network*)\n(deny file-write*)\n(allow file-write* (subpath "{wd}") (literal "/dev/null"))\n'
        cmd = ["/usr/bin/sandbox-exec", "-p", prof, *cmd]
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "TMPDIR": str(workdir), "HOME": str(workdir)}
    cpu_lim, fsize_lim = max(2, int(timeout_s) + 1), max(64 * 1024 * 1024, output_size * 4 + 1024 * 1024)
    try:
        proc = subprocess.run(cmd, cwd=workdir, env=env, capture_output=True, timeout=timeout_s,
                              preexec_fn=lambda: _apply_rlimits(cpu_lim, fsize_lim))
    except subprocess.TimeoutExpired:
        return CpuRefExecResult(False, False, b"", -1, stderr="timeout", timed_out=True)
    except OSError as exc:
        return CpuRefExecResult(False, False, b"", -1, stderr=str(exc))
    err = proc.stderr.decode("utf-8", errors="replace")
    if proc.returncode != 0 or not out_path.exists():
        return CpuRefExecResult(False, True, b"", proc.returncode, stderr=err)
    return CpuRefExecResult(True, True, out_path.read_bytes(), 0, stderr=err)


def run_cpu_ref_cli(
    ref_cmd: Sequence[str], input_bytes: bytes, output_size: int, *, timeout_s: float = 15.0,
    use_manifest: bool = False, dtype: ElemKindName = "bytes", use_seatbelt: bool = False,
) -> CpuRefExecResult:
    if not ref_cmd:
        return CpuRefExecResult(False, False, b"", -1, stderr="empty ref_cmd")
    with tempfile.TemporaryDirectory(prefix="airlean_cpuref_") as td:
        wd = Path(td)
        in_p, out_p = wd / "input.bin", wd / "output.bin"
        in_p.write_bytes(input_bytes)
        if use_manifest:
            mp = wd / "manifest.json"
            mp.write_text(json.dumps({"input_path": str(in_p), "output_path": str(out_p),
                                      "input_bytes": len(input_bytes), "output_bytes": int(output_size),
                                      "dtype": dtype}), encoding="utf-8")
            raw_cmd = [*map(str, ref_cmd), "--manifest", str(mp)]
        else:
            raw_cmd = [*map(str, ref_cmd), str(in_p), str(out_p), str(int(output_size))]
        return _exec_sandboxed(raw_cmd, wd, out_p, output_size, timeout_s, use_seatbelt)


def run_cpu_ref_dylib(
    dylib_path: str | Path, symbol: str, input_bytes: bytes, output_size: int, *,
    timeout_s: float = 15.0, use_seatbelt: bool = False,
) -> CpuRefExecResult:
    with tempfile.TemporaryDirectory(prefix="airlean_cpuref_dylib_") as td:
        wd = Path(td)
        in_p, out_p = wd / "input.bin", wd / "output.bin"
        in_p.write_bytes(input_bytes)
        cmd = [sys.executable, "-I", "-c", _DYLIB_HELPER, str(Path(dylib_path).resolve()),
               symbol, str(in_p), str(out_p), str(int(output_size))]
        return _exec_sandboxed(cmd, wd, out_p, output_size, timeout_s, use_seatbelt)


def decide_cpu_ref_with_lean(
    gpu_runs: Sequence[bytes], cpu_result: CpuRefExecResult, *, dtype: ElemKindName = "bytes",
    canonicalize_qnan_flag: bool = True, has_kernel_ub: bool = False, kernel: str = "kernel", **_kw: object,
) -> CpuRefDiffResult:
    """Delegate `--cpu-ref` differential gating directly to compiled Lean (`wavecheck cpu_ref_gate`)."""
    ans = wavecheck.ask(
        "cpu_ref_gate", dtype=dtype, canonicalize_qnan=canonicalize_qnan_flag,
        cpu_exit_ok=cpu_result.exit_ok, sandbox_clean=cpu_result.sandbox_clean,
        has_kernel_ub=has_kernel_ub, gpu_runs=[list(r) for r in gpu_runs],
        cpu_out=list(cpu_result.output_bytes),
    )
    v = str(ans.get("verdict", "suspect"))
    if v == "pass":
        return CpuRefDiffResult("pass", True, None, None, {"dtype": dtype, "gpu_runs": len(gpu_runs)})
    if v == "confirmed":
        wit = json.dumps(ans.get("witness"), sort_keys=True)
        finding = Finding(
            kind="cpu-ref-mismatch", tier=CONFIRMED, kernel=kernel,
            message=f"Lean CpuRefGate confirmed 3/3 GPU vs --cpu-ref mismatch ({dtype}): {wit}",
            details={"dtype": dtype, "witness": ans.get("witness"), "gpu_runs": len(gpu_runs),
                     "lean": "wavecheck:cpu_ref_gate"},
        )
        return CpuRefDiffResult("confirmed", True, wit, finding, {"dtype": dtype})
    reason = str(ans.get("reason") or "suspect")
    finding = Finding(
        kind="cpu-ref-mismatch", tier=SUSPECT, kernel=kernel,
        message=f"Lean CpuRefGate held --cpu-ref differential at SUSPECT: {reason}",
        details={"dtype": dtype, "reason": reason, "lean": "wavecheck:cpu_ref_gate"},
    )
    return CpuRefDiffResult("suspect", True, reason, finding, {"dtype": dtype, "reason": reason})
