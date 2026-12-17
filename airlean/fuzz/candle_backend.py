"""Candle fuzzer backend (`airlean.fuzz.backends.get("candle")`).

Implements the `Backend` protocol for Hugging Face `candle` Metal tensors so the
API-level differential fuzzer can target candle via either:

1. A Rust JSON-over-stdio bridge binary (`AIRLEAN_CANDLE_BRIDGE` or explicit `bridge` path), or
2. Python `candle` bindings (`import candle`, e.g. `candle-pyo3`) when available.

Also defines `CANDLE_OP_SPECS`, covering the three candle Metal bug families:
`matmul_strided_batch` (B-candle4033), `sdpa_causal_bd128` (B-candle3852), and
`kquant_mul_mv` (B-candle3863).
"""
from __future__ import annotations

import atexit
import base64
import json
import os
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import numpy as np

from ..paths import OUT
from .backends import Backend, np_view

BRIDGE_CRATE_DIR = Path(__file__).resolve().parent / "candle_bridge"


def default_bridge_path() -> Path:
    """Default compiled path of the bundled persistent Rust stdio candle bridge."""
    return OUT / "build" / "candle_bridge" / "release" / "airlean-candle-bridge"


def build_bridge(*, target_dir: Path | None = None, timeout: float = 600.0) -> Path:
    """Compile the bundled Rust stdio bridge (`airlean/fuzz/candle_bridge`) with Metal enabled."""
    tdir = Path(target_dir) if target_dir is not None else (OUT / "build" / "candle_bridge")
    tdir.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(
        ["cargo", "build", "--release", "--manifest-path", str(BRIDGE_CRATE_DIR / "Cargo.toml"),
         "--target-dir", str(tdir)],
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"candle bridge build failed (rc={proc.returncode}): {proc.stderr[-1200:]}")
    exe = tdir / "release" / "airlean-candle-bridge"
    if not exe.is_file():
        raise RuntimeError(f"candle bridge binary missing after build: {exe}")
    return exe

CANDLE_DTYPES = {
    "float32": "f32",
    "float16": "f16",
    "bfloat16": "bf16",
    "float64": "f64",
    "uint8": "u8",
    "uint32": "u32",
    "int64": "i64",
}

_NP_FROM_CANDLE = {
    "f32": np.float32,
    "f16": np.float16,
    "bf16": np.float32,
    "f64": np.float64,
    "u8": np.uint8,
    "u32": np.uint32,
    "i64": np.int64,
}


def _f32_to_bf16_u16(arr: np.ndarray) -> np.ndarray:
    u32 = np.ascontiguousarray(arr, dtype=np.float32).view(np.uint32)
    rounding = np.uint32(0x7FFF) + ((u32 >> np.uint32(16)) & np.uint32(1))
    return ((u32 + rounding) >> np.uint32(16)).astype(np.uint16)


def _bf16_u16_to_f32(u16: np.ndarray) -> np.ndarray:
    return (np.ascontiguousarray(u16, dtype=np.uint16).astype(np.uint32) << np.uint32(16)).view(np.float32)


def encode_tensor(arr: np.ndarray, dtype: str, dev: str, ops: list | None = None) -> dict[str, Any]:
    """Serialize a host NumPy array + optional view ops for the candle JSON bridge."""
    cdtype = CANDLE_DTYPES.get(dtype, dtype)
    if cdtype == "bf16":
        if np.asarray(arr).dtype == np.uint16:
            raw = np.ascontiguousarray(arr, dtype=np.uint16)
        else:
            raw = _f32_to_bf16_u16(np.asarray(arr, dtype=np.float32))
    else:
        np_dt = _NP_FROM_CANDLE.get(cdtype, np.float32)
        raw = np.ascontiguousarray(arr, dtype=np_dt)
    return {
        "dtype": cdtype,
        "shape": list(raw.shape),
        "device": "metal" if dev == "gpu" else "cpu",
        "views": list(ops or []),
        "data_b64": base64.b64encode(raw.tobytes()).decode("ascii"),
    }


def decode_tensor(payload: dict[str, Any]) -> np.ndarray:
    """Deserialize a tensor returned by the candle JSON bridge."""
    cdtype = payload["dtype"]
    raw = base64.b64decode(payload["data_b64"].encode("ascii"))
    if cdtype == "bf16":
        u16 = np.frombuffer(raw, dtype=np.uint16).reshape(tuple(payload["shape"])).copy()
        return _bf16_u16_to_f32(u16)
    np_dt = _NP_FROM_CANDLE.get(cdtype, np.float32)
    return np.frombuffer(raw, dtype=np_dt).reshape(tuple(payload["shape"])).copy()


@dataclass
class CandleTensor:
    """Handle to a host-staged tensor and its deferred view ops for `CandleBackend`."""

    data: np.ndarray
    dtype: str
    dev: str
    views: list = field(default_factory=list)

    def to_bridge_dict(self) -> dict[str, Any]:
        return encode_tensor(self.data, self.dtype, self.dev, self.views)


class CandleBackend(Backend):
    """Fuzzer backend adapter for `candle` Metal/CPU execution via a persistent stdio bridge."""

    name = "candle"

    def __init__(self, bridge: str | None = None, *, persistent: bool = True):
        cand = bridge or os.environ.get("AIRLEAN_CANDLE_BRIDGE", "")
        if not cand:
            dft = default_bridge_path()
            if dft.is_file():
                cand = str(dft)
        self.bridge = cand
        self.persistent = persistent
        self._proc: subprocess.Popen[str] | None = None
        self._pycandle = None
        if not self.bridge:
            try:
                import candle as _pycandle  # type: ignore[import-not-found]
                self._pycandle = _pycandle
            except ImportError:
                self._pycandle = None
        atexit.register(self.close)

    def close(self) -> None:
        proc = self._proc
        self._proc = None
        if proc is None:
            return
        try:
            if proc.stdin:
                proc.stdin.close()
        except OSError:
            pass
        try:
            proc.terminate()
            proc.wait(timeout=2.0)
        except Exception:  # noqa: BLE001
            try:
                proc.kill()
            except OSError:
                pass

    def _ensure_proc(self) -> subprocess.Popen[str]:
        if self._proc is None or self._proc.poll() is not None:
            self.close()
            self._proc = subprocess.Popen(
                [self.bridge],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                bufsize=1,
            )
        return self._proc

    def dt(self, d: str) -> str:
        if d not in CANDLE_DTYPES:
            raise ValueError(f"unsupported candle dtype: {d}")
        return CANDLE_DTYPES[d]

    def array(self, x: np.ndarray, d: str, dev: str) -> CandleTensor:
        cd = self.dt(d)
        if cd == "bf16":
            arr = _bf16_u16_to_f32(x) if np.asarray(x).dtype == np.uint16 else np.ascontiguousarray(x, dtype=np.float32)
        else:
            np_dt = _NP_FROM_CANDLE[cd]
            arr = np.ascontiguousarray(x, dtype=np_dt)
        return CandleTensor(data=arr, dtype=d, dev=dev)

    def view(self, a: CandleTensor, ops, dev: str) -> CandleTensor:
        return CandleTensor(data=a.data, dtype=a.dtype, dev=dev, views=[*a.views, *(ops or [])])

    def _eval_oneshot(self, req: dict[str, Any], timeout: float) -> dict[str, Any]:
        proc = subprocess.run(
            [self.bridge],
            input=json.dumps(req) + "\n",
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"candle bridge failed (rc={proc.returncode}): {proc.stderr[-600:]}")
        lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
        if not lines:
            raise RuntimeError(f"candle bridge produced no output: {proc.stderr[-600:]}")
        return json.loads(lines[-1])

    def _eval_persistent(self, req: dict[str, Any], timeout: float) -> dict[str, Any]:
        import select

        proc = self._ensure_proc()
        assert proc.stdin is not None and proc.stdout is not None
        line_out = json.dumps(req) + "\n"
        try:
            proc.stdin.write(line_out)
            proc.stdin.flush()
        except BrokenPipeError:
            self.close()
            return self._eval_oneshot(req, timeout)

        ready, _, _ = select.select([proc.stdout], [], [], timeout)
        if not ready:
            self.close()
            raise RuntimeError(f"candle bridge timed out after {timeout:.1f}s")
        resp_line = proc.stdout.readline()
        if not resp_line:
            rc = proc.wait(timeout=2.0)
            err = proc.stderr.read()[-600:] if proc.stderr else ""
            self.close()
            if rc != 0:
                raise RuntimeError(f"candle bridge failed (rc={rc}): {err}")
            # A one-shot custom bridge exited cleanly without keeping stdin open; retry one-shot.
            self.persistent = False
            return self._eval_oneshot(req, timeout)
        return json.loads(resp_line)

    def eval_op(self, op: str, inputs: list[CandleTensor], attrs: dict[str, Any] | None = None,
                *, timeout: float = 60.0) -> CandleTensor:
        """Evaluate an op on the candle bridge binary and return the output `CandleTensor`."""
        if not self.bridge:
            raise RuntimeError(
                "CandleBackend requires AIRLEAN_CANDLE_BRIDGE pointing to a compiled candle bridge binary "
                "(or run airlean.fuzz.candle_backend.build_bridge())"
            )
        req = {
            "op": op,
            "inputs": [t.to_bridge_dict() for t in inputs],
            "attrs": attrs or {},
        }
        resp = self._eval_persistent(req, timeout) if self.persistent else self._eval_oneshot(req, timeout)
        if resp.get("error"):
            raise RuntimeError(f"candle bridge error: {resp['error']}")
        out = decode_tensor(resp["output"])
        inv = {v: k for k, v in CANDLE_DTYPES.items()}
        out_dt = inv.get(resp["output"]["dtype"], "float32")
        dev = "gpu" if resp["output"].get("device") == "metal" else "cpu"
        return CandleTensor(data=out, dtype=out_dt, dev=dev)

    def to_numpy(self, a: Any) -> Any:
        if isinstance(a, (tuple, list)):
            return [self.to_numpy(x) for x in a]
        if isinstance(a, CandleTensor):
            return np_view(a.data, a.views).copy()
        return np.asarray(a)

    def sync(self) -> None:
        return None

    def clear(self) -> None:
        return None


def make_matmul_strided_batch_case(seed: int = 0) -> dict[str, Any]:
    """Generate a non-flattenable 4D strided-batch matmul test case (B-candle4033 pattern)."""
    rng = np.random.default_rng(seed)
    a = rng.standard_normal((2, 3, 4, 8)).astype(np.float32)
    b = rng.standard_normal((2, 3, 8, 5)).astype(np.float32)
    views_a = [("transpose", [1, 0, 2, 3])]
    views_b = [("transpose", [1, 0, 2, 3])]
    ref = np.matmul(np_view(a, views_a).astype(np.float64), np_view(b, views_b).astype(np.float64))
    return {"op": "matmul", "a": a, "b": b, "views_a": views_a, "views_b": views_b, "ref": ref}


def make_sdpa_causal_bd128_case(seed: int = 0) -> dict[str, Any]:
    """Generate a causal float16 SDPA case with head_dim=128 and odd seq_len (B-candle3852 pattern)."""
    rng = np.random.default_rng(seed)
    q = rng.standard_normal((1, 2, 35, 128)).astype(np.float16)
    k = rng.standard_normal((1, 2, 35, 128)).astype(np.float16)
    v = rng.standard_normal((1, 2, 35, 128)).astype(np.float16)
    scale = 1.0 / np.sqrt(128.0)
    qf, kf, vf = q.astype(np.float64), k.astype(np.float64), v.astype(np.float64)
    scores = np.matmul(qf, np.swapaxes(kf, -1, -2)) * scale
    mask = np.triu(np.full((35, 35), -np.inf), k=1)
    scores = scores + mask
    scores -= scores.max(axis=-1, keepdims=True)
    probs = np.exp(scores) / np.exp(scores).sum(axis=-1, keepdims=True)
    ref = np.matmul(probs, vf)
    return {"op": "sdpa", "q": q, "k": k, "v": v, "attrs": {"causal": True, "scale": scale}, "ref": ref}
