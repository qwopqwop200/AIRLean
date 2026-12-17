"""Library adapters: host<->device transfer, device selection, views, sentinel prefill.

Device names are 'gpu' (Metal: mx.gpu stream / torch 'mps') and 'cpu' (the library's own CPU
backend), used as the cross-check oracle in triage.
"""
from __future__ import annotations

import contextlib

import numpy as np


# view ops: ('transpose', perm) | ('slice', [[start, stop, step], ...]) | ('broadcast', shape)
#           | ('flip', axis)  (MLX: negative-stride view; torch: copy, torch has no negative strides)
#           | ('expand_dims', axis) | ('offset', elem_offset, shape) (unaligned storage-offset view)


def np_view(x: np.ndarray, ops) -> np.ndarray:
    for op in ops or []:
        k = op[0]
        if k == "transpose":
            x = np.transpose(x, op[1])
        elif k == "slice":
            x = x[tuple(slice(*s) for s in op[1])]
        elif k == "broadcast":
            x = np.broadcast_to(x, tuple(op[1]))
        elif k == "flip":
            x = np.flip(x, op[1])
        elif k == "expand_dims":
            x = np.expand_dims(x, op[1])
        elif k == "offset":
            off, shp = int(op[1]), tuple(op[2])
            n = int(np.prod(shp)) if shp else 1
            x = x.reshape(-1)[off:off + n].reshape(shp)
        else:
            raise ValueError(op)
    return x


class Backend:
    name = "?"

    def device_ctx(self, dev):
        return contextlib.nullcontext()


class MLXBackend(Backend):
    name = "mlx"

    def __init__(self):
        import mlx.core as mx
        self.mx = mx

    def dt(self, d):
        return getattr(self.mx, "bool_" if d == "bool" else d)

    def device_ctx(self, dev):
        return self.mx.stream(self.mx.gpu if dev == "gpu" else self.mx.cpu)

    def array(self, x: np.ndarray, d: str, dev: str):
        mx = self.mx
        if d == "bfloat16":
            a = mx.array(np.asarray(x, dtype=np.float32, order="C")).astype(mx.bfloat16, stream=mx.cpu)
        elif d == "bool":
            a = mx.array(np.asarray(x, dtype=np.bool_, order="C"))
        else:
            a = mx.array(np.asarray(x, order="C"))
            if a.dtype != self.dt(d):
                a = a.astype(self.dt(d), stream=mx.cpu)
        mx.eval(a)
        return a

    def view(self, a, ops, dev):
        mx = self.mx
        with self.device_ctx(dev):
            for op in ops or []:
                k = op[0]
                if k == "transpose":
                    a = mx.transpose(a, op[1])
                elif k == "slice":
                    a = a[tuple(slice(*s) for s in op[1])]
                elif k == "broadcast":
                    a = mx.broadcast_to(a, tuple(op[1]))
                elif k == "flip":
                    idx = [slice(None)] * a.ndim
                    idx[op[1]] = slice(None, None, -1)
                    a = a[tuple(idx)]
                elif k == "expand_dims":
                    a = mx.expand_dims(a, op[1])
                elif k == "offset":
                    off, shp = int(op[1]), tuple(op[2])
                    n = int(np.prod(shp)) if shp else 1
                    a = a.reshape(-1)[off:off + n].reshape(shp)
        return a

    def to_numpy(self, a):
        mx = self.mx
        if isinstance(a, (tuple, list)):
            return [self.to_numpy(t) for t in a]
        mx.eval(a)
        if a.dtype == mx.bfloat16:
            a = a.astype(mx.float32, stream=mx.cpu)
        return np.array(a, copy=True)

    def sync(self):
        self.mx.synchronize()

    def poison(self, nbytes: int, pattern: int = 0x7F7F7F7F):
        """Best-effort: leave a sentinel-filled buffer of `nbytes` in MLX's buffer cache so the
        next same-size allocation (typically the op output) starts with the pattern instead of
        zeros/old data.  Makes unwritten outputs visible (they are not guaranteed to be)."""
        mx = self.mx
        n = max(1, (int(nbytes) + 3) // 4)
        if n > (1 << 28):
            return
        with mx.stream(mx.gpu):
            p = mx.full((n,), pattern, dtype=mx.uint32)
            mx.eval(p)
        del p

    def clear(self):
        try:
            self.mx.clear_cache()
        except Exception:
            pass


class TorchBackend(Backend):
    name = "torch"

    def __init__(self):
        import torch
        self.torch = torch

    def dt(self, d):
        return getattr(self.torch, d)

    def devname(self, dev):
        return "mps" if dev == "gpu" else "cpu"

    def array(self, x: np.ndarray, d: str, dev: str):
        t = self.torch
        if d == "bfloat16":
            a = t.from_numpy(np.asarray(x, dtype=np.float32, order="C")).to(t.bfloat16)
        else:
            a = t.from_numpy(np.array(x, order="C"))
            if a.dtype != self.dt(d):
                a = a.to(self.dt(d))
        return a.to(self.devname(dev))

    def view(self, a, ops, dev):
        t = self.torch
        for op in ops or []:
            k = op[0]
            if k == "transpose":
                a = a.permute(*op[1])
            elif k == "slice":
                a = a[tuple(slice(*s) for s in op[1])]
            elif k == "broadcast":
                a = a.expand(*op[1])
            elif k == "flip":
                a = t.flip(a, [op[1]])
            elif k == "expand_dims":
                a = a.unsqueeze(op[1])
            elif k == "offset":
                off, shp = int(op[1]), tuple(op[2])
                n = int(np.prod(shp)) if shp else 1
                a = a.reshape(-1)[off:off + n].reshape(shp)
        return a

    def to_numpy(self, a):
        t = self.torch
        if isinstance(a, (tuple, list)):
            return [self.to_numpy(x) for x in a]
        if not isinstance(a, t.Tensor):
            return np.asarray(a)
        if a.device.type == "mps":
            t.mps.synchronize()
        a = a.detach().to("cpu")
        if a.dtype == t.bfloat16:
            a = a.float()
        if a.is_complex():
            return a.resolve_conj().numpy().copy()
        return a.numpy().copy()

    def sync(self):
        self.torch.mps.synchronize()

    def clear(self):
        try:
            self.torch.mps.empty_cache()
        except Exception:
            pass


_B = {}


def get(lib: str) -> Backend:
    if lib not in _B:
        if lib == "mlx":
            _B[lib] = MLXBackend()
        elif lib == "candle":
            from .candle_backend import CandleBackend
            _B[lib] = CandleBackend()
        else:
            _B[lib] = TorchBackend()
    return _B[lib]


# float sentinels are NaNs with a distinctive payload (computed NaNs are canonical), compared by bits
SENT_BITS = {"float32": np.uint32(0x7FC5A5A5), "float16": np.uint16(0x7E5A), "bfloat16": np.uint16(0x7FD5)}


def sentinel_array(shape, d: str):
    """Host array (storage repr for torch transfer) filled with the sentinel of dtype d."""
    if d in SENT_BITS:
        bits = SENT_BITS[d]
        a = np.full(shape, bits, dtype=bits.dtype)
        return a  # raw bits; caller views as the float dtype on the device
    return np.full(shape, sentinel_value(d), dtype=np.dtype(d) if d != "bool" else np.bool_)


def sentinel_bits_match(got: np.ndarray, d: str) -> np.ndarray:
    """Elementwise: does the (host-converted) output still hold the sentinel?"""
    if d == "float32":
        return got.astype(np.float32).view(np.uint32) == SENT_BITS[d]
    if d == "float16":
        return got.astype(np.float16).view(np.uint16) == SENT_BITS[d]
    if d == "bfloat16":   # converted to float32 on the host: bf16 bits in the upper half
        return (got.astype(np.float32).view(np.uint32) >> 16) == SENT_BITS[d]
    return got == sentinel_value(d)


def sentinel_value(d: str):
    """A value no op under test should produce by accident (ints: exact compare)."""
    if d in SENT_BITS:
        return float("nan")
    if d == "bool":
        return True
    info = np.iinfo(np.dtype(d))
    return np.dtype(d).type(info.min + 77 if info.min < 0 else info.max - 77)
