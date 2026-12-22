"""Non-interference and layout relations for recorded GPU dispatches and ops.

Library-agnostic checks that detect view / stride / offset bugs without a per-op reference:

  (a) Outside-view non-interference (`outside-view-read`):
      Refill bytes known to be outside an input tensor's view (from recorded view descriptors or
      storage extents) with two finite, dtype-safe sentinels in an A / B / A / B schedule.
      If the outputs differ 3/3 while A1 == A2 and B1 == B2, and the difference repeats in a
      fresh process, Lean (`verdictcheck` `observed` `"non-interference"`) confirms the bug.
      Holds for every deterministic op, including floating-point rounding ops.

  (b) Contiguous-copy layout relation (`layout-mismatch`):
      For exact-class recorded ops (move, index, gather, sort, argmax/argmin, integer ops —
      never floating-point rounding ops) on finite inputs, re-run with non-contiguous inputs
      replaced by contiguous copies. If logical outputs differ 3/3 with A/B/A/B stability and
      repeat in a fresh process, Lean (`verdictcheck` `observed` `"layout-replay"`) confirms it.
"""
from __future__ import annotations

import dataclasses
import hashlib
import struct
from collections.abc import Callable, Sequence
from dataclasses import dataclass

import numpy as np

from airlean.dispatch import CONFIRMED, SUSPECT, Dispatch, Finding
from airlean.lean import observed

MAX_MASK_ELEMS = 1 << 20
MAX_DISPATCH_BYTES = 1 << 26


def sentinel_patterns(dtype: str, itemsize: int = 1) -> tuple[bytes, bytes]:
    """Two distinct, finite, dtype-safe byte patterns for filling outside-view bytes.

    Floats use +1000.0 vs -1000.0 (exact in float16/bfloat16/float32/float64, never NaN/Inf,
    large enough to perturb max/min/argmax). Integers and bools use 0 vs 1 (valid indices,
    avoiding wild out-of-bounds crashes when a buggy kernel reads an outside-view index).
    """
    dt = (dtype or "").lower().replace("torch.", "").replace("mlx.core.", "")
    if dt in ("float32", "f32"):
        return struct.pack("<f", 1000.0), struct.pack("<f", -1000.0)
    if dt in ("float16", "f16", "half"):
        return np.float16(1000.0).tobytes(), np.float16(-1000.0).tobytes()
    if dt in ("bfloat16", "bf16"):
        return struct.pack("<f", 1000.0)[2:4], struct.pack("<f", -1000.0)[2:4]
    if dt in ("float64", "f64", "double"):
        return struct.pack("<d", 1000.0), struct.pack("<d", -1000.0)
    if dt in ("bool", "bool_", "int8", "uint8", "i8", "u8"):
        return b"\x00", b"\x01"
    if dt in ("int16", "uint16", "i16", "u16"):
        return struct.pack("<H", 0), struct.pack("<H", 1)
    if dt in ("int32", "uint32", "i32", "u32"):
        return struct.pack("<I", 0), struct.pack("<I", 1)
    if dt in ("int64", "uint64", "i64", "u64"):
        return struct.pack("<Q", 0), struct.pack("<Q", 1)
    n = max(1, int(itemsize))
    return (b"\x00" * n), (b"\x01" + b"\x00" * (n - 1))


def view_byte_mask(length: int, views: list[dict], *, binding_offset: int = 0) -> np.ndarray | None:
    """Boolean mask of length `length` marking bytes inside at least one view in `views`.

    Each entry in `views` has `offset` (byte offset from storage start), `shape`, `strides`
    (in bytes), and `itemsize`. Returns `None` conservatively if any view exceeds
    `MAX_MASK_ELEMS` or has malformed/out-of-range coordinates (never risks overwriting live bytes).
    """
    if length <= 0 or not views:
        return None
    mask = np.zeros(length, dtype=np.bool_)
    for v in views:
        try:
            shape = tuple(int(s) for s in v["shape"])
            strides = tuple(int(s) for s in v["strides"])
            offset = int(v["offset"])
            itemsize = int(v["itemsize"])
        except (KeyError, TypeError, ValueError):
            return None
        if len(shape) != len(strides) or itemsize <= 0:
            return None
        numel = 1
        for s in shape:
            if s < 0:
                return None
            numel *= s
        if numel == 0:
            continue
        if numel > MAX_MASK_ELEMS:
            return None
        # Compute all element start offsets relative to `binding_offset`
        offs = np.array([offset - binding_offset], dtype=np.int64)
        for dim, st in zip(shape, strides):
            if dim == 1 or st == 0:
                continue
            offs = (offs[:, None] + np.arange(dim, dtype=np.int64)[None, :] * st).reshape(-1)
            if offs.size > MAX_MASK_ELEMS:
                return None
        if offs.size == 0:
            continue
        lo = int(offs.min())
        # If the view references bytes below binding_offset or past length, clamp only when
        # it is strictly inside the storage; bail out if negative beyond binding_offset.
        if lo + binding_offset < 0:
            return None
        if binding_offset == 0:
            if bool(((offs < 0) | (offs + itemsize > length)).any()):
                return None
            for k in range(itemsize):
                mask[offs + k] = True
        else:
            overlap = offs[(offs + itemsize > 0) & (offs < length)]
            if overlap.size > 0:
                for k in range(itemsize):
                    idx = overlap + k
                    valid = idx[(idx >= 0) & (idx < length)]
                    if valid.size > 0:
                        mask[valid] = True
    return mask


def fill_outside_bytes(data: bytes, inside_mask: np.ndarray, pat: bytes) -> bytes:
    """Return a copy of `data` with every byte where `~inside_mask` overwritten by repeating
    element-aligned `pat`, leaving every byte where `inside_mask == True` untouched."""
    out = np.frombuffer(data, dtype=np.uint8).copy()
    outside = ~inside_mask
    if not outside.any():
        return data
    p = np.frombuffer(pat, dtype=np.uint8)
    plen = len(p)
    if plen == 1:
        out[outside] = p[0]
    else:
        idx = np.flatnonzero(outside)
        out[idx] = p[idx % plen]
    return out.tobytes()


# --------------------------------------------------------------------------- Stage A dispatch level

def _binding_outside_spec(b, data_len: int, views_map: dict) -> tuple[np.ndarray, str, int] | None:
    """Return `(inside_mask, dtype, itemsize)` for a read-only binding `b` that has known to be
    outside-view bytes, or None."""
    vlist = views_map.get(b.index)
    if vlist is None:
        vlist = views_map.get(str(b.index))
    if vlist:
        mask = view_byte_mask(data_len, vlist, binding_offset=b.offset)
        if mask is not None and not bool(mask.all()):
            v0 = vlist[0]
            return mask, str(v0.get("dtype", "")), int(v0.get("itemsize", 1))
    # Fallback: library-agnostic storage extent slack `[extent_lo, extent_hi)` in MTLBuffer coordinates
    if (b.extent is not None and len(b.extent) == 2
            and b.extent_src in ("torch-input", "mlx-input", "extent")):
        ext_lo, ext_hi = int(b.extent[0]), int(b.extent[1])
        off = int(b.offset)
        if 0 <= ext_lo <= ext_hi and (ext_hi >= off or ext_lo == ext_hi):
            lo = max(0, ext_lo - off)
            hi = min(data_len, ext_hi - off)
            if lo > 0 or hi < data_len:
                mask = np.zeros(data_len, dtype=np.bool_)
                if lo < hi:
                    mask[lo:hi] = True
                return mask, "", 1
    return None


def _sibling_live_mask(b, data_len: int, d: Dispatch, eff_inputs: dict[int, bytes], views_map: dict) -> np.ndarray:
    """Boolean mask of length `data_len` (relative to `b.offset`) marking bytes that belong to any
    sibling binding sharing `b.buffer_id`. If a sibling has no known view/extent mask, all of its
    bound bytes are conservatively treated as live so refilling `b` never corrupts another view
    (e.g. `x.chunk(2)` sharing one MTLBuffer)."""
    live = np.zeros(data_len, dtype=np.bool_)
    if not b.buffer_id or data_len <= 0:
        return live
    b_lo = int(b.offset)
    b_hi = b_lo + data_len
    for other in d.buffers:
        if other.index == b.index or other.buffer_id != b.buffer_id:
            continue
        o_lo = int(other.offset)
        o_len = len(eff_inputs[other.index]) if other.index in eff_inputs else int(other.length)
        if o_len <= 0:
            continue
        o_hi = o_lo + o_len
        ov_lo = max(b_lo, o_lo)
        ov_hi = min(b_hi, o_hi)
        if ov_lo >= ov_hi:
            continue
        ovlist = views_map.get(other.index)
        if ovlist is None:
            ovlist = views_map.get(str(other.index))
        omask = view_byte_mask(o_len, ovlist, binding_offset=o_lo) if ovlist else None
        if (omask is None and other.extent is not None and len(other.extent) == 2
                and other.extent_src in ("torch-input", "mlx-input", "extent")):
            ext_lo, ext_hi = int(other.extent[0]), int(other.extent[1])
            if 0 <= ext_lo <= ext_hi:
                omask = np.zeros(o_len, dtype=np.bool_)
                lo = max(0, ext_lo - o_lo)
                hi = min(o_len, ext_hi - o_lo)
                if lo < hi:
                    omask[lo:hi] = True
        if omask is None:
            omask = np.ones(o_len, dtype=np.bool_)
        live[ov_lo - b_lo : ov_hi - b_lo] |= omask[ov_lo - o_lo : ov_hi - o_lo]
    return live


def _hash_outputs(bufs_out: dict[int, bytes], watch: list[int]) -> bytes:
    h = hashlib.sha256()
    for i in watch:
        raw = bufs_out.get(i, b"")
        h.update(struct.pack("<II", i, len(raw)))
        h.update(raw)
    return h.digest()


def check_dispatch_noninterference(
    d: Dispatch,
    inputs: dict[int, bytes],
    plain_out: dict[int, bytes],
    *,
    inputs_exact: bool = True,
    timeout_s: float = 60.0,
    run_fn: Callable | None = None,
    code=None,
) -> list[Finding]:
    """Run outside-view A/B/A/B non-interference checks on a recorded Metal dispatch `d`.

    Only refills bindings that are known to be read-only (untouched in `plain_out` and not sharing
    a `buffer_id` with any written binding) and have known to be outside-view bytes (from
    `d.extra["views"]` or `b.extent`). Confirmation is decided by Lean (`verdictcheck`
    `observed` `"non-interference"`).
    """
    ex = d.extra or {}
    if (not inputs_exact or d.pointer_fixups or d.resources
            or ex.get("textures") or ex.get("samplers") or ex.get("linked_functions")):
        return []
    eff_inputs: dict[int, bytes] = {}
    for b in d.buffers:
        raw = inputs.get(b.index)
        if raw is None and b.exact():
            raw = b.data
        if raw is not None:
            eff_inputs[b.index] = bytes(raw)
    if sum(len(v) for v in eff_inputs.values()) > MAX_DISPATCH_BYTES:
        return []
    views_map = ex.get("views") or {}
    # Determine which bindings / buffer_ids were modified by the plain run
    written_idx: set[int] = set()
    written_bids: set[str] = set()
    for b in d.buffers:
        before = eff_inputs.get(b.index)
        after = plain_out.get(b.index)
        if before is not None and after is not None and before != after:
            written_idx.add(b.index)
            if b.buffer_id:
                written_bids.add(b.buffer_id)

    if not written_idx:
        return []

    candidates = []
    for b in d.buffers:
        if b.index in written_idx or (b.buffer_id and b.buffer_id in written_bids):
            continue
        raw = eff_inputs.get(b.index)
        if raw is None or len(raw) == 0:
            continue
        spec = _binding_outside_spec(b, len(raw), views_map)
        if spec is None:
            continue
        inside_mask, dtype, itemsize = spec
        sib_live = _sibling_live_mask(b, len(raw), d, eff_inputs, views_map)
        if sib_live.any():
            inside_mask = inside_mask | sib_live
            if bool(inside_mask.all()):
                continue
        candidates.append((b, raw, (inside_mask, dtype, itemsize)))
    if not candidates:
        return []

    if run_fn is None:
        from airlean.gpu.runner import run_on_gpu
        run_fn = run_on_gpu

    from airlean.gpu.check import replay_view
    rd = replay_view(d)[0]
    findings: list[Finding] = []

    for b, raw, (inside_mask, dtype, itemsize) in candidates:
        watch = sorted(i for i in written_idx if i != b.index)
        if not watch:
            continue
        pat_a, pat_b = sentinel_patterns(dtype, itemsize)
        raw_a = fill_outside_bytes(raw, inside_mask, pat_a)
        raw_b = fill_outside_bytes(raw, inside_mask, pat_b)
        if raw_a == raw_b:
            continue

        siblings = (
            [o for o in d.buffers if o.index != b.index and o.buffer_id == b.buffer_id and o.index in eff_inputs]
            if b.buffer_id else []
        )

        def _exec(payload: bytes, isolate: bool = False) -> bytes | None:
            run_inputs = {**eff_inputs, b.index: payload}
            if siblings:
                b_lo = int(b.offset)
                b_hi = b_lo + len(payload)
                for o in siblings:
                    o_raw = run_inputs[o.index]
                    o_lo = int(o.offset)
                    o_hi = o_lo + len(o_raw)
                    ov_lo, ov_hi = max(b_lo, o_lo), min(b_hi, o_hi)
                    if ov_lo < ov_hi:
                        merged = bytearray(o_raw)
                        merged[ov_lo - o_lo : ov_hi - o_lo] = payload[ov_lo - b_lo : ov_hi - b_lo]
                        run_inputs[o.index] = bytes(merged)
            if code is not None:
                r = run_fn(rd, code=code, inputs=run_inputs, timeout_s=timeout_s, isolate=isolate)
            else:
                r = run_fn(rd, inputs=run_inputs, timeout_s=timeout_s, isolate=isolate)
            if r.status != "ok":
                return None
            return _hash_outputs(r.buffers_out, watch)

        # A / B / A / B schedule
        a1 = _exec(raw_a, isolate=False)
        b1 = _exec(raw_b, isolate=False)
        if a1 is None or b1 is None or a1 == b1:
            continue
        a2 = _exec(raw_a, isolate=False)
        b2 = _exec(raw_b, isolate=False)
        if a2 is None or b2 is None:
            continue
        abab_stable = (a1 == a2) and (b1 == b2)
        reps = 1
        if a2 != b2 and a2 == a1 and b2 == b1:
            reps += 1
        a3 = _exec(raw_a, isolate=False)
        b3 = _exec(raw_b, isolate=False)
        if a3 is not None and b3 is not None and a3 != b3 and a3 == a1 and b3 == b1:
            reps += 1

        # Fresh isolated-process verification
        fa = _exec(raw_a, isolate=True)
        fb = _exec(raw_b, isolate=True)
        fresh = "REPRODUCED" if (fa is not None and fb is not None and fa != fb and fa == a1 and fb == b1) else "CLEAN"

        obs = {
            "inputs_exact": bool(inputs_exact),
            "differs": True,
            "reps": reps,
            "abab_stable": bool(abab_stable),
            "fresh": fresh,
            "kernel": d.kernel,
        }
        ok, text = observed.decide("non-interference", obs)
        outside_n = int((~inside_mask).sum())
        findings.append(Finding(
            kind="outside-view-read",
            tier=CONFIRMED if ok else SUSPECT,
            kernel=d.kernel,
            dispatch_origin=d.origin,
            address=f"buffer({b.index}) outside-view ({outside_n}/{len(raw)} bytes)",
            message=(
                f"non-interference: refilling {outside_n} bytes outside the input view of "
                f"buffer({b.index}) changed the output ({reps}/3, A/B/A/B stable={abab_stable}, "
                f"fresh={fresh})"
            ),
            details={
                "source": "non-interference",
                "binding": b.index,
                "outside_bytes": outside_n,
                "total_bytes": len(raw),
                "dtype": dtype,
                "reps": reps,
                "abab_stable": abab_stable,
                "fresh": fresh,
                "inputs_exact": True,
                "lean": text,
                "dispatch_key": list(d.key()),
            },
        ))
    return findings


# --------------------------------------------------------------------------- Op-level library-agnostic API

@dataclass(frozen=True)
class RecordedTensor:
    """Library-agnostic recorded tensor storage + view descriptor."""
    storage: bytes
    offset_bytes: int
    shape: tuple[int, ...]
    strides_bytes: tuple[int, ...]
    dtype: str
    itemsize: int

    def _np_dtype(self) -> np.dtype:
        dt = self.dtype.lower().replace("torch.", "").replace("mlx.core.", "")
        if dt in ("bfloat16", "bf16"):
            return np.dtype(np.uint16)
        return np.dtype(dt if dt != "bool_" else "bool")

    def is_contiguous(self) -> bool:
        if self.offset_bytes != 0:
            return False
        exp = self.itemsize
        for s, st in zip(reversed(self.shape), reversed(self.strides_bytes)):
            if s > 1 and st != exp:
                return False
            exp *= max(s, 1)
        return len(self.storage) == exp

    def logical_array(self) -> np.ndarray:
        buf = np.frombuffer(self.storage, dtype=np.uint8)
        dt = self._np_dtype()
        if not self.shape:
            return np.frombuffer(self.storage, dtype=dt, count=1, offset=self.offset_bytes).reshape(())
        # Re-interpret each element's raw bytes as dt cleanly
        raw = np.empty(self.shape + (self.itemsize,), dtype=np.uint8)
        for k in range(self.itemsize):
            elem_view = np.lib.stride_tricks.as_strided(
                buf[self.offset_bytes + k:], shape=self.shape, strides=self.strides_bytes, writeable=False,
            )
            raw[..., k] = elem_view
        return np.ascontiguousarray(raw).view(dt).reshape(self.shape)

    def has_specials(self) -> bool:
        dt = self.dtype.lower().replace("torch.", "").replace("mlx.core.", "")
        if dt in ("bfloat16", "bf16"):
            arr = self.logical_array()
            return bool(((arr & np.uint16(0x7F80)) == np.uint16(0x7F80)).any())
        a = self.logical_array()
        if a.dtype.kind in "fc":
            return bool(a.size and not np.isfinite(a).all())
        return False

    def contiguous_copy(self) -> RecordedTensor:
        arr = np.ascontiguousarray(self.logical_array())
        return RecordedTensor(
            storage=arr.tobytes(),
            offset_bytes=0,
            shape=tuple(arr.shape),
            strides_bytes=tuple(int(s) for s in arr.strides),
            dtype=self.dtype,
            itemsize=self.itemsize,
        )

    def outside_mask(self) -> np.ndarray | None:
        v = {
            "offset": self.offset_bytes,
            "shape": list(self.shape),
            "strides": list(self.strides_bytes),
            "itemsize": self.itemsize,
        }
        return view_byte_mask(len(self.storage), [v], binding_offset=0)

    def with_outside_filled(self, pat: bytes) -> RecordedTensor | None:
        mask = self.outside_mask()
        if mask is None or bool(mask.all()):
            return None
        return dataclasses.replace(self, storage=fill_outside_bytes(self.storage, mask, pat))


@dataclass
class RecordedOp:
    """Library-agnostic recorded op for (a) outside-view refill and (b) contiguous-copy replay."""
    lib: str
    op: str
    inputs: list[RecordedTensor]
    run: Callable[[list[RecordedTensor]], list[np.ndarray]]
    exact: bool = False
    kernel: str = ""
    fresh_run: Callable[[list[RecordedTensor]], list[np.ndarray]] | None = None
    out_dtypes: Sequence[str] | None = None


def _arrays_equal(
    a: list[np.ndarray],
    b: list[np.ndarray],
    out_dtypes: Sequence[str] | None = None,
) -> bool:
    if len(a) != len(b):
        return False
    for idx, (x, y) in enumerate(zip(a, b)):
        xa, yb = np.asarray(x), np.asarray(y)
        if xa.shape != yb.shape or xa.dtype != yb.dtype:
            return False
        if xa.size == 0:
            continue
        dt = ""
        if out_dtypes is not None and idx < len(out_dtypes):
            dt = str(out_dtypes[idx] or "").lower().replace("torch.", "").replace("mlx.core.", "")
        if xa.dtype.kind == "c":
            if not _arrays_equal([xa.real, xa.imag], [yb.real, yb.imag]):
                return False
        elif xa.dtype == np.uint16 and dt in ("bfloat16", "bf16"):
            a_nan = ((xa & np.uint16(0x7F80)) == np.uint16(0x7F80)) & ((xa & np.uint16(0x007F)) != np.uint16(0))
            b_nan = ((yb & np.uint16(0x7F80)) == np.uint16(0x7F80)) & ((yb & np.uint16(0x007F)) != np.uint16(0))
            both_nan = a_nan & b_nan
            if bool(((xa != yb) & ~both_nan).any()):
                return False
        elif xa.dtype.kind == "f":
            av = np.ascontiguousarray(xa).view(np.uint8).reshape(xa.size, -1)
            bv = np.ascontiguousarray(yb).view(np.uint8).reshape(yb.size, -1)
            both_nan = (np.isnan(xa) & np.isnan(yb)).reshape(-1)
            if bool(((av != bv).any(axis=1) & ~both_nan).any()):
                return False
        elif bool((xa != yb).any()):
            return False
    return True


def check_recorded_op(rec_op: RecordedOp) -> list[Finding]:
    """Run (a) outside-view non-interference and (b) contiguous-copy layout relation on a
    library-agnostic `RecordedOp`. Confirmation is decided by Lean `verdictcheck`."""
    findings: list[Finding] = []
    kern = rec_op.kernel or f"{rec_op.lib}.{rec_op.op}"
    out_dtypes = getattr(rec_op, "out_dtypes", None)

    # (a) Outside-view non-interference (holds for EVERY deterministic op, exact or round)
    ins_a, ins_b = [], []
    changed_any = False
    for t in rec_op.inputs:
        pa, pb = sentinel_patterns(t.dtype, t.itemsize)
        ta = t.with_outside_filled(pa)
        tb = t.with_outside_filled(pb)
        if ta is not None and tb is not None and ta.storage != tb.storage:
            ins_a.append(ta)
            ins_b.append(tb)
            changed_any = True
        else:
            ins_a.append(t)
            ins_b.append(t)

    if changed_any:
        a1, b1 = rec_op.run(ins_a), rec_op.run(ins_b)
        if not _arrays_equal(a1, b1, out_dtypes):
            a2, b2 = rec_op.run(ins_a), rec_op.run(ins_b)
            abab_stable = _arrays_equal(a1, a2, out_dtypes) and _arrays_equal(b1, b2, out_dtypes)
            reps = 1
            if (not _arrays_equal(a2, b2, out_dtypes) and _arrays_equal(a2, a1, out_dtypes)
                    and _arrays_equal(b2, b1, out_dtypes)):
                reps += 1
            a3, b3 = rec_op.run(ins_a), rec_op.run(ins_b)
            if (not _arrays_equal(a3, b3, out_dtypes) and _arrays_equal(a3, a1, out_dtypes)
                    and _arrays_equal(b3, b1, out_dtypes)):
                reps += 1
            if rec_op.fresh_run is None:
                fresh = "SKIPPED"
            else:
                fa, fb = rec_op.fresh_run(ins_a), rec_op.fresh_run(ins_b)
                fresh = ("REPRODUCED"
                         if (not _arrays_equal(fa, fb, out_dtypes) and _arrays_equal(fa, a1, out_dtypes)
                             and _arrays_equal(fb, b1, out_dtypes))
                         else "CLEAN")
            obs = {
                "inputs_exact": True,
                "differs": True,
                "reps": reps,
                "abab_stable": bool(abab_stable),
                "fresh": fresh,
                "kernel": kern,
            }
            ok, text = observed.decide("non-interference", obs)
            findings.append(Finding(
                kind="outside-view-read",
                tier=CONFIRMED if ok else SUSPECT,
                kernel=kern,
                message=(f"non-interference ({rec_op.lib}.{rec_op.op}): refilling bytes outside "
                         f"the input view changed the output ({reps}/3, A/B/A/B stable={abab_stable}, fresh={fresh})"),
                details={"source": "non-interference", "op": rec_op.op, "lib": rec_op.lib,
                         "inputs_exact": True, "reps": reps, "abab_stable": abab_stable, "fresh": fresh,
                         "lean": text},
            ))

    # (b) Contiguous-copy layout relation (exact ops only; float rounding ops are never confirmed here)
    if any(not t.is_contiguous() for t in rec_op.inputs):
        contig = [t.contiguous_copy() for t in rec_op.inputs]
        specials = any(t.has_specials() for t in rec_op.inputs)
        o1, c1 = rec_op.run(rec_op.inputs), rec_op.run(contig)
        if not _arrays_equal(o1, c1, out_dtypes):
            o2, c2 = rec_op.run(rec_op.inputs), rec_op.run(contig)
            abab_stable = _arrays_equal(o1, o2, out_dtypes) and _arrays_equal(c1, c2, out_dtypes)
            reps = 1
            if (not _arrays_equal(o2, c2, out_dtypes) and _arrays_equal(o2, o1, out_dtypes)
                    and _arrays_equal(c2, c1, out_dtypes)):
                reps += 1
            o3, c3 = rec_op.run(rec_op.inputs), rec_op.run(contig)
            if (not _arrays_equal(o3, c3, out_dtypes) and _arrays_equal(o3, o1, out_dtypes)
                    and _arrays_equal(c3, c1, out_dtypes)):
                reps += 1
            if rec_op.fresh_run is None:
                fresh = "SKIPPED"
            else:
                fo, fc = rec_op.fresh_run(rec_op.inputs), rec_op.fresh_run(contig)
                fresh = ("REPRODUCED"
                         if (not _arrays_equal(fo, fc, out_dtypes) and _arrays_equal(fo, o1, out_dtypes)
                             and _arrays_equal(fc, c1, out_dtypes))
                         else "CLEAN")
            obs = {
                "exact_op": bool(rec_op.exact),
                "specials": bool(specials),
                "differs": True,
                "reps": reps,
                "abab_stable": bool(abab_stable),
                "fresh": fresh,
                "kernel": kern,
            }
            ok, text = observed.decide("layout-replay", obs)
            findings.append(Finding(
                kind="layout-mismatch",
                tier=CONFIRMED if ok else SUSPECT,
                kernel=kern,
                message=(f"layout relation ({rec_op.lib}.{rec_op.op}): non-contiguous input differs "
                         f"from contiguous copy ({reps}/3, exact={rec_op.exact}, A/B/A/B stable={abab_stable}, "
                         f"fresh={fresh})"),
                details={"source": "layout-replay", "op": rec_op.op, "lib": rec_op.lib,
                         "exact_op": rec_op.exact, "specials": specials,
                         "reps": reps, "abab_stable": abab_stable, "fresh": fresh, "lean": text},
            ))

    return findings
