"""Type layout (sizes, alignments, struct offsets) for AIR's datalayout, plus byte
encoding/decoding of runtime values.

Runtime value representation (see machine.py for the full picture):
  * iN         -> Python int in [0, 2**N)  (unsigned, masked)
  * float/half/bfloat/double -> Python float holding exactly a value of that format.
                  NaNs read from memory keep their bit pattern in a NaNBits subclass, except
                  the canonical NaN (either sign): it reads as a plain float NaN, as an
                  arithmetic result is held, so its bits stay APPROX (fp.arith_nan).
  * pointers   -> Python int "fake address": (alloc_uid << 40) + (1 << 39) + offset
  * vectors / arrays / structs -> tuple of element values
"""
from __future__ import annotations

import struct

from air_ref.ast import (
    ArrType,
    FloatType,
    FuncType,
    IntType,
    NamedTypeRef,
    PtrType,
    StructType,
    Unsupported,
    VecType,
    VoidType,
)

PTR_SIZE = 8


class NaNBits(float):
    """A NaN that remembers its exact bit pattern (so load/store round-trips are bit-exact)."""
    __slots__ = ("bits",)

    def __new__(cls, bits: int):
        o = float.__new__(cls, float("nan"))
        o.bits = bits
        return o


# --------------------------------------------------------------------------- layout

class Layout:
    """Computes sizes / alignment for one Module (named struct types resolved lazily)."""

    def __init__(self, module):
        self.module = module
        # ABI alignments in bytes by bit width, from the datalayout (AIR's own list as default)
        self.int_align = {1: 1, 8: 1, 16: 2, 32: 4, 64: 8}
        self.vec_align = {16: 2, 24: 4, 32: 4, 48: 8, 64: 8, 96: 16, 128: 16, 192: 32,
                          256: 32, 512: 64, 1024: 128}
        dl = getattr(module, "datalayout", "") or ""
        for part in dl.split("-"):
            if part[:1] in ("i", "v") and ":" in part:
                try:
                    bits, abi = part[1:].split(":")[:2]
                    (self.int_align if part[0] == "i" else self.vec_align)[int(bits)] = \
                        max(1, int(abi) // 8)
                except ValueError:
                    pass
        self._cache = {}

    def resolve(self, t):
        if isinstance(t, NamedTypeRef):
            return self.module.types[t.name]
        return t

    def info(self, t):
        """(store_size, abi_align, alloc_size) of a type."""
        key = t
        r = self._cache.get(key)
        if r is not None:
            return r
        t = self.resolve(t)
        if isinstance(t, IntType):
            # LLVM 14 DataLayout::getAlignment: the listed width, else the smallest listed
            # larger one, else the largest listed one (i128 -> i64's 8 bytes)
            n = (t.bits + 7) // 8
            ws = [b for b in self.int_align if b >= t.bits]
            a = self.int_align[min(ws) if ws else max(self.int_align)]
            r = (n, a, ((n + a - 1) // a) * a)
        elif isinstance(t, FloatType):
            n = t.bits // 8
            r = (n, n, n)
        elif isinstance(t, PtrType) or isinstance(t, FuncType):
            r = (PTR_SIZE, PTR_SIZE, PTR_SIZE)
        elif isinstance(t, VecType):
            et = self.resolve(t.elem)
            if isinstance(et, IntType) and et.bits == 1:
                bits = t.n
                n = (bits + 7) // 8
            else:
                es = self.info(et)[0]
                n = es * t.n
                bits = n * 8
            a = self.vec_align.get(bits)
            if a is None:
                # LLVM 14: natural alignment, the store size rounded up to a power of two
                a = 1 << (n - 1).bit_length()
            r = (n, a, ((n + a - 1) // a) * a)
        elif isinstance(t, ArrType):
            s, a, al = self.info(t.elem)
            r = (al * t.n, a, al * t.n)
        elif isinstance(t, StructType):
            if t.opaque:
                raise Unsupported(f"layout of opaque struct {t.name}")
            off = 0
            maxa = 1
            for f in t.fields:
                s, a, al = self.info(f)
                if t.packed:
                    a = 1
                off = (off + a - 1) // a * a
                off += al
                maxa = max(maxa, a)
            size = (off + maxa - 1) // maxa * maxa
            r = (size, maxa, size)
        elif isinstance(t, VoidType):
            r = (0, 1, 0)
        else:
            raise Unsupported(f"layout of type {t}")
        self._cache[key] = r
        return r

    def size(self, t):
        return self.info(t)[0]

    def alloc_size(self, t):
        return self.info(t)[2]

    def align(self, t):
        return self.info(t)[1]

    def field_offsets(self, t):
        t = self.resolve(t)
        key = ("fo", t)
        r = self._cache.get(key)
        if r is not None:
            return r
        offs = []
        off = 0
        if isinstance(t, StructType):
            for f in t.fields:
                s, a, al = self.info(f)
                if t.packed:
                    a = 1
                off = (off + a - 1) // a * a
                offs.append(off)
                off += al
        elif isinstance(t, ArrType):
            al = self.alloc_size(t.elem)
            offs = [i * al for i in range(t.n)]
        elif isinstance(t, VecType):
            et = self.resolve(t.elem)
            if isinstance(et, IntType) and et.bits == 1:
                raise Unsupported(f"field_offsets of bit-packed <{t.n} x i1> vector")
            es = self.size(t.elem)
            offs = [i * es for i in range(t.n)]
        r = tuple(offs)
        self._cache[key] = r
        return r


# --------------------------------------------------------------------------- scalar codecs

_S_F32 = struct.Struct("<f")
_S_F64 = struct.Struct("<d")
_S_I32 = struct.Struct("<I")
_S_I64 = struct.Struct("<Q")
_S_E = struct.Struct("<e")
_S_H = struct.Struct("<H")


_NAN = float("nan")


def f32_from_bits(b: int) -> float:
    if (b & 0x7F800000) == 0x7F800000 and (b & 0x7FFFFF):
        if (b & 0x7FFFFF) == 0x400000:      # canonical NaN: maybe an arithmetic result
            return -_NAN if b >> 31 else _NAN
        return NaNBits(b)
    return _S_F32.unpack(_S_I32.pack(b))[0]


def f32_bits(v: float) -> int:
    if v != v and type(v) is NaNBits:
        return v.bits & 0xFFFFFFFF
    return _S_I32.unpack(_S_F32.pack(v))[0]


def f16_from_bits(b: int) -> float:
    if (b & 0x7C00) == 0x7C00 and (b & 0x3FF):
        if (b & 0x3FF) == 0x200:
            return -_NAN if b >> 15 else _NAN
        return NaNBits(b)
    return _S_E.unpack(_S_H.pack(b))[0]


def f16_bits(v: float) -> int:
    if v != v:
        if type(v) is NaNBits:
            return v.bits & 0xFFFF
        sign = 0x8000 if _S_I64.unpack(_S_F64.pack(v))[0] >> 63 else 0
        return sign | 0x7E00
    return _S_H.unpack(_S_E.pack(v))[0]


def bf16_from_bits(b: int) -> float:
    if (b & 0x7F80) == 0x7F80 and (b & 0x7F):
        if (b & 0x7F) == 0x40:
            return -_NAN if b >> 15 else _NAN
        return NaNBits(b)
    return _S_F32.unpack(_S_I32.pack(b << 16))[0]


def bf16_bits(v: float) -> int:
    if v != v:
        if type(v) is NaNBits:
            return v.bits & 0xFFFF
        return (_S_I32.unpack(_S_F32.pack(v))[0] >> 16) | 0x40
    return _S_I32.unpack(_S_F32.pack(v))[0] >> 16


def f64_from_bits(b: int) -> float:
    if (b >> 52 & 0x7FF) == 0x7FF and (b & ((1 << 52) - 1)):
        return NaNBits(b)
    return _S_F64.unpack(_S_I64.pack(b))[0]


def f64_bits(v: float) -> int:
    if v != v and type(v) is NaNBits:
        return v.bits
    return _S_I64.unpack(_S_F64.pack(v))[0]


FLOAT_FROM_BITS = {"float": f32_from_bits, "half": f16_from_bits, "bfloat": bf16_from_bits,
                   "double": f64_from_bits}
FLOAT_TO_BITS = {"float": f32_bits, "half": f16_bits, "bfloat": bf16_bits, "double": f64_bits}


def zero_value(layout: Layout, t):
    t = layout.resolve(t)
    if isinstance(t, IntType) or isinstance(t, PtrType):
        return 0
    if isinstance(t, FloatType):
        return 0.0
    if isinstance(t, VecType) or isinstance(t, ArrType):
        z = zero_value(layout, t.elem)
        return tuple([z] * t.n)
    if isinstance(t, StructType):
        return tuple(zero_value(layout, f) for f in t.fields)
    if isinstance(t, VoidType):
        return None
    raise Unsupported(f"zero value of {t}")


class Codec:
    """Encodes / decodes a value of type `t` to / from bytes. Compiled once per type."""

    def __init__(self, layout: Layout, t):
        self.t = t = layout.resolve(t)
        self.size = layout.size(t)
        self.layout = layout
        self.leaves = []        # list of (offset, kind, nbytes) for every scalar leaf
        self.states = {}        # byte states of a vector load -> its Bad elements (_bad_runs)
        self.kind = None
        self._flatten(t, 0)
        if isinstance(t, IntType):
            self.kind = "int"
        elif isinstance(t, FloatType):
            self.kind = t.kind
        elif isinstance(t, PtrType):
            self.kind = "ptr"
        elif isinstance(t, VecType):
            self.kind = "vec"
        else:
            self.kind = "agg"
        self.nleaves = len(self.leaves)

    def _flatten(self, t, off):
        t = self.layout.resolve(t)
        if isinstance(t, IntType):
            if t.bits == 1:
                self.leaves.append((off, "i1", 1))
            elif t.bits % 8:
                # not a whole number of bytes: the kind is the width, decode keeps N bits
                self.leaves.append((off, t.bits, self.layout.size(t)))
            else:
                self.leaves.append((off, "int", self.layout.size(t)))
        elif isinstance(t, FloatType):
            self.leaves.append((off, t.kind, t.bits // 8))
        elif isinstance(t, PtrType):
            self.leaves.append((off, "ptr", PTR_SIZE))
        elif isinstance(t, (VecType, ArrType, StructType)):
            et = None
            if isinstance(t, VecType):
                et = self.layout.resolve(t.elem)
                if isinstance(et, IntType) and et.bits == 1:
                    for i in range(t.n):
                        self.leaves.append((off + i // 8, ("bit", i % 8), 1))
                    return
            for fo, ft in zip(self.layout.field_offsets(t),
                              (t.fields if isinstance(t, StructType) else [t.elem] * t.n)):
                self._flatten(ft, off + fo)
        else:
            raise Unsupported(f"memory codec for {t}")

    # leaf-level helpers ----------------------------------------------------
    @staticmethod
    def dec_leaf(kind, n, data, o):
        if kind == "int":
            return int.from_bytes(data[o:o + n], "little")
        if kind == "i1":
            return data[o] & 1
        if kind == "ptr":
            return int.from_bytes(data[o:o + 8], "little")
        if kind == "float":
            return f32_from_bits(int.from_bytes(data[o:o + 4], "little"))
        if kind == "half":
            return f16_from_bits(int.from_bytes(data[o:o + 2], "little"))
        if kind == "bfloat":
            return bf16_from_bits(int.from_bytes(data[o:o + 2], "little"))
        if kind == "double":
            return f64_from_bits(int.from_bytes(data[o:o + 8], "little"))
        if kind.__class__ is int:
            return int.from_bytes(data[o:o + n], "little") & ((1 << kind) - 1)
        if kind.__class__ is tuple and kind[0] == "bit":
            return (data[o] >> kind[1]) & 1
        raise Unsupported(kind)

    @staticmethod
    def enc_leaf(kind, n, v, data, o):
        if kind == "int" or kind == "ptr" or kind.__class__ is int:
            data[o:o + n] = (v & ((1 << (8 * n)) - 1)).to_bytes(n, "little")
        elif kind == "i1":
            data[o] = v & 1
        elif kind.__class__ is tuple and kind[0] == "bit":
            bit = kind[1]
            data[o] = (data[o] & ~(1 << bit)) | ((v & 1) << bit)
        elif kind == "float":
            data[o:o + 4] = f32_bits(v).to_bytes(4, "little")
        elif kind == "half":
            data[o:o + 2] = f16_bits(v).to_bytes(2, "little")
        elif kind == "bfloat":
            data[o:o + 2] = bf16_bits(v).to_bytes(2, "little")
        elif kind == "double":
            data[o:o + 8] = f64_bits(v).to_bytes(8, "little")
        else:
            raise Unsupported(kind)

    def flat_values(self, v):
        """Flatten a structured value into leaf order."""
        if self.kind in ("vec", "agg"):
            out = []
            self._flat(self.t, v, out)
            return out
        return [v]

    def _flat(self, t, v, out):
        t = self.layout.resolve(t)
        if isinstance(t, (VecType, ArrType)):
            for e in v:
                self._flat(t.elem, e, out)
        elif isinstance(t, StructType):
            for ft, e in zip(t.fields, v):
                self._flat(ft, e, out)
        else:
            out.append(v)

    def unflatten(self, leaves):
        it = iter(leaves)
        return self._unflat(self.t, it)

    def _unflat(self, t, it):
        t = self.layout.resolve(t)
        if isinstance(t, (VecType, ArrType)):
            return tuple(self._unflat(t.elem, it) for _ in range(t.n))
        if isinstance(t, StructType):
            return tuple(self._unflat(f, it) for f in t.fields)
        return next(it)

    def decode(self, data, o):
        if self.kind in ("vec", "agg"):
            return self.unflatten([self.dec_leaf(k, n, data, o + lo) for lo, k, n in self.leaves])
        lo, k, n = self.leaves[0]
        return self.dec_leaf(k, n, data, o)

    def encode(self, v, data, o):
        if self.kind in ("vec", "agg"):
            for (lo, k, n), x in zip(self.leaves, self.flat_values(v)):
                self.enc_leaf(k, n, x, data, o + lo)
        else:
            lo, k, n = self.leaves[0]
            self.enc_leaf(k, n, v, data, o)
