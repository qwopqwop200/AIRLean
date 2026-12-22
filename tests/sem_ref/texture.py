"""Textures in the interpreter: pixel formats, the read / write conversions
as the GPU does them, and the air.*_texture_* intrinsics.

Model (docs/apple-gpu.md 8):
* A texture argument is a handle (TEX_BASE + i) to a Texture made from the recorded
  `textures` entry of its index: type, pixel format, size, mip levels, array length.
* Contents are known only for a 2D texture made from a buffer that the launch also binds as a
  buffer argument (`buffer`, `buffer_offset`, `bytes_per_row`): its texels are those bytes,
  row-linear. Reads of any other texture are tainted (the recorder does not copy texture
  contents). A buffer-backed texture whose span cannot be placed in a bound buffer has every
  view of that buffer tainted when it is writable, as its writes change bytes the interpreter
  cannot follow.
* read / write convert exactly as MEASURED on M4 for every format in FORMATS (bit-exact over all
  8- and 16-bit texel values and all half inputs, tests/sem/test_sem_texture_hw.py): unorm / snorm
  read c / max (snorm at least -1) rounded to the shader type; written NaN -> 0, clamped, x * max
  rounded half to even exactly; 8/16-bit integers saturate; float32 -> R16Float rounds toward
  zero (finite overflow -> 65504, NaN -> 0x7e00); half <-> float32 drop NaN payloads (0x7fc00000,
  0x7e00); same-width floats keep their bits.
* A read of a texel that this launch wrote (through the texture or a plain store) is tainted:
  without texture fences and barriers which write a read sees depends on the schedule.
* Out of range (coordinate, mip level, array slice): MSL 2.2 defines it (writes are ignored, reads
  return 0 with alpha 0 or 1, MEASURED), so it is a SUSPECT oob-read / oob-write, the read value
  tainted. A write at a tainted coordinate taints the whole texture.
* sample() and gather(): filtering is not modelled; the value is APPROX (tainted), never exact.
"""
from __future__ import annotations

import math

from air_ref.ast import FloatType, Unsupported, VecType, VoidType

from airlean.dispatch import DEFINITE, SUSPECT
from airlean.lean.findtext import texture_oob

from . import fp
from .layout import f16_bits, f16_from_bits, f32_bits, f32_from_bits, zero_value
from .state import APPROX, first_bad, is_tainted

TEX_BASE = 1 << 60       # texture handles: never an interpreter address (state.PTR_SHIFT)

# MTLPixelFormat -> (channels, kind, bits per channel)
FORMATS = {}
for _n, _base in ((1, 0), (2, 20), (4, 60)):
    FORMATS.update({10 + _base: (_n, "unorm", 8), 12 + _base: (_n, "snorm", 8),
                    13 + _base: (_n, "uint", 8), 14 + _base: (_n, "sint", 8)})
for _n, _base in ((1, 20), (2, 60), (4, 110)):
    FORMATS.update({_base: (_n, "unorm", 16), _base + 2: (_n, "snorm", 16),
                    _base + 3: (_n, "uint", 16), _base + 4: (_n, "sint", 16),
                    _base + 5: (_n, "float", 16)})
for _n, _base in ((1, 53), (2, 103), (4, 123)):
    FORMATS.update({_base: (_n, "uint", 32), _base + 1: (_n, "sint", 32), _base + 2: (_n, "float", 32)})
# macOS BGRA, sRGB, and depth formats (matching Check/Texture.lean)
FORMATS.update({
    11: (1, "unorm", 8),    # R8Unorm_sRGB
    31: (2, "unorm", 8),    # RG8Unorm_sRGB
    71: (4, "unorm", 8),    # RGBA8Unorm_sRGB
    80: (4, "unorm", 8),    # BGRA8Unorm
    81: (4, "unorm", 8),    # BGRA8Unorm_sRGB
    250: (1, "unorm", 16),  # Depth16Unorm
    252: (1, "float", 32),  # Depth32Float
})
_BGRA_FMTS = frozenset((80, 81))
_SRGB_FMTS = frozenset((11, 31, 71, 81))

# AIR texture type -> (MTLTextureType, coordinate dimensions, arrayed)
TYPES = {"1d": (0, 1, False), "1d_array": (1, 1, True), "2d": (2, 2, False),
         "2d_array": (3, 2, True), "2d_ms": (4, 2, False), "cube": (5, 2, True),
         "cube_array": (6, 2, True), "3d": (7, 3, False), "2d_ms_array": (8, 2, True),
         "buffer_1d": (9, 1, False)}
# shader element type of the intrinsic name -> register kind
ELEMS = {("", "v4f32"): "float", ("", "f32"): "float",
         ("", "v4f16"): "half", ("", "f16"): "half",
         ("u", "v4i32"): "uint", ("s", "v4i32"): "int"}
_TEX_ATOMIC_OPS = {
    "atomic_load_explicit": "load",
    "atomic_store_explicit": "store",
    "atomic_exchange_explicit": "xchg",
    "atomic_fetch_add_explicit": "add",
    "atomic_fetch_sub_explicit": "sub",
    "atomic_fetch_and_explicit": "and",
    "atomic_fetch_or_explicit": "or",
    "atomic_fetch_xor_explicit": "xor",
    "atomic_fetch_min_explicit": "min",
    "atomic_min_explicit": "min",
    "atomic_fetch_max_explicit": "max",
    "atomic_max_explicit": "max",
}
COMPATIBLE = {"unorm": ("float", "half"), "snorm": ("float", "half"), "float": ("float", "half"),
              "uint": ("uint",), "sint": ("int",)}
_ROUND = {"float": fp.r32, "half": fp.r16}
_QNAN32 = f32_from_bits(0x7FC00000)


# =========================================================================== conversions

def decode(fmt: int, raw: bytes, kind: str) -> list:
    """The 4 register values a read of texel bytes `raw` returns for shader type `kind`."""
    n, k, bits = FORMATS[fmt]
    w = bits // 8
    out = [0.0, 0.0, 0.0, 1.0] if kind in ("float", "half") else [0, 0, 0, 1]
    bgra = fmt in _BGRA_FMTS and k == "unorm"
    for i in range(n):
        ci = 2 if (bgra and i == 0) else (0 if (bgra and i == 2) else i)
        c = int.from_bytes(raw[ci * w:(ci + 1) * w], "little")
        if k == "unorm":
            out[i] = _ROUND[kind](c / ((1 << bits) - 1))
        elif k == "snorm":
            s = c - (1 << bits) if c >> (bits - 1) else c
            out[i] = _ROUND[kind](max(s / ((1 << (bits - 1)) - 1), -1.0))
        elif k == "float":
            x = (f16_from_bits if bits == 16 else f32_from_bits)(c)
            if bits == 16 and kind == "float" and x != x:
                x = _QNAN32
            elif bits == 32 and kind == "half":
                x = fp.r16(x)
            out[i] = x
        elif k == "sint" and c >> (bits - 1):
            out[i] = (c - (1 << bits)) & 0xFFFFFFFF
        else:
            out[i] = c
    return out


def _f16_rtz(x: float) -> int:
    """float32 -> half bits as a texture write rounds: toward zero, finite overflow to the
    largest half, NaN to 0x7e00."""
    if x != x:
        return 0x7E00
    if math.isinf(x):
        return 0xFC00 if x < 0 else 0x7C00
    if abs(x) >= 65504.0:
        return 0xFBFF if x < 0 else 0x7BFF
    b = f16_bits(fp.r16(x))
    return b - 1 if abs(f16_from_bits(b)) > abs(x) else b


def encode(fmt: int, vals, kind: str) -> bytes | None:
    """The texel bytes a write of register values `vals` (shader type `kind`) stores, or None for
    sRGB formats (nonlinear transfer function not modelled)."""
    if fmt in _SRGB_FMTS:
        return None
    n, k, bits = FORMATS[fmt]
    out = bytearray()
    ordered = (vals[2], vals[1], vals[0], vals[3]) if (fmt in _BGRA_FMTS and k == "unorm" and len(vals) >= 4) else vals[:n]
    for v in ordered[:n]:
        if k in ("unorm", "snorm"):
            top = (1 << bits) - 1 if k == "unorm" else (1 << (bits - 1)) - 1
            x = 0.0 if v != v else min(max(v, 0.0 if k == "unorm" else -1.0), 1.0)
            c = round(x * top) & ((1 << bits) - 1)       # exact product, ties to even
        elif k == "float" and bits == 16:
            c = f16_bits(v) if kind == "half" else _f16_rtz(v)
        elif k == "float":
            c = 0x7FC00000 if (kind == "half" and v != v) else f32_bits(v)
        elif bits == 32:
            c = v
        elif k == "uint":
            c = min(v, (1 << bits) - 1)
        else:
            s = v - (1 << 32) if v >> 31 else v
            c = min(max(s, -(1 << (bits - 1))), (1 << (bits - 1)) - 1) & ((1 << bits) - 1)
        out += c.to_bytes(bits // 8, "little")
    return bytes(out)


# =========================================================================== texture objects

class Texture:
    __slots__ = ("idx", "name", "e", "fmt", "type", "size", "mips", "slices", "samples", "bpp", "back",
                 "snap", "written", "dirty")

    def __init__(self, idx, name, e):
        self.idx, self.name, self.e = idx, name, e   # e: the recorded entry, None if unbound
        e = e or {}
        self.fmt = e.get("pixel_format")
        self.type = e.get("type")
        self.size = (e.get("width", 0), e.get("height", 0), e.get("depth", 0))
        self.mips = e.get("mipmap_levels", 1)
        self.slices = e.get("array_length", 1)
        self.samples = e.get("sample_count", 1)
        self.bpp = FORMATS[self.fmt][0] * FORMATS[self.fmt][2] // 8 if self.fmt in FORMATS else 0
        self.back = None        # (Alloc, store offset of texel (0, 0), bytes per row)
        self.snap = b""         # the backing bytes at launch start
        self.written = set()    # texels written in this launch
        self.dirty = False      # a write may have landed anywhere: every read is tainted

    def extent(self, lod):
        return tuple(max(1, s >> lod) for s in self.size)

    def texel_bytes(self, M, x, y):
        a, o0, bpr = self.back
        o = o0 + y * bpr + x * self.bpp
        if a.sparse is not None:
            M.touch(a.sparse, o, o + self.bpp)
        return a, o

    def read(self, M, pos, kind):
        """(values, shadow) of the in-range texel pos = (x, y, slice, lod)."""
        if self.back is None:
            return decode(self.fmt, bytes(self.bpp), kind), 1
        a, o = self.texel_bytes(M, pos[0], pos[1])
        raw = bytes(a.data[o:o + self.bpp])
        r = o - self.back[1]
        exact = not self.dirty and pos not in self.written and raw == self.snap[r:r + self.bpp] \
            and a.state[o:o + self.bpp] == b"\1" * self.bpp and self.fmt not in _SRGB_FMTS
        if not exact:
            M.read_tainted = True       # as a load of tainted bytes: arms the multi-fill net
        return decode(self.fmt, raw, kind), 0 if exact else 1

    def write(self, M, pos, raw):
        self.written.add(pos)
        if self.back is not None:
            a, o = self.texel_bytes(M, pos[0], pos[1])
            a.data[o:o + self.bpp] = raw
            M._write_leaf_state(a, o, self.bpp, 1)   # tainted for plain loads (no ordering)

    def taint_all(self, M):
        self.dirty = True
        if self.back is not None:
            a, o0, _ = self.back
            M._taint_bytes(a, o0 - a.sbase, o0 - a.sbase + len(self.snap))


def of_handle(M, v):
    """The Texture of handle value v, or None when v is not a texture handle."""
    k = v - TEX_BASE if v.__class__ is int else -1
    return M.textures[k] if 0 <= k < len(M.textures) else None


def setup(M, ka, d) -> int:
    """The handle of texture argument `ka` of dispatch `d` (Machine._setup_args, after the
    buffers are bound)."""
    idx = ka.location_index
    e = next((t for t in (d.extra or {}).get("textures") or () if t.get("index") == idx), None)
    tex = Texture(idx, f"texture({idx}) '{ka.name}'", e)
    M.textures.append(tex)
    if e is not None and e.get("buffer"):
        _place(M, tex, e, ka.access in ("write", "read_write"))
    return TEX_BASE + len(M.textures) - 1


def _place(M, tex, e, writable):
    """Back `tex` by the bound buffer it was made from, or taint that buffer if it is writable
    and cannot be placed."""
    bid = e["buffer"]
    views = [(a, b) for a, b, _ in M.buffer_views.values() if b.buffer_id == bid]
    w, h, _ = tex.size
    bpr, off = e.get("bytes_per_row"), e.get("buffer_offset")
    if tex.type == 2 and tex.mips == 1 and tex.bpp and bpr and off is not None and h:
        span = (h - 1) * bpr + w * tex.bpp
        for a, b in views:
            ptr = next(M.arg_values[k.index][0] for k in M.kinfo.args
                       if k.kind == "buffer" and k.location_index == b.index)
            o = ptr - a.base + off - b.offset
            if 0 <= o and o + span <= a.size:
                o += a.sbase
                if a.sparse is not None:
                    M.touch(a.sparse, o, o + span)
                tex.back, tex.snap = (a, o, bpr), bytes(a.data[o:o + span])
                if writable:
                    for va, _vb, wf in M.buffer_views.values():
                        if va.data is a.data:
                            wf[0] = True
                            if M.opt.races and va.space == 1:
                                va.trk_r = True
                return
    if writable:
        for a in M.allocs:
            if a.kind == "buffer" and a.store_id == bid:
                M._taint_bytes(a, 0, a.size)
                for va, _vb, wf in M.buffer_views.values():
                    if va.data is a.data:
                        wf[0] = True
                        if M.opt.races and va.space == 1:
                            va.trk_r = True
        M.res.notes.append(f"{tex.name} writes buffer {bid}, which the interpreter cannot place: "
                           f"that buffer is tainted")


# =========================================================================== intrinsics

def _texture(M, v, s, line, op):
    k = v - TEX_BASE if isinstance(v, int) else -1
    if s or not 0 <= k < len(M.textures):
        M.stop_unsupported(f"{op} of a texture the interpreter cannot identify (line {line})")
    tex = M.textures[k]
    if tex.e is None or "type" not in tex.e:
        # unbound, or bound through a Metal 4 argument table (only the index is recorded)
        M.stop_unsupported(f"{op} of {tex.name}, which is not bound or not recorded (line {line})")
    return tex


def _split_tex_name(head: str):
    if "_texture_" in head:
        op, _, tname = head.partition("_texture_")
        return op, tname, False
    if "_depth_" in head:
        op, _, tname = head.partition("_depth_")
        return op, tname, True
    return head, "", False


def _arg_layout(op, tname, nargs, is_depth=False):
    """Argument positions (coord, slice, offset, lod, value) of a read / write, or None."""
    _, _, arrayed = TYPES[tname]
    if is_depth and op == "read":
        i = 3
        pos = {"coord": i}
        i += 1
        if arrayed:
            pos["slice"] = i
            i += 1
        if tname in ("2d", "2d_array"):
            pos["offset"] = i
            i += 1
        if not tname.startswith("2d_ms"):
            pos["lod"] = i
            i += 1
        return pos if i + 1 == nargs else None
    i = 2 if op == "read" else 1
    pos = {"coord": i}
    i += 1
    if arrayed:
        pos["slice"] = i
        i += 1
    if op == "read" and tname in ("2d", "2d_array", "3d"):
        pos["offset"] = i
        i += 1
    if op == "write":
        pos["value"] = i
        i += 1
    if tname != "buffer_1d" and not tname.startswith("2d_ms"):
        pos["lod"] = i
        i += 1
    return pos if i + 1 == nargs else None


def _atomic_arg_layout(aop, tname, nargs):
    _, _, arrayed = TYPES[tname]
    has_off = tname in ("2d", "2d_array", "3d")
    if aop == "store":
        pos = {"value": 1, "coord": 2}
        i = 3
        if arrayed:
            pos["slice"] = i
            i += 1
        if has_off:
            pos["offset"] = i
            i += 1
        return pos if i + 2 == nargs else None
    pos = {"coord": 1}
    i = 2
    if arrayed:
        pos["slice"] = i
        i += 1
    if has_off:
        pos["offset"] = i
        i += 1
    if aop != "load":
        pos["value"] = i
        i += 1
    return pos if i + 2 == nargs else None


def _s32(x: int) -> int:
    x &= 0xFFFFFFFF
    return x - 0x100000000 if x >= 0x80000000 else x


def _apply_offset(coord, off):
    if off is None:
        return coord, False
    shifted = tuple(c + _s32(o) for c, o in zip(coord, off))
    if any(c < 0 for c in shifted):
        return coord, True
    return shifted, False


def _report_tex_race(M, fr, tex, write, other_write, coord, sl, lod, other_wit, other_line, line, exact=False):
    a_op = "write" if write else "read"
    b_op = "write" if other_write else "read"
    msg = (f"unsynchronized texture {a_op} racing with {b_op} (line {other_line}) on {tex.name} at "
           f"coord {tuple(coord)}, mip {lod}, slice {sl} without threadgroup_barrier(mem_texture)")
    M.add_finding("race", DEFINITE if exact else SUSPECT, line, msg, th=fr.th.wit, other=other_wit,
                  address=tex.name, rule="race-texture",
                  details={"texture": tex.idx, "coord": list(coord), "lod": lod, "slice": sl,
                           "other_line": other_line, "texture_race": True})


def _tex_rmw_lane(aop: str, signed: bool, o: int, v: int) -> int:
    o &= 0xFFFFFFFF
    v &= 0xFFFFFFFF
    if aop == "xchg":
        return v
    if aop == "add":
        return (o + v) & 0xFFFFFFFF
    if aop == "sub":
        return (o - v) & 0xFFFFFFFF
    if aop == "and":
        return o & v
    if aop == "or":
        return o | v
    if aop == "xor":
        return o ^ v
    if aop == "min":
        return (o if _s32(o) <= _s32(v) else v) if signed else (o if o <= v else v)
    if aop == "max":
        return (o if _s32(o) >= _s32(v) else v) if signed else (o if o >= v else v)
    raise Unsupported(f"texture atomic {aop}")


def make(C, ins, name, d):
    """Closure for an air.*texture* / air.*depth* intrinsic, or None (unsupported)."""
    head, *quals = name.split(".")[1:]
    op, tname, is_depth = _split_tex_name(head)
    M, line = C.M, ins.line
    if name == "air.get_read_sampler":
        def f(fr):
            fr.R[d], fr.S[d] = 0, 0
        return f
    if op == "fence" and tname in TYPES:
        return lambda fr: None
    if op in ("sample", "gather", "sample_compare", "gather_compare") and tname in TYPES:
        return _sample(C, ins, d, is_depth=is_depth, op=op)
    if tname not in TYPES:
        return None
    t = C.reg(ins.args[0])
    if op == "is_null":
        def f(fr):
            k = fr.R[t] - TEX_BASE if isinstance(fr.R[t], int) else -1
            if fr.S[t] or not 0 <= k < len(M.textures):
                M.stop_unsupported(f"is_null_texture of an unknown texture (line {line})")
            fr.R[d], fr.S[d] = int(M.textures[k].e is None), 0
        return f
    if op.startswith("get_"):
        return _query(C, ins, op[4:], tname, t, d)
    if op in _TEX_ATOMIC_OPS:
        return _make_atomic(C, ins, name, _TEX_ATOMIC_OPS[op], tname, quals, t, d)
    if op not in ("read", "write"):
        return None
    sign = quals[-2] if len(quals) >= 2 and quals[-2] in ("u", "s") else ""
    kind = ELEMS.get((sign, quals[-1] if quals else ""))
    pos = _arg_layout(op, tname, len(ins.args), is_depth=is_depth)
    if kind is None or pos is None:
        return None
    regs = {k: C.reg(ins.args[i]) for k, i in pos.items()}
    mtype, ndim, _ = TYPES[tname]
    get = (lambda R, r: R[r]) if ndim > 1 else (lambda R, r: (R[r],))
    is_read = op == "read"
    rty = C.L.resolve(ins.ty)
    scalar_ret = is_read and getattr(rty, "fields", None) and isinstance(C.L.resolve(rty.fields[0]), FloatType)

    def f(fr):
        R, S = fr.R, fr.S
        tex = _texture(M, R[t], S[t], line, op)
        if tex.type != mtype or tex.fmt not in FORMATS or kind not in COMPATIBLE[FORMATS[tex.fmt][1]]:
            M.stop_unsupported(f"texture {op} ({name}) of {tex.name}: type {tex.type}, pixel format "
                               f"{tex.fmt} not modelled (line {line})")
        raw_coord = get(R, regs["coord"])
        off = get(R, regs["offset"]) if "offset" in regs else None
        coord, neg_off = _apply_offset(raw_coord, off)
        sl = R[regs["slice"]] if "slice" in regs else 0
        lod = R[regs["lod"]] if "lod" in regs else 0
        shs = [S[regs[k]] for k in ("coord", "slice", "lod", "offset") if k in regs]
        b = next((x for x in map(first_bad, shs) if x is not None), None)
        if b is not None:
            M.report_bad(fr, b, line, f"texture coordinate of a {op} of {tex.name}",
                         suspect_note="; SUSPECT: MSL defines out-of-range texture accesses")
        tainted = fr.th.pt or any(map(is_tainted, shs))
        ext = tex.extent(lod)
        inb = not neg_off and lod < tex.mips and sl < tex.slices and all(c < n for c, n in zip(coord, ext))
        if not inb:
            _report_oob(M, fr, tex, op, coord, sl, lod, line)
        key = (coord + (0, 0))[:3] + (sl, lod)
        tkey = (tex.idx,) + key
        tgs = fr.th.tgs
        tid = fr.th.tidx
        if is_read:
            if inb:
                w = tgs.tex_writes.get(tkey)
                if w is not None and w[0] != tid:
                    _report_tex_race(M, fr, tex, False, True, coord, sl, lod, w[2], w[1], line,
                                     exact=(not tainted and w[3]))
                tgs.tex_reads[tkey] = (tid, line, fr.th.wit, not tainted)
            if inb:
                vals, sh = tex.read(M, key, kind)
            else:
                vals, sh = decode(tex.fmt, bytes(tex.bpp), kind), 1
            R[d] = (vals[0] if scalar_ret else tuple(vals), 0)
            S[d] = (1 if (sh or tainted) else 0, 1)
            return
        v, vs = R[regs["value"]], S[regs["value"]]
        vb = first_bad(vs[:FORMATS[tex.fmt][0]] if vs.__class__ is tuple else vs)   # stored lanes
        if vb is not None:
            M.report_bad(fr, vb, line, f"value stored to {tex.name}")
        if inb:
            stored_sh = vs[:FORMATS[tex.fmt][0]] if vs.__class__ is tuple else vs
            val_exact = not is_tainted(stored_sh) and first_bad(stored_sh) is None
            raw_bytes = encode(tex.fmt, v, kind)
            w_bytes = raw_bytes if (not tainted and val_exact) else None
            w = tgs.tex_writes.get(tkey)
            r = tgs.tex_reads.get(tkey)
            sp = tgs.tex_samples.get(tex.idx)
            if w is not None and w[0] != tid:
                diff_val = w[4] is not None and w_bytes is not None and w[4] != w_bytes
                _report_tex_race(M, fr, tex, True, True, coord, sl, lod, w[2], w[1], line,
                                 exact=(not tainted and w[3] and diff_val))
            elif r is not None and r[0] != tid:
                _report_tex_race(M, fr, tex, True, False, coord, sl, lod, r[2], r[1], line,
                                 exact=(not tainted and r[3]))
            elif sp is not None and sp[0] != tid:
                _report_tex_race(M, fr, tex, True, False, coord, sl, lod, sp[2], sp[1], line, exact=False)
            tgs.tex_writes[tkey] = (tid, line, fr.th.wit, not tainted, w_bytes)
            tex.write(M, key, raw_bytes)
        if tainted:
            tex.taint_all(M)
    return f


def _make_atomic(C, ins, name, aop, tname, quals, t, d):
    M, line = C.M, ins.line
    sign = quals[-2] if len(quals) >= 2 and quals[-2] in ("u", "s") else ""
    kind = ELEMS.get((sign, quals[-1] if quals else ""))
    pos = _atomic_arg_layout(aop, tname, len(ins.args))
    if kind is None or pos is None:
        return None
    regs = {k: C.reg(ins.args[i]) for k, i in pos.items()}
    mtype, ndim, _ = TYPES[tname]
    get = (lambda R, r: R[r]) if ndim > 1 else (lambda R, r: (R[r],))
    is_read = aop == "load"
    is_void = isinstance(C.L.resolve(ins.ty), VoidType)
    is_struct_ret = bool(getattr(C.L.resolve(ins.ty), "fields", None))
    signed = kind == "int"

    def f(fr):
        R, S = fr.R, fr.S
        tex = _texture(M, R[t], S[t], line, f"atomic_{aop}")
        if tex.type != mtype or tex.fmt not in FORMATS or kind not in COMPATIBLE[FORMATS[tex.fmt][1]]:
            M.stop_unsupported(f"texture atomic {aop} ({name}) of {tex.name}: type {tex.type}, pixel format "
                               f"{tex.fmt} not modelled (line {line})")
        raw_coord = get(R, regs["coord"])
        off = get(R, regs["offset"]) if "offset" in regs else None
        coord, neg_off = _apply_offset(raw_coord, off)
        sl = R[regs["slice"]] if "slice" in regs else 0
        shs = [S[regs[k]] for k in ("coord", "slice", "offset") if k in regs]
        b = next((x for x in map(first_bad, shs) if x is not None), None)
        if b is not None:
            M.report_bad(fr, b, line, f"texture coordinate of an atomic {aop} of {tex.name}",
                         suspect_note="; SUSPECT: MSL defines out-of-range texture accesses")
        tainted = fr.th.pt or any(map(is_tainted, shs))
        ext = tex.extent(0)
        inb = not neg_off and sl < tex.slices and all(c < n for c, n in zip(coord, ext))
        if not inb:
            _report_oob(M, fr, tex, "read" if is_read else "write", coord, sl, 0, line)
        key = (coord + (0, 0))[:3] + (sl, 0)
        tkey = (tex.idx,) + key
        tgs = fr.th.tgs
        tid = fr.th.tidx
        if is_read:
            if inb:
                vals, sh = tex.read(M, key, kind)
            else:
                vals, sh = decode(tex.fmt, bytes(tex.bpp), kind), 1
            R[d] = (tuple(vals), 0) if is_struct_ret else tuple(vals)
            S[d] = (1 if (sh or tainted) else 0, 1) if is_struct_ret else (1 if (sh or tainted) else 0)
            return
        v, vs = R[regs["value"]], S[regs["value"]]
        vb = first_bad(vs[:FORMATS[tex.fmt][0]] if vs.__class__ is tuple else vs)
        if vb is not None:
            M.report_bad(fr, vb, line, f"value stored to {tex.name}")
        if inb:
            tgs.tex_writes[tkey] = (tid, line, fr.th.wit, not tainted, None)
        if aop == "store":
            if inb:
                tex.write(M, key, encode(tex.fmt, v, kind))
            if tainted:
                tex.taint_all(M)
            return
        if inb and tex.back is not None:
            old_vals, _ = tex.read(M, key, kind)
            new_vals = tuple(_tex_rmw_lane(aop, signed, o, nv) for o, nv in zip(old_vals, v))
            tex.write(M, key, encode(tex.fmt, new_vals, kind))
        else:
            if inb:
                tex.written.add(key)
            old_vals = decode(tex.fmt, bytes(tex.bpp), kind)
        if tainted:
            tex.taint_all(M)
        if not is_void:
            R[d] = (tuple(old_vals), 0) if is_struct_ret else tuple(old_vals)
            S[d] = (1, 1) if is_struct_ret else 1
    return f


def oob_message(tex, what, coord, sl, lod):
    """The message of a `what` ("read" / "write") of `tex` out of range."""
    return texture_oob(tex.name, tex.size, tex.mips, tex.slices, what, coord, sl, lod)


def _report_oob(M, fr, tex, op, coord, sl, lod, line):
    what = "write" if op == "write" else "read"
    M.add_finding(f"oob-{what}", SUSPECT, line, oob_message(tex, what, coord, sl, lod),
                  th=fr.th.wit, address=tex.name,
                  details={"texture": tex.idx, "coord": list(coord), "lod": lod, "slice": sl})


def _query(C, ins, what, tname, t, d):
    M, line = C.M, ins.line
    lod_r = C.reg(ins.args[1]) if len(ins.args) > 1 else None
    axis = {"width": 0, "height": 1, "depth": 2}.get(what)
    if axis is None and what not in ("num_mip_levels", "array_size", "num_samples"):
        return None

    def f(fr):
        tex = _texture(M, fr.R[t], fr.S[t], line, f"get_{what}")
        lod = fr.R[lod_r] if lod_r is not None else 0
        sh = fr.S[lod_r] if lod_r is not None else 0
        if what == "num_mip_levels":
            v = tex.mips
        elif what == "array_size":
            v = tex.slices
        elif what == "num_samples":
            v = tex.samples
        else:
            v = tex.extent(lod)[axis] if lod < tex.mips else 0
            sh = sh or lod >= tex.mips
        fr.R[d], fr.S[d] = v, 1 if sh else 0
    return f


def _sample(C, ins, d, is_depth=False, op="sample"):
    """sample / gather / sample_compare / gather_compare: the filtered value is APPROX."""
    M, line = C.M, ins.line
    t = C.reg(ins.args[0])
    rty = C.L.resolve(ins.ty)
    f0 = C.L.resolve(rty.fields[0]) if getattr(rty, "fields", None) else None
    if not isinstance(f0, (VecType, FloatType)):
        raise Unsupported(f"texture sample returning {rty}")
    z = zero_value(C.L, rty)
    sh = (APPROX, APPROX)
    c_idx = 3 if (is_depth and op in ("sample_compare", "gather_compare")) else 2
    c = C.reg(ins.args[c_idx])

    def f(fr):
        tex = _texture(M, fr.R[t], fr.S[t], line, op)
        b = first_bad(fr.S[c])
        if b is not None:
            M.report_bad(fr, b, line, "texture sample coordinate",
                         suspect_note="; SUSPECT: the sampler defines out-of-range coordinates")
        tgs = fr.th.tgs
        tid = fr.th.tidx
        for wk, w in tgs.tex_writes.items():
            if wk[0] == tex.idx and w[0] != tid:
                _report_tex_race(M, fr, tex, False, True, (0, 0), 0, 0, w[2], w[1], line, exact=False)
                break
        tgs.tex_samples[tex.idx] = (tid, line, fr.th.wit, False)
        fr.R[d], fr.S[d] = z, sh
    return f
