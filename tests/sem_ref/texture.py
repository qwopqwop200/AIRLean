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
  8- and 16-bit texel values and all half inputs, tests/test_sem_texture_hw.py): unorm / snorm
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

from air_ref.ast import Unsupported, VecType
from airlean.dispatch import SUSPECT
from airlean.findtext import texture_oob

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

# AIR texture type -> (MTLTextureType, coordinate dimensions, arrayed)
TYPES = {"1d": (0, 1, False), "1d_array": (1, 1, True), "2d": (2, 2, False),
         "2d_array": (3, 2, True), "3d": (7, 3, False), "buffer_1d": (9, 1, False)}
# shader element type of the intrinsic name -> register kind
ELEMS = {("", "v4f32"): "float", ("", "v4f16"): "half", ("u", "v4i32"): "uint", ("s", "v4i32"): "int"}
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
    for i in range(n):
        c = int.from_bytes(raw[i * w:(i + 1) * w], "little")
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


def encode(fmt: int, vals, kind: str) -> bytes:
    """The texel bytes a write of register values `vals` (shader type `kind`) stores."""
    n, k, bits = FORMATS[fmt]
    out = bytearray()
    for v in vals[:n]:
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
    __slots__ = ("idx", "name", "e", "fmt", "type", "size", "mips", "slices", "bpp", "back",
                 "snap", "written", "dirty")

    def __init__(self, idx, name, e):
        self.idx, self.name, self.e = idx, name, e   # e: the recorded entry, None if unbound
        e = e or {}
        self.fmt = e.get("pixel_format")
        self.type = e.get("type")
        self.size = (e.get("width", 0), e.get("height", 0), e.get("depth", 0))
        self.mips = e.get("mipmap_levels", 1)
        self.slices = e.get("array_length", 1)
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
            and a.state[o:o + self.bpp] == b"\1" * self.bpp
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
                return
    if writable:
        for a in M.allocs:
            if a.kind == "buffer" and a.store_id == bid:
                M._taint_bytes(a, 0, a.size)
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


def _arg_layout(op, tname, nargs):
    """Argument positions (coord, slice, offset, lod, value) of a read / write, or None."""
    _, _, arrayed = TYPES[tname]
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
    if tname != "buffer_1d":
        pos["lod"] = i
        i += 1
    return pos if i + 1 == nargs else None


def make(C, ins, name, d):
    """Closure for an air.*texture* intrinsic, or None (unsupported)."""
    head, *quals = name.split(".")[1:]
    op, _, tname = head.partition("_texture_")
    M, line = C.M, ins.line
    if name == "air.get_read_sampler":
        def f(fr):
            fr.R[d], fr.S[d] = 0, 0
        return f
    if op == "fence" and tname in TYPES:
        return lambda fr: None
    if op in ("sample", "gather") and not tname.startswith(("depth", "cube")):
        return _sample(C, ins, d)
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
    if op not in ("read", "write"):
        return None
    sign = quals[-2] if len(quals) >= 2 and quals[-2] in ("u", "s") else ""
    kind = ELEMS.get((sign, quals[-1] if quals else ""))
    pos = _arg_layout(op, tname, len(ins.args))
    if kind is None or pos is None:
        return None
    regs = {k: C.reg(ins.args[i]) for k, i in pos.items()}
    mtype, ndim, _ = TYPES[tname]
    get = (lambda R, r: R[r]) if ndim > 1 else (lambda R, r: (R[r],))
    is_read = op == "read"

    def f(fr):
        R, S = fr.R, fr.S
        tex = _texture(M, R[t], S[t], line, op)
        if tex.type != mtype or tex.fmt not in FORMATS or kind not in COMPATIBLE[FORMATS[tex.fmt][1]]:
            M.stop_unsupported(f"texture {op} ({name}) of {tex.name}: type {tex.type}, pixel format "
                               f"{tex.fmt} not modelled (line {line})")
        if "offset" in regs and any(get(R, regs["offset"])):
            M.stop_unsupported(f"texture read with a texel offset (line {line})")
        coord = get(R, regs["coord"])
        sl = R[regs["slice"]] if "slice" in regs else 0
        lod = R[regs["lod"]] if "lod" in regs else 0
        shs = [S[regs[k]] for k in ("coord", "slice", "lod") if k in regs]
        b = next((x for x in map(first_bad, shs) if x is not None), None)
        if b is not None:
            M.report_bad(fr, b, line, f"texture coordinate of a {op} of {tex.name}",
                         suspect_note="; SUSPECT: MSL defines out-of-range texture accesses")
        tainted = fr.th.pt or any(map(is_tainted, shs))
        ext = tex.extent(lod)
        inb = lod < tex.mips and sl < tex.slices and all(c < n for c, n in zip(coord, ext))
        if not inb:
            _report_oob(M, fr, tex, op, coord, sl, lod, line)
        key = (coord + (0, 0))[:3] + (sl, lod)
        if is_read:
            if inb:
                vals, sh = tex.read(M, key, kind)
            else:
                vals, sh = decode(tex.fmt, bytes(tex.bpp), kind), 1
            R[d] = (tuple(vals), 0)
            S[d] = (1 if (sh or tainted) else 0, 1)
            return
        v, vs = R[regs["value"]], S[regs["value"]]
        vb = first_bad(vs[:FORMATS[tex.fmt][0]] if vs.__class__ is tuple else vs)   # stored lanes
        if vb is not None:
            M.report_bad(fr, vb, line, f"value stored to {tex.name}")
        if inb:
            tex.write(M, key, encode(tex.fmt, v, kind))
        if tainted:
            tex.taint_all(M)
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
    if axis is None and what not in ("num_mip_levels", "array_size"):
        return None

    def f(fr):
        tex = _texture(M, fr.R[t], fr.S[t], line, f"get_{what}")
        lod = fr.R[lod_r] if lod_r is not None else 0
        sh = fr.S[lod_r] if lod_r is not None else 0
        if what == "num_mip_levels":
            v = tex.mips
        elif what == "array_size":
            v = tex.slices
        else:
            v = tex.extent(lod)[axis] if lod < tex.mips else 0
            sh = sh or lod >= tex.mips
        fr.R[d], fr.S[d] = v, 1 if sh else 0
    return f


def _sample(C, ins, d):
    """sample / gather: the filtered value is not modelled (APPROX)."""
    M, line = C.M, ins.line
    t = C.reg(ins.args[0])
    rty = C.L.resolve(ins.ty)
    if not getattr(rty, "fields", None) or not isinstance(C.L.resolve(rty.fields[0]), VecType):
        raise Unsupported(f"texture sample returning {rty}")
    z = zero_value(C.L, rty)
    sh = (APPROX, APPROX)
    c = C.reg(ins.args[2])

    def f(fr):
        _texture(M, fr.R[t], fr.S[t], line, "sample")
        b = first_bad(fr.S[c])
        if b is not None:
            M.report_bad(fr, b, line, "texture sample coordinate",
                         suspect_note="; SUSPECT: the sampler defines out-of-range coordinates")
        fr.R[d], fr.S[d] = z, sh
    return f
