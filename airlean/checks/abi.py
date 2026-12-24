"""Host-vs-AIR struct ABI layout extractor and validator bridge.

Extracts host struct layouts from:
1. Explicit schema dictionaries (C, C++, Swift, Rust, or explicit byte offsets/sizes/alignments),
2. Clang `-Xclang -fdump-record-layouts-simple` / `-fdump-record-layouts` compiler dumps, and
3. MSL scalar/vector alignment tables (explicitly distinguishing `float3` 16B/16B vs `packed_float3`
   12B/4B, `half3` 8B/8B vs `packed_half3` 6B/2B, and `bool` 1B vs 4B host representations).

Formats structured JSON requests for Lean's `AIRLean.Verdict.AbiLayout` decider and provides a
SUSPECT-only local preview checker preserving AIRLean's zero-FP invariant (dead/unused trailing
fields never trigger mismatches).
"""
from __future__ import annotations

import re
import subprocess
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean.errors import ToolError, UsageError

# MSL natural (size_bytes, align_bytes) table (MSL 3.x / 4.x specification).
MSL_TYPE_LAYOUTS: dict[str, tuple[int, int]] = {
    "bool": (1, 1),
    "char": (1, 1),
    "int8_t": (1, 1),
    "i8": (1, 1),
    "uchar": (1, 1),
    "uint8_t": (1, 1),
    "u8": (1, 1),
    "short": (2, 2),
    "int16_t": (2, 2),
    "i16": (2, 2),
    "ushort": (2, 2),
    "uint16_t": (2, 2),
    "u16": (2, 2),
    "half": (2, 2),
    "f16": (2, 2),
    "bfloat": (2, 2),
    "bf16": (2, 2),
    "int": (4, 4),
    "int32_t": (4, 4),
    "i32": (4, 4),
    "uint": (4, 4),
    "uint32_t": (4, 4),
    "u32": (4, 4),
    "float": (4, 4),
    "f32": (4, 4),
    "long": (8, 8),
    "int64_t": (8, 8),
    "i64": (8, 8),
    "ulong": (8, 8),
    "uint64_t": (8, 8),
    "u64": (8, 8),
    "double": (8, 8),
    "f64": (8, 8),
    # 2-component vectors
    "char2": (2, 2),
    "uchar2": (2, 2),
    "short2": (4, 4),
    "ushort2": (4, 4),
    "half2": (4, 4),
    "int2": (8, 8),
    "uint2": (8, 8),
    "float2": (8, 8),
    "long2": (16, 16),
    "ulong2": (16, 16),
    # 3-component vectors (MSL pads to 4 components: sizeof == alignof == 4 * elem_size)
    "char3": (4, 4),
    "uchar3": (4, 4),
    "short3": (8, 8),
    "ushort3": (8, 8),
    "half3": (8, 8),
    "int3": (16, 16),
    "uint3": (16, 16),
    "float3": (16, 16),
    "long3": (32, 32),
    "ulong3": (32, 32),
    # Packed 3-component vectors (tight 3-element size and scalar alignment)
    "packed_char3": (3, 1),
    "packed_uchar3": (3, 1),
    "packed_short3": (6, 2),
    "packed_ushort3": (6, 2),
    "packed_half3": (6, 2),
    "packed_int3": (12, 4),
    "packed_uint3": (12, 4),
    "packed_float3": (12, 4),
    # 4-component vectors
    "char4": (4, 4),
    "uchar4": (4, 4),
    "short4": (8, 8),
    "ushort4": (8, 8),
    "half4": (8, 8),
    "int4": (16, 16),
    "uint4": (16, 16),
    "float4": (16, 16),
    "long4": (32, 32),
    "ulong4": (32, 32),
}

# Common host C/C++/Rust/WGSL scalar/array pitfalls (e.g. float[3] = 12B/4B, bool32 = 4B/4B).
HOST_TYPE_LAYOUTS: dict[str, tuple[int, int]] = {
    **MSL_TYPE_LAYOUTS,
    "c_float3": (12, 4),
    "rust_f32x3": (12, 4),
    "c_half3": (6, 2),
    "c_int3": (12, 4),
    "c_uint3": (12, 4),
    "bool32": (4, 4),
    "objc_bool": (1, 1),
    "gl_bool": (4, 4),
}


@dataclass(frozen=True)
class HostFieldLayout:
    """Host-side struct field layout matching `AIRLean.Verdict.AbiLayout.HostField`."""

    name: str
    offset: int
    size: int
    align: int
    is_dead: bool = False


@dataclass(frozen=True)
class HostStructLayout:
    """Host-side struct layout matching `AIRLean.Verdict.AbiLayout.HostStruct`."""

    name: str
    fields: tuple[HostFieldLayout, ...]
    size: int
    align: int
    stride: int


@dataclass(frozen=True)
class AirFieldLayout:
    """AIR-side struct field layout matching `AIRLean.Verdict.AbiLayout.AirFieldLayout`."""

    index: int
    offset: int
    size: int
    align: int
    alloc: int


@dataclass(frozen=True)
class AirStructLayout:
    """AIR-side struct layout matching `AIRLean.Verdict.AbiLayout.AirStructLayout`."""

    name: str
    fields: tuple[AirFieldLayout, ...]
    size: int
    align: int
    alloc: int
    packed: bool = False


@dataclass(frozen=True)
class AbiMismatchRecord:
    """One ABI mismatch preview record (SUSPECT until confirmed by Lean `AbiLayout`)."""

    kind: str
    struct_name: str
    field_name: str = ""
    field_index: int | None = None
    host_value: int = 0
    air_value: int = 0
    tier: str = "suspect"
    details: dict[str, Any] = field(default_factory=dict)


def _round_up(offset: int, align: int) -> int:
    a = max(1, align)
    return ((offset + a - 1) // a) * a


def compute_msl_struct_layout(
    name: str,
    fields: Sequence[tuple[str, str] | dict[str, Any]],
    *,
    packed: bool = False,
) -> AirStructLayout:
    """Compute an exact MSL/AIR struct layout matching `AIRLean.Sem.Layout.structLayout`."""
    cur = 0
    max_align = 1
    out_fields: list[AirFieldLayout] = []
    for idx, item in enumerate(fields):
        if isinstance(item, dict):
            ftype = str(item.get("type") or "")
        else:
            _, ftype = item
        if ftype not in MSL_TYPE_LAYOUTS:
            raise UsageError(f"unknown MSL field type {ftype!r} in struct {name!r}")
        sz, al = MSL_TYPE_LAYOUTS[ftype]
        eff_align = 1 if packed else max(1, al)
        off = _round_up(cur, eff_align)
        alloc = _round_up(sz, eff_align)
        out_fields.append(
            AirFieldLayout(index=idx, offset=off, size=sz, align=al, alloc=alloc)
        )
        cur = off + alloc
        if eff_align > max_align:
            max_align = eff_align
    total_size = _round_up(cur, max_align)
    return AirStructLayout(
        name=name,
        fields=tuple(out_fields),
        size=total_size,
        align=max_align,
        alloc=total_size,
        packed=packed,
    )


def extract_from_schema(schema: dict[str, Any]) -> HostStructLayout:
    """Build a `HostStructLayout` from an explicit JSON/dict schema.

    Each field may specify explicit `offset`/`size`/`align`, or omit them and provide `type`
    (resolved via `HOST_TYPE_LAYOUTS` with natural C/host alignment, or `packed: true`).
    """
    if not isinstance(schema, dict):
        raise UsageError(f"host struct schema must be a dict, got {type(schema).__name__}")
    name = str(schema.get("name") or "")
    if not name:
        raise UsageError("host struct schema missing non-empty 'name'")
    raw_fields = schema.get("fields")
    if not isinstance(raw_fields, list):
        raise UsageError(f"host struct {name!r}: 'fields' must be a list")
    packed = bool(schema.get("packed", False))

    cur = 0
    max_align = 1
    parsed: list[HostFieldLayout] = []
    for idx, raw in enumerate(raw_fields):
        if not isinstance(raw, dict):
            raise UsageError(f"host struct {name!r} fields[{idx}]: expected dict")
        fname = str(raw.get("name") or f"field_{idx}")
        ftype = raw.get("type")
        if "size" in raw and "align" in raw:
            sz = int(raw["size"])
            al = int(raw["align"])
        elif isinstance(ftype, str) and ftype in HOST_TYPE_LAYOUTS:
            default_sz, default_al = HOST_TYPE_LAYOUTS[ftype]
            sz = int(raw.get("size", default_sz))
            al = int(raw.get("align", default_al))
        else:
            raise UsageError(
                f"host struct {name!r} field {fname!r}: supply 'size'+'align' or a known 'type' "
                f"(got {ftype!r})"
            )
        if sz < 0 or al < 1:
            raise UsageError(f"host struct {name!r} field {fname!r}: invalid size={sz}, align={al}")
        eff_align = 1 if packed else al
        off = int(raw["offset"]) if "offset" in raw else _round_up(cur, eff_align)
        is_dead = bool(raw.get("is_dead", False))
        parsed.append(HostFieldLayout(name=fname, offset=off, size=sz, align=al, is_dead=is_dead))
        cur = max(cur, off + sz)
        if eff_align > max_align:
            max_align = eff_align

    align = int(schema.get("align", max_align))
    size = int(schema.get("size", _round_up(cur, align)))
    stride = int(schema.get("stride", size))
    return HostStructLayout(name=name, fields=tuple(parsed), size=size, align=align, stride=stride)


_SIMPLE_TYPE_RE = re.compile(r"^Type:\s*(?:struct|class|union)\s+([A-Za-z_][\w:]*)\s*$")
_SIMPLE_OFFSETS_RE = re.compile(r"^\s*FieldOffsets:\s*\[([^\]]*)\]\s*$")
_SIMPLE_SIZE_RE = re.compile(r"^\s*Size:\s*(\d+)\s*$")
_SIMPLE_ALIGN_RE = re.compile(r"^\s*Alignment:\s*(\d+)\s*$")
_FULL_FIELD_RE = re.compile(r"^\s*(\d+)\s*\|\s*(.+?)\s+([A-Za-z_]\w*)\s*$")
_FULL_SIZEOF_RE = re.compile(r"sizeof=(\d+),\s*dsize=\d+,\s*align=(\d+)")


def parse_clang_record_layouts(dump_text: str) -> dict[str, HostStructLayout]:
    """Parse Clang `-Xclang -fdump-record-layouts-simple` (and standard `-fdump-record-layouts`)
    stdout into `{struct_name: HostStructLayout}`.

    In `-fdump-record-layouts-simple`, Clang reports `FieldOffsets`, `Size`, and `Alignment` in
    bits; this parser converts bit measurements cleanly into byte offsets/sizes/alignments.
    """
    out: dict[str, HostStructLayout] = {}
    lines = dump_text.splitlines()
    i = 0
    n = len(lines)

    while i < n:
        line = lines[i].strip()
        m_simple = _SIMPLE_TYPE_RE.match(line)
        if m_simple:
            sname = m_simple.group(1)
            offsets_bits: list[int] | None = None
            size_bits: int | None = None
            align_bits: int | None = None
            i += 1
            while i < n and not lines[i].strip().startswith("Type:") and not lines[i].strip().startswith("***"):
                cur = lines[i]
                mo = _SIMPLE_OFFSETS_RE.match(cur)
                ms = _SIMPLE_SIZE_RE.match(cur)
                ma = _SIMPLE_ALIGN_RE.match(cur)
                if mo:
                    raw = mo.group(1).strip()
                    offsets_bits = [int(x.strip()) for x in raw.split(",") if x.strip()] if raw else []
                elif ms:
                    size_bits = int(ms.group(1))
                elif ma:
                    align_bits = int(ma.group(1))
                i += 1
            if offsets_bits is not None and size_bits is not None and align_bits is not None:
                size_bytes = size_bits // 8
                align_bytes = max(1, align_bits // 8)
                byte_offs = [b // 8 for b in offsets_bits]
                fields: list[HostFieldLayout] = []
                for idx, off in enumerate(byte_offs):
                    next_off = byte_offs[idx + 1] if idx + 1 < len(byte_offs) else size_bytes
                    fsize = max(0, next_off - off)
                    falign = min(align_bytes, fsize) if fsize > 0 else 1
                    # Normalize inferred alignment to largest power-of-two dividing offset (or align_bytes).
                    if falign > 1 and off > 0:
                        pow2 = 1
                        while pow2 * 2 <= align_bytes and (off % (pow2 * 2) == 0) and pow2 * 2 <= fsize:
                            pow2 *= 2
                        falign = pow2
                    fields.append(
                        HostFieldLayout(name=f"field_{idx}", offset=off, size=fsize, align=max(1, falign))
                    )
                out[sname] = HostStructLayout(
                    name=sname,
                    fields=tuple(fields),
                    size=size_bytes,
                    align=align_bytes,
                    stride=size_bytes,
                )
            continue

        if line.startswith("0 | struct ") or line.startswith("0 | class "):
            sname = line.split()[3].strip()
            raw_entries: list[tuple[int, str, str]] = []
            size_bytes = 0
            align_bytes = 1
            i += 1
            while i < n:
                cur = lines[i]
                msz = _FULL_SIZEOF_RE.search(cur)
                if msz:
                    size_bytes = int(msz.group(1))
                    align_bytes = max(1, int(msz.group(2)))
                    i += 1
                    break
                mf = _FULL_FIELD_RE.match(cur)
                if mf:
                    raw_entries.append((int(mf.group(1)), mf.group(2).strip(), mf.group(3).strip()))
                i += 1
            fields = []
            for idx, (off, ftype, fname) in enumerate(raw_entries):
                tok = ftype.replace("const ", "").strip()
                if tok in HOST_TYPE_LAYOUTS:
                    fsz, fal = HOST_TYPE_LAYOUTS[tok]
                else:
                    next_off = raw_entries[idx + 1][0] if idx + 1 < len(raw_entries) else size_bytes
                    fsz = max(0, next_off - off)
                    fal = min(align_bytes, fsz) if fsz > 0 else 1
                fields.append(HostFieldLayout(name=fname, offset=off, size=fsz, align=max(1, fal)))
            out[sname] = HostStructLayout(
                name=sname,
                fields=tuple(fields),
                size=size_bytes,
                align=align_bytes,
                stride=size_bytes,
            )
            continue

        i += 1

    return out


def extract_from_clang(
    source_path: str | Path,
    *,
    compiler: str = "clang",
    extra_flags: Sequence[str] = (),
    timeout: float = 30.0,
) -> dict[str, HostStructLayout]:
    """Run `clang -fsyntax-only -Xclang -fdump-record-layouts-simple` on `source_path`."""
    src = Path(source_path)
    if not src.is_file():
        raise UsageError(f"host source file not found: {src}")
    cmd = [
        compiler,
        "-fsyntax-only",
        "-Xclang",
        "-fdump-record-layouts-simple",
        *extra_flags,
        str(src),
    ]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ToolError(f"failed to run {compiler} for record layout dump: {exc}") from exc
    if proc.returncode != 0:
        raise ToolError(
            f"{compiler} failed (exit {proc.returncode}): {(proc.stderr or proc.stdout).strip()[:300]}"
        )
    return parse_clang_record_layouts(proc.stdout)


def to_lean_abi_request(host: HostStructLayout, air: AirStructLayout) -> dict[str, Any]:
    """Serialize `(host, air)` into a JSON request matching `AIRLean.Verdict.AbiLayout`."""
    return {
        "op": "abi_layout",
        "host": {
            "name": host.name,
            "fields": [
                {
                    "name": f.name,
                    "offset": f.offset,
                    "size": f.size,
                    "align": f.align,
                    "isDead": f.is_dead,
                }
                for f in host.fields
            ],
            "size": host.size,
            "align": host.align,
            "stride": host.stride,
        },
        "air": {
            "name": air.name,
            "fields": [asdict(f) for f in air.fields],
            "size": air.size,
            "align": air.align,
            "alloc": air.alloc,
            "packed": air.packed,
        },
    }


def _has_dead_trailing(fields: Sequence[HostFieldLayout]) -> bool:
    return bool(fields) and fields[-1].is_dead


def check_struct_abi_preview(
    host: HostStructLayout,
    air: AirStructLayout,
) -> list[AbiMismatchRecord]:
    """Local SUSPECT-only preview mirroring `AIRLean.Verdict.AbiLayout.checkStructAbi`.

    Preserves the zero-FP dead-field invariant (dead fields and dead trailing fields never trigger
    mismatches). Authoritative DEFINITE verdicts belong to Lean `AIRLean.Verdict.AbiLayout`.
    """
    mismatches: list[AbiMismatchRecord] = []
    for idx, (hf, af) in enumerate(zip(host.fields, air.fields, strict=False)):
        if hf.is_dead:
            continue
        if hf.offset != af.offset:
            mismatches.append(
                AbiMismatchRecord(
                    kind="field-offset-drift",
                    struct_name=host.name,
                    field_name=hf.name,
                    field_index=idx,
                    host_value=hf.offset,
                    air_value=af.offset,
                    tier="suspect",
                    details={"host_offset": hf.offset, "air_offset": af.offset},
                )
            )
        if hf.size != af.size:
            mismatches.append(
                AbiMismatchRecord(
                    kind="size-mismatch",
                    struct_name=host.name,
                    field_name=hf.name,
                    field_index=idx,
                    host_value=hf.size,
                    air_value=af.size,
                    tier="suspect",
                    details={"host_size": hf.size, "air_size": af.size},
                )
            )
        if hf.align != af.align:
            mismatches.append(
                AbiMismatchRecord(
                    kind="align-mismatch",
                    struct_name=host.name,
                    field_name=hf.name,
                    field_index=idx,
                    host_value=hf.align,
                    air_value=af.align,
                    tier="suspect",
                    details={"host_align": hf.align, "air_align": af.align},
                )
            )

    has_live = any(not f.is_dead for f in host.fields)
    if has_live and not _has_dead_trailing(host.fields) and host.stride != air.alloc:
        mismatches.append(
            AbiMismatchRecord(
                kind="stride-skew",
                struct_name=host.name,
                host_value=host.stride,
                air_value=air.alloc,
                tier="suspect",
                details={"host_stride": host.stride, "air_alloc": air.alloc},
            )
        )
    return mismatches
