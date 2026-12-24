"""Host-vs-AIR struct ABI layout extractor backed by compiled Lean `wavecheck abi_layout`."""
from __future__ import annotations

import re
import subprocess
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean.errors import ToolError, UsageError
from airlean.lean import wavecheck

_SCALARS: dict[str, tuple[int, int]] = {
    **dict.fromkeys(("bool", "char", "int8_t", "i8", "uchar", "uint8_t", "u8"), (1, 1)),
    **dict.fromkeys(("short", "int16_t", "i16", "ushort", "uint16_t", "u16", "half", "f16", "bfloat", "bf16"), (2, 2)),
    **dict.fromkeys(("int", "int32_t", "i32", "uint", "uint32_t", "u32", "float", "f32"), (4, 4)),
    **dict.fromkeys(("long", "int64_t", "i64", "ulong", "uint64_t", "u64", "double", "f64"), (8, 8)),
}
_VECS = (("char", 1), ("uchar", 1), ("short", 2), ("ushort", 2), ("half", 2), ("int", 4), ("uint", 4), ("float", 4))
MSL_TYPE_LAYOUTS: dict[str, tuple[int, int]] = {
    **_SCALARS,
    **{f"{t}{n}": (s * (4 if n == 3 else n), s * (4 if n == 3 else n)) for t, s in (*_VECS, ("long", 8), ("ulong", 8)) for n in (2, 3, 4)},
    **{f"packed_{t}3": (s * 3, s) for t, s in _VECS},
}
HOST_TYPE_LAYOUTS: dict[str, tuple[int, int]] = {
    **MSL_TYPE_LAYOUTS,
    "c_float3": (12, 4), "rust_f32x3": (12, 4), "c_half3": (6, 2),
    "c_int3": (12, 4), "c_uint3": (12, 4), "bool32": (4, 4), "objc_bool": (1, 1), "gl_bool": (4, 4),
}


@dataclass(frozen=True)
class HostFieldLayout:
    name: str
    offset: int
    size: int
    align: int
    is_dead: bool = False


@dataclass(frozen=True)
class HostStructLayout:
    name: str
    fields: tuple[HostFieldLayout, ...]
    size: int
    align: int
    stride: int


@dataclass(frozen=True)
class AirFieldLayout:
    index: int
    offset: int
    size: int
    align: int
    alloc: int


@dataclass(frozen=True)
class AirStructLayout:
    name: str
    fields: tuple[AirFieldLayout, ...]
    size: int
    align: int
    alloc: int
    packed: bool = False


@dataclass(frozen=True)
class AbiMismatchRecord:
    kind: str
    struct_name: str
    field_name: str = ""
    field_index: int | None = None
    host_value: int = 0
    air_value: int = 0
    tier: str = "definite"
    details: dict[str, Any] = field(default_factory=dict)


def _round_up(offset: int, align: int) -> int:
    a = max(1, align)
    return ((offset + a - 1) // a) * a


def compute_msl_struct_layout(
    name: str, fields: Sequence[tuple[str, str] | dict[str, Any]], *, packed: bool = False
) -> AirStructLayout:
    cur, max_align, out_fields = 0, 1, []
    for idx, item in enumerate(fields):
        ftype = str(item.get("type") or "") if isinstance(item, dict) else item[1]
        if ftype not in MSL_TYPE_LAYOUTS:
            raise UsageError(f"unknown MSL field type {ftype!r} in struct {name!r}")
        sz, al = MSL_TYPE_LAYOUTS[ftype]
        eff = 1 if packed else max(1, al)
        off, alloc = _round_up(cur, eff), _round_up(sz, eff)
        out_fields.append(AirFieldLayout(idx, off, sz, al, alloc))
        cur, max_align = off + alloc, max(max_align, eff)
    total = _round_up(cur, max_align)
    return AirStructLayout(name, tuple(out_fields), total, max_align, total, packed)


def extract_from_schema(schema: dict[str, Any]) -> HostStructLayout:
    if not isinstance(schema, dict) or not schema.get("name") or not isinstance(schema.get("fields"), list):
        raise UsageError("host struct schema must be a dict with non-empty 'name' and list 'fields'")
    name, packed, cur, max_align, parsed = str(schema["name"]), bool(schema.get("packed", False)), 0, 1, []
    for idx, raw in enumerate(schema["fields"]):
        if not isinstance(raw, dict):
            raise UsageError(f"host struct {name!r} fields[{idx}]: expected dict")
        fname, ftype = str(raw.get("name") or f"field_{idx}"), raw.get("type")
        if "size" in raw and "align" in raw:
            sz, al = int(raw["size"]), int(raw["align"])
        elif isinstance(ftype, str) and ftype in HOST_TYPE_LAYOUTS:
            dsz, dal = HOST_TYPE_LAYOUTS[ftype]
            sz, al = int(raw.get("size", dsz)), int(raw.get("align", dal))
        else:
            raise UsageError(f"host struct {name!r} field {fname!r}: unknown type {ftype!r}")
        if sz < 0 or al < 1:
            raise UsageError(f"host struct {name!r} field {fname!r}: invalid size={sz}, align={al}")
        eff = 1 if packed else al
        off = int(raw["offset"]) if "offset" in raw else _round_up(cur, eff)
        parsed.append(HostFieldLayout(fname, off, sz, al, bool(raw.get("is_dead", False))))
        cur, max_align = max(cur, off + sz), max(max_align, eff)
    align = int(schema.get("align", max_align))
    size = int(schema.get("size", _round_up(cur, align)))
    return HostStructLayout(name, tuple(parsed), size, align, int(schema.get("stride", size)))


_SIMPLE_TYPE_RE = re.compile(r"^Type:\s*(?:struct|class|union)\s+([A-Za-z_][\w:]*)\s*$")
_SIMPLE_OFFSETS_RE = re.compile(r"^\s*FieldOffsets:\s*\[([^\]]*)\]\s*$")
_SIMPLE_SIZE_RE = re.compile(r"^\s*Size:\s*(\d+)\s*$")
_SIMPLE_ALIGN_RE = re.compile(r"^\s*Alignment:\s*(\d+)\s*$")
_FULL_FIELD_RE = re.compile(r"^\s*(\d+)\s*\|\s*(.+?)\s+([A-Za-z_]\w*)\s*$")
_FULL_SIZEOF_RE = re.compile(r"sizeof=(\d+),\s*dsize=\d+,\s*align=(\d+)")


def parse_clang_record_layouts(dump_text: str) -> dict[str, HostStructLayout]:
    out: dict[str, HostStructLayout] = {}
    lines, i = dump_text.splitlines(), 0
    n = len(lines)
    while i < n:
        line = lines[i].strip()
        if m := _SIMPLE_TYPE_RE.match(line):
            sname, offs, sbits, abits, i = m.group(1), None, None, None, i + 1
            while i < n and not lines[i].strip().startswith(("Type:", "***")):
                if mo := _SIMPLE_OFFSETS_RE.match(lines[i]):
                    offs = [int(x) for x in mo.group(1).split(",") if x.strip()]
                elif ms := _SIMPLE_SIZE_RE.match(lines[i]):
                    sbits = int(ms.group(1))
                elif ma := _SIMPLE_ALIGN_RE.match(lines[i]):
                    abits = int(ma.group(1))
                i += 1
            if offs is not None and sbits is not None and abits is not None:
                sb, ab, boffs = sbits // 8, max(1, abits // 8), [b // 8 for b in offs]
                flds = []
                for idx, off in enumerate(boffs):
                    fsz = max(0, (boffs[idx + 1] if idx + 1 < len(boffs) else sb) - off)
                    fal = min(ab, fsz) if fsz > 0 else 1
                    if fal > 1 and off > 0:
                        p2 = 1
                        while p2 * 2 <= ab and off % (p2 * 2) == 0 and p2 * 2 <= fsz:
                            p2 *= 2
                        fal = p2
                    flds.append(HostFieldLayout(f"field_{idx}", off, fsz, max(1, fal)))
                out[sname] = HostStructLayout(sname, tuple(flds), sb, ab, sb)
            continue
        if line.startswith(("0 | struct ", "0 | class ")):
            sname, entries, sb, ab, i = line.split()[3].strip(), [], 0, 1, i + 1
            while i < n:
                if msz := _FULL_SIZEOF_RE.search(lines[i]):
                    sb, ab, i = int(msz.group(1)), max(1, int(msz.group(2))), i + 1
                    break
                if mf := _FULL_FIELD_RE.match(lines[i]):
                    entries.append((int(mf.group(1)), mf.group(2).strip(), mf.group(3).strip()))
                i += 1
            flds = []
            for idx, (off, ft, fn) in enumerate(entries):
                tok = ft.replace("const ", "").strip()
                span = max(0, (entries[idx + 1][0] if idx + 1 < len(entries) else sb) - off)
                fsz, fal = HOST_TYPE_LAYOUTS.get(tok, (span, min(ab, max(1, span))))
                flds.append(HostFieldLayout(fn, off, fsz, max(1, fal)))
            out[sname] = HostStructLayout(sname, tuple(flds), sb, ab, sb)
            continue
        i += 1
    return out


def extract_from_clang(
    source_path: str | Path, *, compiler: str = "clang", extra_flags: Sequence[str] = (), timeout: float = 30.0
) -> dict[str, HostStructLayout]:
    src = Path(source_path)
    if not src.is_file():
        raise UsageError(f"host source file not found: {src}")
    try:
        proc = subprocess.run([compiler, "-fsyntax-only", "-Xclang", "-fdump-record-layouts-simple", *extra_flags, str(src)],
                              capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ToolError(f"failed to run {compiler}: {exc}") from exc
    if proc.returncode != 0:
        raise ToolError(f"{compiler} failed (exit {proc.returncode}): {(proc.stderr or proc.stdout).strip()[:300]}")
    return parse_clang_record_layouts(proc.stdout)


def to_lean_abi_request(host: HostStructLayout, air: AirStructLayout) -> dict[str, Any]:
    return {
        "op": "abi_layout",
        "host": {
            "name": host.name, "size": host.size, "align": host.align, "stride": host.stride,
            "fields": [{"name": f.name, "offset": f.offset, "size": f.size, "align": f.align, "isDead": f.is_dead} for f in host.fields],
        },
        "air": {"name": air.name, "fields": [asdict(f) for f in air.fields], "size": air.size,
                "align": air.align, "alloc": air.alloc, "packed": air.packed},
    }


def check_struct_abi(host: HostStructLayout, air: AirStructLayout, *, tier_override: str | None = None) -> list[AbiMismatchRecord]:
    req = to_lean_abi_request(host, air)
    ans = wavecheck.ask("abi_layout", host=req["host"], air=req["air"])
    return [
        AbiMismatchRecord(
            str(m["kind"]), str(m.get("struct_name") or host.name), str(m.get("field_name") or ""),
            int(m["field_index"]) if "field_index" in m else None,
            int(m.get("host_offset", m.get("host_size", m.get("host_align", m.get("host_stride", 0))))),
            int(m.get("air_offset", m.get("air_size", m.get("air_align", m.get("air_stride", 0))))),
            tier_override or str(m.get("tier") or "definite"), dict(m),
        )
        for m in (ans.get("mismatches") or [])
    ]


def check_struct_abi_preview(host: HostStructLayout, air: AirStructLayout) -> list[AbiMismatchRecord]:
    return check_struct_abi(host, air, tier_override="suspect")
