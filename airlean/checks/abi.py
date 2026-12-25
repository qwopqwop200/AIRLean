"""Host-vs-AIR struct ABI layout extractor backed by Lean `hazardextcmd` & `wavecheck`."""
from __future__ import annotations

import subprocess
from collections.abc import Sequence
from dataclasses import asdict, field, make_dataclass
from pathlib import Path
from typing import Any

from airlean.errors import ToolError, UsageError
from airlean.lean import corecmd, wavecheck

_dc = lambda n, fs: make_dataclass(n, fs, frozen=True)
HostFieldLayout = _dc("HostFieldLayout", ["name", "offset", "size", "align", ("is_dead", bool, False)])
HostStructLayout = _dc("HostStructLayout", ["name", "fields", "size", "align", "stride"])
AirFieldLayout = _dc("AirFieldLayout", ["index", "offset", "size", "align", "alloc"])
AirStructLayout = _dc("AirStructLayout", ["name", "fields", "size", "align", "alloc", ("packed", bool, False)])
AbiMismatchRecord = _dc("AbiMismatchRecord", [
    "kind", "struct_name", ("field_name", str, ""), ("field_index", int | None, None),
    ("host_value", int, 0), ("air_value", int, 0), ("tier", str, "definite"),
    ("details", dict[str, Any], field(default_factory=dict)),
])

def _host_from_json(d: dict[str, Any]) -> HostStructLayout:
    flds = tuple(HostFieldLayout(str(f["name"]), int(f["offset"]), int(f["size"]), int(f["align"]),
                                 bool(f.get("is_dead", f.get("isDead", False)))) for f in (d.get("fields") or ()))
    return HostStructLayout(str(d["name"]), flds, int(d["size"]), int(d["align"]), int(d["stride"]))

def _air_from_json(d: dict[str, Any]) -> AirStructLayout:
    flds = tuple(AirFieldLayout(int(f["index"]), int(f["offset"]), int(f["size"]), int(f["align"]), int(f["alloc"]))
                 for f in (d.get("fields") or ()))
    return AirStructLayout(str(d["name"]), flds, int(d["size"]), int(d["align"]),
                           int(d["alloc"]), bool(d.get("packed", False)))

def compute_msl_struct_layout(
    name: str, fields: Sequence[tuple[str, str] | dict[str, Any]], *, packed: bool = False
) -> AirStructLayout:
    msl = [[str(it.get("name") or ""), str(it.get("type") or "")] if isinstance(it, dict) else [str(it[0]), str(it[1])]
           for it in fields]
    try:
        ans = corecmd.ask("hazardextcmd", "check_clang_vs_air_abi", struct_name=name, msl_fields=msl,
                          packed=packed, host_schema={"name": name or "_", "fields": []})
    except ToolError as exc:
        raise UsageError(str(exc)) from exc
    return _air_from_json(ans["air"])

def extract_from_schema(schema: dict[str, Any]) -> HostStructLayout:
    if not isinstance(schema, dict):
        raise UsageError("host struct schema must be a dict with non-empty 'name' and list 'fields'")
    try:
        ans = corecmd.ask("hazardextcmd", "check_clang_vs_air_abi",
                          host_schema=schema, air={"name": "", "fields": [], "size": 0})
    except ToolError as exc:
        raise UsageError(str(exc)) from exc
    return _host_from_json(ans["host"])

def parse_clang_record_layouts(dump_text: str) -> dict[str, HostStructLayout]:
    ans = corecmd.ask("hazardextcmd", "parse_clang_abi", dump_text=dump_text)
    return {k: _host_from_json(v) for k, v in (ans.get("structs") or {}).items()}

def extract_from_clang(
    source_path: str | Path, *, compiler: str = "clang", extra_flags: Sequence[str] = (), timeout: float = 30.0
) -> dict[str, HostStructLayout]:
    src = Path(source_path)
    if not src.is_file():
        raise UsageError(f"host source file not found: {src}")
    cmd = [compiler, "-fsyntax-only", "-Xclang", "-fdump-record-layouts-simple", *extra_flags, str(src)]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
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
            "fields": [{"name": f.name, "offset": f.offset, "size": f.size, "align": f.align, "isDead": f.is_dead}
                       for f in host.fields],
        },
        "air": {"name": air.name, "fields": [asdict(f) for f in air.fields], "size": air.size,
                "align": air.align, "alloc": air.alloc, "packed": air.packed},
    }

def check_struct_abi(
    host: HostStructLayout, air: AirStructLayout, *, tier_override: str | None = None
) -> list[AbiMismatchRecord]:
    req = to_lean_abi_request(host, air)
    ans = wavecheck.ask("abi_layout", host=req["host"], air=req["air"])
    return [
        AbiMismatchRecord(
            str(m["kind"]), str(m.get("struct_name") or host.name), str(m.get("field_name") or ""),
            int(m["field_index"]) if "field_index" in m else None,
            int(m.get("host_offset", m.get("host_size", m.get("host_align", m.get("host_stride", 0))))),
            int(m.get("air_offset", m.get("air_size", m.get("air_align", m.get("air_stride", 0))))),
            tier_override or str(m.get("tier") or "definite"), dict(m),
        ) for m in (ans.get("mismatches") or ())
    ]

def check_struct_abi_preview(host: HostStructLayout, air: AirStructLayout) -> list[AbiMismatchRecord]:
    return check_struct_abi(host, air, tier_override="suspect")
