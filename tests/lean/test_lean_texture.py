"""Textures in the Lean witness replay (lean/AIRLean/Check/Texture.lean).

Texture and sampler arguments are handles; size queries are exact; a texel of a read-only 2D
texture made from a bound buffer is exact (the bytes still the launch's), any other texel and a
sampled value are unknown; a writable texture made from a bound buffer is "cannot check". The
interpreter's DEFINITE findings in such launches are checked here before Lean's taint monitor
(tests/lean/test_lean_monitor.py, `test_launches_with_textures`)."""
from __future__ import annotations

import json
import struct
from pathlib import Path

import pytest
from conftest import lean_bin
from test_lean_replay import H, cert_of, check

from airlean.analyze import analyze_dispatches
from airlean.dispatch import BufferBinding, Dispatch, load_jsonl
from airlean.engine import verify

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(scope="module")
def bins() -> Path:
    return lean_bin("airlean-check")


@pytest.fixture(autouse=True)
def no_monitor(monkeypatch):
    from airlean.lean import monitor as monitorlean
    monkeypatch.setattr(monitorlean, "check", lambda *a, **k: None)


def _tex(index, fmt, w, h=1, buffer=None, bpr=None, type_=2):
    t = {"index": index, "type": type_, "pixel_format": fmt, "width": w, "height": h, "depth": 1,
         "mipmap_levels": 1, "array_length": 1}
    if buffer:
        t.update(buffer=buffer, buffer_offset=0, bytes_per_row=bpr)
    return t


def _buf(index, data, bid):
    return BufferBinding(index, len(data), buffer_id=bid, alloc_length=len(data), data=bytes(data), data_valid=True)


def run(tmp, params, body, buffers, textures, threads=32, samplers=None):
    src = H + (f"kernel void k({params}, uint i [[thread_position_in_grid]], "
               f"uint l [[thread_position_in_threadgroup]]) {{ {body} }}")
    extra = {"textures": textures}
    if samplers:
        extra["samplers"] = samplers
    rec = tmp / "tex.jsonl"
    rec.write_text(Dispatch(kernel="k", library_kind="source", source=src, dispatch_kind="threads",
                            grid=(threads, 1, 1), threads_per_threadgroup=(threads, 1, 1), pid=1, seq=0,
                            buffers=buffers, extra=extra, origin="rec:pid=1 textures-bound(unsupported)").to_json() + "\n")
    return analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)


OUT = "device int* o [[buffer(0)]]"


@pytest.mark.parametrize("params,body,textures,samplers", [
    # a texel of a texture of its own (unknown) stored; the write past o does not rest on it
    (f"texture2d<float, access::read> t [[texture(0)]], {OUT}", "o[i] = int(t.read(uint2(i, 0)).x); o[i + 1] = 1;",
     [_tex(0, 125, 32)], None),
    # a sampled value (unknown), through a sampler argument
    (f"texture2d<float> t [[texture(0)]], sampler s [[sampler(0)]], {OUT}",
     "o[i] = int(t.sample(s, float2(0.5f)).x); o[i + 1] = 1;", [_tex(0, 70, 4, 4)], [0]),
    # a write to a texture of its own changes nothing the replay reads
    (f"texture2d<uint, access::write> t [[texture(0)]], {OUT}", "t.write(uint4(i), uint2(i, 0)); o[i + 1] = 1;",
     [_tex(0, 53, 32)], None),
    # the address rests on a size query, which is exact
    (f"texture2d<uint, access::read> t [[texture(0)]], {OUT}", "o[i + t.get_width() - 7u] = 1;",
     [_tex(0, 53, 8)], None),
], ids=["unknown-texel", "sampled", "write", "query"])
def test_fault_beside_textures_is_confirmed(bins, tmp_path, params, body, textures, samplers):
    out = run(tmp_path, params, body, [_buf(0, bytes(128), "0xa")], textures, samplers=samplers)
    verdict, why = check(bins, cert_of(out, "oob-write"), tmp_path)
    assert verdict == "verified" and "offset 128 of an allocation of 128 bytes (buffer(0))" in why, why


GATHER = "o[i] = src[idx.read(uint2(i, 0)).x];"


@pytest.mark.parametrize("ty,fmt,texels,offset", [
    ("uint", 53, struct.pack("<8I", 0, 1, 2, 3, 4, 5, 6, 100), 400),
    ("int", 14, struct.pack("<8b", 0, 1, 2, 3, 4, 5, 6, -1), -4),          # R8Sint: sign-extended
    ("uint", 23, struct.pack("<8H", 0, 1, 2, 3, 4, 5, 6, 40000), 160000),  # R16Uint
], ids=["R32Uint", "R8Sint", "R16Uint"])
def test_texel_of_a_buffer_texture_is_exact(bins, tmp_path, ty, fmt, texels, offset):
    """idx is made from the bound buffer `raw`: thread 7's texel indexes src out of bounds, at the
    offset the interpreter gives."""
    out = run(tmp_path, f"texture2d<{ty}, access::read> idx [[texture(0)]], device const uint* raw [[buffer(1)]], "
              f"device const int* src [[buffer(2)]], {OUT}", GATHER,
              [_buf(0, bytes(32), "0xa"), _buf(1, texels, "raw"), _buf(2, bytes(32), "0xc")],
              [_tex(0, fmt, 8, 1, "raw", len(texels))], threads=8)
    verdict, why = check(bins, cert_of(out, "oob-read"), tmp_path)
    assert verdict == "verified" and f"at offset {offset} of an allocation of 32 bytes (buffer(2))" in why, why


def _relined(c, edit):
    """Certificate c on its recording line changed by `edit` (the line's dict, in place)."""
    rec = Path(c["recording"])
    d = json.loads(rec.read_text())
    edit(d)
    rec.write_text(json.dumps(d) + "\n")
    line = verify.dispatch_lines(rec, {(1, 0, 0)})[(1, 0, 0)]
    c = json.loads(json.dumps(c))
    c["dispatch"]["line"] = line
    return c


def test_texel_not_known_is_never_confirmed(bins, tmp_path):
    """The same claim on a launch whose texture is not made from a buffer (its texels are unknown),
    or is of a pixel format the interpreter does not model: not confirmed."""
    out = run(tmp_path, f"texture2d<uint, access::read> idx [[texture(0)]], device const uint* raw [[buffer(1)]], "
              f"device const int* src [[buffer(2)]], {OUT}", GATHER,
              [_buf(0, bytes(32), "0xa"), _buf(1, struct.pack("<8I", *range(7), 100), "raw"), _buf(2, bytes(32), "0xc")],
              [_tex(0, 53, 8, 1, "raw", 32)], threads=8)
    c = cert_of(out, "oob-read")
    got = check(bins, _relined(c, lambda d: d["textures"][0].pop("buffer")), tmp_path)
    assert got[0] == "cannot check" and "past faults whose results" in got[1], got
    got = check(bins, _relined(c, lambda d: d["textures"][0].update(pixel_format=80)), tmp_path)
    assert got[0] == "cannot check" and "does not model" in got[1], got


def test_writable_buffer_texture_is_modelled(bins, tmp_path):
    """PR #133 modeled writable buffer-backed textures in Check/Texture.lean: the OOB write
    on o[i + 1] replays and verifies cleanly."""
    out = run(tmp_path, f"texture2d<uint, access::read_write> t [[texture(0)]], device const uint* raw [[buffer(1)]], {OUT}",
              "t.write(uint4(1), uint2(i, 0)); o[i + 1] = int(raw[i]);",
              [_buf(0, bytes(128), "0xa"), _buf(1, bytes(128), "raw")], [_tex(0, 53, 32, 1, "raw", 128)])
    got = check(bins, cert_of(out, "oob-write"), tmp_path)
    assert got[0] == "verified", got


def test_race_beside_a_texture_query_is_confirmed(bins, tmp_path):
    """Every thread writes its index plus the texture's width to s[0] with no barrier between."""
    out = run(tmp_path, f"texture2d<uint, access::read> t [[texture(0)]], {OUT}",
              "threadgroup int s[64]; s[0] = int(l + t.get_width()); "
              "threadgroup_barrier(mem_flags::mem_threadgroup); o[i] = s[0];",
              [_buf(0, bytes(256), "0xa")], [_tex(0, 53, 8)], threads=64)
    (c,) = [c for f, c in out.certificates if f.kind.startswith("race")]
    verdict, why = check(bins, c, tmp_path)
    assert verdict == "verified", why
