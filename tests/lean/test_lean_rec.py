"""The Lean recording reader and certificate check (lean/AIRLean/Rec).

Differential: `lake exe airlean-test recread dump` prints a canonical summary of every dispatch of a
recording (key, kernel, kind, grid, threadgroup size, library, source hash, per binding its
offsets, sizes, validity, the length and sha256 of its bytes and its tensor extent) and of its events; `py_dump`
prints the same from airlean/record/reader.py's `iter_dispatches`. They must agree on every recording
the tests ship (format corpus, golden v0.1, regression fixtures, hazard traces) and on synthetic
ones for each reader rule (GPU copies, blob store, validity, torn and corrupt lines, format and
library checks); with the GPU, on a fresh recording. SHA-256 and inflate are compared with
hashlib and zlib on random inputs.

`lake exe airlean-bin airlean-check` reads certificates (airlean/engine/verify.py, version 2): every hash and fact it
can check without the evaluator, then the replay of the witness (tests/lean/test_lean_replay.py), which
these stand-in certificates do not get past.
"""
from __future__ import annotations

import base64
import copy
import gzip
import hashlib
import json
import random
import shutil
import struct
import subprocess
import zlib
from pathlib import Path

import pytest
from conftest import lean_bin
from test_recording import FORMATS, VERSIONS, _blob_rec, _gpu_rec, _put, _rec, corpus
from test_sem_extent import KARG_CASES, KSRC, _call, _each, _launches

from airlean.dispatch import BufferBinding, Dispatch
from airlean.engine.verify import dispatch_lines, input_hashes
from airlean.record import reader as recording
from airlean.record.reader import FORMAT, FORMAT_VERSION, iter_dispatches, read_lines

pytestmark = pytest.mark.lean

FIX = Path(__file__).parents[1] / "fixtures"
START = {"phase": "start", "pid": 1, "format": FORMAT, "format_version": FORMAT_VERSION,
         "requires": ["snapshot-validity", "blob-store"]}


@pytest.fixture(scope="module")
def bins() -> Path:
    return lean_bin("recread", "airlean-check")


# --------------------------------------------------------------------------- the dumps

def _sha(b):
    return None if b is None else [len(b), hashlib.sha256(b).hexdigest()]


def _binding(b) -> dict:
    return {"index": b.index, "offset": b.offset, "length": b.length, "buffer_id": b.buffer_id,
            "alloc_length": b.alloc_length, "gpu_address": b.gpu_address, "valid": b.data_valid,
            "data": _sha(b.data), "before": _sha(b.data_before), "unordered": b.extra.get("unordered"),
            "extent": None if b.extent is None else [*b.extent, b.extent_src]}


def py_dump(rec) -> list:
    """What `recread dump` prints for `rec`, from airlean/record/reader.py."""
    recording._stores.clear()       # a blob store notes a torn record when it is first opened
    out, notes = [{"recording": str(rec)}], []
    try:
        for d in iter_dispatches(rec, notes):
            out.append({"key": list(d.key()), "kernel": d.kernel, "kind": d.dispatch_kind,
                        "grid": list(d.grid), "tpt": list(d.threads_per_threadgroup),
                        "library_kind": d.library_kind, "library_path": d.library_path,
                        "source": hashlib.sha256(d.source.encode()).hexdigest() if d.source is not None else None,
                        "cb": d.command_buffer, "origin": d.origin,
                        "buffers": [_binding(b) for b in d.buffers],
                        "resources": [_binding(b) for b in d.resources],
                        "bytes_args": [[b.index, hashlib.sha256(b.data).hexdigest()] for b in d.bytes_args]})
        ev = Path(f"{rec}.events.jsonl")
        for _no, e in read_lines(ev, notes) if ev.exists() else ():
            out.append({"event": [e.get(k) for k in ("pid", "epoch", "n", "ev")]})
        out.append({"notes": len(notes)})
    except Exception as e:      # the Lean side prints {"error"} too; messages are not compared
        out.append({"error": f"{type(e).__name__}: {e}"})
    return out


def _errors_alike(lines: list) -> list:
    """A recording one reader refuses must be refused by the other; what each printed before
    (Lean streams per line, Python per batch) and the messages are not compared."""
    return [lines[0], {"error": True}] if "error" in lines[-1] else lines


def same_as_python(bins: Path, recs: list) -> None:
    """Both readers agree on every recording of `recs` (one recread process)."""
    r = subprocess.run([str(bins / "recread"), "dump", *map(str, recs)], capture_output=True,
                       text=True, timeout=600)
    assert r.returncode == 0, r.stderr
    lean, cur = {}, None
    for line in r.stdout.splitlines():
        x = json.loads(line)
        if "recording" in x:
            cur = lean.setdefault(x["recording"], [])
        cur.append(x)
    for rec in recs:
        want = py_dump(rec)
        assert len(want) > 2 or "error" in want[-1]
        assert _errors_alike(lean[str(rec)]) == _errors_alike(want), rec


# --------------------------------------------------------------------------- SHA-256 and inflate

# FIPS 180-4 example messages (NIST CSRC examples) and their digests
NIST = {b"abc": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        b"": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq":
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu":
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
        b"a" * 1000000: "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"}


def test_sha256_matches_hashlib(bins):
    """The NIST examples, every length around a block boundary, random and large inputs; recread
    also hashes each input in pieces of 1, 2, 3, ... bytes (`State.update`) and says `error` if
    that differs."""
    rnd = random.Random(7)
    ins = [*NIST, *(rnd.randbytes(n) for n in [*range(130), 4096, 3 << 20])] + \
        [rnd.randbytes(rnd.randrange(3000)) for _ in range(300)]
    r = subprocess.run([str(bins / "recread"), "sha256"], input="".join(x.hex() + "\n" for x in ins),
                       capture_output=True, text=True, timeout=120)
    assert r.stdout.split() == [hashlib.sha256(x).hexdigest() for x in ins]
    assert r.stdout.split()[:len(NIST)] == list(NIST.values())


def _deflate(raw: bytes, level: int, strategy: int = zlib.Z_DEFAULT_STRATEGY, cut: int = -1) -> bytes:
    """A zlib stream of `raw`; `cut`: a sync flush there (a byte-aligned empty stored block)."""
    c = zlib.compressobj(level, zlib.DEFLATED, 15, 9, strategy)
    return (c.compress(raw[:cut]) + c.flush(zlib.Z_SYNC_FLUSH) + c.compress(raw[cut:]) if cut >= 0
            else c.compress(raw)) + c.flush()


def _inflate(bins: Path, cases: list) -> list:
    """recread inflate on (limit, stream) pairs: the sha256 of each content, or "error"."""
    r = subprocess.run([str(bins / "recread"), "inflate"], input="".join(f"{n} {z.hex()}\n" for n, z in cases),
                       capture_output=True, text=True, timeout=300)
    return [x.split()[0] for x in r.stdout.splitlines()]


def _content(rnd: random.Random, n: int) -> bytes:
    """Random, repetitive, text, skewed (Huffman codes longer than the decoding table) or
    mixed content."""
    kinds = [lambda: rnd.randbytes(n), lambda: bytes(rnd.choice(b"ab\0\1") for _ in range(n)),
             lambda: (b"kernel void k() {} " * (n // 19 + 1))[:n],
             lambda: bytes(rnd.choices(range(256), weights=[0.6 ** (k % 40) for k in range(256)], k=n)),
             lambda: b"".join(rnd.choice([rnd.randbytes(300), bytes(700), b"float4 x = a[i];" * 20])
                              for _ in range(n // 300 + 1))[:n]]
    return rnd.choice(kinds)()


def test_inflate_matches_zlib(bins):
    """Every block type (stored, fixed, dynamic; zlib's strategies; sync flushes between blocks),
    small, random and large content; output past the limit, a cut stream, a wrong Adler-32 check
    a window wider than 32 KiB and a distance past the window the header declares are refused."""
    rnd = random.Random(8)
    cases = []
    for _ in range(200):
        raw = _content(rnd, rnd.randrange(80000))
        z = _deflate(raw, rnd.choice([0, 1, 6, 9]),
                     rnd.choice([zlib.Z_DEFAULT_STRATEGY, zlib.Z_FIXED, zlib.Z_RLE, zlib.Z_HUFFMAN_ONLY, zlib.Z_FILTERED]),
                     rnd.choice([-1, rnd.randrange(len(raw) + 1)]))
        cases.append((len(raw), z, hashlib.sha256(raw).hexdigest()))
    for level in [0, 1, 9]:
        raw = _content(random.Random(level), 3 << 20)
        cases.append((len(raw), _deflate(raw, level), hashlib.sha256(raw).hexdigest()))
    c = zlib.compress(b"x" * 100)
    wide = bytes([0x88, -0x8800 % 31]) + c[2:]          # a 64 KiB window: zlib refuses it
    far = zlib.compress(rnd.randbytes(1000) * 3)
    far = bytes([0x08, -0x0800 % 31]) + far[2:]         # distances of 1000 in a 256-byte window
    cases += [(99, c, "error"), (100, c[:-1], "error"), (100, c[:-4] + b"\0\0\0\0", "error"), (100, wide, "error"),
              (3000, far, "error")]
    assert _inflate(bins, [(n, z) for n, z, _ in cases]) == [w for _, _, w in cases]


def test_inflate_refuses_what_zlib_refuses(bins):
    """Streams with changed or missing bytes: the content zlib gives, or an error where zlib gives
    one (a bad code, an over-subscribed or incomplete code, a distance too far back, a bad block
    type or check...). The header is left alone: zlib's window check depends on its buffers."""
    rnd = random.Random(9)
    cases, want = [], []
    for _ in range(1500):
        z = bytearray(_deflate(_content(rnd, rnd.randrange(1, 3000)), rnd.choice([1, 6, 9]),
                               rnd.choice([zlib.Z_DEFAULT_STRATEGY, zlib.Z_FIXED])))
        for _ in range(rnd.choice([1, 1, 2, 3])):
            i = rnd.randrange(2, len(z))
            z[i] ^= 1 << rnd.randrange(8)
        if rnd.random() < 0.1:
            del z[rnd.randrange(2, len(z)):]
        try:
            want.append(hashlib.sha256(zlib.decompress(bytes(z))).hexdigest())
        except zlib.error:
            want.append("error")
        cases.append((1 << 30, bytes(z)))
    assert _inflate(bins, cases) == want
    assert want.count("error") > 1000


def _dynamic(lit: dict, dist: dict, data: list) -> bytes:
    """A zlib stream of one dynamic block: code lengths `lit` and `dist` (symbol -> length; 257
    and 1 of them), then the codes of `data` (symbols of the literal/length code), uncompressed
    content not checked: the Adler-32 check is of the literals in `data`."""
    bits = []

    def put(v, n, msb=False):           # Huffman codes go most significant bit first
        bits.extend(((v >> (n - 1 - k)) if msb else (v >> k)) & 1 for k in range(n))

    def codes(lengths: dict) -> dict:   # canonical codes (RFC 1951 3.2.2)
        code, out = 0, {}
        for n in range(1, 16):
            for sym in sorted(k for k, v in lengths.items() if v == n):
                out[sym] = (code, n)
                code += 1
            code <<= 1
        return out

    put(1, 1), put(2, 2), put(0, 5), put(0, 5), put(14, 4)     # last, dynamic, 257, 1, 18 lengths
    order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1]
    for sym in order:                   # code-length code: 0, 1, 2 and 18 in two bits each
        put(2 if sym in (0, 1, 2, 18) else 0, 3)
    cl = codes({0: 2, 1: 2, 2: 2, 18: 2})
    lengths, zeros = [lit.get(i, 0) for i in range(257)] + [dist.get(0, 0)], 0
    for v in lengths + [None]:
        if v == 0:
            zeros += 1
            continue
        while zeros:                    # runs of zeros: 18 (11-138), then 0s
            k = min(zeros, 138)
            if k >= 11:
                put(*cl[18], True), put(k - 11, 7)
            else:
                for _ in range(k):
                    put(*cl[0], True)
            zeros -= k
        if v is not None:
            put(*cl[v], True)
    lc = codes(lit)
    for sym in data:
        put(*lc[sym], True)
    raw = bytes(x for x in data if x < 256)
    body = bytes(sum(b << k for k, b in enumerate(bits[i:i + 8])) for i in range(0, len(bits), 8))
    return b"\x78\x01" + body + zlib.adler32(raw).to_bytes(4, "big")


def test_inflate_code_checks_are_zlibs(bins):
    """zlib refuses an over-subscribed set of code lengths and an incomplete one, except a single
    one-bit code (inflate_table); Lean decodes such a code through its table and must agree."""
    a = ord("a")
    streams = [_dynamic({a: 2, 256: 2}, {0: 1}, [a, 256]),          # incomplete: refused
               _dynamic({a: 1, ord("b"): 1, 256: 1}, {0: 1}, [256]),  # over-subscribed: refused
               _dynamic({256: 1}, {0: 0}, [256]),                   # a single one-bit code
               _dynamic({a: 1, 256: 1}, {0: 1}, [a, a, 256]),        # complete, one-bit codes
               _dynamic({a: 2, 256: 2, ord("b"): 1}, {0: 0}, [a, ord("b"), 256])]
    want = []
    for z in streams:
        try:
            want.append(hashlib.sha256(zlib.decompress(z)).hexdigest())
        except zlib.error:
            want.append("error")
    assert want[:2] == ["error", "error"] and "error" not in want[2:]
    assert _inflate(bins, [(100, z) for z in streams]) == want


# --------------------------------------------------------------------------- recordings

def _unzip(src: Path, dst: Path) -> None:
    dst.mkdir(parents=True, exist_ok=True)
    for f in src.iterdir():
        if f.is_file():
            data = f.read_bytes()
            (dst / f.name.removesuffix(".gz")).write_bytes(gzip.decompress(data) if f.suffix == ".gz" else data)


@pytest.mark.filterwarnings("ignore:.*is gone:airlean.record.reader.RecordingWarning")
def test_shipped_recordings(bins, tmp_path):
    """The format corpus (every version), the v0.1 golden recordings, the regression fixtures
    and the hazard traces."""
    recs = []
    for v in VERSIONS:
        (tmp_path / v).mkdir()
        recs.append(corpus(tmp_path / v, v))
    for d in sorted((FIX / "golden-v0.1").iterdir()):
        _unzip(d, tmp_path / "golden" / d.name)
        recs.append(tmp_path / "golden" / d.name / "r.jsonl")
    _unzip(FIX / "regress", tmp_path / "regress")
    recs += sorted((tmp_path / "regress").glob("*.dispatch.jsonl"))
    _unzip(FIX / "hazard", tmp_path / "hazard")
    recs += sorted(p for p in (tmp_path / "hazard").glob("*.jsonl") if not p.name.endswith(".events.jsonl"))
    assert len(recs) == len(VERSIONS) + 4 + 9 + 3 and FORMATS.is_dir()
    same_as_python(bins, recs)


def _line(**k) -> dict:
    return json.loads(Dispatch(kernel="k", pid=1, **k).to_json())


RAW = bytes(range(16))
LIB = Path(__file__)


def _synthetic(root: Path) -> list:
    """One recording per reader rule, each in a folder of its own."""
    made = []

    def at(name):
        d = root / name
        d.mkdir()
        made.append(d / "r.jsonl")
        return d

    _gpu_rec(at("gpu"), [(0, RAW, 4)], [(0, 0), (1, 4)])
    _gpu_rec(at("gpu-window"), [(0, RAW, 4), (4, RAW[4:8], 4)], [(1, 4)])
    _gpu_rec(at("gpu-window-reversed"), [(4, RAW[4:8], 4), (0, RAW, 4)], [(1, 4)])
    _gpu_rec(at("gpu-not-reaching"), [(8, RAW[8:], 4)], [(1, 4)])
    _gpu_rec(at("gpu-not-completed"), [(0, None, 5)], [(0, 0)])
    _gpu_rec(at("gpu-no-validity"), [(0, RAW, 4)], [(0, 0)], requires=())
    _gpu_rec(at("gpu-invalid"), [(0, RAW, 4)], [(0, 0)], invalid=["0xa"])
    _gpu_rec(at("gpu-unordered"), [(0, RAW, 4)], [(0, 0)], unordered=[3, -1])
    for chunk in (16, 5):
        for off in (0, 6):
            _blob_rec(at(f"blob-{chunk}-{off}"), bytes(range(16)), chunk, off)
    d = at("blob-torn")
    _blob_rec(d, RAW, 5, 6)
    with open(d / "r.jsonl.blobs", "ab") as f:
        f.write(bytes(20))
    d = at("blob-changed")
    _blob_rec(d, RAW, 16, 6)
    b = (d / "r.jsonl.blobs").read_bytes()
    (d / "r.jsonl.blobs").write_bytes(b.replace(RAW[2:4], b"!!", 1))
    d = at("blob-chunk-missing")
    with open(d / "r.jsonl.blobs", "wb") as f:
        m = _put(f, bytes(16) + bytes.fromhex(_put(f, b"B" * 16)), kind=1)
    bnd = {**_line(buffers=[BufferBinding(0, 16, buffer_id="0xa", alloc_length=32)])["buffers"][0],
           "blob": {"id": m, "start": 0, "len": 32}, "offset": 16}
    _rec(d, [json.dumps({**_line(), "buffers": [bnd], "fmt": 2})], [START])

    def validity(name, meta, fmt=1):
        lines = [json.dumps({**_line(seq=i, buffers=[BufferBinding(0, 4, data=b"abcd", data_valid=True,
                                                                   buffer_id=f"0x{i}")]),
                             **({"fmt": fmt} if fmt else {})}) for i in range(2)]
        _rec(at(name), lines, meta)
    v = {**START, "requires": ["snapshot-validity"]}
    validity("valid-invalid-line", [v, {"phase": "invalid", "pid": 1, "seq": 1, "buffer": "0x1"},
                                    {"phase": "invalid", "pid": 1, "seq": 0, "buffer": "0x1"}])
    validity("valid-older", [{**v, "format_version": "1.1", "requires": []}])
    validity("valid-other-pid", [{**v, "pid": 2}])
    validity("valid-no-meta", None)
    validity("valid-format-0", None, fmt=None)
    validity("refused-newer", [{**v, "format_version": "3.0"}])
    validity("refused-feature", [{**v, "requires": ["snapshot-validity", "teleport"]}])
    validity("refused-newer-line", [v], fmt=3)
    sha = hashlib.sha256(LIB.read_bytes()).hexdigest()
    lib = {"phase": "library", "pid": 1, "path": str(LIB), "size": LIB.stat().st_size, "sha256": sha}
    validity("library-same", [v, lib, lib])
    validity("library-changed", [v, {**lib, "sha256": "0" * 64}])
    validity("library-gone", [v, {**lib, "path": str(root / "gone.metallib")}])

    # tensor extents: in the line (an input's storage, a declared range) and from the meta file's
    # extent lines (op results: by image, buffer and seq range; not past alloc_length)
    ext = [_line(seq=i, buffers=[
        BufferBinding(0, 64, buffer_id="0xa", alloc_length=64, extent=[0, 40], extent_src="torch-input"),
        BufferBinding(1, 64, buffer_id="0xb", alloc_length=64),
        BufferBinding(2, 16, buffer_id="0xc", alloc_length=16),
        BufferBinding(3, 64, buffer_id="0xd", alloc_length=64, extent=[8, 24], extent_src="annotation")])
        for i in range(3)]
    _rec(at("extents"), [json.dumps(x) for x in ext], [
        START, {"phase": "extent", "pid": 1, "buffer": "0xb", "nbytes": 48, "seq_lo": 1, "seq_hi": 3},
        {"phase": "extent", "pid": 1, "buffer": "0xa", "nbytes": 8, "seq_lo": 0, "seq_hi": 3},
        {"phase": "extent", "pid": 1, "buffer": "0xc", "nbytes": 32, "seq_lo": 0, "seq_hi": 3},
        {"phase": "extent", "pid": 2, "buffer": "0xb", "nbytes": 8, "seq_lo": 0, "seq_hi": 3}])
    _rec(at("refused-extent-line"), [json.dumps(ext[0])], [START, {"phase": "extent", "pid": 1, "buffer": "0xb"}])

    lines = [Dispatch(kernel=f"k{i}", seq=i, buffers=[BufferBinding(0, 4, data=b"abcd")]).to_json()
             for i in range(3)]
    _rec(at("torn-last-line"), lines[:2] + [lines[2][:40]], end="")
    _rec(at("torn-middle-line"), [lines[0], lines[1][:40], lines[2]])
    _rec(at("blank-lines"), [lines[0], "", "  ", lines[1]])
    _rec(at("not-an-object"), [lines[0], "[1, 2]", lines[1]])
    _rec(at("no-kernel"), [json.dumps({"seq": 0}), lines[0]])
    d = at("events")
    _rec(d, lines)
    (d / "r.jsonl.events.jsonl").write_text(
        "".join(json.dumps({"ev": "cb", "pid": 0, "epoch": 0, "n": i, "cb": 1}) + "\n" for i in range(3)) + '{"ev": "co')

    # an indirect dispatch whose grid is in a GPU copy, in the blob store (format 2), and one
    # whose copy is unordered; a pointer target and setBytes arguments
    for name, unordered in (("indirect", []), ("indirect-unordered", [5])):
        d = at(name)
        with open(d / "r.jsonl.blobs", "wb") as f:
            gid = _put(f, struct.pack("<3I", 2, 3, 4))
            sid = _put(f, RAW)
        res = {**_line(buffers=[BufferBinding(-1, 16, buffer_id="0xr", alloc_length=16)])["buffers"][0],
               "snap": "gpu", "resident": "use"}
        line = {**_line(dispatch_kind="indirect", origin="rec:pid=1 indirect(unresolved)",
                        bytes_args=[], pointer_fixups=[{"in": "bytes", "index": 1, "offset": 0, "target": "0xr",
                                                        "target_offset": 0}]),
                "resources": [res], "indirect_args": {"buffer": "0xi", "offset": 4}, "fmt": 2,
                "bytes_args": [{"index": 1, "data": base64.b64encode(bytes(8)).decode()}]}
        _rec(d, [json.dumps(line)], [START])
        (d / "r.jsonl.gpu.jsonl").write_text("".join(json.dumps(g) + "\n" for g in [
            {"seq": 0, "pid": 1, "epoch": 0, "buffer": "0xi", "start": 4, "status": 4, "blob": gid, "len": 12,
             "data": None, **({"unordered": unordered} if unordered else {})},
            {"seq": 0, "pid": 1, "epoch": 0, "buffer": "0xr", "start": 0, "status": 4, "blob": sid, "len": 16,
             "data": None}]))

    # visible function tables (format 2.1): taken unless a table-changed line names one
    vft = "rec:pid=1 linked-functions function-table(unsupported)"
    tabled = [json.dumps({**_line(seq=i, origin=vft), "function_tables": t}) for i, t in enumerate([
        [{"index": 3, "size": 1, "entries": ["f"]}], [{"index": 3, "size": 1, "entries": ["f"]}],
        [{"index": -1, "size": 0, "entries": []}], [], {"index": 3}])]
    _rec(at("function-tables"), tabled, [START, {"phase": "table-changed", "pid": 1, "seq": 1, "table": 3},
                                         {"phase": "table-changed", "pid": 1, "seq": 0, "table": 4}])
    _rec(at("function-tables-unchecked"), tabled[:1], [{**START, "requires": ["blob-store"]}])

    # extents of a custom kernel's arrays from the call marks (test_sem_extent's cases)
    src2 = KSRC.replace("  uint3", "  device float* inp2 [[buffer(2)]],\n  uint3")
    for i, (calls, shared, source) in enumerate([(c, False, KSRC) for c, _w in KARG_CASES] + [
            (_each(_call()), True, src2), (_each(_call()), True, KSRC),
            (_each(_call()), False, "// Copyright \u00a9 2025 Apple Inc.\n" + KSRC)]):
        _launches(at(f"kernel-args-{i}"), calls, shared, source)
        made[-1] = made[-1].parent / "c.jsonl"
    return made


def test_synthetic_recordings(bins, tmp_path):
    recs = _synthetic(tmp_path)
    dumps = {r.parent.name: py_dump(r) for r in recs}
    # the cases cover what they are named for
    assert all("error" in dumps[k][-1] for k in dumps if k.startswith(("refused", "torn-middle", "blob-changed",
                                                                         "blob-chunk", "library-changed",
                                                                         "not-an-object", "no-kernel")))
    assert dumps["indirect"][1]["grid"] == [2, 3, 4] and dumps["indirect-unordered"][1]["kind"] == "indirect"
    assert dumps["gpu-unordered"][1]["buffers"][0]["unordered"] == [3, -1]
    assert [d["origin"].split()[-1] for d in dumps["function-tables"][1:-1]] == [
        "function-table", *["function-table(unsupported)"] * 4]
    assert dumps["function-tables-unchecked"][1]["origin"].endswith("function-table(unsupported)")
    assert [[b["extent"] for b in d["buffers"]] for d in dumps["extents"][1:3]] == [
        [[0, 40, "torch-input"], None, None, [8, 24, "annotation"]],
        [[0, 40, "torch-input"], [0, 48, "torch-output"], None, [8, 24, "annotation"]]]
    assert [d["notes"] for k in ("torn-last-line", "blob-torn", "library-gone", "events") for d in dumps[k][-1:]] == [1] * 4
    same_as_python(bins, recs)


@pytest.mark.gpu
def test_a_fresh_recording(bins, tmp_path):
    """The recorder of this checkout: large snapshots (blob manifests, compressed chunks), a
    custom kernel's source in the store, GPU copies of stale bindings, events."""
    pytest.importorskip("mlx")
    from airlean.record.recorder import record
    rec = tmp_path / "r.jsonl"
    record('''import mlx.core as mx
k = mx.fast.metal_kernel(name="twice", input_names=["a"], output_names=["out"],
                         source="uint i = thread_position_in_grid.x; out[i] = 2 * a[i];" + " " * 1100)
a = mx.arange(40000, dtype=mx.float32)
(o,) = k(inputs=[a], grid=(40000, 1, 1), threadgroup=(256, 1, 1), output_shapes=[(40000,)],
         output_dtypes=[mx.float32])
mx.eval((o + mx.zeros(40000)).sum())
''', rec)
    same_as_python(bins, [rec])
    assert any(b["data"] and b["data"][0] > 65536 for x in py_dump(rec) for b in x.get("buffers", ()))


# --------------------------------------------------------------------------- certificates

def _cert(rec: Path, d: Dispatch, *, kind="oob-read", thread=((0, 0, 0), (3, 0, 0)), fact=None,
          air=None) -> dict:
    """A version-2 certificate of a finding in launch d of `rec`, as verify.certificate writes it."""
    got = next(x for x in iter_dispatches(rec) if x.key() == d.key())
    line = dispatch_lines(rec, {got.key()})[got.key()]
    return {"schema": "airlean-witness", "schema_version": 2, "recording": str(rec),
            "dispatch": {"pid": got.pid, "epoch": got.epoch, "seq": got.seq, "kernel": got.kernel,
                         "code": "-", "kind": got.dispatch_kind, "grid": list(got.grid),
                         "tpt": list(got.threads_per_threadgroup), "line": line,
                         "source_sha256": hashlib.sha256(got.source.encode()).hexdigest() if got.source else None,
                         "library_path": got.library_path},
            "air_sha256": hashlib.sha256(air.read_bytes()).hexdigest() if air else None,
            "air_path": str(air) if air else None, "inputs": input_hashes(got, got),
            "witness": {"threadgroups": [list(thread[0])]},
            "schedule": {"barrier_phase_order": None, "simd_lane_order": None},
            "finding": {"kind": kind, "tier": "definite", "line": 7, "source": "sem",
                        "thread": [list(x) for x in thread], "other_thread": None,
                        "fact": fact or {"alloc": "buffer(0) 'a'", "offset": 64, "bytes": 4, "size": 64}}}


def check(bins: Path, cert: dict, tmp_path: Path, *rec) -> tuple:
    p = tmp_path / "cert.json"
    p.write_text(json.dumps(cert))
    r = subprocess.run([str(bins / "airlean-check"), str(p), *(["--recording", str(rec[0])] if rec else [])],
                       capture_output=True, text=True, timeout=60)
    verdict = r.stdout.split(":")[0]
    assert r.returncode == {"verified": 0, "refuted": 1, "cannot check": 3}[verdict], r.stdout
    return verdict, r.stdout


@pytest.fixture
def oob(tmp_path):
    """A format-2 recording of one launch (4 threads, buffer 0 of 64 bytes in the blob store at
    offset 16 of its MTLBuffer, buffer 1 a GPU copy) and a stand-in AIR file."""
    with open(tmp_path / "r.jsonl.blobs", "wb") as f:
        a = _put(f, bytes(range(80)))
        g = _put(f, RAW * 4)
    b0 = {**_line(buffers=[BufferBinding(0, 64, offset=16, buffer_id="0xa", alloc_length=80, data_valid=True)])["buffers"][0],
          "blob": {"id": a, "start": 0, "len": 80}}
    b1 = {**_line(buffers=[BufferBinding(1, 64, buffer_id="0xb", alloc_length=64)])["buffers"][0], "snap": "gpu"}
    line = {**_line(dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                    library_kind="source", source="kernel void k() {}"), "buffers": [b0, b1], "fmt": 2}
    rec = _rec(tmp_path, [json.dumps({**_line(seq=1), "fmt": 2}), json.dumps(line)], [START])
    Path(f"{rec}.gpu.jsonl").write_text(json.dumps({"seq": 0, "pid": 1, "epoch": 0, "buffer": "0xb", "start": 0,
                                                    "status": 4, "blob": g, "len": 64, "data": None}) + "\n")
    air = tmp_path / "k.ll"
    air.write_text("; AIR\n")
    (d,) = [x for x in iter_dispatches(rec) if x.seq == 0]
    assert [(b.exact(), len(b.data_before or b"")) for b in d.buffers] == [(True, 16), (True, 0)]
    return rec, d, air


def _set(cert, path, value):
    c = copy.deepcopy(cert)
    *keys, last = path
    x = c
    for k in keys:
        x = x[k]
    if value is KeyError:
        del x[last]
    else:
        x[last] = value
    return c


def test_certificate_hashes_and_facts_are_checked(bins, oob, tmp_path):
    rec, d, air = oob
    cert = _cert(rec, d, air=air)
    verdict, out = check(bins, cert, tmp_path)
    assert verdict == "cannot check" and "replay:" in out
    v1 = {k: v for k, v in cert.items() if k not in ("air_path", "witness", "schedule")}
    v1["schema_version"] = 1
    assert "names no AIR file" in check(bins, v1, tmp_path)[1]          # found by key, hashes checked
    moved = tmp_path / "moved"
    moved.mkdir()
    for f in tmp_path.glob("r.jsonl*"):
        shutil.copy(f, moved / f.name)
    assert "replay:" in check(bins, _set(cert, ("recording",), "/nonexistent"), tmp_path,
                              moved / "r.jsonl")[1]
    for path, value, verdict, why in [
        (("finding", "thread"), [[1, 0, 0], [0, 0, 0]], "refuted", "outside the launch"),
        (("finding", "thread"), [[0, 0, 0], [4, 0, 0]], "refuted", "outside the launch"),
        (("witness", "threadgroups"), [[0, 0, 0], [0, 2, 0]], "refuted", "outside the launch"),
        (("finding", "fact", "offset"), 60, "refuted", "lies inside size 64"),
        (("finding", "fact", "size"), 32, "refuted", "not a size the recording gives buffer(0)"),
        (("finding", "fact", "size"), 80, "refuted", "lies inside"),       # alloc_length: inside
        (("finding", "kind"), "launch-limit", "cannot check", "replay:"),   # not of the launch check
        (("finding", "tier"), "suspect", "cannot check", "only DEFINITE"),
        (("dispatch", "line", "offset"), 0, "cannot check", "line differs"),
        (("dispatch", "line", "sha256"), "0" * 64, "cannot check", "line differs"),
        (("dispatch", "grid"), [8, 1, 1], "cannot check", "differs in grid"),
        (("dispatch", "source_sha256"), None, "cannot check", "differs in source"),
        (("inputs", 0, "sha256"), "0" * 64, "cannot check", "bytes differ"),
        (("inputs", 0, "bytes"), 63, "cannot check", "not the 63"),         # a snapshot is all of it
        (("inputs", 0, "before_sha256"), "0" * 64, "cannot check", "before its offset differ"),
        (("inputs", 0, "before_sha256"), KeyError, "cannot check", "omits before_sha256"),
        (("inputs", 1, "from"), "chained", "cannot check", "chained replay"),
        (("inputs", 1, "buffer_id"), "0xc", "cannot check", "differ from the recorded bindings"),
        (("inputs", 1, "buffer_id"), KeyError, "cannot check", "differ from the recorded bindings"),
        (("inputs", 1, "length"), KeyError, "cannot check", "differ from the recorded bindings"),
        (("inputs", 1, "length"), 32, "cannot check", "differ from the recorded bindings"),
        (("finding", "tier"), KeyError, "cannot check", "only DEFINITE"),
        (("inputs",), [], "cannot check", "differ from the recorded bindings"),
        (("air_sha256",), "0" * 64, "cannot check", "AIR differs"),
        (("air_path",), "/nonexistent.ll", "cannot check", "AIR file is gone"),
        (("recording",), "/nonexistent.jsonl", "cannot check", "recording not found"),
        (("dispatch", "seq"), KeyError, "cannot check", "malformed"),
        (("schema_version",), 3, "cannot check", "not a version-1 or -2"),
    ]:
        got, out = check(bins, _set(cert, path, value), tmp_path)
        assert (got, why in out) == (verdict, True), (path, value, out)


def test_window_and_unordered_inputs(bins, oob, tmp_path):
    """A window: the bytes the interpreter got are a prefix. An unordered GPU copy the interpreter
    narrowed to exact bytes: Lean's reader does not narrow it (hazardcheck `untaint` does, with the AIR),
    so it cannot check; one the interpreter read as inexact (`valid` false) is inexact here too."""
    rec, d, air = oob
    cert = _cert(rec, d, air=air)
    win = _set(_set(cert, ("inputs", 1, "from"), "window"), ("inputs", 1, "bytes"), 16)
    win["inputs"][1]["sha256"] = hashlib.sha256(RAW).hexdigest()
    assert "replay:" in check(bins, win, tmp_path)[1]
    g = Path(f"{rec}.gpu.jsonl")
    g.write_text(json.dumps({**json.loads(g.read_text()), "unordered": [1]}) + "\n")
    assert "unordered GPU copy" in check(bins, cert, tmp_path)[1]
    assert "unordered GPU copy" in check(bins, _set(cert, ("inputs", 1, "valid"), True), tmp_path)[1]
    assert "replay:" in check(bins, _set(cert, ("inputs", 1, "valid"), False), tmp_path)[1]


def test_launch_limit_is_verified_from_the_grid(bins, tmp_path):
    """A launch-limit finding of the launch check needs no evaluator: an axis of the grid has
    more than 2^32-1 threads, read from the recording by Lean."""
    rec = _rec(tmp_path, [json.dumps({**_line(grid=(1 << 23, 1, 1), threads_per_threadgroup=(1024, 1, 1)),
                                      "fmt": 2})], [START])
    (d,) = list(iter_dispatches(rec))
    cert = _cert(rec, d, kind="launch-limit", thread=((0, 0, 0), (0, 0, 0)), fact={})
    cert["finding"]["source"] = "launch"
    assert check(bins, cert, tmp_path)[0] == "verified"
    small = _rec(tmp_path, [json.dumps({**_line(grid=(1 << 21, 1, 1), threads_per_threadgroup=(1024, 1, 1)),
                                        "fmt": 2})], [START])
    (d,) = list(iter_dispatches(small))
    cert = _cert(small, d, kind="launch-limit", thread=((0, 0, 0), (0, 0, 0)), fact={})
    cert["finding"]["source"] = "launch"
    assert check(bins, cert, tmp_path) == ("refuted", "refuted: no axis of the grid has more than 2^32-1 threads\n")


@pytest.mark.toolchain
def test_analysis_certificate(bins, tmp_path, capsys):
    """A certificate `analyze --witness` writes: Lean checks it and replays the witness (a float
    kernel: the replay's integer primitives cannot, Sem/Concrete.lean can); `airlean verify` takes
    Lean's verdict or re-checks it in Python and says so, and takes Lean's refutation."""
    from test_verify import SRC

    from airlean import cli
    from airlean.analyze import analyze_dispatches
    from airlean.dispatch import load_jsonl
    rec = tmp_path / "r.jsonl"
    d = Dispatch(kernel="diff", library_kind="source", source=SRC, dispatch_kind="threads",
                 grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
                 buffers=[BufferBinding(0, 256, buffer_id="0xa", alloc_length=256,
                                        data=struct.pack("<64f", *range(64)), data_valid=True),
                          BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=bytes(256),
                                        data_valid=True)])
    rec.write_text(d.to_json() + "\n")
    out = analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)
    ((_f, cert),) = out.certificates
    verdict, text = check(bins, cert, tmp_path)
    assert verdict in ("verified", "cannot check") and "replay:" in text
    p = tmp_path / "c.json"
    p.write_text(json.dumps(cert))
    assert cli.main(["verify", str(p)]) == 0
    assert "replay:" in capsys.readouterr().out
    p.write_text(json.dumps(_set(cert, ("finding", "fact", "offset"), 252)))
    assert cli.main(["verify", str(p)]) == 1
    assert "lies inside size 256 (Lean)" in capsys.readouterr().out
