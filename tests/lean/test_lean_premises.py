"""Premises of CONFIRMED that verdictcheck derives itself: the atomics of a
kernel's AIR (AirFacts.atomicsOf), stage D's element types and comparison of bytes (StageD),
the validation triage, the neighbour fill and the live-validation tier (Replays), each against the
Python that decided it before (tests/stage_d_ref.py, tests/premises_ref.py)."""
from __future__ import annotations

import math
import random
import struct
from pathlib import Path

import leandiff
import numpy as np
import premises_ref as P
import pytest
import stage_d_ref as R

from airlean.dispatch import SUSPECT, BufferBinding, Dispatch, Finding
from airlean.gpu.diffexec import DiffOptions, InterpRun, View
from airlean.lean import verdict

LEANDIFF = leandiff.corpus_dir()
CORPUS = sorted(LEANDIFF.glob("*/kernel.ll"))


def _parse(ll: Path):
    from air_ref.parse import parse_module
    return parse_module(ll.read_text(), str(ll))


def _declared_unknown(module) -> bool:
    """A declared function that is not an AIR or LLVM intrinsic, or an indirect call: code the
    module does not hold."""
    if any(fn.is_decl and not fn.name.startswith(("air.", "llvm.")) for fn in module.functions.values()):
        return True
    return any(ins.op == "call" and not (ins.extra.get("callee") or "")
               for fn in module.functions.values() if not fn.is_decl for b in fn.blocks for ins in b.instrs)


# ------------------------------------------------------------------ atomics (nondeterminism)

def test_atomics_of_the_corpus():
    """verdictcheck's atomics of a whole module: True where the Python scan finds an atomic, False
    only where neither the scan nor the old text test does, unknown only for code outside the
    module (an external or indirect call)."""
    assert CORPUS
    seen = {True: 0, False: 0, None: 0}
    for ll in CORPUS:
        lean = verdict.decide("atomics", {"op": "atomics", "ll": str(ll)})["atomics"]
        try:
            m = _parse(ll)
        except Exception:  # noqa: BLE001 - the Python parser rejects it: Lean must not say False
            assert lean is not False, ll
            continue
        ref = R._module_uses_atomics(m)
        text = R.uses_atomics_text(ll.read_text())
        seen[lean] += 1
        if lean is None:
            assert _declared_unknown(m), ll
        else:
            assert lean == ref, ll
            if lean is False:
                assert not text, ll
    assert seen[True] and seen[False], seen


def test_atomics_of_no_file_is_unknown(tmp_path):
    assert verdict.decide("atomics", {"op": "atomics", "ll": None})["atomics"] is None
    assert verdict.decide("atomics", {"op": "atomics", "ll": str(tmp_path / "none.ll")})["atomics"] is None
    (tmp_path / "bad.ll").write_text("not AIR")
    assert verdict.decide("atomics", {"op": "atomics", "ll": str(tmp_path / "bad.ll")})["atomics"] is None


def _nondet(ll, **kw):
    req = dict(op="nondet", exact=True, plain_ok=True, ll=ll, differs=True, fixups=False, oob=False)
    req.update(kw)
    return verdict.decide("nondet", req)["tier"] or "suspect"      # gpucheck.nondet_tier


def test_nondet_tier_reads_the_atomics_itself():
    """A race from repeats is CONFIRMED only on AIR verdictcheck reads as atomics-free
    (Verdict.AirFacts.nondet_atomics_free)."""
    atomic = next(ll for ll in CORPUS if R.uses_atomics_text(ll.read_text()))
    clean = LEANDIFF / "k-13b8c9c1b9" / "kernel.ll"
    assert _nondet(str(clean)) == "confirmed"
    assert _nondet(str(atomic)) == "suspect"
    assert _nondet(None) == "suspect"
    assert _nondet(str(clean), exact=False) == "suspect"
    assert _nondet(str(clean), fixups=True) == "suspect"


# ------------------------------------------------------------------ stage D: element types

def _facts(ll, kernel):
    return verdict.decide("air facts", {"op": "air_facts", "ll": str(ll), "kernel": kernel})


def test_stage_d_types_of_the_corpus():
    """Element types, byte bindings and the single device store type of each kernel, read by
    verdictcheck, equal the Python helpers' on the functions the kernel reaches."""
    from air_ref.parse import list_kernels, load_kernel
    n = 0
    for ll in CORPUS:
        for kernel in list_kernels(str(ll)):
            try:
                m = load_kernel(str(ll), kernel)
            except Exception:  # noqa: BLE001
                continue
            a = _facts(ll, kernel)
            assert a["parsed"], ll
            kinds = R.binding_float_kinds(m, kernel)
            sizes = R.binding_elem_sizes(m, kernel)
            assert {i: (k, s) for i, k, s in a["types"]} == {i: (kinds.get(i), s) for i, s in sizes.items()}, ll
            byte = set(R.binding_store_kinds(m, kernel)) if R.device_store_kind(m) else None
            if byte is not None:
                assert set(a["bytes"]) >= byte, ll
            if a["kernel_atomics"] is not None:
                assert a["store_kind"] == R.device_store_kind(m), ll
            else:
                assert a["store_kind"] is None or a["store_kind"] == R.device_store_kind(m), ll
            n += 1
    assert n > 50


# ------------------------------------------------------------------ stage D: the comparison

LL = """target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"
define void @k(float addrspace(1)* %f, half addrspace(1)* %h, i8 addrspace(1)* %c, i32 addrspace(1)* %n, i32 %gid) {
  %p = getelementptr inbounds float, float addrspace(1)* %f, i32 %gid
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, half addrspace(1)*, i8 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6, !7}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"f"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 2, !"air.arg_type_align_size", i32 2, !"air.arg_type_name", !"half", !"air.arg_name", !"h"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"char", !"air.arg_name", !"c"}
!6 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"n"}
!7 = !{i32 4, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
"""

_FLOATS = [0.0, -0.0, 1.0, -1.0, 1.0000001, 3.5, 1e-30, 6e-8, 65504.0, math.inf, -math.inf, math.nan, 1e38, 2.5e-45]


def _value(kind: str, rng) -> bytes:
    x = rng.choice(_FLOATS) * rng.choice([1.0, 1.0, 1.0 + 2 ** -20, 1.001])
    if kind == "float":
        return struct.pack("<f", x if abs(x) < 3.4e38 or math.isinf(x) or x != x else math.inf)
    if kind == "half":
        try:
            return struct.pack("<e", x)
        except OverflowError:
            return struct.pack("<e", math.inf)
    return bytes(rng.getrandbits(8) for _ in range(4))


def _near(raw: bytes, rng) -> bytes:
    """raw, or a value near it, or other bytes."""
    r = rng.random()
    if r < 0.5:
        return raw
    if r < 0.8:
        v = bytearray(raw)
        v[0] ^= 1 << rng.randrange(3)
        return bytes(v)
    return bytes(rng.getrandbits(8) for _ in raw)


def _view(n, esz, kind, rng):
    data, cls, g = bytearray(), bytearray(), bytearray()
    for _ in range(n // esz):
        raw = _value(kind, rng)[:esz] if kind in ("float", "half") else bytes(rng.getrandbits(8) for _ in range(esz))
        c = rng.choice([0, 1, 1, 1, 2, 3])
        cs = bytes([c] * esz) if rng.random() < 0.9 else bytes(rng.choice([0, 1, 2]) for _ in range(esz))
        data += raw
        cls += cs
        g += _near(raw, rng)
    return bytes(data), bytes(cls), bytes(g)


def _run(views: dict) -> InterpRun:
    return InterpRun("strict", {i: View(d, c, bytearray(1 if x else 0 for x in c)) for i, (d, c) in views.items()},
                     [], None, [], [(0, 0, 0)], 1, 0.0, 0)


def _write(tmp: Path, name: str, r: InterpRun) -> dict:
    p = tmp / name
    p.mkdir()
    for i, v in r.views.items():
        (p / f"{i}.data").write_bytes(v.data)
        (p / f"{i}.cls").write_bytes(v.state)
    return {"dir": str(p), "indices": sorted(r.views), "branch": None, "dst": None, "nonterminating": False,
            "tgs_run": 1, "rounded": 0, "round_failed": False, "findings": []}


def _bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def _float(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def _same_float(a, b):
    return (a != a and b != b) or a == b


@pytest.mark.parametrize("seed", range(40))
def test_stage_d_against_the_python_comparison(tmp_path, seed):
    """One launch of random reference bytes, byte classes and GPU outputs (two runs, some bytes
    nondeterministic; aliasing bindings of one MTLBuffer): verdictcheck's kinds, compared bytes,
    exact mismatches, tainted bytes, approximate candidates and Monte-Carlo judgement equal the
    Python's."""
    from air_ref.parse import load_kernel
    rng = random.Random(seed)
    ll = tmp_path / "k.ll"
    ll.write_text(LL)
    module = load_kernel(str(ll), "k")
    sizes = {0: (4, "float"), 1: (2, "half"), 2: (1, None), 3: (4, None)}
    n = {i: rng.choice([0, 1, 3, 8]) * 4 for i in sizes}
    alias = rng.random() < 0.3
    bufs = [BufferBinding(index=i, length=n[i], offset=(4 if alias and i == 3 else 0),
                          buffer_id=("same" if alias and i in (0, 3) else f"b{i}")) for i in sizes]
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
                 buffers=bufs)
    a, b, gpu0, gpu1 = {}, {}, {}, {}
    for i, (esz, kind) in sizes.items():
        vk = kind or ("float" if i == 2 and rng.random() < 0.5 else None)   # char bytes holding floats
        data, cls, g = _view(n[i], 4 if vk == "float" else esz, vk, rng)
        a[i] = (data, cls)
        b[i] = (data, bytes(rng.choice([0, 1, 1, 2]) if c else 0 for c in cls))
        gpu0[i] = g
        gpu1[i] = g if rng.random() < 0.6 else bytes(x ^ (rng.random() < 0.1) for x in g)
    A, B = _run(a), _run(b)
    mcs = [_run({i: (bytes(_near(v[0][k:k + 1], rng)[0] if rng.random() < 0.2 else v[0][k] for k in range(len(v[0]))),
                     v[1]) for i, v in a.items()}) for _ in range(3)]
    opts = DiffOptions()
    gdirs = []
    for k, g in enumerate((gpu0, gpu1)):
        p = tmp_path / f"g{k}"
        p.mkdir()
        for i, x in g.items():
            (p / f"{i}.bin").write_bytes(x)
        gdirs.append({"dir": str(p), "indices": sorted(g)})
    req = {"op": "stage_d", "ll": str(ll), "kernel": "k",
           "bindings": [[x.index, x.offset, x.buffer_id] for x in bufs], "dispatch_kind": "threads",
           "grid": [1, 1, 1], "tpt": [1, 1, 1], "fixups": 0,
           "tol": [_bits(opts.tol_spread), _bits(opts.tol_ulps), _bits(opts.tol_rel)], "gpu": gdirs,
           "a": _write(tmp_path, "a", A), "b": _write(tmp_path, "b", B),
           "mc": [_write(tmp_path, f"mc{j}", m) for j, m in enumerate(mcs)], "models": []}
    got = verdict.decide("stage D", req)

    outs = [gpu0, gpu1]
    kinds, inferred, order, nexact, nondet, exact, dets = R.classify(module, "k", d, A, outs)
    assert {int(i): k for i, k in got["kinds"].items()} == kinds
    assert {int(i): k for i, k in got["inferred"].items()} == inferred
    assert got["order"] == order
    assert (got["exact_bytes"], got["nondet_bytes"]) == (nexact, nondet)
    assert {int(i): [tuple(e) for e in es] for i, es in got["exact"].items()} == exact
    # tainted bytes and the approximate path
    need_b, teq = False, 0
    for i in order:
        v, g = A.views[i], gpu0[i]
        tb = (np.frombuffer(bytes(v.written), np.uint8).astype(bool) & (np.frombuffer(v.state, np.uint8) >= 2)
              & dets[i])
        neq = int((tb & (np.frombuffer(v.data, np.uint8) != np.frombuffer(g, np.uint8)[:len(v.data)])).sum())
        teq += int(tb.sum()) - neq
        need_b |= bool(neq and i in kinds)
    assert (got["need_b"], got["tainted_equal_bytes"]) == (need_b, teq)
    cands, nap = {}, 0
    for i in order:
        if i in kinds:
            c, cl = R._approx_candidates(A.views[i], B.views[i], gpu0[i], dets[i], kinds[i], opts)
            nap += c
            if cl:
                cands[i] = cl
    assert got["approx_elems"] == nap
    assert {int(i): c for i, c in got["cands"].items()} == cands
    bad = {}
    for i, cl in cands.items():
        x = R.mc_judge(A.views[i], gpu0[i], [m.views.get(i) for m in mcs], cl, kinds[i], opts)
        if x:
            bad[i] = x
    gb = {int(i): [(e0, _float(s), _float(t)) for e0, s, t in xs] for i, xs in got["approx_bad"].items()}
    assert gb.keys() == bad.keys()
    for i in bad:
        assert len(gb[i]) == len(bad[i])
        for (e0, s, t), (f0, s2, t2) in zip(gb[i], bad[i]):
            assert e0 == f0 and _same_float(s, s2) and _same_float(t, t2), (i, e0, s, t, s2, t2)
    # caps and tiers: each finding's tier is the mismatch decision (Verdict.decide) on the
    # Python's caps, elements and coverage
    caps = R._caps(d, A, R._module_uses_atomics(module))
    assert got["caps"] == caps
    want = [("exact", i, es) for i, es in exact.items()] + [
        ("approx", i, [(e0, e0 + R._SCALARS[kinds[i]], True) for e0, *_ in xs]) for i, xs in bad.items()]
    assert [(f["path"], f["binding"]) for f in got["found"]] == [(p, i) for p, i, _ in want]
    for f, (path, i, es) in zip(got["found"], want):
        v, g = A.views[i].data, gpu0[i]
        dec = verdict.decide("mismatch", {
            "op": "mismatch", "path": path, "kind": kinds.get(i), "caps": caps, "full": True, "mis": False,
            "elements": [[e1 - e0, int.from_bytes(v[e0:e1], "little"), int.from_bytes(g[e0:e1], "little"), w]
                         for e0, e1, w in es]})
        assert (f["tier"], f["rule"], f["signatures"]) == (dec["tier"], dec["rule"], dec["signatures"])
    assert "confirmed" in {f["tier"] for f in got["found"]} or not got["found"] or seed % 7


def test_stage_d_without_the_module_caps_every_finding(tmp_path):
    """No `.ll` verdictcheck can read: atomics are not known, so no finding is CONFIRMED."""
    a = {0: (struct.pack("<f", 1.0), bytes([1] * 4))}
    A = _run(a)
    g = tmp_path / "g"
    g.mkdir()
    (g / "0.bin").write_bytes(struct.pack("<f", 2.0))
    req = {"op": "stage_d", "ll": str(tmp_path / "missing.ll"), "kernel": "k", "bindings": [[0, 0, "x"]],
           "dispatch_kind": "threads", "grid": [1, 1, 1], "tpt": [1, 1, 1], "fixups": 0,
           "tol": [_bits(0.0)] * 3, "gpu": [{"dir": str(g), "indices": [0]}], "a": _write(tmp_path, "a", A),
           "b": None, "mc": None, "models": []}
    got = verdict.decide("stage D", req)
    assert got["caps"] and got["caps"][0].startswith("atomics")
    assert got["found"] and all(f["tier"] == SUSPECT for f in got["found"])


# ------------------------------------------------------------------ triage, fill, live

_SPACES = ["'device' or 'constant'", "'threadgroup'", "'device'"]


def _msg(op, space, off, fn):
    return (f"Invalid Metal usage: Invalid {op} in {space} address space at offset {off}, "
            f"executing compute function: \"{fn}\"")


def _triage_request(f, d, status, msgs, sure):
    from airlean.analyze import _triage_request
    req = _triage_request(f, d)
    req.update(status=status, messages=msgs, sure=sure)
    return req


@pytest.mark.parametrize("seed", range(300))
def test_triage_against_the_python_verdict(seed):
    rng = random.Random(seed)
    bufs = []
    for i in range(rng.randint(1, 3)):
        n = rng.choice([8, 16, 32])
        exact = rng.random() < 0.9
        bufs.append(BufferBinding(index=i, length=n, offset=rng.choice([0, 0, 8]),
                                  buffer_id=rng.choice(["1", "2", f"u{i}"]),
                                  alloc_length=rng.choice([None, n + 8, 4]),
                                  data=b"\0" * n if exact else None, data_valid=exact))
    extra = {"textures": [{"type": rng.choice([2, 3]), "buffer": "1"}]} if rng.random() < 0.1 else {}
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
                 buffers=bufs, extra=extra)
    off = rng.choice([-4, 0, 8, 16, 24, 32, 40, None])
    f = Finding(kind=rng.choice(["oob-read", "oob-write", "race"]), tier="suspect", kernel="k", message="m",
                details=dict(alloc=rng.choice(["buffer(0)", "buffer(1)", "buffer(7)", "tg0"]), offset=off,
                             bytes=rng.choice([None, 1, 4]), size=rng.choice([None, 8, 16, 48])))
    status = rng.choice(["validation", "ok", "error"])
    msgs = [_msg(rng.choice(["load", "store"]), rng.choice(_SPACES), rng.choice([0, 8, 16, 24, 32, 40]),
                 rng.choice(["k", "other"])) for _ in range(rng.randint(0, 3))]
    sure = rng.random() < 0.8
    got = verdict.decide("triage", _triage_request(f, d, status, msgs, sure))
    assert got["applies"] == P.triage_applies(f, d)
    assert got["verdict"] == P.validation_verdict(f, d, status, msgs, sure)


@pytest.mark.parametrize("seed", range(200))
def test_fill_against_the_python_conclusion(tmp_path, seed):
    from airlean.gpu.check import _fill_request
    rng = random.Random(seed)
    n = rng.choice([8, 16])
    exact = rng.random() < 0.9
    b = BufferBinding(index=0, length=n, offset=rng.choice([0, 4]), alloc_length=rng.choice([None, n, n + 16]),
                      data=b"\0" * n if exact else None, data_valid=exact)
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), buffers=[b])
    offset, nbytes, write = rng.choice([0, 8, 16, 20, 32]), rng.choice([1, 4]), rng.random() < 0.5
    req = _fill_request(d, 0, offset, nbytes, write)
    runs = []
    for k, s in enumerate((0xA5, 0x5A, 0xA5, 0x5A)):
        own = bytes(rng.choice([0, 1]) for _ in range(n))
        claimed = bytes([s]) * nbytes if rng.random() < 0.7 else bytes([0]) * nbytes
        others = {1: bytes([rng.choice([0, s, s])])}
        runs.append((own, claimed, others))
        p = tmp_path / str(k)
        p.mkdir()
        (p / "own").write_bytes(own)
        (p / "claimed").write_bytes(claimed)
        (p / "b1").write_bytes(others[1])
        req["runs"].append({"claimed": str(p / "claimed"), "outputs": [[0, str(p / "own")], [1, str(p / "b1")]]})
    got = verdict.decide("fill", req)
    applies = P.fill_applies(b, offset, nbytes)
    assert got["applies"] == applies
    if not applies:
        assert got["observed"] is None
        return
    want = P.fill_observed(write, nbytes, runs)
    assert got["observed"] == want["observed"]
    if not write:
        assert (got["stable"], got["differs"]) == (want["stable"], want["differs"])


@pytest.mark.parametrize("seed", range(100))
def test_live_tiers_against_the_python_rule(seed):
    from airlean.gpu.check import _parse_validation, finding_kind
    rng = random.Random(seed)
    reps, want = [], []
    for i in range(rng.randint(1, 3)):
        lines = [_msg(rng.choice(["load", "store"]), rng.choice(_SPACES), 8, "k")
                 if rng.random() < 0.8 else "Stack Overflow executing compute function: \"k\""]
        lines += ["* frame #0: k() at k.metal:3"] * rng.randint(0, 1)
        apple = rng.random() < 0.2
        codes = {rng.choice(["c1", "c2"]) for _ in range(rng.randint(1, 2))}
        reps.append({"lines": lines, "apple": apple, "codes": sorted(codes)})
        msgs = [s for s in lines if not s.startswith("* frame #")][:1] + [s for s in lines if s.startswith("* frame #")]
        want.append([P.live_tier(i, finding_kind(v["op"]), apple, codes)
                     for v in _parse_validation(msgs) or [{"op": "?"}]])
    got = verdict.decide("live", {"op": "live", "reports": reps})["reports"]
    assert [[v["tier"] for v in r] for r in got] == want
