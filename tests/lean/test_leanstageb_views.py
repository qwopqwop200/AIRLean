"""Stage B on the Lean finder (airlean/lean/stageb.py) on views of one MTLBuffer that no single
device view covers: bindings with logical lengths at different offsets (two device views,
overlapping or disjoint; a device and a constant view). The interpreter (the test reference)
shares the MTLBuffer's bytes, byte states and race records among the views
(`Machine._setup_args`, `_link_views`); the finder holds them in a holder allocation of the whole
store (`Rec.FinderCase.views`) and must give the interpreter's findings, messages and details.
Needs `lake` (marker lean)."""
from __future__ import annotations

import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from sem_ref import run_dispatch
from test_leanstageb import _view
from test_sem_ir import DECLS, DL

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.engine.runopts import SemOptions
from airlean.lean import stageb as leanstageb

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module", autouse=True)
def built():
    leanstageb.ready()


def _md(space2):
    return f"""
!air.kernel = !{{!0}}
!0 = !{{void (i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace({space2})*, i32)* @k, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5, !6}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"x"}}
!5 = !{{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"{'air.read' if space2 == 2 else 'air.read_write'}", !"air.address_space", i32 {space2}, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"y"}}
!6 = !{{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}}
"""


def _mod(body, space2=1):
    hdr = (f"define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %x, "
           f"i32 addrspace({space2})* %y, i32 %gid) {{\n")
    return parse_module(DL + hdr + body + "\n}\n" + DECLS + _md(space2), "t.ll")


def _launch(xv, yv, n=4, tpg=None, alloc=64, data=True):
    """x at offset xv[0] with logical length xv[1], y at yv[0] with yv[1], both of MTLBuffer
    "b" of `alloc` bytes holding 0, 1, 2, ... as int32 (or nothing recorded: `data` False)."""
    mem = b"".join(i.to_bytes(4, "little") for i in range(alloc // 4))

    def view(idx, off, ln):
        return BufferBinding(idx, alloc - off, offset=off, buffer_id="b", alloc_length=alloc,
                             data=mem[off:] if data else None, data_valid=data, logical_length=ln)
    return Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                    threads_per_threadgroup=tpg or (n, 1, 1),
                    buffers=[BufferBinding(0, 4 * 64, data=bytes(4 * 64), data_valid=True),
                             view(1, *xv), view(2, *yv)])


def _both(m, d):
    want = run_dispatch(m, d, options=SemOptions(fills=()))
    got = leanstageb.run_dispatch(air_file(m), d, options=SemOptions(fills=()))
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want)
    assert got.threadgroups_run == want.threadgroups_run
    return want


# y[gid] = 100 + gid, then out[x[k + gid]] = 1 (out holds 64 ints): out of bounds only where x
# reads what y stored
STORE_THEN_READ = """  %yp = getelementptr inbounds i32, i32 addrspace(1)* %y, i32 %gid
  %s = add i32 %gid, 100
  store i32 %s, i32 addrspace(1)* %yp, align 4
  %k = add i32 %gid, {k}
  %xp = getelementptr inbounds i32, i32 addrspace(1)* %x, i32 %k
  %v = load i32, i32 addrspace(1)* %xp, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v
  store i32 1, i32 addrspace(1)* %op, align 4
  ret void"""


@pytest.mark.parametrize("xv,yv,k,want", [
    ((0, 32), (16, 32), 4, ["oob-write"]),     # overlapping: x[4..7] is y[0..3]
    ((16, 32), (0, 32), 0, []),                # overlapping, y first: x[0..3] is y[4..7]
    ((0, 16), (32, 16), 0, []),                # disjoint
    ((32, 16), (0, 16), 0, []),                # disjoint, y first
], ids=["overlap", "overlap-y-first", "disjoint", "disjoint-y-first"])
def test_two_device_views(xv, yv, k, want):
    r = _both(_mod(STORE_THEN_READ.format(k=k)), _launch(xv, yv))
    assert sorted({f.kind for f in r.findings if f.tier == DEFINITE}) == want


def test_a_view_past_another_is_out_of_bounds_of_its_own_length():
    """x[gid + 4] past x's logical length (16 bytes) reaches y's bytes: an oob-read of x."""
    body = """  %k = add i32 %gid, 4
  %xp = getelementptr inbounds i32, i32 addrspace(1)* %x, i32 %k
  %v = load i32, i32 addrspace(1)* %xp, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %op, align 4
  ret void"""
    r = _both(_mod(body), _launch((0, 16), (16, 16)))
    assert [f.kind for f in r.findings] == ["oob-read"]


def test_a_device_and_a_constant_view_neither_whole():
    """x (device) from byte 16, y (constant) from byte 0: what x stores, y reads back."""
    body = """  %xp = getelementptr inbounds i32, i32 addrspace(1)* %x, i32 %gid
  %s = add i32 %gid, 100
  store i32 %s, i32 addrspace(1)* %xp, align 4
  %k = add i32 %gid, 4
  %yp = getelementptr inbounds i32, i32 addrspace(2)* %y, i32 %k
  %v = load i32, i32 addrspace(2)* %yp, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v
  store i32 1, i32 addrspace(1)* %op, align 4
  ret void"""
    r = _both(_mod(body, 2), _launch((16, 32), (0, 32)))
    assert [(f.kind, f.tier) for f in r.findings] == [("oob-write", DEFINITE)]


def test_generated_bytes_of_two_views_are_suspect():
    """Nothing recorded: the bytes are generated, the index read through x is not exact."""
    r = _both(_mod(STORE_THEN_READ.format(k=0)), _launch((0, 32), (16, 32), data=False))
    assert all(f.tier == SUSPECT for f in r.findings)


# threads 0..31 write x[8], threads 32..63 write y[0]: the same bytes when y starts 32 bytes on
RACE = """  %lo = icmp ult i32 %gid, 32
  br i1 %lo, label %a, label %b
a:
  %xp = getelementptr inbounds i32, i32 addrspace(1)* %x, i32 8
  store i32 %gid, i32 addrspace(1)* %xp, align 4
  br label %e
b:
  store i32 %gid, i32 addrspace(1)* %y, align 4
  br label %e
e:
  ret void"""


@pytest.mark.parametrize("tpg", [(64, 1, 1), (32, 1, 1)], ids=["simd-groups", "threadgroups"])
def test_a_race_through_two_views(tpg):
    """(Threads 0 to 31 writing x[8] in lock-step are a SUSPECT race of their own.) The race of
    the two views names y, the view of the access that makes it, at its offset in y."""
    r = _both(_mod(RACE), _launch((0, 64), (32, 64), n=64, tpg=tpg, alloc=128))
    (f,) = [f for f in r.findings if f.tier == DEFINITE]
    assert f.kind == "race" and f.address == "buffer(2) 'y' (size 64) +0"


def test_no_race_through_two_views_of_other_bytes():
    r = _both(_mod(RACE), _launch((0, 64), (36, 64), n=64, tpg=(32, 1, 1), alloc=128))
    assert not [f for f in r.findings if f.tier == DEFINITE]


# threads 0..31 write x[8], threads 32..63 read y[0] (a device or constant view) into out
READ_RACE = """  %lo = icmp ult i32 %gid, 32
  br i1 %lo, label %a, label %b
a:
  %xp = getelementptr inbounds i32, i32 addrspace(1)* %x, i32 8
  store i32 %gid, i32 addrspace(1)* %xp, align 4
  br label %e
b:
  %v = load i32, i32 addrspace({space})* %y, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %op, align 4
  br label %e
e:
  ret void"""


@pytest.mark.parametrize("space", [1, 2], ids=["device", "constant"])
def test_a_read_through_another_view_races_only_through_a_device_view(space):
    """The interpreter records the accesses of device views alone (`Alloc.trk_r`)."""
    r = _both(_mod(READ_RACE.format(space=space), space),
              _launch((0, 64), (32, 64), n=64, tpg=(64, 1, 1), alloc=128))
    races = [f.address for f in r.findings if f.kind == "race" and f.tier == DEFINITE]
    assert races == (["buffer(2) 'y' (size 64) +0"] if space == 1 else [])


def test_a_constant_view_inside_the_whole_device_view():
    """x (device) is the whole MTLBuffer, y (constant) a view from byte 16 on, both with logical
    lengths: y's pointer is its own first byte (`Machine.view_start` is where it starts in the
    store)."""
    body = """  %k = add i32 %gid, 4
  %xp = getelementptr inbounds i32, i32 addrspace(1)* %x, i32 %k
  %s = add i32 %gid, 100
  store i32 %s, i32 addrspace(1)* %xp, align 4
  %yp = getelementptr inbounds i32, i32 addrspace(2)* %y, i32 %gid
  %v = load i32, i32 addrspace(2)* %yp, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v
  store i32 1, i32 addrspace(1)* %op, align 4
  ret void"""
    r = _both(_mod(body, 2), _launch((0, 64), (16, 16)))
    assert [(f.kind, f.tier) for f in r.findings] == [("oob-write", DEFINITE)]


def _whole(n, tpg, alloc, extent, src="torch-input"):
    """x (device) and y bound to all of MTLBuffer "b" (no logical length), each with the tensor
    extent `extent` (torch208128's generated_kernel_0: out_ptr3 and in_ptr1 are one storage)."""
    mem = b"".join(i.to_bytes(4, "little") for i in range(alloc // 4))
    return Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=tpg,
                    buffers=[BufferBinding(0, 4 * 64, data=bytes(4 * 64), data_valid=True)]
                    + [BufferBinding(i, alloc, buffer_id="b", alloc_length=alloc, data=mem, data_valid=True,
                                     extent=extent, extent_src=src) for i in (1, 2)])


# threads 0..31 store y[8] + 1 to x[8], threads 32..63 read y[8] into out: x and y are one storage
WHOLE_RACE = """  %lo = icmp ult i32 %gid, 32
  %yp = getelementptr inbounds i32, i32 addrspace(2)* %y, i32 8
  %v = load i32, i32 addrspace(2)* %yp, align 4
  br i1 %lo, label %a, label %b
a:
  %w = add i32 %v, 1
  %xp = getelementptr inbounds i32, i32 addrspace(1)* %x, i32 8
  store i32 %w, i32 addrspace(1)* %xp, align 4
  br label %e
b:
  %xq = getelementptr inbounds i32, i32 addrspace(1)* %x, i32 8
  %u = load i32, i32 addrspace(1)* %xq, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %u, i32 addrspace(1)* %op, align 4
  br label %e
e:
  ret void"""


@pytest.mark.parametrize("tpg", [(64, 1, 1), (32, 1, 1)], ids=["simd-groups", "threadgroups"])
def test_a_device_and_a_constant_view_of_a_tensor_race(tpg):
    """The whole MTLBuffer bound as a device and a constant argument, both with the tensor's
    extent: the device view holds the bytes; the race through it is DEFINITE."""
    r = _both(_mod(WHOLE_RACE, 2), _whole(64, tpg, 128, [0, 128]))
    assert ("race", DEFINITE) in [(f.kind, f.tier) for f in r.findings]


@pytest.mark.parametrize("extent", [[0, 64], [32, 128]], ids=["head", "tail"])
@pytest.mark.parametrize("src", ["torch-input", "torch-output"])
def test_views_of_a_tensor_in_part_of_its_buffer(extent, src):
    """The tensor's storage is part of the MTLBuffer: bytes outside an input's storage are stale
    (`_apply_extent`), in both views, and reading them is `oob-tensor`. The finding names the
    allocation read, which Lean knows only as the holder: it does not take that launch
    (`LeanEval`: a value read from a view); the others it gives as the interpreter."""
    body = """  %yp = getelementptr inbounds i32, i32 addrspace(2)* %y, i32 %gid
  %v = load i32, i32 addrspace(2)* %yp, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v
  store i32 1, i32 addrspace(1)* %op, align 4
  %xp = getelementptr inbounds i32, i32 addrspace(1)* %x, i32 %gid
  %u = load i32, i32 addrspace(1)* %xp, align 4
  %oq = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %u
  store i32 1, i32 addrspace(1)* %oq, align 4
  ret void"""
    m, d = _mod(body, 2), _whole(32, (32, 1, 1), 128, extent, src)
    want = run_dispatch(m, d, options=SemOptions(fills=()))
    got = leanstageb.run_dispatch(air_file(m), d, options=SemOptions(fills=()))
    if src == "torch-input":
        assert [f.kind for f in want.findings] == ["oob-tensor", "oob-tensor"]
        assert got.unsupported.startswith(leanstageb.NOT_TAKEN), got.unsupported
        assert "a value read from a view of an MTLBuffer" in got.unsupported, got.unsupported
        assert got.findings == []
    else:
        assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
        assert _view(got) == _view(want) == []


@pytest.mark.parametrize("shape", ["holder", "whole-extent"])
def test_the_case_is_the_references(shape, tmp_path):
    """leaneval's case of these launches (`Rec.FinderCase`, `Rec.Views`) is `leandiff._case`'s."""
    from sem_ref.machine import Machine
    from test_lean_finder_case import compare, set_up
    m, d = ((_mod(STORE_THEN_READ.format(k=4)), _launch((0, 32), (16, 32))) if shape == "holder"
            else (_mod(WHOLE_RACE, 2), _whole(64, (32, 1, 1), 128, [32, 128])))
    assert compare([set_up(Machine(m, d, SemOptions(), 3, 1000))], tmp_path) == 1
