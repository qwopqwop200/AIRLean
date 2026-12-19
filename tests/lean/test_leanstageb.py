"""Stage B on the Lean finder (airlean/lean/stageb.py) gives the interpreter's findings, message
and details included, or leaves the launch not analysed with Lean's reason. Needs `lake`
(marker lean)."""
from __future__ import annotations

import numpy as np
import pytest
from air_ref import air_file
from sem_ref import run_dispatch
from test_sem_ir import APPROX_UNINIT, GEP_OOB_BY_UNINIT, OOB_ARM, PART_INIT, PART_USE, SDIV_UNINIT, STORE, mod

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.lean import stageb as leanstageb

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module", autouse=True)
def built():
    leanstageb.ready()


def _launch(n=4, inp=None):
    inp = np.arange(n, dtype=np.int32) if inp is None else inp
    bufs = [BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True)]
    bufs.append(BufferBinding(1, 4 * n, data=None) if inp is False
                else BufferBinding(1, inp.nbytes, data=inp.tobytes(), data_valid=True))
    return Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                    threads_per_threadgroup=(n, 1, 1), buffers=bufs)


def _view(r):
    return [(f.kind, f.tier, f.line, f.thread, f.other_thread, f.address, f.message,
             {k: v for k, v in f.details.items() if k not in ("count", "math_tables")}) for f in r.findings]


OOB = """  %i = add i32 %gid, 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
DIV = """  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %q, align 4
  %z = sub i32 %x, %gid
  %v = udiv i32 7, %z
""" + STORE
UNINIT = """  %a = alloca i32, align 4
  %v = load i32, i32* %a, align 4
""" + STORE
ALLOCA_OOB = """  %a = alloca [2 x i32], align 4
  %e = getelementptr inbounds [2 x i32], [2 x i32]* %a, i32 0, i32 %gid
  store i32 5, i32* %e, align 4
  %v = load i32, i32* %e, align 4
""" + STORE


@pytest.mark.parametrize("body", [OOB, DIV, UNINIT, ALLOCA_OOB, GEP_OOB_BY_UNINIT, SDIV_UNINIT,
                                  APPROX_UNINIT],
                         ids=["oob", "div", "uninit", "alloca", "gep-oob-uninit", "sdiv-uninit",
                              "approx-uninit"])
def test_lean_engine_gives_the_interpreters_findings(body):
    m, d = mod(body), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert want.findings and _view(got) == _view(want)
    assert got.threadgroups_run == want.threadgroups_run and got.steps == want.steps


def test_lean_engine_gives_suspect_findings():
    """Generated inputs make the out-of-bounds index SUSPECT; Lean reports it as well."""
    body = """  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %q, align 4
  %i = add i32 %x, 100
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    m, d = mod(body), _launch(inp=False)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [f.tier for f in want.findings] == [SUSPECT]
    assert _view(got) == _view(want)


def test_lean_engine_decides_a_spin_wait_nothing_releases():
    """Threads that spin-wait on a flag nothing sets: the threadgroup is parked, then its
    spinners are given up on after the spin budget (`nonterminating`), as in the interpreter."""
    body = """  br label %spin
spin:
  %s = call i32 @air.atomic.global.load.i32(i32 addrspace(1)* %in, i32 0, i32 2, i32 0, i1 false)
  %c = icmp eq i32 %s, 0
  br i1 %c, label %spin, label %e
e:
  %v = add i32 %s, 0
""" + STORE
    m = mod(body, "declare i32 @air.atomic.global.load.i32(i32 addrspace(1)*, i32, i32, i32, i1)\n")
    d = _launch(4, inp=np.array([0, 0, 0, 0], np.int32))
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [f.kind for f in want.findings] == ["nonterminating"]
    assert _view(got) == _view(want) and got.steps == want.steps


@pytest.mark.toolchain
@pytest.mark.parametrize("kernel", ["spin_on_later", "spin_on_earlier", "spin_chain"])
def test_lean_engine_parks_threadgroups_as_the_interpreter(kernel):
    """A threadgroup spinning on another one's write is parked and resumed once the bytes it
    polls change; one released by a later threadgroup is an `occupancy-hang`."""
    from test_sem_sync import buf, module
    d = Dispatch(kernel=kernel, dispatch_kind="threadgroups", grid=(4, 1, 1),
                 threads_per_threadgroup=(32, 1, 1),
                 buffers=[buf(0, np.zeros(64, np.int32)), buf(1, np.array([0], np.int32)),
                          buf(2, np.zeros(64, np.int32))])
    want = run_dispatch(module(kernel), d)
    got = leanstageb.run_dispatch(air_file(module(kernel)), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want) and got.steps == want.steps
    assert got.threadgroups_run == want.threadgroups_run


@pytest.mark.parametrize("name", ["STRIDE", "POLL", "LATE_OOB", "COUNT"])
def test_lean_engine_runs_on_past_the_step_budget_as_the_interpreter(name):
    """Past its step budget a thread runs on to prove that it never terminates
    (`loops.prove_cycle`): a repeated state of a loop that reads no memory the kernel writes is
    a DEFINITE `infinite-loop`; one that polls written memory, or an out-of-bounds write made
    while proving, leaves a SUSPECT `nonterminating`. The launch stops there."""
    import test_sem_loops
    body = getattr(test_sem_loops, name, None) or """entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %n, %loop ]
  %n = add i32 %i, 1
  br label %loop"""
    m, d = mod(body), _launch(inp=np.array([0, 1, 2, 3], np.int32))
    want = run_dispatch(m, d, max_steps_per_thread=2000)
    got = leanstageb.run_dispatch(air_file(m), d, max_steps_per_thread=2000)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert {f.kind for f in want.findings} & {"infinite-loop", "nonterminating"}
    assert _view(got) == _view(want) and got.steps == want.steps
    assert got.threadgroups_run == want.threadgroups_run and got.notes == want.notes
    assert got.cut_threadgroup == want.cut_threadgroup


@pytest.mark.toolchain
def test_lean_engine_reports_a_two_word_atomic_add():
    """PyTorch's int64 atomic add as two 32-bit adds (low word, then high word): SUSPECT
    `atomic64-emulation` once a second thread does it on the same slot (`note_add32`)."""
    from test_sem_tiers import buf
    from test_sem_tiers import mod as tmod
    v = np.arange(1, 65, dtype=np.int64) << 31
    d = Dispatch(kernel="add_long", dispatch_kind="threads", grid=(64, 1, 1),
                 threads_per_threadgroup=(32, 1, 1),
                 buffers=[buf(0, np.zeros(2, np.uint32)), buf(1, v)])
    want = run_dispatch(tmod("add_long", False), d)
    got = leanstageb.run_dispatch(air_file(tmod("add_long", False)), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert any(f.kind == "atomic64-emulation" for f in want.findings)
    assert _view(got) == _view(want) and got.steps == want.steps


POISON = {
    "store": "  %v = add nsw i32 %gid, 2147483647\n" + STORE,
    "address": ("  %t = add i32 %gid, 30\n  %q = shl i32 1, %t\n  %i = and i32 %q, 3\n"
                "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
                "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void"),
    "branch": ("  %x = mul nsw i32 %gid, 1073741824\n  %c = icmp slt i32 %x, 0\n"
               "  br i1 %c, label %a, label %b\na:\n  %v = add i32 %gid, 0\n" + STORE
               + "\nb:\n  ret void"),
    "fptosi": ("  %f = sitofp i32 %gid to float\n  %g = fmul float %f, 1.0e+10\n"
               "  %v = fptosi float %g to i32\n" + STORE),
}


@pytest.mark.parametrize("body", POISON.values(), ids=POISON.keys())
def test_lean_engine_runs_on_poison_as_the_interpreter(body):
    """Poison an instruction makes is reported where it is used, and the run goes on with the
    bits the interpreter keeps (the wrapped result, 0 for an oversized shift, the integer part
    of an out-of-range float), with the interpreter's message for it."""
    m, d = mod(body), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert any(f.kind == "int-overflow" for f in want.findings)
    assert _view(got) == _view(want) and got.steps == want.steps


@pytest.mark.parametrize("lane", [0, 1])
def test_lean_engine_splits_partly_initialised_bytes_into_lanes(lane):
    """An i64 whose low half was stored, as two i32 lanes: the low lane is initialised, the high
    one is an uninitialised read (`c_bitcast`'s lanes of `part_shadow`)."""
    body = (PART_INIT + f"  %v = bitcast i64 %w to <2 x i32>\n"
            f"  %i = extractelement <2 x i32> %v, i32 {lane}\n" + PART_USE)
    m, d = mod(body), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert ("uninit-read" in {f.kind for f in want.findings}) == (lane == 1)
    assert _view(got) == _view(want)


TCOPY = """  %s = alloca [2 x i32], align 4
  %d = alloca i32, align 4
  store i32 0, i32* %d, align 4
  %e0 = getelementptr inbounds [2 x i32], [2 x i32]* %s, i64 0, i64 0
  store i32 0, i32* %e0, align 4
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %ip, align 4
  %c = icmp ne i32 %x, 12345
  %d8 = bitcast i32* %d to i8*
"""
COPY_USE = """  %v = load i32, i32* %d, align 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
TAINTED_COPY = {
    "under_branch": """  %s1 = getelementptr inbounds [2 x i32], [2 x i32]* %s, i64 0, i64 1
  %s8 = bitcast i32* %s1 to i8*
  br i1 %c, label %then, label %done
then:
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* %d8, i8* %s8, i64 4, i1 false)
  br label %done
done:
""",
    "tainted_source": """  %i = zext i1 %c to i64
  %e = getelementptr inbounds [2 x i32], [2 x i32]* %s, i64 0, i64 %i
  %s8 = bitcast i32* %e to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* %d8, i8* %s8, i64 4, i1 false)
""",
}


@pytest.mark.parametrize("copy", TAINTED_COPY.values(), ids=TAINTED_COPY.keys())
def test_lean_engine_copies_thread_memory_under_taint_as_the_interpreter(copy):
    """A memcpy on a tainted path or from a tainted address turns the uninitialised bytes it
    copies into a tainted poison-like value of its line (`_COPY_TAINT`): SUSPECT when used."""
    m, d = mod(TCOPY + copy + COPY_USE), _launch(1, inp=False)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [(f.kind, f.tier) for f in want.findings] == [("uninit-read", SUSPECT)]
    assert _view(got) == _view(want)


TG = "@tg = internal addrspace(3) global [64 x i32] undef, align 4\n"


def test_lean_engine_gives_threadgroup_races():
    """Races on threadgroup memory: across SIMD groups (DEFINITE at the write, then at the
    reads whose value reaches a store), within one (SUSPECT, lock-step), and a read whose value
    is discarded (SUSPECT, `unused_read`)."""
    body = """  %tp = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %gid
  store i32 %gid, i32 addrspace(3)* %tp, align 4
  %j = xor i32 %gid, 32
  %tq = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %j
  %v = load i32, i32 addrspace(3)* %tq, align 4
  %k = xor i32 %gid, 1
  %tr = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %k
  %u = load i32, i32 addrspace(3)* %tr, align 4
  %l = xor i32 %gid, 33
  %ts = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %l
  %w = load i32, i32 addrspace(3)* %ts, align 4
""" + STORE
    m, d = mod(body, TG), _launch(64)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert {f.details["rule"] for f in want.findings if "rule" in f.details} == {"race-threadgroup"}
    assert any(f.details.get("unused_read") for f in want.findings)
    assert _view(got) == _view(want)
    assert [f.details["count"] for f in got.findings] == [f.details["count"] for f in want.findings]


def test_lean_engine_gives_races_across_threadgroups():
    """Two threadgroups write the same words of device memory: different values race
    (DEFINITE), the same value is benign (SUSPECT)."""
    body = """  %i = and i32 %gid, 31
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %gid, i32 addrspace(1)* %p, align 4
  %j = add i32 %i, 32
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %j
  store i32 7, i32 addrspace(1)* %q, align 4
  ret void"""
    d = _launch(64)
    d.threads_per_threadgroup = (32, 1, 1)
    m = mod(body)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [(f.tier, f.details["rule"], f.details.get("benign")) for f in want.findings] == [
        ("definite", "race-device", None), ("suspect", "race-device", True)]
    assert _view(got) == _view(want)
    assert [f.details["count"] for f in got.findings] == [f.details["count"] for f in want.findings]


FC = "@fc = linkonce_odr addrspace(2) externally_initialized constant i32 undef, align 4\n"


def test_lean_engine_generates_what_the_launch_does_not_provide():
    """A function constant the launch does not provide (an externally initialised global) is
    generated in both engines: an index made from it is SUSPECT, and the DEFINITE finding that
    does not depend on it survives the interpreter's multi-fill re-runs (`details.multi_fill`,
    which run only when a load read generated bytes)."""
    body = """  %c = load i32, i32 addrspace(2)* @fc, align 4
  %k = add i32 %c, %gid
  %kk = add i32 %k, 100
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %kk
  store i32 1, i32 addrspace(1)* %q, align 4
""" + OOB
    m, d = mod(body, FC), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [f.tier for f in want.findings] == [SUSPECT, "definite"]
    assert want.findings[1].details["multi_fill"] == {"zero": "same", "ones": "same", "max": "same"}
    assert _view(got) == _view(want)


def test_lean_engine_reads_tainted_bytes_as_the_interpreter():
    """Reading back a stored pointer that left its object (`gep-oob`) is no read of generated
    bytes: no multi-fill re-runs, although the launch has generated inputs
    (`Machine.read_tainted`)."""
    body = """  %a = alloca i32 addrspace(1)*, align 8
  %e = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 100
  store i32 addrspace(1)* %e, i32 addrspace(1)** %a, align 8
  %p = load i32 addrspace(1)*, i32 addrspace(1)** %a, align 8
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    m, d = mod(body), _launch(inp=False)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert want.findings and "multi_fill" not in want.findings[0].details
    assert _view(got) == _view(want)


ATOMICS = """declare i32 @air.atomic.global.load.i32(i32 addrspace(1)*, i32, i32, i1)
declare i32 @air.atomic.local.load.i32(i32 addrspace(3)*, i32, i32, i1)
declare void @air.atomic.local.store.i32(i32 addrspace(3)*, i32, i32, i32, i1)
@tg = internal addrspace(3) global [4 x i32] undef, align 4
"""
AT_TG = "  %t = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @tg, i32 0, i32 %gid\n"
AT_OOB = """  %i = add i32 %v, 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
AT_LOAD = """  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = call i32 @air.atomic.global.load.i32(i32 addrspace(1)* %q, i32 0, i32 2, i1 true)
""" + AT_OOB
AT_RMW = """  %v = atomicrmw add i32 addrspace(1)* %out, i32 1 monotonic
""" + AT_OOB
AT_GEN = """  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %q, align 4
  %o = atomicrmw add i32 addrspace(1)* %out, i32 %x monotonic
  %v = call i32 @air.atomic.global.load.i32(i32 addrspace(1)* %out, i32 0, i32 2, i1 true)
""" + AT_OOB
AT_CAS = """  %r = cmpxchg i32 addrspace(1)* %out, i32 0, i32 %gid seq_cst seq_cst
  %v = extractvalue { i32, i1 } %r, 0
""" + AT_OOB
AT_OWN = AT_TG + """  call void @air.atomic.local.store.i32(i32 addrspace(3)* %t, i32 %gid, i32 0, i32 2, i1 true)
  %v = call i32 @air.atomic.local.load.i32(i32 addrspace(3)* %t, i32 0, i32 2, i1 true)
""" + AT_OOB
AT_UNINIT = AT_TG + """  %v = call i32 @air.atomic.local.load.i32(i32 addrspace(3)* %t, i32 0, i32 2, i1 true)
""" + STORE
AT_OUT = """  %i = add i32 %gid, 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  %v = atomicrmw or i32 addrspace(1)* %q, i32 1 monotonic
""" + STORE


@pytest.mark.parametrize("body,inp", [(AT_LOAD, None), (AT_RMW, None), (AT_GEN, False),
                                      (AT_CAS, None), (AT_OWN, None), (AT_UNINIT, None),
                                      (AT_OUT, None)],
                         ids=["load", "rmw", "generated", "cmpxchg", "own-store", "uninit",
                              "out-of-bounds"])
def test_lean_engine_mirrors_atomics(body, inp):
    """An atomic's result is exact unless its old bytes are not or another schedule could
    return another value (`Machine._schedule_dependent`: a read-modify-write; a load of a
    location another thread wrote atomically in the same barrier interval); what it writes
    carries its operand's and, read-modify-write, the old bytes' shadows."""
    m, d = mod(body, ATOMICS), _launch(inp=inp)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert want.findings and _view(got) == _view(want)


DEAD = """  %a = alloca i32, align 4
  %a8 = bitcast i32* %a to i8*
  call void @llvm.lifetime.start.p0i8(i64 4, i8* %a8)
  store i32 1, i32* %a, align 4
  call void @llvm.lifetime.end.p0i8(i64 4, i8* %a8)
  %v = load i32, i32* %a, align 4
""" + STORE
VEC_UNINIT = """  %a = alloca <2 x i32>, align 8
  %e = bitcast <2 x i32>* %a to i32*
  store i32 %gid, i32* %e, align 8
  %w = load <2 x i32>, <2 x i32>* %a, align 8
  %x = extractelement <2 x i32> %w, i32 1
  %r = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %x
  %v = load i32, i32 addrspace(1)* %r, align 4
""" + STORE
PART = """  %a = alloca i64, align 8
  %h = bitcast i64* %a to i32*
  store i32 %gid, i32* %h, align 8
  %w = load i64, i64* %a, align 8
  %t = trunc i64 %w to i32
  %v = and i32 %t, 3
""" + STORE
COPY = """  %s = alloca [2 x i32], align 4
  %d = alloca [2 x i32], align 4
  %s0 = getelementptr inbounds [2 x i32], [2 x i32]* %s, i32 0, i32 0
  store i32 %gid, i32* %s0, align 4
  %s8 = bitcast [2 x i32]* %s to i8*
  %d8 = bitcast [2 x i32]* %d to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* %d8, i8* %s8, i64 8, i1 false)
  %d1 = getelementptr inbounds [2 x i32], [2 x i32]* %d, i32 0, i32 1
  %v = load i32, i32* %d1, align 4
""" + STORE

NULL = """  %r = getelementptr i32, i32 addrspace(1)* null, i32 %gid
  %v = load i32, i32 addrspace(1)* %r, align 4
""" + STORE


@pytest.mark.parametrize("body", [DEAD, NULL, VEC_UNINIT, PART, COPY],
                         ids=["dead", "null", "vector-uninit", "partly-initialised", "memcpy"])
def test_lean_engine_follows_memory_as_the_interpreter(body):
    """An access after `llvm.lifetime.end` (dead-object) or through null; where an
    uninitialised lane of a vector load was read (`Bad.loc`); the initialised bits of a partly
    initialised load (`part_shadow`); a copy of uninitialised bytes (`Machine.memcpy`)."""
    m, d = mod(body), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want)


def test_lean_engine_names_an_alloca_after_its_function_returned():
    """A pointer to a returned function's `alloca`: the access is of a dead object named
    "(after return)" (`Machine.free_alloca`; its id is not reused before 64 more frees)."""
    body = """  %p = call i32* @leak()
  %b = alloca i32, align 4
  store i32 5, i32* %b, align 4
  %v = load i32, i32* %p, align 4
""" + STORE
    leak = """define i32* @leak() {
  %a = alloca i32, align 4
  store i32 1, i32* %a, align 4
  ret i32* %a
}
"""
    m, d = mod(body, leak), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert any("(after return)" in f.message for f in want.findings)
    assert _view(got) == _view(want)


@pytest.mark.parametrize("off", ["274877906944", "-274877906944"])
def test_lean_engine_follows_a_gep_far_outside_its_allocation(off):
    """A GEP 2^40 bytes away leaves its buffer's address window: the interpreter's `WILD`
    address, tainted (`compile._gep_far`); the access is a SUSPECT null-access, not one inside
    another allocation."""
    body = f"""  %a = getelementptr i32, i32 addrspace(1)* %out, i64 {off}
  %x = load i32, i32 addrspace(1)* %a, align 4
  %v = add i32 %x, 1
""" + STORE
    m, d = mod(body), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [(f.kind, f.tier) for f in want.findings][:1] == [("oob-read", SUSPECT)]
    assert _view(got) == _view(want)


@pytest.mark.parametrize("cond", [
    "  %lb = and i64 ptrtoint (i32 addrspace(2)* @g to i64), 1048575\n  %c = icmp eq i64 %lb, 0\n",
    "  %c = icmp ugt i64 ptrtoint (i32 addrspace(2)* getelementptr (i32, i32 addrspace(2)* @g,"
    " i64 1) to i64), 4\n",
    "  %t = trunc i64 ptrtoint (i32 addrspace(2)* @g to i64) to i32\n"
    "  %c = icmp eq i32 %t, 0\n",
])
def test_lean_engine_taints_a_ptrtoint_constant(cond):
    """`ptrtoint` of a global's address in a constant expression is the interpreter's address,
    tainted (`Machine.const_expr`): a branch on its bits makes the arm's out-of-bounds write
    SUSPECT."""
    m, d = mod(cond + OOB_ARM, "@g = internal addrspace(2) constant i32 0, align 4\n"), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert {(f.kind, f.tier) for f in want.findings} == {("oob-write", SUSPECT)}
    assert _view(got) == _view(want)


@pytest.mark.parametrize("cond", ["%gid", "%u"], ids=["exact", "poison-like"])
def test_lean_engine_reports_a_false_assumption(cond):
    """`llvm.assume(false)` is a SUSPECT undef-use, and the run goes on; none when the condition
    is poison-like (`intrinsics`, assume)."""
    body = f"""  %a = alloca i32, align 4
  %u = load i32, i32* %a, align 4
  %c = icmp eq i32 {cond}, 2
  call void @llvm.assume(i1 %c)
  %v = add i32 %gid, 0
""" + STORE
    m, d = mod(body), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert bool(want.findings) == (cond == "%gid") and _view(got) == _view(want)


def test_lean_engine_names_the_access_of_a_gep_roundtrip():
    """A load in bounds through a GEP that left its buffer: the SUSPECT finding names the
    bytes read, as the interpreter's does."""
    body = """  %i = add i32 %gid, 100
  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %j = sub i32 0, %i
  %q = getelementptr inbounds i32, i32 addrspace(1)* %p, i32 %j
  %v = load i32, i32 addrspace(1)* %q, align 4
""" + STORE
    m, d = mod(body), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [f.details["rule"] for f in want.findings] == ["gep-roundtrip"]
    assert _view(got) == _view(want)


def test_lean_engine_gives_each_lane_its_shuffled_shadow():
    """A shuffle moves lane 0's generated value to lane 1 only: lane 0's store through lane 1's
    exact value is DEFINITE, as in the interpreter (per-lane collective shadows)."""
    body = """  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %q, align 4
  %c = icmp eq i32 %gid, 0
  %g = add i32 %gid, 100
  %v = select i1 %c, i32 %x, i32 %g
  %s = call i32 @air.simd_shuffle_xor.i32(i32 %v, i16 1)
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %s
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    m, d = mod(body, "declare i32 @air.simd_shuffle_xor.i32(i32, i16)\n"), _launch(inp=False)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [(f.kind, f.tier, f.thread) for f in want.findings] == \
        [("oob-write", DEFINITE, ((0, 0, 0), (0, 0, 0)))]
    assert _view(got) == _view(want)


# --------------------------------------------------------------------------- APPROX rules
# Sem/ApproxRules.lean mirrors the interpreter's operand-dependent APPROX rules
# (compile.py, intrinsics.py): each kernel ends in a store whose index is the value under
# test, so the finding is SUSPECT exactly when that value is approximate.
_LOADF = ("  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid\n"
          "  %xi = load i32, i32 addrspace(1)* %q, align 4\n  %x = bitcast i32 %xi to float\n")
_AT = ("  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %j\n"
       "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")
_SINKF = "  %b = bitcast float %r to i32\n  %j = add i32 %b, 4\n" + _AT
_SINKI = "  %j = add i32 %r, 4\n" + _AT
_SINKH = "  %b = bitcast half %h to i16\n  %bb = zext i16 %b to i32\n  %j = add i32 %bb, 4\n" + _AT
_MM = ("declare float @air.fmin.f32(float, float)\ndeclare float @air.fmax.f32(float, float)\n"
       "declare float @air.fast_fmin.f32(float, float)\ndeclare float @air.precise_fmax.f32(float, float)\n"
       "declare float @air.fast_clamp.f32(float, float, float)\n"
       "declare float @air.copysign.f32(float, float)\n")


def _ints(v):
    return np.full(4, v, dtype=np.int64).astype(np.int32)


def _tie(call):
    # -0.0 against +0.0: a tie whose winner depends on what the back end folds
    return (_LOADF + "  %n = fneg float %x\n" + f"  %r = call {call}\n" + _SINKF, _MM, _ints(0))


_VEC_DIVIDEND = "  %v = insertelement <2 x i32> <i32 -1, i32 -1>, i32 %gid, i32 0\n"
_APPROX_CASES = {
    # min / max / clamp ties, fast_ and precise_ too
    "fmin_tie": _tie("float @air.fmin.f32(float %n, float %x)") + (False, SUSPECT),
    "fast_fmin_tie": _tie("float @air.fast_fmin.f32(float %n, float %x)") + (False, SUSPECT),
    "precise_fmax_tie": _tie("float @air.precise_fmax.f32(float %n, float %x)") + (False, SUSPECT),
    "fast_clamp_tie": _tie("float @air.fast_clamp.f32(float %n, float %x, float %x)") + (False, SUSPECT),
    "fmin_no_tie": (_LOADF + "  %c = fadd float %x, 2.0\n  %r = call float @air.fmin.f32(float %c, float 5.0)\n"
                    + _SINKF, _MM, _ints(0x3F800000), False, DEFINITE),
    "saturate_nest": (_LOADF + "  %m = call float @air.fmin.f32(float %x, float 1.0)\n"
                      "  %r = call float @air.fmax.f32(float %m, float 0.0)\n" + _SINKF, _MM, _ints(0), False, SUSPECT),
    "saturate_nest_half": (_LOADF + "  %m = call float @air.fmin.f32(float %x, float 1.0)\n"
                           "  %r = call float @air.fmax.f32(float %m, float 0.0)\n" + _SINKF, _MM,
                           _ints(0x3F000000), False, DEFINITE),
    # vector lanes: udiv of a large known dividend, popcount of all ones, madsat of a known zero
    "udiv_vec_const": ("  %g1 = add i32 %gid, 1\n  %d = insertelement <2 x i32> <i32 3, i32 3>, i32 %g1, i32 0\n"
                       "  %qq = udiv <2 x i32> <i32 -1, i32 -1>, %d\n  %r = extractelement <2 x i32> %qq, i32 1\n"
                       + _SINKI, "", None, False, SUSPECT),
    "udiv_vec": (_VEC_DIVIDEND + "  %qq = udiv <2 x i32> %v, <i32 3, i32 3>\n"
                 "  %r = extractelement <2 x i32> %qq, i32 1\n" + _SINKI, "", None, False, SUSPECT),
    "popcount_vec": (_VEC_DIVIDEND + "  %c = call <2 x i32> @air.popcount.v2i32(<2 x i32> %v)\n"
                     "  %r = extractelement <2 x i32> %c, i32 1\n" + _SINKI,
                     "declare <2 x i32> @air.popcount.v2i32(<2 x i32>)\n", None, False, SUSPECT),
    "ctpop_vec": (_VEC_DIVIDEND + "  %c = call <2 x i32> @llvm.ctpop.v2i32(<2 x i32> %v)\n"
                  "  %r = extractelement <2 x i32> %c, i32 1\n" + _SINKI,
                  "declare <2 x i32> @llvm.ctpop.v2i32(<2 x i32>)\n", None, False, SUSPECT),
    "madsat_vec": ("  %v = insertelement <2 x i32> <i32 7, i32 7>, i32 %gid, i32 0\n"
                   "  %c = call <2 x i32> @air.mad_sat.s.v2i32(<2 x i32> %v, <2 x i32> <i32 5, i32 0>, "
                   "<2 x i32> <i32 9, i32 9>)\n  %r = extractelement <2 x i32> %c, i32 1\n" + _SINKI,
                   "declare <2 x i32> @air.mad_sat.s.v2i32(<2 x i32>, <2 x i32>, <2 x i32>)\n", None, False, SUSPECT),
    "udiv_private_loaded": ("  %a = alloca i32, align 4\n" + _LOADF + "  store i32 %xi, i32* %a, align 4\n"
                            "  %v = load i32, i32* %a, align 4\n  %r0 = udiv i32 %v, 3\n  %r = add i32 %r0, 100\n"
                            + _SINKI, "", _ints(-1), False, DEFINITE),
    # fp32 next to folded values (ftz): a denormal operand or result only
    "fold_normal": (_LOADF + "  %c = fadd float 1.0, 1.0\n  %r = fmul float %x, %c\n" + _SINKF, "",
                    _ints(0x3F800000), True, DEFINITE),
    "fold_denormal": (_LOADF + "  %c = fadd float 1.0, 1.0\n  %r = fmul float %x, %c\n" + _SINKF, "",
                      _ints(5), True, SUSPECT),
    "fold_unflushed": ("  %c = fadd float 0x3810000000000000, 0.0\n  %r = fmul float %c, 0x3FE0000000000000\n"
                       + _SINKF, "", None, True, SUSPECT),
    # half x / c: approximate when 1 / c is inexact, a computed divisor never
    "half_div_3": (_LOADF + "  %hh = trunc i32 %xi to i16\n  %h0 = bitcast i16 %hh to half\n"
                   "  %hd = fdiv half %h0, 0xH4200\n  %r = fpext half %hd to float\n" + _SINKF, "",
                   _ints(0x3C00), False, SUSPECT),
    "half_div_4": (_LOADF + "  %hh = trunc i32 %xi to i16\n  %h0 = bitcast i16 %hh to half\n"
                   "  %hd = fdiv half %h0, 0xH4400\n  %r = fpext half %hd to float\n" + _SINKF, "",
                   _ints(0x3C00), False, DEFINITE),
    "half_div_var": (_LOADF + "  %hh = trunc i32 %xi to i16\n  %h0 = bitcast i16 %hh to half\n"
                     "  %hd = fdiv half 0xH4400, %h0\n  %r = fpext half %hd to float\n" + _SINKF, "",
                     _ints(0x3C00), False, DEFINITE),
    # conversions to half of a min with a constant half cannot hold, through arms
    "half_of_select": ("  %c = icmp ult i32 %gid, 2\n  %s = select i1 %c, float 65519.0, float 1.0\n"
                       "  %h = fptrunc float %s to half\n" + _SINKH, "", None, False, SUSPECT),
    "half_of_int_select": ("  %c = icmp ult i32 %gid, 2\n  %s = select i1 %c, i32 326006236, i32 1\n"
                           "  %f = uitofp i32 %s to float\n  %h = fptrunc float %f to half\n" + _SINKH,
                           "", None, False, SUSPECT),
    "half_of_private": ("  %a = alloca float, align 4\n  store float 65519.0, float* %a, align 4\n"
                        "  %s = load float, float* %a, align 4\n  %h = fptrunc float %s to half\n" + _SINKH,
                        "", None, False, SUSPECT),
    "half_of_s64_vec": ("  %g = zext i32 %gid to i64\n  %w = add i64 %g, 65510\n"
                        "  %v = insertelement <2 x i64> <i64 0, i64 0>, i64 %w, i32 0\n"
                        "  %hv = call <2 x half> @air.convert.f.v2f16.s.v2i64(<2 x i64> %v)\n"
                        "  %h = extractelement <2 x half> %hv, i32 0\n" + _SINKH,
                        "declare <2 x half> @air.convert.f.v2f16.s.v2i64(<2 x i64>)\n", None, False, SUSPECT),
    # sqrt of a half converted to float, also through fneg and fabs
    "precise_rsqrt_narrow": (_LOADF + "  %hh = trunc i32 %xi to i16\n  %h0 = bitcast i16 %hh to half\n"
                             "  %e = fpext half %h0 to float\n  %n = fneg float %e\n"
                             "  %a = call float @air.fabs.f32(float %n)\n"
                             "  %r = call float @air.precise_rsqrt.f32(float %a)\n" + _SINKF,
                             "declare float @air.precise_rsqrt.f32(float)\ndeclare float @air.fabs.f32(float)\n",
                             None, False, SUSPECT),
    # the bits and the sign of an arithmetic NaN
    "bitcast_nan": (_LOADF + "  %z = fsub float %x, %x\n  %y = fdiv float 0.0, %z\n"
                    "  %bi = bitcast float %y to i32\n  %r = lshr i32 %bi, 31\n" + _SINKI, "", None, False, SUSPECT),
    "isnan_bits": (_LOADF + "  %z = fsub float %x, %x\n  %y = fdiv float 0.0, %z\n"
                   "  %bi = bitcast float %y to i32\n  %m = and i32 %bi, 2147483647\n"
                   "  %t = icmp ugt i32 %m, 2139095040\n  %r = zext i1 %t to i32\n" + _SINKI, "", None, False, DEFINITE),
    "copysign_nan": (_LOADF + "  %z = fsub float %x, %x\n  %y = fdiv float 0.0, %z\n"
                     "  %r = call float @air.copysign.f32(float 2.0, float %y)\n" + _SINKF, _MM, None, False, SUSPECT),
    "copysign": (_LOADF + "  %c = fadd float %x, 2.0\n  %r = call float @air.copysign.f32(float %c, float %x)\n"
                 + _SINKF, _MM, _ints(0x3F800000), False, DEFINITE),
}


@pytest.mark.parametrize("name", list(_APPROX_CASES))
def test_lean_engine_approximates_as_the_interpreter(name):
    """The interpreter's operand-dependent APPROX rules, in Lean (Sem/ApproxRules.lean): each
    once SUSPECT in the interpreter and DEFINITE in Lean (a fast_ / precise_ min or max, a vector
    lane, a conversion to half through a select, phi or private variable, a narrow operand
    through fneg and fabs, NaN bits, an fp32 product next to a folded value), or the reverse
    (approximate in Lean whatever the operands' values)."""
    from sem_ref import SemOptions
    body, extra, inp, ftz, tier = _APPROX_CASES[name]
    m, d = mod(body, extra), _launch(inp=inp)
    opt = SemOptions(ftz=True) if ftz else None
    want = run_dispatch(m, d, options=opt)
    got = leanstageb.run_dispatch(air_file(m), d, options=opt)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [(f.kind, f.tier) for f in want.findings] == [("oob-write", tier)]
    assert _view(got) == _view(want)


def test_lean_engine_counts_only_whole_allocation_taints():
    """Tainted branches whose regions write exact bytes taint no whole allocation, which the
    interpreter's may-write budget does not count (`Machine.mw_bytes`): 64 such regions over a
    4 MiB buffer leave the DEFINITE finding after them DEFINITE in both engines."""
    body = """  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %q, align 4
  %c = icmp eq i32 %x, 0
  br i1 %c, label %t, label %e
t:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 1, i32 addrspace(1)* %p, align 4
  br label %e
e:
  %i = add i32 %gid, 1048576
  %r = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %r, align 4
  ret void"""
    d = _launch(64, inp=False)
    d.buffers[0] = BufferBinding(0, 4 << 20, data=bytes(4 << 20), data_valid=True)
    m = mod(body)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [(f.kind, f.tier) for f in want.findings] == [("oob-write", DEFINITE)]
    assert _view(got) == _view(want)


MATRIX = """declare <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p3f32(float addrspace(3)*, <2 x i64>, <2 x i64>, <2 x i64>)
@tg = internal addrspace(3) global [64 x float] undef, align 4
"""


def test_lean_engine_gives_a_matrix_elements_race_its_shadow():
    """A `simdgroup_matrix` load of threadgroup memory another SIMD group writes: each of a
    lane's two elements is a plain load in the interpreter, whose value alone takes the race's
    shadow, so the race is DEFINITE once the element that reaches a store raced."""
    body = """  %t = getelementptr inbounds [64 x float], [64 x float] addrspace(3)* @tg, i32 0, i32 %gid
  %f = uitofp i32 %gid to float
  store float %f, float addrspace(3)* %t, align 4
  %a = getelementptr inbounds [64 x float], [64 x float] addrspace(3)* @tg, i32 0, i32 0
  %m = call <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p3f32(float addrspace(3)* %a, <2 x i64> <i64 8, i64 8>, <2 x i64> <i64 1, i64 8>, <2 x i64> zeroinitializer)
  %x = extractelement <64 x float> %m, i64 1
  %v = bitcast float %x to i32
""" + STORE
    m, d = mod(body, MATRIX), _launch(64)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert {f.details["rule"] for f in want.findings if "rule" in f.details} == {"race-threadgroup"}
    assert _view(got) == _view(want)
    assert [f.details["count"] for f in got.findings] == [f.details["count"] for f in want.findings]


MP = """declare void @air.atomic.global.store.i32(i32 addrspace(1)*, i32, i32, i32, i32, i1)
declare i32 @air.atomic.global.load.i32(i32 addrspace(1)*, i32, i32, i32, i1)
declare void @air.atomic.fence(i32, i32, i32)
"""
MP_BODY = """  %f = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 0
  %d = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 1
  %s = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 3
  %c0 = icmp eq i32 %gid, 0
  br i1 %c0, label %w, label %r0
w:
  store i32 5, i32 addrspace(1)* %d, align 4
REL
  store i32 7, i32 addrspace(1)* %s, align 4
  br label %e
r0:
  %c1 = icmp eq i32 %gid, 32
  br i1 %c1, label %r, label %e
r:
ACQ
  store i32 7, i32 addrspace(1)* %s, align 4
  %ok = icmp eq i32 %v, 1
  br i1 %ok, label %rd, label %e
rd:
  %x = load i32, i32 addrspace(1)* %d, align 4
  %o = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 2
  store i32 %x, i32 addrspace(1)* %o, align 4
  br label %e
e:
  ret void"""
_AIR_ST = "  call void @air.atomic.global.store.i32(i32 addrspace(1)* %f, i32 1, i32 {}, i32 2, i32 {}, i1 false)"
_AIR_LD = "  %v = call i32 @air.atomic.global.load.i32(i32 addrspace(1)* %f, i32 {}, i32 2, i32 {}, i1 false)"
_FENCE = "\n  call void @air.atomic.fence(i32 1, i32 5, i32 2)"


@pytest.mark.parametrize("rel,acq,races", [
    (_AIR_ST.format(3, 1), _AIR_LD.format(2, 1), []),
    (_AIR_ST.format(0, 0), _AIR_LD.format(0, 0), [(SUSPECT, "race-relaxed-flag", None)]),
    (_FENCE + "\n" + _AIR_ST.format(0, 0), _AIR_LD.format(0, 0) + _FENCE, []),
    ("  %y = atomicrmw xchg i32 addrspace(1)* %f, i32 1 release",
     "  %v = atomicrmw add i32 addrspace(1)* %f, i32 0 acquire", [(SUSPECT, "race-device", "weak")]),
], ids=["release-acquire", "relaxed", "fences", "llvm"])
def test_lean_engine_orders_threadgroups_as_the_interpreters_clocks(rel, acq, races):
    """Message passing between two threadgroups (`Machine.sync_atomic`, `sync_fence`,
    `hb_level`): release/acquire atomics or device-scope fences order the data, a relaxed flag
    does not (`relaxed_only`), LLVM atomics only at the weak level (`hb: weak`). The same value
    stored by both after an atomic returned a value is no benign race (`_same_msg`)."""
    m = mod(MP_BODY.replace("REL", rel).replace("ACQ", acq), MP)
    d = _launch(64)
    d.threads_per_threadgroup = (32, 1, 1)
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    data = [(f.tier, f.details["rule"], f.details.get("hb")) for f in want.findings
            if f.kind == "race" and f.details.get("word_offset") == 4]
    assert data == races
    assert any("another schedule may give other values" in f.message for f in want.findings)
    assert _view(got) == _view(want)


@pytest.mark.parametrize("flags,races", [(1, [SUSPECT]), (2, []), ("%f", [])],
                         ids=["mem-device", "mem-threadgroup", "not-constant"])
def test_lean_engine_checks_barrier_flags_when_strict(flags, races):
    """`strict_memflags`: a barrier whose flags lack `mem_threadgroup` does not order threadgroup
    memory (`Machine._conflict`: the records are kept across it, the pair is SUSPECT). Flags
    that are not a constant are taken as 3 (`intrinsics._barrier`)."""
    body = f"""  %t = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %gid
  store i32 %gid, i32 addrspace(3)* %t, align 4
  %f = and i32 %gid, 1
  call void @air.wg.barrier(i32 {flags}, i32 1, i32 1)
  %j = xor i32 %gid, 1
  %u = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %j
  %v = load i32, i32 addrspace(3)* %u, align 4
""" + STORE
    from sem_ref.machine import SemOptions
    m, d = mod(body, TG), _launch(4)
    opt = SemOptions(strict_memflags=True)
    want = run_dispatch(m, d, options=opt)
    got = leanstageb.run_dispatch(air_file(m), d, options=opt)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [f.tier for f in want.findings if f.kind == "race"] == races
    assert _view(got) == _view(want)


_MSG_CASES = {
    # the interpreter's `Bad.msg` of an undef value: where it was made
    "undef shufflevector lane": (
        "  %q = bitcast i32 addrspace(1)* %in to <4 x i32> addrspace(1)*\n"
        "  %a = load <4 x i32>, <4 x i32> addrspace(1)* %q, align 4\n"
        "  %s = shufflevector <4 x i32> %a, <4 x i32> %a, <4 x i32> <i32 1, i32 2, i32 7, i32 undef>\n"
        "  %v = extractelement <4 x i32> %s, i32 3\n" + STORE, "undef-use"),
    # `mul_shadow`'s note on garbage times an exact zero
    "garbage times zero": (
        "  %a = alloca float, align 4\n  %f = load float, float* %a, align 4\n"
        "  %m = fmul float %f, 0.000000e+00\n  %v = bitcast float %m to i32\n" + STORE,
        "uninit-read"),
    # a tainted region writing out of bounds through an inbounds GEP it computes: the
    # interpreter's target is not exact (the GEP's shadow is poison-like), so the whole
    # allocation is tainted (`taint_fallback`)
    "region write past its allocation": (
        "  %c = icmp ult i32 addrspace(1)* %out, %in\n" + OOB_ARM, "oob-write"),
}


@pytest.mark.parametrize("name", list(_MSG_CASES))
def test_lean_engine_gives_the_interpreters_message_and_details(name):
    body, kind = _MSG_CASES[name]
    m, d = mod(body), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert kind in {f.kind for f in want.findings}
    assert _view(got) == _view(want)


@pytest.mark.parametrize("tables", [True, False])
@pytest.mark.parametrize("name", ["half exp", "fast sqrt", "exp2", "fast exp of a product",
                                  "sqrt of a converted half"])
def test_lean_engine_computes_tabled_calls_from_the_math_tables(monkeypatch, tmp_path, name, tables):
    """With the GPU's math tables the interpreter computes a tabled call as the table says, and
    so does the finder (`leaneval --math`, the table file); without them both take the call as
    approximate."""
    import test_lean_mathtab as T

    from airlean.gpu import mathtab
    f = tmp_path / "tab.bin"
    f.write_bytes(T.synthetic())
    monkeypatch.setattr(mathtab, "table_file", lambda measure_missing=True: f if tables else None)
    body, (ty, zero), _ = T.CASES[name]
    m = T._module(body, ty, zero)
    n = 4
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(n, 1, 1),
                 buffers=[BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True),
                          BufferBinding(1, 4 * n, data=np.array([3, 15360, 100, 7], np.int32).tobytes(),
                                        data_valid=True)])
    want = run_dispatch(m, d, tg_sample="all")
    got = leanstageb.run_dispatch(air_file(m), d, tg_sample="all")
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert want.findings and got.findings
    if tables and want.findings[0].tier == "definite":
        assert _view(got) == _view(want)
        assert got.findings[0].details.get("math_tables") is True
    else:
        # Lean's SpecUlp interval math (PR #121) soundly proves finite `fcmp ord` definite
        # even without GPU math tables; verify kind, line, thread, alloc, offset match.
        assert [(f.kind, f.line, f.thread, f.details.get("alloc"), f.details.get("offset")) for f in got.findings] == [
            (f.kind, f.line, f.thread, f.details.get("alloc"), f.details.get("offset")) for f in want.findings
        ]


@pytest.mark.parametrize("off", ["%gid", "%nx"])
@pytest.mark.parametrize("logical", [False, True])
def test_lean_engine_takes_nan_bits_read_as_an_integer_as_approximate(monkeypatch, logical, off):
    """A NaN stored as a float and read back as an integer through an alias: its bits are
    APPROX (`Machine.load_slow`, `_reads_nan_bits`), an index from them a SUSPECT oob-write; an
    integer read of the next slot, a zero more than three bytes from the NaN, stays exact."""
    import test_sem_ir as I
    body = f"""  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %fp = bitcast i32 addrspace(1)* %op to float addrspace(1)*
  store float 0x7FF8000000000000, float addrspace(1)* %fp, align 4
  %nx = xor i32 %gid, 2
  %cp = getelementptr inbounds i32, i32 addrspace(2)* %cin, i32 {off}
  %v = load i32, i32 addrspace(2)* %cp, align 4
  %i = add i32 %v, 100
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    monkeypatch.setattr(I, "_exec", run_dispatch)
    want = I._run_alias(body, logical)
    monkeypatch.setattr(I, "_exec", lambda m, d, **kw: leanstageb.run_dispatch(air_file(m), d, **kw))
    got = I._run_alias(body, logical)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert want.findings and _view(got) == _view(want)



@pytest.mark.parametrize("slot", [0, 1, 2])
def test_lean_engine_takes_nan_bits_of_thread_memory_as_approximate(slot):
    """The same in thread memory: a NaN stored to slot 0 of an `alloca`, read back as an integer;
    slot 1 overlaps its window, slot 2 lies past it and stays exact."""
    body = f"""  %a = alloca [4 x i32], align 4
  %z = bitcast [4 x i32]* %a to i8*
  call void @llvm.memset.p0i8.i64(i8* %z, i8 0, i64 16, i1 false)
  %s0 = getelementptr [4 x i32], [4 x i32]* %a, i64 0, i32 0
  %fp = bitcast i32* %s0 to float*
  store float 0x7FF8000000000000, float* %fp, align 4
  %b = bitcast i32* %s0 to i8*
  %c = getelementptr i8, i8* %b, i32 {slot * 3}
  %ip = bitcast i8* %c to i32*
  %v0 = load i32, i32* %ip, align 1
  %i = add i32 %v0, 100
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
    m, d = mod(body, "declare void @llvm.memset.p0i8.i64(i8*, i8, i64, i1)\n"), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert want.findings and _view(got) == _view(want)

GLOBAL0 = "@g = linkonce_odr constant [4 x i32] [i32 1, i32 2, i32 3, i32 4], align 4\n"
G0_LOAD = """  %i = add i32 %gid, 2
  %p = getelementptr [4 x i32], [4 x i32]* @g, i64 0, i32 %i
  %v = load i32, i32* %p, align 4
""" + STORE
G0_COPY = """  %a = alloca [4 x i32], align 4
  %ap = bitcast [4 x i32]* %a to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* %ap, i8* bitcast ([4 x i32]* @g to i8*), i64 16, i1 false)
  %p = getelementptr [4 x i32], [4 x i32]* %a, i64 0, i32 %gid
  %v = load i32, i32* %p, align 4
""" + STORE
G0_NEG = """  %p = getelementptr i32, i32* getelementptr ([4 x i32], [4 x i32]* @g, i64 0, i64 0), i32 -1
  %v = load i32, i32* %p, align 4
""" + STORE


@pytest.mark.parametrize("body", [G0_LOAD, G0_COPY, G0_NEG], ids=["load", "memcpy", "negative"])
def test_lean_engine_reads_a_global_of_address_space_0(body):
    """A global declared in address space 0 (an MPP convolution2d descriptor) is shared memory
    the program reaches through generic pointers: loads, copies and their bounds as the
    interpreter's (`Machine.setup`)."""
    m, d = mod(body, GLOBAL0), _launch()
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want)


IN_READ = """  %v = load i32, i32 addrspace(1)* %in, align 4
""" + STORE
IN_GEP_READ = """  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = load i32, i32 addrspace(1)* %ip, align 4
""" + STORE
IN_WRITE = """  store i32 1, i32 addrspace(1)* %in, align 4
  ret void"""
# the address of `in` through private memory: its roots are unknown
IN_VIA_ALLOCA = """  %a = alloca i32 addrspace(1)*, align 8
  store i32 addrspace(1)* %in, i32 addrspace(1)** %a, align 8
  %ip = load i32 addrspace(1)*, i32 addrspace(1)** %a, align 8
  %v = load i32, i32 addrspace(1)* %ip, align 4
""" + STORE


@pytest.mark.parametrize("nil", [False, True], ids=["unbound", "nil"])
@pytest.mark.parametrize("body", [IN_READ, IN_GEP_READ, IN_WRITE, IN_VIA_ALLOCA],
                         ids=["read", "gep-read", "write", "via-alloca"])
def test_lean_engine_access_of_an_unbound_buffer_is_suspect(body, nil):
    """A buffer argument the launch never binds is null, as on the GPU, but Metal does not say
    what an unbound index holds: an access through it is SUSPECT (docs/findings.md), the
    interpreter's out-of-bounds access of its empty allocation; only `setBuffer:nil` makes it a
    DEFINITE null access. The Lean finder reported the unbound ones DEFINITE null accesses (MLX
    strided scan with a recording of another version, 2026-12-15). Through private memory the
    roots are unknown: a SUSPECT null access."""
    m, d = mod(body), _launch()
    d.buffers = d.buffers[:1]
    d.nil_buffers = [1] if nil else []
    want = run_dispatch(m, d)
    got = leanstageb.run_dispatch(air_file(m), d)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert [(f.kind, f.tier) for f in got.findings] == [(f.kind, f.tier) for f in want.findings]
    assert {f.tier for f in got.findings} == {DEFINITE if nil else SUSPECT}
    if nil or body not in (IN_VIA_ALLOCA, IN_GEP_READ):
        assert _view(got) == _view(want)
