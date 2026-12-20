"""hazardcheck's binding facts (lean/AIRLean/Hazard/HazardBind.lean, HazardBindRead.lean): Lean reads the
dispatch lines and combines them with each kernel's AIR facts. On random process images, with
kernels whose AIR declares random arguments, they equal the Python rules they replaced
(tests/bindings_ref.py): a trace's may-write rows, MLX fence kernels and pair codes, the
outputs of custom kernels, and the GPU copies made exact; read from a recording as from lines
sent in memory."""
from __future__ import annotations

import hashlib
import json
import random
from pathlib import Path

import bindings_ref as ref
import pytest
from test_sem_ir import DECLS, DL

from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.hazard import bindings, lean
from airlean.hazard.trace import Op, Trace

pytestmark = pytest.mark.lean
BIDS = ("0xa", "0xb", "0xc", "0xd")


def kernel_text(name: str, args: list, forms: bool = False) -> str:
    """AIR of kernel `name` whose buffer arguments are `args`: [(index, "read" | "read_write",
    address space, unused)]; `forms`: it stores through a pointer made from an integer."""
    tys, md = [], []
    for i, (loc, acc, space, unused) in enumerate(args):
        flag = ', !"air.arg_unused"' if unused else ""
        tys.append(f"i32 addrspace({space})*")
        md.append(f'!{3 + i} = !{{i32 {i}, !"air.buffer", !"air.location_index", i32 {loc}, i32 1, '
                  f'!"air.{acc}", !"air.address_space", i32 {space}, !"air.arg_type_size", i32 4, '
                  f'!"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", '
                  f'!"air.arg_name", !"a{i}"{flag}}}')
    body = ("  %p = inttoptr i64 64 to i32 addrspace(1)*\n  store i32 1, i32 addrspace(1)* %p, align 4\n"
            if forms else "")
    params = ", ".join(f"{t} %a{i}" for i, t in enumerate(tys))
    return (DL + f"define void @{name}({params}) {{\n{body}  ret void\n}}\n" + DECLS
            + f"\n!air.kernel = !{{!0}}\n!0 = !{{void ({', '.join(tys)})* @{name}, !1, !2}}\n!1 = !{{}}\n"
            + f"!2 = !{{{', '.join(f'!{3 + i}' for i in range(len(args)))}}}\n" + "\n".join(md) + "\n")


def rand_kernel(rng, name: str) -> str:
    """AIR of kernel `name` with 1-4 buffer arguments at random indices, each read-only or not,
    in the device or constant address space, used or not; one in seven forms a pointer from an
    integer."""
    args = []
    for loc in rng.sample(range(5), rng.randint(1, 4)):
        space = 2 if rng.random() < 0.2 else 1
        acc = "read" if space == 2 or rng.random() < 0.4 else "read_write"
        args.append((loc, acc, space, rng.random() < 0.2))
    return kernel_text(name, args, rng.random() < 1 / 7)


@pytest.fixture
def kernels(monkeypatch, tmp_path):
    """name -> AIR text: bindings.air_path gives a dispatch of that kernel a file with that text."""
    texts: dict = {}

    def air_path(d):
        t = texts.get(d.kernel)
        if t is None:
            return None
        p = tmp_path / f"{hashlib.sha1(t.encode()).hexdigest()}.ll"
        if not p.exists():
            p.write_text(t)
        return str(p)
    monkeypatch.setattr(bindings, "air_path", air_path)
    monkeypatch.setattr(bindings, "_key", lambda d: (d.kernel, json.dumps(d.function_constants or {})))
    return texts


def _modes(texts: dict):
    """bindings._binding_modes from Lean's AIR facts of `texts` (hazardcheck `air`)."""
    facts: dict = {}

    def modes(d):
        if d is None:
            return None
        if d.kernel not in facts:
            t = texts.get(d.kernel)
            a = lean._run({"air": [[t, d.kernel, {}]]})["air"][0] if t is not None else None
            facts[d.kernel] = None if isinstance(a, str) else a
        return ref.binding_modes(d, facts[d.kernel])
    return modes


def rand_dispatch(rng, seq: int, names: list, pid: int = 1) -> Dispatch:
    kernel = rng.choice(names)
    bufs = []
    for i in rng.sample(range(6), rng.randint(0, 4)):
        bid = rng.choice(BIDS)
        off = rng.choice((0, 0, 16))
        alloc = rng.choice((64, 128))
        ext = rng.random() < 0.3
        bufs.append(BufferBinding(i, alloc - off, offset=off, buffer_id=bid, alloc_length=alloc,
                                  gpu_address=0x10000 * (1 + BIDS.index(bid)) + off,
                                  extent=[off, off + 32] if ext else None,
                                  extent_src=rng.choice(("kernel-arg", "torch-input")) if ext else None))
    res = [BufferBinding(-1, 64, buffer_id=rng.choice(BIDS), alloc_length=64,
                         gpu_address=0x10000 * (1 + BIDS.index(b)))
           for b in rng.sample(BIDS, rng.choice((0, 0, 1, 2)))]
    fx = [{"in": rng.choice(("buffer", "bytes")), "index": rng.choice((0, 1, 2, 5, None)), "offset": 0,
           "target": rng.choice(BIDS), "target_offset": 0} for _ in range(rng.choice((0, 0, 1)))]
    origin = f"rec:pid={pid}" + rng.choice(("", "", "", " x(unsupported)", " useHeap"))
    return Dispatch(kernel=kernel, seq=seq, pid=pid, origin=origin, buffers=bufs, resources=res,
                    pointer_fixups=fx, source="src" if rng.random() < 0.8 else None,
                    bytes_args=[BytesBinding(1, bytes([rng.randrange(256) for _ in range(rng.choice((4, 8, 2)))]))]
                    if rng.random() < 0.5 else [])


def rand_image(rng, texts: dict):
    """A random process image: kernels, a trace of dispatches (some without a line) and blits on
    the buffers of BIDS, command buffers some never committed."""
    names = ["fence_update", "fence_wait"] + [f"custom_kernel_{i}" for i in range(3)] + [f"k{i}" for i in range(3)]
    for nm in names:
        if rng.random() < 0.9:
            texts[nm] = rand_kernel(rng, nm)
    t = Trace(pid=1)
    ncb = rng.randint(1, 3)
    for cb in range(ncb):
        t.cbs[cb] = dict(q=0, commit=None if rng.random() < 0.2 else 1000 + cb, encs=[])
    t.encs[0] = dict(cb=0, kind="compute", n=0, concurrent=False, barriers=[])
    dmap = {}
    for n in range(rng.randint(1, 16)):
        if rng.random() < 0.75:
            op = Op(n, 1, 0, rng.randrange(ncb), "dispatch", seq=n)
            d = rand_dispatch(rng, n, names)
            uids = {b: 1 + BIDS.index(b) for b in {x.buffer_id for x in d.buffers + d.resources}}
            op.bufs = {u: b for b, u in uids.items()}
            if rng.random() < 0.9:
                dmap[(1, 0, n)] = d
        else:
            op = Op(n, 1, 0, rng.randrange(ncb), rng.choice(("copy", "fill")))
            dst = rng.randint(1, 4)
            op.bufs[dst] = BIDS[dst - 1]
            op.writes[dst] = [(0, 16)]
        t.ops.append(op)
    return t, dmap


def _rows(t, dmap) -> dict:
    return lean._run(lean._with_trace(t, dmap, {"binding_rows": True}))["binding_rows"]


def _want(t, dmap, modes) -> dict:
    """The rows the Python rules gave (lean._air_rows, races.check_races, before Lean did)."""
    def dsp(op):
        return dmap.get((t.pid, t.epoch, op.seq)) if op.kind == "dispatch" else None
    fences = ref.fence_kernels(t, dmap)
    enc = {op.n: op.enc for op in t.ops}
    return {"may_write": sorted([op.n, u] for op in t.ops for u in op.bufs if ref.may_write(op, u, dsp(op), modes)),
            "mlx": [[enc[n], k == "fence_update", u, v, n] for n, (k, u, v) in fences.items()],
            "fence_ops": [[n, u] for n, (_k, u, _v) in fences.items() if u is not None],
            "modes": sorted([op.n, u, m] for op in t.ops for u in op.bufs
                            if (m := ref.race_mode(op, u, dsp(op), modes)) != 3)}


def _outputs_want(t, dmap, modes) -> list:
    out = []
    for op in t.ops:
        d = dmap.get((t.pid, t.epoch, op.seq)) if op.kind == "dispatch" else None
        c = t.cbs.get(op.cb)
        if not ref.custom(d) or (c is not None and c.get("commit") is None):
            continue
        uids = {bid: uid for uid, bid in op.bufs.items()}
        for bid, (i, lo, hi, ty) in ref.outputs(d, modes).items():
            if bid in uids:
                out.append([op.n, uids[bid], bid, i, lo, hi, ty])
    return out


def test_trace_facts_are_the_pythons(kernels, cases=300):
    """may-write rows, MLX fence kernels, fence words, pair codes and custom-kernel outputs."""
    rng = random.Random(0)
    seen = dict(mw0=0, code0=0, code5=0, fence=0, word=0, out=0)
    for _ in range(cases):
        kernels.clear()
        t, dmap = rand_image(rng, kernels)
        modes = _modes(kernels)
        got, want = _rows(t, dmap), _want(t, dmap, modes)
        got["may_write"], got["modes"] = sorted(got["may_write"]), sorted(got["modes"])
        assert got == want
        outs = lean.unwritten_outputs(t, dmap)
        assert outs == _outputs_want(t, dmap, modes)
        seen["mw0"] += sum(len(op.bufs) for op in t.ops) > len(want["may_write"])
        seen["code0"] += any(m == 0 for *_x, m in want["modes"])
        seen["code5"] += any(m == 5 for *_x, m in want["modes"])
        seen["fence"] += bool(want["mlx"])
        seen["word"] += bool(want["fence_ops"])
        seen["out"] += bool(outs)
    assert all(seen.values()), seen


def test_facts_read_from_a_recording(kernels, tmp_path):
    """The same rows when Lean reads the lines and events from the recording."""
    from airlean import hazard
    rng = random.Random(1)
    checked = 0
    for case in range(40):
        kernels.clear()
        t, dmap = rand_image(rng, kernels)
        rec = tmp_path / f"r{case}.jsonl"
        ev = [dict(ev="buffer", pid=1, n=0, uid=u, buf=b, hazard="untracked") for u, b in enumerate(BIDS, 1)]
        ev += [dict(ev="cb", pid=1, cb=cb, q=0) for cb in t.cbs]
        ev += [dict(ev="enc", pid=1, enc=0, cb=0, kind="compute")]
        for op in t.ops:
            if op.kind == "dispatch":
                ev.append(dict(ev="dispatch", pid=1, seq=op.seq, enc=0, cb=op.cb,
                               bufs=[[b, u] for u, b in op.bufs.items()]))
            else:
                ev.append(dict(ev="blit", pid=1, op=op.kind, enc=0, cb=op.cb, size=16,
                               dst=[op.bufs[next(iter(op.writes))], next(iter(op.writes))]))
        ev += [dict(ev="commit", pid=1, cb=cb) for cb, c in t.cbs.items() if c["commit"] is not None]
        for i, e in enumerate(ev):
            e["n"] = i
        rec.write_text("".join(d.to_json() + "\n" for d in dmap.values()))
        hazard.events_path(rec).write_text("".join(json.dumps(e) + "\n" for e in ev))
        (rt,) = hazard.load_traces(hazard.events_path(rec)).values()
        rmap = {d.key(): d for d in dmap.values()}
        modes = _modes(kernels)
        got, want = _rows(rt, rmap), _want(rt, rmap, modes)
        got["may_write"], got["modes"] = sorted(got["may_write"]), sorted(got["modes"])
        assert got == want
        assert lean.unwritten_outputs(rt, rmap) == _outputs_want(rt, rmap, modes)
        checked += bool(want["modes"])
    assert checked


def _copies(rng, names: list) -> list:
    """Dispatches of one image whose bindings hold GPU copies read with `unordered` seqs of the
    others (or of none, or -1)."""
    ds = [rand_dispatch(rng, s, names) for s in range(rng.randint(2, 6))]
    for d in ds:
        for b in d.buffers + d.resources:
            if rng.random() < 0.6:
                b.data = bytes(b.length)
                b.data_before = bytes(b.offset) if b.offset else None
                b.extra["unordered"] = rng.sample(range(len(ds) + 1), rng.randint(1, 2)) + (
                    [-1] if rng.random() < 0.1 else [])
            if rng.random() < 0.1:
                b.gpu_address = None
    return ds


def _state(ds) -> list:
    return [[(len(b.data) if b.data is not None else None, b.data_before is not None, b.data_valid,
              b.extra.get("unordered")) for b in d.buffers + d.resources] for d in ds]


@pytest.mark.parametrize("from_rec", [False, True])
def test_untaint_is_the_pythons(kernels, tmp_path, from_rec, cases=150):
    """The bytes of GPU copies Lean makes exact (bindings.untaint): those no unordered dispatch
    may write, by the AIR of each."""
    import copy
    rng = random.Random(2)
    names = [f"k{i}" for i in range(4)]
    made = 0
    for case in range(cases):
        kernels.clear()
        for nm in names:
            if rng.random() < 0.9:
                kernels[nm] = rand_kernel(rng, nm)
        ds = _copies(rng, names)
        mine = copy.deepcopy(ds)
        rec = None
        if from_rec:
            rec = tmp_path / f"u{case}.jsonl"
            rec.write_text("".join(json.dumps({**d.to_dict()}) + "\n" for d in ds))
        modes = _modes(kernels)
        n = ref.untaint_unordered(ds, lambda q: ref.may_write_buffers(q, modes))
        assert bindings.untaint(mine, rec) == n
        assert _state(mine) == _state(ds)
        made += n
    assert made


# --------------------------------------------------------------------------- kernel-arg extents

def _rand_source(rng, kernel: str, params: list) -> str:
    """A custom kernel's source declaring `params` ([(name, index)]), sometimes one name twice,
    a parameter only named in a comment, or a character past ASCII next to a declaration."""
    decl = [f"  device float* {p} [[buffer({i})]]" if rng.random() < 0.8 else
            f"  const device float*\t{p}[[ buffer( {i} ) ]]" for p, i in params]
    if params and rng.random() < 0.1:
        decl.append(f"  device float* {params[0][0]} [[buffer({params[0][1] + 3})]]")
    head = "// © 2025\n" if rng.random() < 0.1 else ""
    if rng.random() < 0.05 and decl:
        decl[0] = decl[0].replace("float* ", "float* ")
    tail = "  // buffer(5) unused\n" if rng.random() < 0.2 else ""
    return (head + f"[[kernel]] void {kernel}(\n" + ",\n".join(decl)
            + ",\n  uint3 gid [[thread_position_in_grid]]) {\n" + tail + "}\n")


def _rand_extent_rec(rng, path):
    """A random recording of `mx.fast.metal_kernel` launches and call marks: names with and
    without suffixes, grids that match or not, sizes calls agree on or not, records that cannot
    be read, launches without a call, buffers bound twice, extents from the line, images with
    two start lines. Returns (path, the pids with a call whose grid holds something other than
    a number: Python's rule took it for another grid, Lean for one it cannot read, any grid)."""
    names = ["shift", "add", "shift_x"]
    lines, meta, bad = [], [], set()
    for pid in (7, 8):
        meta += [{"phase": "start", "pid": pid}] * (2 if rng.random() < 0.1 else 1)
        params = {nm: [(p, i) for p, i in zip(("inp", "out", "w", "b"), rng.sample(range(5), rng.randint(1, 4)))]
                  for nm in names}
        sizes = {nm: {p: rng.choice((64, 128, 256)) for p in ("inp", "out", "w", "b")} for nm in names}
        seq = 0
        for _ in range(rng.randint(1, 5)):
            nm = rng.choice(names)
            grid = rng.choice(((64, 1, 1), (64, 1, 1), (32, 1, 1)))
            if rng.random() < 0.9:          # the call before its launch, mostly a readable one
                cnm = nm if rng.random() < 0.9 else rng.choice(names + [None])
                cgrid = list(grid) if rng.random() < 0.85 else rng.choice(([32, 1, 1], None, [64, "x", 1]))
                args = {p: (v if rng.random() < 0.9 else rng.choice((64, None, "x")))
                        for p, v in sizes[nm].items() if rng.random() < 0.9}
                r = {"name": cnm, "grid": cgrid, "args": args} if rng.random() < 0.95 else []
                if r and cgrid and "x" in cgrid:
                    bad.add(pid)
                meta.append({"phase": "mark", "pid": pid, "seq": seq,
                             "label": "airlean:args " + json.dumps(r)})
                seq += 1
            kernel = "custom_kernel_" + nm + rng.choice(("", "_float_float", "_float_float", "x"))
            ps = params[nm]
            bufs = []
            for p, i in ps:
                bid = rng.choice(BIDS)
                off = rng.choice((0, 0, 64))
                ext = [0, 8] if rng.random() < 0.1 else None
                bufs.append(BufferBinding(i, 512 - off, offset=off, buffer_id=bid,
                                          alloc_length=rng.choice((512, 512, 128, None)), extent=ext,
                                          extent_src="annotation" if ext else None))
            if rng.random() < 0.2:
                bufs.append(BufferBinding(5, 64, buffer_id=bufs[0].buffer_id if bufs else "0xa", alloc_length=512))
            d = Dispatch(kernel=kernel, seq=seq, pid=pid, origin=f"rec:pid={pid}", grid=grid, buffers=bufs,
                         source=_rand_source(rng, kernel, ps) if rng.random() < 0.95 else None)
            lines.append(d.to_json())
            seq += 1
    path.write_text("".join(x + "\n" for x in lines))
    Path(str(path) + ".meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    return path, bad


def _extents(ds) -> list:
    return [[(b.extent, b.extent_src) for b in d.buffers] for d in ds]


def test_kernel_extents_are_the_pythons(tmp_path, monkeypatch, cases=300):
    """The extents of `mx.fast.metal_kernel` arrays Lean reads from the call marks (hazardcheck
    `kernel_extents`) are those of the Python rules it replaced (tests/recording_ref.py) on
    random recordings. Two differences, where Lean gives none (a subset): a declaration next to
    a character past ASCII (Python's classes are Unicode ones there), and an image with a call
    whose grid is not all numbers."""
    import recording_ref

    from airlean.record import reader as recording
    from airlean.record.reader import read_dispatches
    rng = random.Random(3)
    seen = {"some": 0, "subset": 0}
    for case in range(cases):
        rec, bad = _rand_extent_rec(rng, tmp_path / f"e{case}.jsonl")
        got = _extents(read_dispatches(rec))
        calls, launches = recording_ref.calls_and_launches(rec)
        with monkeypatch.context() as m:
            m.setattr(recording, "_attach_kernel_extents", lambda batch, _ext: recording_ref.attach_kernel_extents(
                [d for _at, d in batch], calls, launches))
            want = _extents(read_dispatches(rec))
        if got != want:
            ds = read_dispatches(rec)
            for g, w, d in zip(got, want, ds):
                assert g == w or ((d.pid in bad or any(ord(c) > 127 for c in d.source or "")) and all(
                    x == y or x[1] is None and y[1] == "kernel-arg" for x, y in zip(g, w))), (case, g, w)
            seen["subset"] += 1
        seen["some"] += any(s == "kernel-arg" for x in got for _e, s in x)
    assert all(seen.values()), seen


def test_pointer_target_on_readonly_binding_may_write(kernels):
    """A pointer-forming kernel binding a buffer read-only while also targeting it via a pointer
    fixup must be marked may_write (raceMode != 1) so read-before-write races are not dropped."""
    kernels["ptr_k"] = kernel_text("ptr_k", [(0, "read", 1, False), (1, "read", 1, False)], forms=True)
    t = Trace(pid=1)
    t.cbs[1] = dict(q=100, commit=10, encs=[])
    t.encs[10] = dict(cb=1, kind="compute", n=0, concurrent=False, barriers=[])
    op = Op(1, 1, 10, 1, "dispatch", seq=1)
    op.bufs = {1: "0xa", 2: "0xb"}
    t.ops.append(op)
    d = Dispatch(
        kernel="ptr_k", seq=1, pid=1, origin="rec:pid=1",
        buffers=[
            BufferBinding(0, 64, buffer_id="0xa", alloc_length=64),
            BufferBinding(1, 64, buffer_id="0xb", alloc_length=64),
        ],
        pointer_fixups=[{"in": "buffer", "index": 1, "offset": 0, "target": "0xa", "target_offset": 0}],
        source="src",
    )
    rows = _rows(t, {(1, 0, 1): d})
    assert [1, 1] in rows["may_write"]
    # code 3 (may access + may write, not only-reads) is omitted from sparse modes
    assert all(r[:2] != [1, 1] for r in rows["modes"])


def test_missing_buffer_id_does_not_claim_no_access(kernels):
    """An op whose buffer binding has no buffer_id (None / sentinel) must never get raceMode 0."""
    kernels["k_ro"] = kernel_text("k_ro", [(0, "read", 1, False)], forms=False)
    t = Trace(pid=1)
    t.cbs[1] = dict(q=100, commit=10, encs=[])
    t.encs[10] = dict(cb=1, kind="compute", n=0, concurrent=False, barriers=[])
    op = Op(1, 1, 10, 1, "dispatch", seq=1)
    op.bufs = {1: None}
    t.ops.append(op)
    d = Dispatch(
        kernel="k_ro", seq=1, pid=1, origin="rec:pid=1",
        buffers=[BufferBinding(0, 64, buffer_id="0xa", alloc_length=64)],
        source="src",
    )
    rows = _rows(t, {(1, 0, 1): d})
    assert all(not (r[0] == 1 and r[1] == 1 and r[2] == 0) for r in rows["modes"])


def test_cyclic_type_alias_terminates_in_hazard_air():
    """Cyclic named struct types must terminate in HazardAir.hasPtr instead of diverging."""
    ll = (
        DL
        + "%A = type { %B }\n%B = type { %A }\n"
        + "define void @cyc(i32 addrspace(1)* %a0, %A addrspace(1)* %a1) {\n"
        + "  %v = load %A, %A addrspace(1)* %a1, align 4\n"
        + "  ret void\n}\n"
        + DECLS
        + "\n!air.kernel = !{!0}\n"
        + "!0 = !{void (i32 addrspace(1)*, %A addrspace(1)*)* @cyc, !1, !2}\n"
        + "!1 = !{}\n!2 = !{!3}\n"
        + '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", '
        + '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
        + 'i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"a0"}\n'
    )
    ans = lean._run({"air": [[ll, "cyc", {}]]})["air"][0]
    assert isinstance(ans, dict) and ans["forms_pointers"] is True


def test_partial_mtl4_intermediate_producer_qbarrier_caps_to_suspect():
    """A vis=0 producer q_barrier in an intermediate Metal 4 encoder between x and y must cap the
    race tier to SUSPECT (matching CmdOrder.m4Direct's intermediate-encoder rule)."""
    m4_disp = 1 << 27
    diff_byte = [0, 1, 0, 1, 0, 0, True, True, 7, 1, 0, 1, 0, 1, 0, 1]
    trace = {
        "cbs": [[1, 100, 30, None, None, None, True]],
        "encs": [
            [10, 1, 1, True, True, True],
            [20, 1, 5, True, True, True],
            [30, 1, 10, True, True, True],
        ],
        "ops": [[2, 10, 1, [1], m4_disp], [12, 30, 1, [1], m4_disp]],
        "untracked": [1],
        "may_write": [[2, 1], [12, 1]],
        "barriers": [],
        "q_barriers": [[20, 1, 6, True, m4_disp, m4_disp, 0]],
        "fence_updates": [],
        "fence_waits": [],
        "signals": [],
        "waits": [],
        "q_signals": [],
        "q_waits": [],
        "host_events": [],
        "host_signals": [],
        "mlx": [],
        "icb_calls": [],
    }
    ans = lean._run({
        "trace": trace,
        "ctx": {"blits": [], "icb": [], "mtl4": True, "efault": False},
        "race": [[2, 12, 1, [diff_byte]]],
    })
    assert ans["race"][0] == ["u", "cross-encoder-mtl4", "suspect"], ans
