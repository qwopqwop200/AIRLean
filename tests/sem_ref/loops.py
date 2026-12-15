"""Proven non-termination: DEFINITE `infinite-loop`.

When a thread exhausts the interpreter's step budget (Machine._nonterminating), prove_cycle runs
it on, block by block, and looks for a repeated state with Brent's cycle detection: the same
block entered with the same register values (floats compared by their bits). The repetition is
a proof that the thread never terminates under the recorded inputs when, between the two
entries,
  * every value computed (instruction results, phi moves, branch conditions) is exact (shadow
    clean: no generated data, poison, approximate fast-math result or tainted control);
  * no atomic, fence, barrier or SIMD-group operation runs, no function is called (intrinsics
    without pointer operands that are pure math only) and nothing is allocated;
  * every load reads memory that no thread of the dispatch writes: constant memory, a buffer or
    threadgroup variable that no write of the kernel may reach (the roots of every write of the
    kernel are known; a write with an unknown target prevents any proof; a texture write
    reaches the buffer backing the texture), or the thread's own private memory that no store
    between the two entries writes.
Then the loop's next state depends on nothing but its registers, which repeat. Stores are
allowed: they never feed a load of the loop. A launch with an out-of-bounds write, before or
during the proof run, is not proven (on the GPU the dropped write may land in memory the loop
reads).

Otherwise the finding stays SUSPECT `nonterminating`. A loop without side effects that never
terminates is undefined behaviour as well (LangRef `mustprogress`), so the back end may also
drop it: either way the kernel is wrong for these inputs.
"""
from __future__ import annotations

from . import texture
from .compile import CBlock
from .state import StopDispatch

MAX_ENTRIES = 1 << 16       # block entries run past the step budget
_IMPURE = ("barrier", "fence", "simd", "quad", "atomic", "wg.", "texture", "sample", "read",
           "write", "get_", "tensor", "matrix", "printf", "trap", "imageblock")
_ABORT, _LOAD, _STORE, _COND = range(4)


class _NoProof(Exception):
    pass


def prove_cycle(M, th, blk):
    """{"period", "steps", "lines"} when thread th, about to enter block blk, provably never
    terminates (see the module docstring); None otherwise. Runs the thread on: call only on the
    way to stopping the dispatch."""
    fr = th.frame
    if fr is None or fr.caller is not None or th.pt or _oob_write(M):
        return None
    comp = fr.fn.comp
    written = _written(comp)
    if written is None:
        return None
    try:
        out = _run(M, fr, comp, blk, {_wkey(M, fr.R[r]) for r in written})
    except (_NoProof, StopDispatch):
        return None
    return None if _oob_write(M) else out     # also one made while running the proof


def _oob_write(M):
    return any(k[0] == "oob-write" for k in M.findings)


def _wkey(M, v):
    """Storage key (_store) a write through root value v may change. A texture write changes
    the buffer backing the texture; a texture that is not backed is never read by a load."""
    tex = texture.of_handle(M, v) if M.textures else None
    if tex is None:
        return _store(_alloc(M, v))
    if tex.back is not None:
        return _store(tex.back[0])
    if tex.e and tex.e.get("buffer"):
        raise _NoProof                  # made from a buffer the interpreter could not place
    return None


def _written(comp):
    """Root registers (FnCompiler.roots) of every write of the kernel; None when one is unknown
    (a call of a defined function, a pointer loaded from memory)."""
    w = getattr(comp, "nc8_written", ...)
    if w is ...:
        w = set()
        for b in comp.fn.blocks:
            for ins in b.instrs:
                for ptr, _n in comp.write_targets(ins):
                    r = comp.roots(ptr) if ptr is not None else None
                    if r is None:
                        w = None
                        break
                    w.update(r)
                if w is None:
                    break
            if w is None:
                break
        comp.nc8_written = w
    return w


def _alloc(M, p):
    a = M.lookup(p)
    if M.is_raw_gpu_address(a, p):
        q = M.translate_gpu_address(p)
        if q is None:
            raise _NoProof
        a = M.lookup(q)
    return a


def _store(a):
    """The storage of allocation a: the bindings of one MTLBuffer share it."""
    return ("buffer", a.store_id) if a.kind == "buffer" else ("alloc", a.uid)


def _checks(comp, cb):
    """Per compiled instruction of block cb: None, or (what to check, register)."""
    cache = comp.__dict__.setdefault("nc8_checks", {})
    ch = cache.get(cb.id)
    if ch is None:
        ch = []
        body = [i for i in comp.fn.blocks[cb.id].instrs if i.op != "phi"]
        for ins in body:
            op = ins.op
            if op in ("atomicrmw", "cmpxchg", "fence", "alloca"):
                c = (_ABORT, 0)
            elif op == "load":
                c = (_ABORT, 0) if "volatile" in (ins.flags or ()) else (_LOAD, comp.reg(ins.args[0]))
            elif op == "store":
                c = (_STORE, comp.reg(ins.args[1]))
            elif op in ("condbr", "switch"):
                c = (_COND, comp.reg(ins.args[0]))
            elif op == "call":
                c = None if _pure_call(comp, ins) else (_ABORT, 0)
            else:
                c = None
            ch.append(c)
        cache[cb.id] = ch
    return ch


def _pure_call(comp, ins) -> bool:
    from air_ref.ast import PtrType
    name = ins.extra.get("callee") or ""
    fn = comp.M.module.functions.get(name)
    if not name.startswith(("air.", "llvm.")) or (fn is not None and not fn.is_decl):
        return False
    if any(s in name for s in _IMPURE):
        return False
    return not any(isinstance(comp.L.resolve(a.ty), PtrType) for a in ins.args)


def _state(R):
    return tuple(_val(v) for v in R)


def _val(v):
    c = v.__class__
    if c is tuple:
        return tuple(_val(x) for x in v)
    if c is float:
        return v.hex()                  # -0.0 and 0.0 differ
    return (c, getattr(v, "bits", v))   # NaNBits: its bit pattern


def _run(M, fr, comp, blk, wkeys):
    S = fr.S
    power = lam = 1
    snap_blk, snap = blk, _state(fr.R)
    loaded, stored, lines = set(), set(), {blk.first_line}
    steps = 0
    cur = blk
    for _ in range(MAX_ENTRIES):
        fr.blk = cur
        ch = _checks(comp, cur)
        code, dsts, R = cur.code, cur.dsts, fr.R
        nxt = None
        for i in range(cur.n):
            c = ch[i]
            if c is not None:
                k, reg = c
                if k == _ABORT:
                    raise _NoProof
                if k == _COND:
                    if S[reg]:
                        raise _NoProof
                else:
                    a = _alloc(M, R[reg])
                    key = _store(a)
                    if k == _STORE:
                        if a.space == 0:
                            stored.add(key)
                    elif a.space == 0:
                        loaded.add(key)
                    elif a.space != 2 and key in wkeys:
                        raise _NoProof
            r = code[i](fr)
            d = dsts[i]
            if d >= 0 and S[d]:
                raise _NoProof
            if r is None:
                continue
            if r.__class__ is not CBlock:
                raise _NoProof              # a call, return, barrier wait or exit
            for md, _ms in r.phi_moves.get(cur.label, ()):
                if S[md]:
                    raise _NoProof
            nxt = r
            break
        if nxt is None:
            raise _NoProof
        steps += cur.n
        cur = nxt
        lines.add(cur.first_line)
        if cur is snap_blk and _state(fr.R) == snap:
            if loaded & stored:
                raise _NoProof
            return {"period": lam, "steps": steps, "lines": sorted(lines)}
        if power == lam:
            snap_blk, snap = cur, _state(fr.R)
            power, lam, steps = power * 2, 0, 0
            loaded, stored, lines = set(), set(), {cur.first_line}
        lam += 1
    return None
