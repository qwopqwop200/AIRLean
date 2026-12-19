"""The Python rules of `recording.attach_kernel_extents` (the extents of `mx.fast.metal_kernel`
arrays from the pyhook's call marks) that Lean replaced (Rec.attachKernelExtents, hazardcheck
`kernel_extents`), kept as the reference of tests/hazard/test_hazard_bind.py."""
from __future__ import annotations

import bisect
import re
from collections import Counter
from typing import Optional


def _agree(a: Optional[dict], b: Optional[dict]) -> Optional[dict]:
    """The parameter sizes two kernel calls agree on; None: none at all."""
    if a is None or b is None:
        return None
    return {p: a[p] for p in a.keys() & b.keys() if a[p] == b[p]}


def kernel_calls(marks: list) -> dict:
    """(pid, epoch) -> (name, grid) -> ([seq], [sizes]) of the custom-kernel calls, from the
    (image, seq, record) of their marks: in the order of seq, and for each call the parameter
    sizes ({param: nbytes}) every call of that name and grid up to it agrees on. A record that
    cannot be read stands for any grid of its kernel (no name: any kernel) and agrees on none."""
    out: dict = {}
    for image, seq, r in sorted(marks, key=lambda m: m[1]):
        name, grid, args = r.get("name"), r.get("grid"), r.get("args")
        name = name if isinstance(name, str) else None
        if (name and isinstance(grid, list) and isinstance(args, dict)
                and all(type(v) is int or v is None for v in args.values())):
            grid, args = tuple(grid), {p: v for p, v in args.items() if v is not None}
        else:
            grid = args = None
        seqs, agreed = out.setdefault(image, {}).setdefault((name, grid), ([], []))
        agreed.append(_agree(agreed[-1], args) if agreed else args)
        seqs.append(seq)
    return out


_PARAM = re.compile(r"\b(\w+)\s*\[\[\s*buffer\s*\(\s*(\d+)\s*\)\s*\]\]")


def _buffer_params(source: str) -> dict:
    """{param name: buffer index} of the `[[buffer(i)]]` parameters in a source; a name
    declared at two indices is left out."""
    seen: dict = {}
    for name, idx in _PARAM.findall(source):
        seen.setdefault(name, set()).add(int(idx))
    return {n: min(i) for n, i in seen.items() if len(i) == 1}


def _of(kernel: str, name: str) -> bool:
    """Whether `kernel` can be a launch of custom kernel `name` (MLX appends a hash and types)."""
    return kernel == "custom_kernel_" + name or kernel.startswith("custom_kernel_" + name + "_")


def attach_kernel_extents(dispatches: list, calls: dict, launches: Optional[Counter] = None) -> int:
    """Give the bindings of `mx.fast.metal_kernel` launches the extent of the array passed for
    their parameter ("kernel-arg"): [offset, offset + nbytes) of the MTLBuffer. A launch of
    `custom_kernel_NAME...` with grid G comes from a call of NAME with grid G made before it;
    MLX evaluates lazily, so which call is not known: a parameter gets an extent only when every
    candidate call before the launch gave it the same size. Launches of NAME get extents only
    when the image recorded as many of them as calls of NAME (launches: Counter of (pid, epoch,
    kernel) over the whole recording, by default over `dispatches`): a kernel launched without
    a recorded call (a reference to the API taken before the hook) cannot borrow another call's
    sizes. A buffer also bound without an extent at an index the source names gets none (MLX
    leaves an earlier kernel's bindings on the encoder: those the kernel cannot reach). Returns
    the number attached."""
    if launches is None:
        launches = Counter((*d.key()[:2], d.kernel) for d in dispatches)
    balanced: dict = {}

    def balance(image, name, by_call) -> bool:
        if (image, name) not in balanced:
            calls_n = sum(len(seqs) for (nm, _g), (seqs, _a) in by_call.items() if nm == name)
            balanced[image, name] = calls_n == sum(c for (pid, epoch, k), c in launches.items()
                                                   if (pid, epoch) == image and _of(k, name))
        return balanced[image, name]

    n = 0
    for d in dispatches if calls else ():
        image = d.key()[:2]
        by_call = calls.get(image)
        if not by_call or not d.kernel.startswith("custom_kernel_") or not d.source:
            continue
        names = {nm for nm, _g in by_call if nm is not None and _of(d.kernel, nm)}
        if not names or not all(balance(image, nm, by_call) for nm in names):
            continue
        sizes, grid = "none", tuple(d.grid)
        for (name, g), (seqs, agreed) in by_call.items():
            if name is not None and not _of(d.kernel, name):
                continue
            k = bisect.bisect_right(seqs, d.seq)
            if k and (g is None or g == grid):
                sizes = agreed[k - 1] if sizes == "none" else _agree(sizes, agreed[k - 1])
        if not sizes or sizes == "none":
            continue
        ext = {}
        for p, i in _buffer_params(d.source).items():
            b, nb = d.buffer(i), sizes.get(p)
            if b is not None and nb and b.extent is None and b.offset + nb <= (b.alloc_length or 0):
                ext[i] = [b.offset, b.offset + nb]
        named = {int(i) for i in re.findall(r"buffer\s*\(\s*(\d+)", d.source)}
        for b in d.buffers:
            if b.index in ext and all(o.index in ext for o in d.buffers
                                      if o.buffer_id == b.buffer_id and o.index in named):
                b.extent, b.extent_src = ext[b.index], "kernel-arg"
                n += 1
    return n


def calls_and_launches(rec) -> tuple:
    """(kernel_calls of recording rec's call marks in the images with one start line, the
    launches per (pid, epoch, kernel) of its lines), as recording._read_meta and
    recording.iter_dispatches read them before Lean did."""
    import json

    from airlean.dispatch import pid_of_origin
    from airlean.recording import ARGS_MARK, icb_ran, icb_ranges, iter_meta, read_lines
    marks, starts = [], Counter()
    for m in iter_meta(rec, []):
        image = (m.get("pid", 0), m.get("epoch", 0))
        if m.get("phase") == "start":
            starts[image] += 1
        elif m.get("phase") == "mark" and str(m.get("label", "")).startswith(ARGS_MARK):
            try:
                r = json.loads(m["label"][len(ARGS_MARK):])
            except (ValueError, RecursionError):
                r = None
            seq = m.get("seq")
            marks.append((image, seq if isinstance(seq, int) else 0, r if isinstance(r, dict) else {}))
    launches: Counter = Counter()
    ranges = icb_ranges(rec, [])
    for _no, obj in read_lines(rec, []):
        pid = obj["pid"] if "pid" in obj else pid_of_origin(str(obj.get("origin", "")))
        if isinstance(obj.get("icb_range_pending"), dict) and not icb_ran(
                obj["icb_range_pending"], (pid, obj.get("epoch", 0)), ranges):
            continue
        launches[tuple(x if isinstance(x, (int, str)) else None
                       for x in (pid, obj.get("epoch", 0), obj.get("kernel")))] += 1
    return kernel_calls([m for m in marks if starts[m[0]] <= 1]), launches
