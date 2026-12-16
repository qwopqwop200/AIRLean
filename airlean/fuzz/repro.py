"""Standalone repro script writer."""
from __future__ import annotations

import os

import numpy as np

from . import dtypes as D
from .backends import SENT_BITS
from .core import Case, OpSpec

INLINE_MAX = 4096


def _arr_code(name, a: np.ndarray, npz_ref) -> str:
    if a.size <= INLINE_MAX:
        dt = "np.float32" if a.dtype == np.float32 else f"np.{a.dtype.name}"
        if a.dtype.kind == "f":
            vals = ", ".join(_flit(v) for v in a.reshape(-1))
        elif a.dtype.kind == "c":
            vals = ", ".join(f"complex({_flit(v.real)}, {_flit(v.imag)})" for v in a.reshape(-1))
        elif a.dtype == np.bool_:
            vals = ", ".join("True" if v else "False" for v in a.reshape(-1))
        else:
            vals = ", ".join(str(int(v)) for v in a.reshape(-1))
        return f"{name} = np.array([{vals}], dtype={dt}).reshape({tuple(a.shape)})"
    npz_ref[name] = a
    return f"{name} = _npz['{name}']"


def _flit(v) -> str:
    v = float(v)
    if np.isnan(v):
        return "np.nan"
    if np.isinf(v):
        return "np.inf" if v > 0 else "-np.inf"
    if v == 0 and np.signbit(v):
        return "-0.0"
    return repr(v)


def _view_code(lib, name, ops) -> list:
    out = []
    for op in ops or []:
        k = op[0]
        if k == "transpose":
            out.append(f"{name} = mx.transpose({name}, {list(op[1])})" if lib == "mlx" else f"{name} = {name}.permute(*{list(op[1])})")
        elif k == "slice":
            sl = ", ".join(":".join("" if v is None else str(v) for v in s) for s in op[1])
            out.append(f"{name} = {name}[{sl}]")
        elif k == "broadcast":
            out.append(f"{name} = mx.broadcast_to({name}, {tuple(op[1])})" if lib == "mlx" else f"{name} = {name}.expand(*{tuple(op[1])})")
        elif k == "flip":
            if lib == "mlx":
                out.append(f"{name} = {name}[" + ", ".join([":"] * op[1] + ["::-1"]) + "]")
            else:
                out.append(f"{name} = torch.flip({name}, [{op[1]}])")
        elif k == "expand_dims":
            out.append(f"{name} = mx.expand_dims({name}, {op[1]})" if lib == "mlx" else f"{name} = {name}.unsqueeze({op[1]})")
    return out


def _input_lines(lib, case: Case, ind: str, host_prefix: str = "") -> list:
    """Device arrays (with their views) for every input of `case`, from `<prefix><name>_host`."""
    out = []
    for n in case.inputs:
        d = case.dt(n)
        h = f"{host_prefix}{n}_host"
        if lib == "mlx":
            if d == "bfloat16":
                out.append(f"{ind}{n} = mx.array({h}).astype(mx.bfloat16)")
            else:
                out.append(f"{ind}{n} = mx.array({h})" + (f".astype(mx.{'bool_' if d == 'bool' else d})" if d not in D.FLOATS or d == "float16" else ""))
        else:
            out.append(f"{ind}{n} = torch.from_numpy({h}.copy()).to(torch.{d}).to(dv)")
        out += [ind + l for l in _view_code(lib, n, case.views.get(n))]
    return out


def _prelude(lib) -> list:
    """Imports, and names for the non-finite floats that repr() writes into parameters."""
    return (["import sys, math", "import numpy as np"]
            + (["import mlx.core as mx", "import mlx.nn as nn"] if lib == "mlx" else
               ["import torch", "import torch.nn.functional as F"])
            + ["inf, nan = math.inf, math.nan"])


def _npz_line(base: str) -> str:
    """Load the .npz next to the script (or at the path it was written to)."""
    name = os.path.basename(base) + ".npz"
    return f"_npz = np.load({name!r} if __import__('os').path.exists({name!r}) else {base + '.npz'!r})"


def _run_body(lib, case: Case, code: str, host_prefix: str = "", extra=()) -> list:
    """Body of `def run(dev)`: the inputs of `case` on the device, `extra` lines, `r = code`,
    the outputs as NumPy arrays."""
    if lib == "mlx":
        ind = " " * 8
        head = ["    with mx.stream(mx.gpu if dev == 'gpu' else mx.cpu):"]
        tail = [f"{ind}mx.eval(r)",
                f"{ind}return [np.array(t.astype(mx.float32) if t.dtype == mx.bfloat16 else t) for t in r]"]
    else:
        ind = " " * 4
        head = [f"{ind}dv = 'mps' if dev == 'gpu' else 'cpu'"]
        tail = [f"{ind}if dv == 'mps': torch.mps.synchronize()",
                f"{ind}return [t.detach().cpu().float().numpy() if t.dtype == torch.bfloat16 "
                "else t.detach().cpu().numpy() for t in r]"]
    return (head + _input_lines(lib, case, ind, host_prefix) + [ind + x for x in extra]
            + [f"{ind}r = {code}", f"{ind}r = list(r) if isinstance(r, (tuple, list)) else [r]"] + tail)


def _sentinel_out(finding: dict, case: Case) -> str:
    """`out = ...`: the output prefilled with the sentinel the finding saw unwritten."""
    sd = finding.get("sentinel_dtype", case.dtype)
    shp = tuple(finding["out_shape"])
    if sd in SENT_BITS:
        host = f"np.full({shp}, {int(SENT_BITS[sd]):#x}, np.{SENT_BITS[sd].dtype.name})"
        if sd == "bfloat16":
            return f"out = torch.from_numpy({host}.view(np.int16)).view(torch.bfloat16).to(dv)  # NaN-payload sentinel"
        return f"out = torch.from_numpy({host}.view(np.{sd})).to(dv)  # NaN-payload sentinel"
    return f"out = torch.full({shp}, {finding['sentinel']!r}, dtype=torch.{sd}, device=dv)"


def _write(base: str, lines: list, npz: dict) -> str:
    with open(base + ".py", "w") as f:
        f.write("\n".join(lines) + "\n")
    if npz:
        np.savez_compressed(base + ".npz", **npz)
    return base + ".py"


def _crash_main(finding: dict) -> list:
    """Main block of a repro for a GPU exception: reproduced when the GPU run raises the same
    exception type with the same library-internal error text and the CPU run does not raise."""
    return [
        "# GPU exception finding: exit status 1 = the GPU run raises the recorded library-internal",
        "# error (same exception type and error text) while the CPU run does not raise.",
        f"EXPECT_TYPE = {finding.get('error_type', '')!r}",
        f"EXPECT_TEXT = {finding.get('error_token', '')!r}",
        "",
        "def attempt(dev):",
        "    try:",
        "        run(dev)",
        "        return None",
        "    except Exception as e:",
        "        return f'{type(e).__name__}: {e}'",
        "",
        "if __name__ == '__main__':",
        "    g = attempt('gpu')",
        "    c = attempt('cpu')",
        "    print('GPU:', g)",
        "    print('CPU:', c)",
        "    ok = (g is not None and c is None and bool(EXPECT_TEXT)",
        "          and g.split(':', 1)[0].strip() == EXPECT_TYPE and EXPECT_TEXT in g.lower())",
        "    print('REPRODUCED' if ok else 'NOT REPRODUCED')",
        "    sys.exit(1 if ok else 0)",
    ]


def write_repro(path: str, spec: OpSpec, case: Case, finding: dict) -> str:
    """Write <path>.py (and <path>.npz for large inputs). The script exits 1 if the bug reproduces."""
    lib = spec.lib
    npz = {}
    base = os.path.splitext(path)[0]
    lines = ["#!/usr/bin/env python3",
             f"# AIRLean fuzz finding {finding['id']} [{finding['tier']}] {finding['category']}",
             f"# {lib}.{spec.name}: " + " ".join(str(finding['message'][:300]).split()),
             f"# library versions at discovery: {finding.get('versions')}",
             "# Exit status 1 = bug reproduces (GPU deviates from the float64 reference beyond the bound",
             "# at the recorded elements while the CPU backend does not), 0 = not reproduced."]
    lines += _prelude(lib) + [f"p = {case.params!r}"]
    arr_lines = [_arr_code(f"{n}_host", a, npz) for n, a in case.inputs.items()]
    if npz:
        lines.append(_npz_line(base))
    lines += arr_lines + ["", "def run(dev):"]
    code, extra = spec.code, []
    if lib == "torch" and finding.get("kind_detail") == "unwritten" and spec.out_sentinel:
        extra = [_sentinel_out(finding, case)]
        code = code[:-1] + ", out=out)"
    lines += _run_body(lib, case, code, extra=extra) + [""]
    if finding.get("kind_detail") == "crash":
        return _write(base, lines + _crash_main(finding), npz)
    # expected values at sample points
    samples = finding.get("samples", [])
    lines.append(f"SAMPLES = {samples!r}  # (output index, element index, expected (float64 reference), allowed |err| or None=exact)")
    lines.append(f"KIND = {finding.get('kind_detail')!r}")
    ftz = D.min_normal(case.dtype) if case.dtype in ("float32", "bfloat16") else 0.0
    lines.append(f"FTZ = {ftz!r}  # exact compares: subnormals equal zero (Apple GPUs flush them)")
    lines += [
        "",
        "def bad_at(outs, o, idx, exp, tol):",
        "    g = outs[o][tuple(idx)]",
        "    if KIND in ('index', 'tie'):",
        "        return int(g) != int(exp)",
        "    if exp is None:",
        "        return False",
        "    if isinstance(exp, dict):  # accepted alternatives (e.g. fully-masked-row conventions)",
        "        gv = float(g)",
        "        for a in exp['any_of']:",
        "            a = float(a)",
        "            if gv == a or (math.isnan(a) and math.isnan(gv)) or (not math.isnan(a) and abs(gv - a) <= exp.get('rtol', 0.0) * (abs(a) + exp.get('rtol', 0.0))):",
        "                return False",
        "        return True",
        "    if isinstance(exp, int) and not isinstance(exp, bool):",
        "        return int(g) != exp",
        "    if isinstance(exp, str):",
        "        exp = float(exp)",
        "    if isinstance(exp, list):",
        "        exp = complex(exp[0], exp[1]); return abs(complex(g) - exp) > (tol if tol is not None else 0)",
        "    g = float(g) if not isinstance(g, (bool, np.bool_)) else bool(g)",
        "    if isinstance(exp, bool) or tol is None:",
        "        if isinstance(exp, float) and math.isnan(exp): return not math.isnan(g)",
        "        if isinstance(exp, float) and abs(g) < FTZ and abs(exp) < FTZ: return False",
        "        return g != exp",
        "    if math.isnan(exp) or math.isnan(g): return math.isnan(exp) != math.isnan(g)",
        "    if math.isinf(exp) or math.isinf(g): return g != exp",
        "    return abs(g - exp) > tol",
        "",
        "if __name__ == '__main__':",
        "    gpu = run('gpu')",
        "    try:",
        "        cpu = run('cpu')",
        "    except Exception as e:",
        "        cpu = None; print('CPU backend failed:', e)",
        "    hits = 0",
        "    for o, idx, exp, tol in SAMPLES:",
        "        g = gpu[o][tuple(idx)]",
        "        c = cpu[o][tuple(idx)] if cpu is not None else None",
        "        bg = bad_at(gpu, o, idx, exp, tol)",
        "        bc = bad_at(cpu, o, idx, exp, tol) if cpu is not None else None",
        "        print(f'out[{o}]{list(idx)}: gpu={g!r} cpu={c!r} expected={exp!r} tol={tol!r} gpu_bad={bg} cpu_bad={bc}')",
        "        hits += int(bg and not bc)",
        "    print('REPRODUCED' if hits else 'NOT REPRODUCED')",
        "    sys.exit(1 if hits else 0)",
    ]
    return _write(base, lines, npz)


def write_meta_repro(path: str, mc, finding: dict) -> str:
    """Standalone repro of a metamorphic relation violation (airlean.fuzz.metamorphic.MetaCase):
    runs every variant on the GPU and on the CPU backend and compares the related outputs.
    Exit status 1 = the GPU violates the relation while the CPU backend satisfies it (or cannot
    run the variants), 0 = not reproduced."""
    lib = mc.spec.lib
    npz = {}
    base = os.path.splitext(path)[0]
    lines = ["#!/usr/bin/env python3",
             f"# AIRLean metamorphic finding {finding['id']} [{finding['tier']}]",
             f"# {lib}.{mc.spec.name}: {mc.relation} relation ({mc.kind}, class {mc.cls}): {mc.rel.why}",
             "# " + " ".join(str(finding.get('message', ''))[:400].split()),
             f"# library versions at discovery: {finding.get('versions')}",
             "# Exit status 1 = the GPU outputs violate the relation while the CPU backend satisfies it",
             "# (or cannot run the variants), 0 = not reproduced."] + _prelude(lib)
    arr = []
    for k, v in enumerate(mc.variants):
        arr += [_arr_code(f"v{k}_{n}_host", a, npz) for n, a in v.case.inputs.items()]
    if npz:
        lines.append(_npz_line(base))
    lines += arr
    for k, v in enumerate(mc.variants):
        lines += ["", f"# variant {k}: {v.label}: {v.case.describe()[:300]}", f"def run_v{k}(dev):",
                  f"    p = {v.case.params!r}"]
        lines += _run_body(lib, v.case, v.spec.code, host_prefix=f"v{k}_")
    cmps = [{"a": [cp.a[0], cp.a[1], [list(s) for s in cp.a[2]]], "b": [cp.b[0], cp.b[1], [list(s) for s in cp.b[2]]],
             "fits": cp.fits, "sort_axis": cp.sort_axis} for cp in mc.compares]
    lines += ["", f"VARIANTS = [{', '.join(f'run_v{k}' for k in range(len(mc.variants)))}]",
              f"COMPARES = {cmps!r}",
              "MIN_NORMAL = 2.0 ** -126   # float32 / bfloat16 results below it compare equal (flushed)",
              "",
              "def sel(a, s):",
              "    a = np.asarray(a)",
              "    idx = [slice(None)] * a.ndim",
              "    for ax, b, e in s:",
              "        idx[ax] = slice(b, e)",
              "    return a[tuple(idx)] if a.ndim else a",
              "",
              "def violations(outs):",
              "    bad_total, first = 0, None",
              "    for c in COMPARES:",
              "        A = sel(outs[c['a'][0]][c['a'][1]], c['a'][2])",
              "        B = sel(outs[c['b'][0]][c['b'][1]], c['b'][2])",
              "        if c['sort_axis'] is not None and A.ndim:",
              "            A, B = np.sort(A, axis=c['sort_axis']), np.sort(B, axis=c['sort_axis'])",
              "        if A.shape != B.shape:",
              "            return 1, ('shape', A.shape, B.shape)",
              "        mask = np.ones(A.shape, bool)",
              "        if c['fits'] == 'a' and A.dtype.kind in 'iu':",
              "            info = np.iinfo(A.dtype)",
              "            Bo = B.astype(object)",
              "            mask = np.asarray((Bo >= int(info.min)) & (Bo <= int(info.max)), bool)",
              "        if A.dtype.kind in 'fc' or B.dtype.kind in 'fc':",
              "            ct = np.complex128 if 'c' in (A.dtype.kind, B.dtype.kind) else np.float64",
              "            a, b = A.astype(ct), B.astype(ct)",
              "            eq = (a == b) | ((np.isnan(a.real) | np.isnan(a.imag)) & (np.isnan(b.real) | np.isnan(b.imag)))",
              "            if ct is np.float64 and A.dtype != np.float16:",
              "                eq |= (np.abs(a) < MIN_NORMAL) & (np.abs(b) < MIN_NORMAL)",
              "        else:",
              "            eq = np.asarray(A.astype(object) == B.astype(object), bool)",
              "        bad = ~eq & mask",
              "        n = int(bad.sum())",
              "        if n and first is None:",
              "            i = tuple(int(v) for v in np.unravel_index(int(np.flatnonzero(bad.reshape(-1))[0]), bad.shape))",
              "            first = (c, i, A[i], B[i])",
              "        bad_total += n",
              "    return bad_total, first",
              "",
              "if __name__ == '__main__':",
              "    gpu = [f('gpu') for f in VARIANTS]",
              "    ng, fg = violations(gpu)",
              "    print(f'GPU: {ng} elements violate the relation; first: {fg}')",
              "    try:",
              "        cpu = [f('cpu') for f in VARIANTS]",
              "        nc, fc = violations(cpu)",
              "        print(f'CPU: {nc} elements violate the relation; first: {fc}')",
              "    except Exception as e:",
              "        nc = None; print('CPU backend failed:', type(e).__name__, e)",
              "    ok = ng > 0 and (nc is None or nc == 0)",
              "    print('REPRODUCED' if ok else 'NOT REPRODUCED')",
              "    sys.exit(1 if ok else 0)"]
    return _write(base, lines, npz)
