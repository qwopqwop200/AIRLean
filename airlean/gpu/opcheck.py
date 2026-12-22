"""Op-level CPU cross-check analyser.

Reads `airlean:opdiff` marks emitted by PyTorch's `_ExtentMode` (`_airlean_torch_extents.py`)
during recording. Every candidate mismatch is checked against Lean's `fuzzcheck`:

  * If `fuzzcheck` finds the GPU output `within` the proved error bound, the candidate is
    dismissed as benign floating-point rounding (no finding).
  * A finding becomes `CONFIRMED` ONLY through the existing Lean fuzz gate
    (`fuzzcheck` confirms GPU and finds CPU `within`, 3/3 GPU determinism, fresh-process
    reproduction on the saved input bundle, and `verdictcheck` `observed` `"fuzz"` confirms).
  * Every other CPU-vs-GPU difference (op without a `fuzzcheck` model, `unchecked` case,
    non-reproducing fresh replay) stays `SUSPECT`.
"""
from __future__ import annotations

import json
import math
import os
import signal
import subprocess
import sys
import zipfile
from pathlib import Path

import numpy as np

from airlean.dispatch import CONFIRMED, SUSPECT, Dispatch, Finding
from airlean.engine import sandbox
from airlean.errors import ToolError
from airlean.lean import fuzzwire as leanfuzz
from airlean.lean import observed
from airlean.lean.exe import Mismatch
from airlean.record.reader import iter_meta

_NP_DTYPES = {
    "bool": np.bool_,
    "int8": np.int8,
    "int16": np.int16,
    "int32": np.int32,
    "int64": np.int64,
    "uint8": np.uint8,
    "uint16": np.uint16,
    "uint32": np.uint32,
    "uint64": np.uint64,
    "float16": np.float16,
    "float32": np.float32,
    "float64": np.float64,
}


def _load_tensor(zf: zipfile.ZipFile, desc: dict) -> tuple[np.ndarray, str]:
    """Reconstruct a logical NumPy array with exact strides/offset from a `.zip` bundle entry."""
    tname = str(desc["__tensor__"])
    raw = zf.read(f"{tname}.bin")
    dt = desc["dtype"]
    if dt != "bfloat16" and dt not in _NP_DTYPES:
        raise ToolError(f"opcheck bundle tensor {tname!r}: unsupported dtype {dt!r}")
    shape = tuple(int(s) for s in desc["shape"])
    strides = tuple(int(s) for s in desc["strides"])
    offset = int(desc["offset"])
    itemsize = 2 if dt == "bfloat16" else np.dtype(_NP_DTYPES[dt]).itemsize
    if len(shape) != len(strides) or offset < 0 or any(s < 0 for s in shape):
        raise ToolError(
            f"opcheck bundle tensor {tname!r}: invalid shape/strides/offset "
            f"({shape!r}, {strides!r}, {offset!r})"
        )
    n_elems = len(raw) // itemsize
    if 0 not in shape:
        min_idx = offset + sum((d - 1) * st for d, st in zip(shape, strides) if st < 0)
        max_idx = offset + sum((d - 1) * st for d, st in zip(shape, strides) if st > 0)
        if min_idx < 0 or max_idx >= n_elems:
            raise ToolError(
                f"opcheck bundle tensor {tname!r}: element range [{min_idx}, {max_idx}] "
                f"out of bounds for buffer of {n_elems} elements"
            )
    elif offset > n_elems:
        raise ToolError(
            f"opcheck bundle tensor {tname!r}: offset {offset} out of bounds for {n_elems} elements"
        )
    if dt == "bfloat16":
        u16 = np.frombuffer(raw, dtype=np.uint16)
        view_u16 = np.lib.stride_tricks.as_strided(
            u16[offset:], shape=shape, strides=tuple(s * itemsize for s in strides), writeable=False
        )
        f32 = (view_u16.astype(np.uint32) << 16).view(np.float32)
        return np.array(f32, dtype=np.float64), "bfloat16"
    np_dt = _NP_DTYPES[dt]
    flat = np.frombuffer(raw, dtype=np_dt)
    view = np.lib.stride_tricks.as_strided(
        flat[offset:], shape=shape, strides=tuple(s * itemsize for s in strides), writeable=False
    )
    arr = np.array(view, copy=True)
    return arr, dt


def _val_tok(v, dt: str) -> str:
    if dt in leanfuzz.INTS or dt == "bool":
        return str(int(v))
    return leanfuzz.hx(v)


def _arr_tok(a, dt: str) -> str:
    if dt in leanfuzz.INTS or dt == "bool":
        return leanfuzz.ints(a)
    return leanfuzz.hxs(a)


def _decode_arg(zf: zipfile.ZipFile, item):
    if isinstance(item, dict) and "__tensor__" in item:
        return _load_tensor(zf, item)
    if isinstance(item, dict) and "__seq__" in item:
        return [_decode_arg(zf, x) for x in item["__seq__"]]
    return item


def _row_along(a: np.ndarray, dim, keepdim: bool, w: tuple[int, ...]) -> np.ndarray:
    if dim is None:
        return a.reshape(-1)
    dims = [dim] if isinstance(dim, int) else list(dim)
    axes = tuple(sorted(d % a.ndim for d in dims))
    keep = [d for d in range(a.ndim) if d not in axes]
    if keepdim and len(w) == a.ndim:
        idx = list(w)
    else:
        it = iter(w)
        idx = [next(it) if d in keep else 0 for d in range(a.ndim)]
    sel = tuple(slice(None) if d in axes else idx[d] for d in range(a.ndim))
    return a[sel].reshape(-1)


def _build_fuzzcheck_line(meta: dict, zf: zipfile.ZipFile) -> str | None:
    """Translate a recorded PyTorch aten op mismatch into a `fuzzcheck` request line, or None."""
    op = str(meta.get("op") or "")
    where = tuple(int(x) for x in (meta.get("where") or ()))
    if meta.get("kind") == "shape":
        return None
    g_arr, odt = _load_tensor(zf, meta["gpu_out"])
    c_arr, _ = _load_tensor(zf, meta["cpu_out"])
    if len(where) != g_arr.ndim or any(not (0 <= t < n) for t, n in zip(where, g_arr.shape)):
        return None
    args = [_decode_arg(zf, a) for a in meta.get("args") or ()]
    kw = {k: _decode_arg(zf, v) for k, v in (meta.get("kwargs") or {}).items()}
    gv = g_arr[where]
    cv = c_arr[where]

    def mk(fuzz_op: str, dt: str, fields: dict, *, out_dt: str | None = None) -> str | None:
        eff_odt = out_dt or odt
        if sum(str(v).count(",") + 1 for v in fields.values()) > leanfuzz.MAX_VALUES:
            return None
        tok = {
            "id": "0",
            "op": f"torch.{fuzz_op}",
            "dt": dt,
            "odt": eff_odt,
            "gpu": _val_tok(gv, eff_odt),
            "cpu": _val_tok(cv, eff_odt),
        }
        tok.update(fields)
        return " ".join(f"{k}={v}" for k, v in tok.items())

    # 1. SDPA (aten._scaled_dot_product_attention_math_for_mps.default / _math.default)
    if "scaled_dot_product_attention" in op and len(args) >= 3:
        if not all(isinstance(args[i], tuple) for i in range(3)):
            return None
        q, qdt = args[0]
        k, _ = args[1]
        v, _ = args[2]
        if qdt not in ("float32", "float16", "bfloat16"):
            return None
        dropout_p = kw["dropout_p"] if "dropout_p" in kw else (args[4] if len(args) > 4 else 0.0)
        if dropout_p is not None and (
            isinstance(dropout_p, bool) or not isinstance(dropout_p, (int, float)) or float(dropout_p) != 0.0
        ):
            return None
        dropout_mask = kw.get("dropout_mask")
        if dropout_mask is None and len(args) > 6:
            dropout_mask = args[6]
        if dropout_mask is not None:
            return None
        if q.ndim < 3 or k.ndim < 3 or v.ndim < 3:
            return None
        # Normalize to 4D (B, H, T, Dh) by flattening leading batch dims
        bshape = np.broadcast_shapes(q.shape[:-3], k.shape[:-3], v.shape[:-3])
        Nq, Tq, Dh = q.shape[-3], q.shape[-2], q.shape[-1]
        Nkv, Tkv, Dv = k.shape[-3], k.shape[-2], v.shape[-1]
        if Nkv == 0 or Nq % Nkv != 0:
            return None
        qb = np.broadcast_to(q, bshape + (Nq, Tq, Dh))
        kb = np.broadcast_to(k, bshape + (Nkv, Tkv, Dh))
        vb = np.broadcast_to(v, bshape + (Nkv, Tkv, Dv))
        if len(where) != len(bshape) + 3:
            return None
        bi, h, qi, d = where[:-3], where[-3], where[-2], where[-1]
        hk = h // (Nq // Nkv)
        scale = kw.get("scale")
        if isinstance(scale, bool):
            return None
        if scale is None and len(args) > 7 and args[7] is not None:
            if isinstance(args[7], bool):
                return None
            if isinstance(args[7], (int, float)):
                scale = float(args[7])
        if scale is None:
            scale = 1.0 / math.sqrt(float(Dh))
        fields = {
            "q": leanfuzz.hxs(qb[bi][h, qi]),
            "k": leanfuzz.hxs(kb[bi][hk]),
            "v": leanfuzz.hxs(vb[bi][hk, :, d]),
            "scale": leanfuzz.hx(scale),
        }
        mask = args[3] if len(args) > 3 else kw.get("attn_mask")
        causal = bool(args[5]) if len(args) > 5 else bool(kw.get("is_causal", False))
        if causal:
            fields["keep"] = leanfuzz.ints(np.arange(Tkv) <= qi)
        elif isinstance(mask, tuple):
            m_arr, m_dt = mask
            mb = np.broadcast_to(m_arr, bshape + (Nq, Tq, Tkv))[bi][h, qi]
            if m_dt == "bool":
                fields["keep"] = leanfuzz.ints(mb.astype(bool))
            else:
                fields["am"] = leanfuzz.hxs(mb)
        return mk("sdpa", qdt, fields)

    # 2. Matmul / mm / bmm / addmm
    if op in ("aten.mm.default", "aten.bmm.default", "aten.matmul.default") and len(args) >= 2:
        if isinstance(args[0], tuple) and isinstance(args[1], tuple):
            a, adt = args[0]
            b, _ = args[1]
            if adt in ("float32", "float16", "bfloat16") and a.ndim >= 2 and b.ndim >= 2:
                bs = np.broadcast_shapes(a.shape[:-2], b.shape[:-2])
                A = np.broadcast_to(a, bs + a.shape[-2:])[where[:-2]][where[-2], :]
                B = np.broadcast_to(b, bs + b.shape[-2:])[where[:-2]][:, where[-1]]
                return mk("matmul", adt, {"a": leanfuzz.hxs(A), "b": leanfuzz.hxs(B)})

    # 3. Softmax / log_softmax
    if op in ("aten._softmax.default", "aten._log_softmax.default") and len(args) >= 2:
        if isinstance(args[0], tuple) and isinstance(args[1], int):
            a, adt = args[0]
            if adt in ("float32", "float16", "bfloat16"):
                ax = args[1] % a.ndim
                line = a[tuple(slice(None) if d == ax else where[d] for d in range(a.ndim))]
                fn = "log_softmax" if "log_softmax" in op else "softmax"
                return mk(fn, adt, {"x": leanfuzz.hxs(line), "j": str(where[ax])})

    # 4. Reductions: sum, mean, amax, amin, argmax, argmin, logsumexp, cumsum
    base = op.split(".")[1] if "." in op else op
    if base in ("sum", "mean", "amax", "amin", "argmax", "argmin", "logsumexp", "cumsum") and args:
        if isinstance(args[0], tuple):
            a, adt = args[0]
            if (base not in ("argmax", "argmin")
                    and (adt in ("float16", "bfloat16", "float32", "float64")
                         or odt in ("float16", "bfloat16", "float32", "float64"))
                    and adt != odt):
                return None
            dim = args[1] if len(args) > 1 and isinstance(args[1], (int, list)) else kw.get("dim")
            kd = bool(args[2]) if len(args) > 2 and isinstance(args[2], bool) else bool(kw.get("keepdim", False))
            if base == "cumsum" and isinstance(dim, int):
                ax = dim % a.ndim
                line = a[tuple(slice(None) if d == ax else where[d] for d in range(a.ndim))]
                seg = line[:where[ax] + 1]
                return mk("cumsum", adt, {"x": _arr_tok(seg, adt)})
            if base in ("sum", "mean", "amax", "amin", "argmax", "argmin", "logsumexp"):
                row = _row_along(a, dim, kd, where)
                fop = {"amax": "max", "amin": "min"}.get(base, base)
                return mk(fop, adt, {"x": _arr_tok(row, adt)})

    # 5. Gather / index_select / take / where / tril / triu / flip / roll
    if base == "gather" and len(args) >= 3 and isinstance(args[0], tuple) and isinstance(args[1], int) and isinstance(args[2], tuple):
        a, adt = args[0]
        ax = args[1] % a.ndim
        ii, _ = args[2]
        line = a[tuple(slice(None) if d == ax else where[d] for d in range(a.ndim))]
        return mk("gather", adt, {"line": _arr_tok(line, adt), "idx": str(int(ii[where]))})

    if base == "index_select" and len(args) >= 3 and isinstance(args[0], tuple) and isinstance(args[1], int) and isinstance(args[2], tuple):
        a, adt = args[0]
        ax = args[1] % a.ndim
        ii, _ = args[2]
        line = a[tuple(slice(None) if d == ax else where[d] for d in range(a.ndim))]
        return mk("index_select", adt, {"line": _arr_tok(line, adt), "idx": str(int(ii[where[ax]]))})

    if base == "where" and len(args) >= 3 and all(isinstance(args[i], tuple) for i in range(3)):
        c_a, _ = args[0]
        x_a, _ = args[1]
        y_a, _ = args[2]
        cm = bool(np.broadcast_to(c_a, g_arr.shape)[where])
        xv = np.broadcast_to(x_a, g_arr.shape)[where]
        yv = np.broadcast_to(y_a, g_arr.shape)[where]
        return mk("where", odt, {"c": "1" if cm else "0", "x": _val_tok(xv, odt), "y": _val_tok(yv, odt)})

    if base in ("tril", "triu") and args and isinstance(args[0], tuple) and len(where) >= 2:
        a, adt = args[0]
        k_diag = int(args[1]) if len(args) > 1 and isinstance(args[1], int) else 0
        return mk(base, adt, {
            "row": str(where[-2]), "col": str(where[-1]), "k": str(k_diag),
            "upper": "1" if base == "triu" else "0", "x": _val_tok(a[where], adt),
        })

    # 6. Elementwise binary / unary / comparisons
    elem_bin = {
        "add": "add", "sub": "subtract", "mul": "multiply", "div": "divide",
        "maximum": "maximum", "minimum": "minimum", "remainder": "remainder",
    }
    cmp_bin = {"eq": "eq", "ne": "ne", "lt": "lt", "le": "le", "gt": "gt", "ge": "ge"}
    elem_un = {
        "sqrt": "sqrt", "rsqrt": "rsqrt", "exp": "exp", "expm1": "expm1",
        "log": "log", "abs": "abs", "neg": "negative", "reciprocal": "reciprocal",
    }
    if base in elem_bin and len(args) >= 2 and isinstance(args[0], tuple) and isinstance(args[1], tuple):
        if base in ("add", "sub"):
            alpha = kw.get("alpha", args[2] if len(args) > 2 else 1)
            if alpha is not None and (isinstance(alpha, bool) or not isinstance(alpha, (int, float)) or alpha != 1):
                return None
        if base == "div":
            rmode = kw.get("rounding_mode", args[2] if len(args) > 2 else None)
            if rmode is not None:
                return None
        a, adt = args[0]
        b, bdt = args[1]
        if adt == bdt and adt in ("float32", "float16", "bfloat16"):
            xv = np.broadcast_to(a, g_arr.shape)[where]
            yv = np.broadcast_to(b, g_arr.shape)[where]
            return mk(elem_bin[base], adt, {"x": _val_tok(xv, adt), "y": _val_tok(yv, adt)})
    if base in cmp_bin and len(args) >= 2 and isinstance(args[0], tuple) and isinstance(args[1], tuple):
        a, adt = args[0]
        b, bdt = args[1]
        if adt == bdt:
            xv = np.broadcast_to(a, g_arr.shape)[where]
            yv = np.broadcast_to(b, g_arr.shape)[where]
            return mk(f"t_{base}", adt, {"x": _val_tok(xv, adt), "y": _val_tok(yv, adt), "cmp": cmp_bin[base]},
                      out_dt="bool")
    if base in elem_un and args and isinstance(args[0], tuple):
        a, adt = args[0]
        if adt in ("float32", "float16", "bfloat16"):
            xv = np.broadcast_to(a, g_arr.shape)[where]
            return mk(elem_un[base], adt, {"x": _val_tok(xv, adt)})
    return None


_FRESH_SCRIPT = r"""
import json, sys, zipfile
import numpy as np
import torch

path = sys.argv[1]
with zipfile.ZipFile(path, "r") as zf:
    meta = json.loads(zf.read("meta.json"))

    def load(desc, dev):
        raw = zf.read(f"{desc['__tensor__']}.bin")
        dt = getattr(torch, desc["dtype"])
        buf = torch.from_numpy(np.frombuffer(raw, dtype=np.uint8).copy())
        t = buf.view(dt).as_strided(tuple(desc["shape"]), tuple(desc["strides"]), int(desc["offset"]))
        return t.to(dev)

    def dec(v, dev):
        if isinstance(v, dict) and "__tensor__" in v:
            return load(v, dev)
        if isinstance(v, dict) and "__seq__" in v:
            return [dec(x, dev) for x in v["__seq__"]]
        return v

    op = meta["op"]
    parts = op.split(".")
    func = getattr(getattr(torch.ops.aten, parts[1]), parts[2])
    m_args = [dec(a, "mps") for a in meta["args"]]
    m_kw = {k: dec(v, "mps") for k, v in meta["kwargs"].items()}
    c_args = [dec(a, "cpu") for a in meta["args"]]
    c_kw = {k: dec(v, "cpu") for k, v in meta["kwargs"].items()}
    out_idx = int(meta["out_idx"])
    with torch.no_grad():
        mr = func(*m_args, **m_kw)
        if op == "aten._scaled_dot_product_attention_math_for_mps.default":
            mask = c_args[3] if len(c_args) > 3 else c_kw.get("attn_mask")
            causal = bool(c_args[5]) if len(c_args) > 5 else bool(c_kw.get("is_causal", False))
            scale = c_kw.get("scale") if "scale" in c_kw else (
                c_args[7] if len(c_args) > 7 and not isinstance(c_args[7], bool) else None)
            if isinstance(scale, bool):
                scale = None
            cr = (torch.nn.functional.scaled_dot_product_attention(
                c_args[0], c_args[1], c_args[2], attn_mask=mask, dropout_p=0.0, is_causal=causal, scale=scale),)
        else:
            cr = func(*c_args, **c_kw)
    gm = (mr if isinstance(mr, (list, tuple)) else (mr,))[out_idx].detach().to("cpu")
    cm = (cr if isinstance(cr, (list, tuple)) else (cr,))[out_idx].detach().to("cpu")
    w = tuple(int(x) for x in meta["where"])
    kind = meta["kind"]
    if kind == "shape":
        print("REPRODUCED" if tuple(gm.shape) != tuple(cm.shape) else "CLEAN")
    elif kind == "exact":
        print("REPRODUCED" if int(gm[w].item()) != int(cm[w].item()) else "CLEAN")
    else:
        gf = float(gm.to(torch.float64)[w].item())
        cf = float(cm.to(torch.float64)[w].item())
        if kind == "special":
            same_sp = (np.isnan(gf) == np.isnan(cf)) and (np.isinf(gf) == np.isinf(cf)) and (
                not np.isinf(gf) or np.sign(gf) == np.sign(cf))
            print("CLEAN" if same_sp else "REPRODUCED")
        else:
            dt = str(gm.dtype).replace("torch.", "")
            atol, rtol = (1e-3, 1e-2) if dt == "float32" else (2e-2, 5e-2)
            print("REPRODUCED" if abs(gf - cf) > atol + rtol * abs(cf) else "CLEAN")
"""


def _fresh_replay(bundle_path: str, python_exe: str = "", timeout: float = 30.0) -> str:
    """Replay the recorded op mismatch in a clean fresh subprocess (no recorder dylib).

    Never executes a recording-supplied `python_exe`: always runs under the current interpreter
    with a scrubbed environment in its own process group so timeouts reap child processes.
    """
    _ = python_exe
    if sandbox.untrusted() or not bundle_path or not Path(bundle_path).is_file():
        return "SKIPPED"
    try:
        proc = subprocess.Popen(
            [sys.executable, "-c", _FRESH_SCRIPT, bundle_path],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env=sandbox.scrub_env(allow_airlean=True),
            start_new_session=True,
        )
    except OSError:
        return "ERROR"
    try:
        stdout, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            try:
                proc.kill()
            except OSError:
                pass
            try:
                proc.wait(timeout=5)
            except (OSError, subprocess.TimeoutExpired):
                pass
            for pipe in (proc.stdout, proc.stderr):
                if pipe is not None:
                    try:
                        pipe.close()
                    except OSError:
                        pass
        return "ERROR"
    out = (stdout or "").strip().splitlines()
    return out[-1].strip() if proc.returncode == 0 and out else "ERROR"


def _kernel_for_range(ds: list[Dispatch], lo: int, hi: int, fallback: str,
                      pid: int | None = None, epoch: int | None = None
                      ) -> tuple[str, Dispatch | None, int, bool]:
    """Find dispatches in `[lo, hi)` matching `(pid, epoch)` when given, returning
    `(kernel, picked_dispatch, dispatches_in_call, has_apple)`. Multi-dispatch or Apple-code
    brackets are recorded so confirmation is capped at SUSPECT."""
    from airlean.engine.pipeline import apple_origin
    in_range: list[Dispatch] = []
    for d in ds:
        if pid is not None and (d.pid != pid or (epoch is not None and d.epoch != epoch)):
            continue
        if lo <= d.seq < hi:
            in_range.append(d)
    if not in_range:
        return (fallback, None, 0, False)
    non_apple = [d for d in in_range if not apple_origin(d)]
    pick = non_apple[-1] if non_apple else in_range[-1]
    has_apple = any(apple_origin(d) for d in in_range)
    return (pick.kernel, pick, len(in_range), has_apple)


def findings(rec, ds: list[Dispatch], *, fresh_replay: bool = True) -> list[Finding]:
    """Build `numeric` findings from `airlean:opdiff` marks in `rec`.

    Only promotes to `CONFIRMED` when Lean's `fuzzcheck` confirms the GPU element while finding
    CPU `within`, GPU reproduced 3/3, a fresh subprocess reproduced the mismatch, and
    `verdictcheck` `observed` `"fuzz"` confirms the gate. Benign rounding differences (`within`)
    are dismissed; unmodelled or `unchecked` CPU differences remain `SUSPECT`.
    """
    if not rec or sandbox.untrusted():
        return []
    out: list[Finding] = []
    by_key: dict[tuple, int] = {}
    for m in iter_meta(rec, []):
        if m.get("phase") != "mark":
            continue
        label = str(m.get("label") or "")
        if not label.startswith("airlean:opdiff "):
            continue
        try:
            rec_obj = json.loads(label[len("airlean:opdiff "):])
        except ValueError:
            continue
        op = str(rec_obj.get("op") or "")
        lo = int(rec_obj.get("lo", -1))
        hi = int(rec_obj.get("hi", -1))
        out_idx = int(rec_obj.get("out_idx", 0))
        mark_pid = m.get("pid")
        mark_epoch = m.get("epoch", 0)
        pid_i = int(mark_pid) if isinstance(mark_pid, int) and not isinstance(mark_pid, bool) else None
        ep_i = int(mark_epoch) if isinstance(mark_epoch, int) and not isinstance(mark_epoch, bool) else 0
        kernel, disp, dispatches_in_call, has_apple = _kernel_for_range(ds, lo, hi, op, pid=pid_i, epoch=ep_i)
        dedup_k = (op, kernel, out_idx, rec_obj.get("dtype"))
        prev_idx = by_key.get(dedup_k)
        if prev_idx is not None and out[prev_idx].tier == CONFIRMED:
            continue

        kind = str(rec_obj.get("kind") or "value")
        dtype = str(rec_obj.get("dtype") or "")
        reps = int(rec_obj.get("reps", 1))
        bundle = rec_obj.get("bundle")
        lean_verdict = "unchecked"
        cpu_verdict = "unchecked"
        lean_why = "no Lean fuzzcheck model for this aten op"
        python_exe = ""

        if bundle and Path(bundle).is_file():
            try:
                with zipfile.ZipFile(bundle, "r") as zf:
                    bmeta = json.loads(zf.read("meta.json"))
                    if str(bmeta.get("op") or "") != op:
                        lean_why = f"bundle op {bmeta.get('op')!r} does not match mark op {op!r}"
                        line = None
                    else:
                        python_exe = str(bmeta.get("python") or "")
                        line = _build_fuzzcheck_line(bmeta, zf)
                if line is not None:
                    ans = leanfuzz.run([line])
                    if ans:
                        lean_verdict = ans[0]["verdict"]
                        cpu_verdict = ans[0].get("cpu", "unchecked")
                        lean_why = ans[0].get("why", "")
            except (ToolError, Mismatch):
                raise
            except Exception as e:  # noqa: BLE001 - fall back to SUSPECT on bundle read errors
                lean_why = f"bundle check failed: {type(e).__name__}: {e}"

        # Benign rounding within Lean's bound: dismiss.
        if lean_verdict == "within":
            continue
        if prev_idx is not None and lean_verdict != "confirmed":
            continue

        tier = SUSPECT
        fresh = "SKIPPED"
        gate_text = f"unchecked: {lean_why}"
        lean_confirmed = lean_verdict == "confirmed"
        cpu_within = cpu_verdict == "within"
        if lean_confirmed and cpu_within and reps == 3:
            if has_apple:
                gate_text = "unchecked: Apple code in op bracket is capped at SUSPECT"
            elif dispatches_in_call != 1:
                gate_text = f"unchecked: op bracketed {dispatches_in_call} dispatches (single dispatch required)"
            else:
                fresh = _fresh_replay(bundle, python_exe) if fresh_replay else "SKIPPED"
                if fresh == "REPRODUCED":
                    ok, gtext = observed.decide("fuzz", {
                        "kernel": kernel,
                        "kind": kind,
                        "dtype": dtype,
                        "tie_documented": False,
                        "reps": reps,
                        "cpu": "pass" if cpu_within else cpu_verdict,
                        "cpu32": None,
                        "exact_ref": False,
                        "half_acc": False,
                        "fresh": fresh,
                        "lean": [[lean_verdict, cpu_verdict]],
                    })
                    gate_text = gtext
                    if ok:
                        tier = CONFIRMED
                else:
                    gate_text = f"unchecked: fresh-process replay returned {fresh}"

        where = rec_obj.get("where")
        msg = (
            f"MPS op {op} differs from CPU ({kind}, dtype={dtype}, {reps}/3 on GPU): "
            f"at {where} GPU={rec_obj.get('gpu_val')} vs CPU={rec_obj.get('cpu_val')} "
            f"({rec_obj.get('n_bad')}/{rec_obj.get('n_total')} elements)"
        )
        if tier == CONFIRMED:
            msg += f" — confirmed by Lean fuzzcheck ({lean_why})"
        else:
            msg += f" [SUSPECT: {gate_text}]"
        det = {
            "source": "op-cpu-check",
            "op": op,
            "lo": lo,
            "hi": hi,
            "dispatches_in_call": dispatches_in_call,
            "out_idx": out_idx,
            "mismatch_kind": kind,
            "dtype": dtype,
            "where": where,
            "gpu_val": rec_obj.get("gpu_val"),
            "cpu_val": rec_obj.get("cpu_val"),
            "n_bad": rec_obj.get("n_bad"),
            "n_total": rec_obj.get("n_total"),
            "reps": reps,
            "cpu_within": cpu_within,
            "lean_confirmed": lean_confirmed,
            "fresh": fresh,
            "lean": gate_text,
            "rule": "fuzz" if tier == CONFIRMED else None,
        }
        if has_apple:
            det["apple_code"] = True
        if disp is not None:
            det["seq"] = disp.seq
            det["pid"] = disp.pid
        f_new = Finding(
            kind="numeric",
            tier=tier,
            kernel=kernel,
            message=msg,
            witness=disp.key() if disp is not None else None,
            dispatch_origin=disp.origin if disp is not None else "",
            details=det,
        )
        if prev_idx is not None:
            if tier == CONFIRMED:
                out[prev_idx] = f_new
        else:
            by_key[dedup_k] = len(out)
            out.append(f_new)
    return out
