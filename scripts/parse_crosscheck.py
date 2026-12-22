#!/usr/bin/env python3
"""Cross-check the Lean AIR parser (`airparse --json`) or reference parser against llvmlite (LLVM 14).

In default `--parser lean` mode, every `.ll` file is parsed directly by `airlean-test airparse --json`
(no Python reference parser in the loop) and compared with llvmlite's view of the same defined
functions: number of blocks, exact opcode sequence per function, operand counts, and every scalar
integer/float constant operand of instructions whose operand order matches LLVM's.

usage: python scripts/parse_crosscheck.py [LL_DIR] [--parser lean|ref] [--n 200] [--max-mb 30] [--seed 0]

Exit 1 when a module/kernel mismatches or nothing was compared, else 0.
"""
from __future__ import annotations

import argparse
import gzip
import json
import math
import os
import random
import re
import struct
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

from airlean.lean import exe as leanexe  # noqa: E402
from airlean.paths import mlx_air_dir  # noqa: E402


def _load_llvm():
    import llvmlite.binding as llvm
    try:
        llvm.initialize()           # llvmlite >= 0.45 initializes itself and raises here
    except RuntimeError:
        pass
    llvm.initialize_native_target()
    llvm.initialize_native_asmparser()
    return llvm


class _FrozenOperand:
    """Minimal operand view matching llvmlite's operand methods used by compare_*."""
    __slots__ = ("_kind", "_val")

    def __init__(self, spec):
        if spec is None:
            self._kind, self._val = None, None
        else:
            self._kind, self._val = spec[0], spec[1]

    def get_constant_value(self, round_fp: bool = False):
        if self._kind == "i":
            return int(self._val)
        if self._kind == "f" and round_fp:
            if self._val == "nan":
                return float("nan")
            if self._val == "inf":
                return float("inf")
            if self._val == "-inf":
                return float("-inf")
            return float(self._val)
        return None

    def __str__(self) -> str:
        return f"frozen({self._kind}:{self._val})"


class _FrozenInstr:
    __slots__ = ("opcode", "operands")

    def __init__(self, opcode: str, operands: list):
        self.opcode = opcode
        self.operands = [_FrozenOperand(o) for o in operands]


class _FrozenBlock:
    __slots__ = ("instructions",)

    def __init__(self, instructions: list):
        self.instructions = instructions


class _FrozenFunction:
    __slots__ = ("name", "is_declaration", "blocks")

    def __init__(self, name: str, data: dict):
        self.name = name
        self.is_declaration = False
        n_blocks = int(data["n_blocks"])
        ops = data["ops"]
        same_ops = data["same_ops"]
        instrs = []
        si = 0
        for op in ops:
            if op in _SAME_ORDER:
                instrs.append(_FrozenInstr(op, same_ops[si]))
                si += 1
            else:
                instrs.append(_FrozenInstr(op, []))
        # Group all instructions into block 0 and pad empty blocks so len(blocks) matches.
        if n_blocks <= 0:
            self.blocks = []
        else:
            self.blocks = [_FrozenBlock(instrs)] + [_FrozenBlock([]) for _ in range(n_blocks - 1)]


class FrozenModule:
    """Serializable LLVM 14 module view consumed by compare_lean_module and compare_kernel."""

    def __init__(self, data: dict):
        self._fns = {name: _FrozenFunction(name, fdata) for name, fdata in data.items()}
        self.functions = list(self._fns.values())

    def get_function(self, name: str):
        return self._fns[name]


def _encode_operand(lo):
    try:
        v = lo.get_constant_value()
    except Exception:
        v = None
    if isinstance(v, int) and not isinstance(v, bool):
        return ["i", v]
    try:
        fv = lo.get_constant_value(round_fp=True)
    except Exception:
        fv = None
    if isinstance(fv, float):
        if math.isnan(fv):
            return ["f", "nan"]
        if math.isinf(fv):
            return ["f", "inf" if fv > 0 else "-inf"]
        return ["f", fv]
    return None


def extract_llvm_module(lm) -> dict:
    """Extract the compact JSON-serializable LLVM 14 view of `lm` for FrozenModule."""
    out = {}
    for f in lm.functions:
        if f.is_declaration:
            continue
        blocks = list(f.blocks)
        ops = []
        same_ops = []
        for b in blocks:
            for ins in b.instructions:
                op = ins.opcode
                ops.append(op)
                if op in _SAME_ORDER:
                    same_ops.append([_encode_operand(lo) for lo in ins.operands])
        out[f.name] = {"n_blocks": len(blocks), "ops": ops, "same_ops": same_ops}
    return out


def _load_frozen(path: str) -> dict:
    p = Path(path)
    raw = gzip.decompress(p.read_bytes()).decode() if p.suffix == ".gz" else p.read_text()
    data = json.loads(raw)
    if isinstance(data, dict) and "leandiff" in data and isinstance(data["leandiff"], dict):
        return data["leandiff"]
    return data

# ops whose LLVM operand order equals ours (instr.args)
_SAME_ORDER = {"add", "sub", "mul", "sdiv", "udiv", "srem", "urem", "shl", "lshr", "ashr", "and",
               "or", "xor", "fadd", "fsub", "fmul", "fdiv", "frem", "fneg", "icmp", "fcmp",
               "select", "store", "extractelement", "insertelement", "zext", "sext", "trunc",
               "fpext", "fptrunc", "bitcast", "freeze", "getelementptr"}


def _fval_bits(kind: str, bits: int) -> float:
    if kind == "double":
        return struct.unpack("<d", struct.pack("<Q", bits))[0]
    if kind == "float":
        return struct.unpack("<f", struct.pack("<I", bits))[0]
    if kind == "half":
        return struct.unpack("<e", struct.pack("<H", bits))[0]
    return struct.unpack("<f", struct.pack("<I", bits << 16))[0]


def _const_mismatch_json(arg: dict, theirs) -> bool:
    """True if a Lean JSON scalar constant operand differs from llvmlite's operand."""
    k = arg.get("k")
    if k == "int":
        v = theirs.get_constant_value()
        bits = int(arg["bits"])
        ours = int(arg["val"])
        return isinstance(v, int) and (v - ours) % (1 << bits) != 0
    if k == "float":
        v = theirs.get_constant_value(round_fp=True)
        a = _fval_bits(arg["kind"], int(arg["bits"]))
        if isinstance(v, float):
            return not ((math.isnan(a) and math.isnan(v)) or a == v)
    return False


_CHECKED_FLAGS = {"nsw", "nuw", "exact", "inbounds", "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc", "fast"}
_LLVM_LHS_RE = re.compile(r'^(?:%(?:"(?:\\.|[^"\\])*"|[^\s=]+))\s*=\s*')


def _llvm_instr_flags_and_pred(li) -> tuple[set[str], str | None]:
    """Extract flags and icmp/fcmp predicate from a live llvmlite instruction string."""
    if isinstance(li, _FrozenInstr):
        return set(), None
    txt = _LLVM_LHS_RE.sub("", str(li).strip(), count=1)
    toks = txt.split()
    if not toks:
        return set(), None
    op = toks[0]
    flags: set[str] = set()
    pred: str | None = None
    idx = 1
    while idx < len(toks) and toks[idx] in _CHECKED_FLAGS:
        flags.add(toks[idx])
        idx += 1
    if op in ("icmp", "fcmp") and idx < len(toks):
        pred = toks[idx]
    return flags, pred


def compare_lean_module(lean_doc: dict, lm) -> tuple[list, int, int]:
    """Compare one `airparse --json` document directly against llvmlite's module `lm`:
    (mismatches, functions compared, scalar constant operands compared)."""
    if not lean_doc.get("ok"):
        return [("parse_error", lean_doc.get("line"), lean_doc.get("error"))], 0, 0
    bad = []
    n_fn = nconst = 0
    lean_fns = lean_doc.get("functions", [])
    llvm_defined = {f.name: f for f in lm.functions if not f.is_declaration}
    lean_names = {f["name"] for f in lean_fns}
    if lean_names != set(llvm_defined):
        bad.append(("functions", sorted(lean_names - set(llvm_defined))[:5],
                    sorted(set(llvm_defined) - lean_names)[:5]))
    for fn in lean_fns:
        name = fn["name"]
        lf = llvm_defined.get(name)
        if lf is None:
            continue
        lblocks = list(lf.blocks)
        mblocks = fn["blocks"]
        ops_l = [i.opcode for b in lblocks for i in b.instructions]
        ops_m = [i["op"] for b in mblocks for i in b["instrs"]]
        n_fn += 1
        if len(lblocks) != len(mblocks) or ops_l != ops_m:
            bad.append((name, len(lblocks), len(mblocks), len(ops_l), len(ops_m)))
            continue
        linstrs = [i for b in lblocks for i in b.instructions]
        minstrs = [i for b in mblocks for i in b["instrs"]]
        for li, mi in zip(linstrs, minstrs):
            if mi["op"] not in _SAME_ORDER:
                continue
            lflags, lpred = _llvm_instr_flags_and_pred(li)
            if lpred is not None and mi.get("pred") != lpred:
                bad.append((name, mi["line"], "predicate", mi.get("pred"), lpred))
                break
            if not isinstance(li, _FrozenInstr) and "flags" in mi:
                mflags = set(mi["flags"]) & _CHECKED_FLAGS
                if mflags != lflags:
                    bad.append((name, mi["line"], "flags", sorted(mflags), sorted(lflags)))
                    break
            lops = list(li.operands)
            margs = mi["args"]
            if len(lops) != len(margs):
                bad.append((name, mi["line"], "operand count", len(lops), len(margs)))
                break
            for a, lo in zip(margs, lops):
                if a.get("k") in ("int", "float"):
                    nconst += 1
                    if _const_mismatch_json(a, lo):
                        bad.append((name, mi["line"], "constant", a, str(lo)))
                        break
    return bad, n_fn, nconst


def external_print_roundtrip(ll_path: Path, exe: Path | None = None) -> tuple[bool, str]:
    """Pipe `airparse --print` through `metal-as` and `metal-opt -S` to verify printed AIR
    is accepted externally by Apple's Metal assembler/verifier."""
    import tempfile

    from airlean.air.compile import CompileError, _run

    bin_path = exe or (leanexe.BIN / "airparse")
    if not bin_path.exists():
        return False, f"airparse not found at {bin_path}"
    pr = subprocess.run([str(bin_path), "--print"], input=f"{ll_path}\n", capture_output=True, text=True)
    if pr.returncode != 0 or not pr.stdout.strip():
        return False, f"airparse --print failed: {pr.stderr[-300:]}"
    with tempfile.TemporaryDirectory(prefix="airlean-print-rt-") as td:
        p_ll = Path(td) / "printed.ll"
        p_bc = Path(td) / "printed.bc"
        p_ll.write_text(pr.stdout, encoding="utf-8")
        try:
            _run("metal-as", [str(p_ll), "-o", str(p_bc)])
        except CompileError as e:
            return False, f"metal-as rejected printed AIR: {(getattr(e, 'stderr', '') or str(e))[-300:]}"
        try:
            _run("metal-opt", ["-S", str(p_bc), "-o", "-"])
        except CompileError as e:
            return False, f"metal-opt rejected printed AIR: {(getattr(e, 'stderr', '') or str(e))[-300:]}"
    return True, "ok"


def parse_with_airparse(files: list[str], exe: Path | None = None) -> dict[str, dict]:
    """Run `airparse --json` in batch over `files` and return `{path: parsed_json}`."""
    if not files:
        return {}
    bin_path = exe or (leanexe.BIN / "airparse")
    if not bin_path.exists():
        raise RuntimeError(f"airparse executable not found at {bin_path}; run `cd lean && lake build airlean-test`")
    payload = "\n".join(files) + "\n"
    proc = subprocess.run([str(bin_path), "--json"], input=payload, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"airparse --json failed (exit {proc.returncode}): {proc.stderr[-500:]}")
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != len(files):
        raise RuntimeError(f"airparse --json returned {len(lines)} lines for {len(files)} files")
    return {f: json.loads(ln) for f, ln in zip(files, lines)}


def _collect_ll_files(ll_dir: str) -> list[str]:
    p = Path(ll_dir)
    if p.is_file() and p.suffix == ".ll":
        return [str(p)]
    if not p.is_dir():
        return []
    return sorted(str(x) for x in p.rglob("*.ll"))


def _compare_ref_kernel(m, lm) -> tuple:
    from air_ref.ast import ConstFloat, ConstInt

    bad = []
    n_fn = nconst = 0
    for fn in m.functions.values():
        if fn.is_decl:
            continue
        lf = lm.get_function(fn.name)
        lblocks = list(lf.blocks)
        ops_l = [i.opcode for b in lblocks for i in b.instructions]
        ops_m = ["br" if i.op == "condbr" else i.op for b in fn.blocks for i in b.instrs]
        n_fn += 1
        if len(lblocks) != len(fn.blocks) or ops_l != ops_m:
            bad.append((fn.name, len(lblocks), len(fn.blocks), len(ops_l), len(ops_m)))
            continue
        linstrs = [i for b in lblocks for i in b.instructions]
        minstrs = [i for b in fn.blocks for i in b.instrs]
        for li, mi in zip(linstrs, minstrs):
            if mi.op not in _SAME_ORDER:
                continue
            lops = list(li.operands)
            if len(lops) != len(mi.args):
                bad.append((fn.name, mi.line, "operand count"))
                break
            for a, lo in zip(mi.args, lops):
                if isinstance(a, ConstInt):
                    nconst += 1
                    v = lo.get_constant_value()
                    if isinstance(v, int) and (v - a.value) % (1 << a.ty.bits) != 0:
                        bad.append((fn.name, mi.line, "constant", a, str(lo)))
                        break
                elif isinstance(a, ConstFloat):
                    nconst += 1
                    v = lo.get_constant_value(round_fp=True)
                    fv = _fval_bits(a.ty.kind, a.bits)
                    if isinstance(v, float) and not ((math.isnan(fv) and math.isnan(v)) or fv == v):
                        bad.append((fn.name, mi.line, "constant", a, str(lo)))
                        break
    return bad, n_fn, nconst


compare_kernel = _compare_ref_kernel

DEFAULT_DIR = str(mlx_air_dir("head"))


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("ll_dir", nargs="?", default=DEFAULT_DIR)
    ap.add_argument("--parser", choices=("lean", "ref"), default="lean",
                    help="parser to cross-check against llvmlite (default: lean)")
    ap.add_argument("--frozen", default=None,
                    help="JSON(.gz) file with frozen LLVM 14 reference snapshots (no llvmlite needed)")
    ap.add_argument("--n", type=int, default=200)
    ap.add_argument("--max-mb", type=float, default=30.0)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args(argv)

    ll_path = Path(args.ll_dir)
    if (ll_path.is_file() and ll_path.name.endswith(".tar.gz")) or (
        not ll_path.exists() and Path(f"{ll_path}.tar.gz").is_file()
    ):
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tests"))
        import leandiff
        arc = ll_path if ll_path.is_file() else Path(f"{ll_path}.tar.gz")
        args.ll_dir = str(leandiff.unpack_archive(arc))

    every = _collect_ll_files(args.ll_dir)
    if not every:
        sys.exit(f"no .ll file in {args.ll_dir} (`airlean setup --mlx-air head` makes the default corpus)")
    files = [f for f in every if os.path.getsize(f) <= args.max_mb * 1e6]
    skipped = [os.path.basename(f) for f in every if f not in files]
    rng = random.Random(args.seed)

    frozen_map = _load_frozen(args.frozen) if args.frozen else None
    llvm = None
    if frozen_map is None and files:
        llvm = _load_llvm()

    def _get_lm(fpath: str):
        if frozen_map is not None:
            for key in (fpath, os.path.basename(fpath),
                        os.path.relpath(fpath, args.ll_dir) if os.path.isdir(args.ll_dir) else fpath):
                if key in frozen_map:
                    return FrozenModule(frozen_map[key])
            raise KeyError(f"no frozen LLVM 14 snapshot for {os.path.basename(fpath)}")
        with open(fpath) as fh:
            return llvm.parse_assembly(fh.read())

    t0 = time.time()
    n_ok = n_bad = n_fn = nconst = 0
    rejected = []

    if args.parser == "lean":
        sample_files = rng.sample(files, min(args.n, len(files))) if files else []
        parsed = parse_with_airparse(sample_files) if sample_files else {}
        for f in sorted(sample_files):
            try:
                lm = _get_lm(f)
            except Exception as e:
                rejected.append((os.path.basename(f), str(e).splitlines()[0][:200]))
                continue
            bad, nf, nc = compare_lean_module(parsed[f], lm)
            n_fn += nf
            nconst += nc
            if bad:
                n_bad += 1
                print("MISMATCH", os.path.basename(f), bad[:3])
            else:
                n_ok += 1
            del lm
        print(f"modules checked (lean): {n_ok + n_bad} (functions compared: {n_fn}); "
              f"match: {n_ok}; mismatch: {n_bad}; scalar constant operands compared: {nconst}; "
              f"{time.time() - t0:.1f}s")
    else:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tests"))
        from air_ref.parse import list_kernels, load_kernel

        pool = [(f, k) for f in files for k in list_kernels(f)]
        sample = rng.sample(pool, min(args.n, len(pool)))
        by_file: dict[str, list[str]] = {}
        for f, k in sample:
            by_file.setdefault(f, []).append(k)
        for f, ks in sorted(by_file.items()):
            try:
                lm = _get_lm(f)
            except Exception as e:
                rejected.append((os.path.basename(f), str(e).splitlines()[0][:200]))
                continue
            for k in ks:
                bad, nf, nc = _compare_ref_kernel(load_kernel(f, k), lm)
                n_fn += nf
                nconst += nc
                if bad:
                    n_bad += 1
                    print("MISMATCH", os.path.basename(f), k, bad[:3])
                else:
                    n_ok += 1
            del lm
        print(f"kernels checked (ref): {n_ok + n_bad} (functions compared: {n_fn}); "
              f"match: {n_ok}; mismatch: {n_bad}; scalar constant operands compared: {nconst}; "
              f"{time.time() - t0:.1f}s")

    print(f"files skipped (> {args.max_mb} MB): {sorted(skipped)}")
    if rejected:
        print("files llvmlite rejected:")
        for r in rejected:
            print("  ", r)
    if n_ok + n_bad == 0:
        print("no kernel was compared")
        return 1
    return 1 if n_bad else 0


if __name__ == "__main__":
    sys.exit(main())
