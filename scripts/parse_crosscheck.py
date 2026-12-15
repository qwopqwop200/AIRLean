#!/usr/bin/env python3
"""Cross-check the reference parser tests/air_ref/parse.py against llvmlite (LLVM 14's own IR parser).

For a random sample of kernels, load_kernel() is compared with llvmlite's view of the same
functions (kernel + every defined callee): number of blocks, and the exact opcode sequence
per function (our 'condbr' is LLVM's 'br'), operand counts and every scalar integer/float
constant operand of instructions whose operand order matches LLVM's.

usage: python scripts/parse_crosscheck.py [LL_DIR] [--n 200] [--max-mb 30] [--seed 0]

Exit 1 when a kernel mismatches or no kernel was compared (every file too large or rejected
by llvmlite), else 0.
"""
from __future__ import annotations

import argparse
import glob
import math
import struct
import os
import random
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tests"))  # the reference parser

import llvmlite.binding as llvm  # noqa: E402

from air_ref.ast import ConstFloat, ConstInt  # noqa: E402
from air_ref.parse import list_kernels, load_kernel  # noqa: E402

# ops whose LLVM operand order equals ours (instr.args)
_SAME_ORDER = {"add", "sub", "mul", "sdiv", "udiv", "srem", "urem", "shl", "lshr", "ashr", "and",
               "or", "xor", "fadd", "fsub", "fmul", "fdiv", "frem", "fneg", "icmp", "fcmp",
               "select", "store", "extractelement", "insertelement", "zext", "sext", "trunc",
               "fpext", "fptrunc", "bitcast", "freeze", "getelementptr"}


def _fval(c: ConstFloat) -> float:
    k = c.ty.kind
    if k == "double":
        return struct.unpack("<d", struct.pack("<Q", c.bits))[0]
    if k == "float":
        return struct.unpack("<f", struct.pack("<I", c.bits))[0]
    if k == "half":
        return struct.unpack("<e", struct.pack("<H", c.bits))[0]
    return struct.unpack("<f", struct.pack("<I", c.bits << 16))[0]


def _const_mismatch(ours, theirs) -> bool:
    """True if a scalar constant operand differs."""
    if isinstance(ours, ConstInt):
        v = theirs.get_constant_value()
        return isinstance(v, int) and (v - ours.value) % (1 << ours.ty.bits) != 0
    if isinstance(ours, ConstFloat):
        v = theirs.get_constant_value(round_fp=True)
        a = _fval(ours)
        if isinstance(v, float):
            return not ((math.isnan(a) and math.isnan(v)) or a == v)
    return False


def compare_kernel(m, lm) -> tuple:
    """Compare the parsed kernel module m (with its callees) with llvmlite's module lm:
    (mismatches, functions compared, scalar constant operands compared)."""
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
                nconst += isinstance(a, (ConstInt, ConstFloat))
                if _const_mismatch(a, lo):
                    bad.append((fn.name, mi.line, "constant", a, str(lo)))
                    break
    return bad, n_fn, nconst


from airlean.paths import mlx_air_dir  # noqa: E402
DEFAULT_DIR = str(mlx_air_dir("head"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ll_dir", nargs="?", default=DEFAULT_DIR)
    ap.add_argument("--n", type=int, default=200)
    ap.add_argument("--max-mb", type=float, default=30.0)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    try:
        llvm.initialize()           # llvmlite >= 0.45 initializes itself and raises here
    except RuntimeError:
        pass
    llvm.initialize_native_target()
    llvm.initialize_native_asmparser()
    every = sorted(glob.glob(os.path.join(args.ll_dir, "*.ll")))
    if not every:
        sys.exit(f"no .ll file in {args.ll_dir} (`airlean setup --mlx-air head` makes the default corpus)")
    files = [f for f in every if os.path.getsize(f) <= args.max_mb * 1e6]
    skipped = [os.path.basename(f) for f in every if f not in files]
    rng = random.Random(args.seed)
    pool = [(f, k) for f in files for k in list_kernels(f)]
    sample = rng.sample(pool, min(args.n, len(pool)))
    by_file = {}
    for f, k in sample:
        by_file.setdefault(f, []).append(k)
    n_ok = n_bad = n_fn = nconst = 0
    rejected = []
    t0 = time.time()
    for f, ks in sorted(by_file.items()):
        try:
            with open(f) as fh:
                lm = llvm.parse_assembly(fh.read())
        except Exception as e:  # llvmlite rejected the file
            rejected.append((os.path.basename(f), str(e).splitlines()[0][:200]))
            continue
        for k in ks:
            bad, nf, nc = compare_kernel(load_kernel(f, k), lm)
            n_fn += nf
            nconst += nc
            if bad:
                n_bad += 1
                print("MISMATCH", os.path.basename(f), k, bad[:3])
            else:
                n_ok += 1
        del lm
    print(f"kernels checked: {n_ok + n_bad} (functions compared: {n_fn}); "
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
