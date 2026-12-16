#!/usr/bin/env python3
"""Cross-check the Lean AIR parser (`airparse --json`) or reference parser against llvmlite (LLVM 14).

In default `--parser lean` mode, every `.ll` file is parsed directly by `lake exe airparse --json`
(no Python reference parser in the loop) and compared with llvmlite's view of the same defined
functions: number of blocks, exact opcode sequence per function, operand counts, and every scalar
integer/float constant operand of instructions whose operand order matches LLVM's.

usage: python scripts/parse_crosscheck.py [LL_DIR] [--parser lean|ref] [--n 200] [--max-mb 30] [--seed 0]

Exit 1 when a module/kernel mismatches or nothing was compared, else 0.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import random
import struct
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

import llvmlite.binding as llvm  # noqa: E402

from airlean import leanexe  # noqa: E402
from airlean.paths import mlx_air_dir  # noqa: E402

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


def parse_with_airparse(files: list[str], exe: Path | None = None) -> dict[str, dict]:
    """Run `airparse --json` in batch over `files` and return `{path: parsed_json}`."""
    if not files:
        return {}
    bin_path = exe or (leanexe.BIN / "airparse")
    if not bin_path.exists():
        raise RuntimeError(f"airparse executable not found at {bin_path}; run `cd lean && lake build airparse`")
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


DEFAULT_DIR = str(mlx_air_dir("head"))


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("ll_dir", nargs="?", default=DEFAULT_DIR)
    ap.add_argument("--parser", choices=("lean", "ref"), default="lean",
                    help="parser to cross-check against llvmlite (default: lean)")
    ap.add_argument("--n", type=int, default=200)
    ap.add_argument("--max-mb", type=float, default=30.0)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args(argv)
    try:
        llvm.initialize()           # llvmlite >= 0.45 initializes itself and raises here
    except RuntimeError:
        pass
    llvm.initialize_native_target()
    llvm.initialize_native_asmparser()

    every = _collect_ll_files(args.ll_dir)
    if not every:
        sys.exit(f"no .ll file in {args.ll_dir} (`airlean setup --mlx-air head` makes the default corpus)")
    files = [f for f in every if os.path.getsize(f) <= args.max_mb * 1e6]
    skipped = [os.path.basename(f) for f in every if f not in files]
    rng = random.Random(args.seed)

    t0 = time.time()
    n_ok = n_bad = n_fn = nconst = 0
    rejected = []

    if args.parser == "lean":
        sample_files = rng.sample(files, min(args.n, len(files))) if files else []
        parsed = parse_with_airparse(sample_files) if sample_files else {}
        for f in sorted(sample_files):
            try:
                with open(f) as fh:
                    lm = llvm.parse_assembly(fh.read())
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
                with open(f) as fh:
                    lm = llvm.parse_assembly(fh.read())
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
