#!/usr/bin/env python3
"""Replay the one Metal compute launch of this bundle on the GPU and report what it shows.

Needs only Python 3 and PyObjC's Metal module (pip install pyobjc-framework-Metal); written by
`airlean export` (AIRLean's docs/usage.md, "Repro bundles"). launch.json describes the launch;
buffers/ holds the input bytes it needs (a buffer without a file starts as zeros).

    python3 run.py              run the checks; exit 1 reproduced, 0 not reproduced, 2 cannot run
    python3 run.py --recorded   the same with the recorded grid, when the bundle's grid is smaller
    python3 run.py --observe    print what the checks saw as JSON (airlean export uses it)

The checks of launch.json "checks":
  validation  one run under Metal's shader validation: it reports invalid loads and stores
  repeat      three runs with the same inputs: different results show a race or a read of
              memory nobody wrote (only for kernels without atomics)
  neighbour   four runs with the bytes after every buffer set to 0x00, 0x47, 0x00, 0x47: a
              change of those bytes shows a write past the end of a buffer, and a result that
              follows them a read past it (only when the repeat check ran and saw the same
              result three times: a result that varies on its own can follow them by chance)
A command buffer that fails with a page fault, an invalid resource, a memoryless or a stack
overflow error is reported too. "Reproduced" means at least one of these was seen.
"""
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import traceback
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPRODUCED, NOT_REPRODUCED, CANNOT_RUN = 1, 0, 2
PAD = 4096                      # bytes after every buffer in the neighbour check
FILLS = (0x00, 0x47, 0x00, 0x47)     # 0x47..: a large normal number in float, half and bfloat
TIMEOUT = 300                   # seconds per child process
VALIDATION_ENV = dict(MTL_SHADER_VALIDATION="1", MTL_DEBUG_LAYER="1", MTL_DEBUG_LAYER_ERROR_MODE="nslog",
                      MTL_SHADER_VALIDATION_REPORT_TO_STDERR="1")
INVALID = re.compile(r"Invalid (load|store|atomic[a-z ]*) in '([a-z]+)'(?: or '([a-z]+)')? address space")
PROGRAM_ERRORS = {3: "page fault", 9: "invalid resource", 10: "memoryless", 12: "stack overflow"}


def cannot_run(why):
    print(f"CANNOT RUN: {why}", flush=True)
    sys.exit(CANNOT_RUN)


def _uncaught(kind, value, tb):
    traceback.print_exception(kind, value, tb)
    print(f"CANNOT RUN: uncaught {kind.__name__}: {value}", flush=True)
    os._exit(CANNOT_RUN)


# ----------------------------------------------------------------------------- one launch (child)

def _library(Metal, dev, code):
    if code["kind"] == "source":
        o = Metal.MTLCompileOptions.new()
        c = code.get("compile_options") or {}
        if c.get("languageVersion"):
            o.setLanguageVersion_(int(c["languageVersion"]))
        if c.get("mathMode") is not None:
            o.setMathMode_(int(c["mathMode"]))
        elif c.get("fastMathEnabled") is not None:
            o.setFastMathEnabled_(bool(c["fastMathEnabled"]))
        if c.get("mathFloatingPointFunctions") is not None:
            o.setMathFloatingPointFunctions_(int(c["mathFloatingPointFunctions"]))
        if c.get("preprocessorMacros"):
            o.setPreprocessorMacros_({str(k): v for k, v in c["preprocessorMacros"].items()})
        lib, err = dev.newLibraryWithSource_options_error_((HERE / code["file"]).read_text(), o, None)
    else:
        from Foundation import NSURL
        path = str(HERE / code["file"]) if code["kind"] == "metallib" else code["path"]
        lib, err = dev.newLibraryWithURL_error_(NSURL.fileURLWithPath_(path), None)
    if lib is None:
        raise RuntimeError(f"the library does not load: {err}")
    return lib


def _pipeline(Metal, dev, lib, L):
    import ctypes
    if L["function_constants"]:
        cv, keep = Metal.MTLFunctionConstantValues.new(), []
        for c in L["function_constants"]:
            raw = base64.b64decode(c["raw"])
            keep.append(ctypes.create_string_buffer(raw, len(raw)))
            if c["index"] is not None:
                cv.setConstantValue_type_atIndex_(ctypes.addressof(keep[-1]), c["type"], c["index"])
            else:
                cv.setConstantValue_type_withName_(ctypes.addressof(keep[-1]), c["type"], c["name"])
        fn, err = lib.newFunctionWithName_constantValues_error_(L["kernel"], cv, None)
    else:
        fn, err = lib.newFunctionWithName_(L["kernel"]), None
    if fn is None:
        raise RuntimeError(f"no function {L['kernel']}: {err}")
    pso, err = dev.newComputePipelineStateWithFunction_error_(fn, None)
    if pso is None:
        raise RuntimeError(f"no pipeline: {err}")
    return pso


def _run(Metal, dev, queue, pso, L, grid, pad=0, fill=0):
    """One launch; what came out: status, error, logs, a hash of every buffer, and the buffers
    whose bytes after the end (pad) changed."""
    bufs = {}
    for b in L["buffers"]:
        n = max(b["size"] + pad, 16)
        mtl = dev.newBufferWithLength_options_(n, Metal.MTLResourceStorageModeShared)
        mv = mtl.contents().as_buffer(n)
        if b.get("file"):
            mv[:b["size"]] = (HERE / b["file"]).read_bytes()
        mv[b["size"]:b["size"] + pad] = bytes([fill]) * pad
        bufs[b["name"]] = (mtl, mv, b["size"])
    cb = queue.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    for x in L["bindings"]:
        enc.setBuffer_offset_atIndex_(bufs[x["buffer"]][0], x["offset"], x["index"])
    for x in L["bytes"]:
        data = base64.b64decode(x["data"])
        enc.setBytes_length_atIndex_(data, len(data), x["index"])
    for i, n in L["threadgroup_memory"].items():
        enc.setThreadgroupMemoryLength_atIndex_(int(n), int(i))
    g, t = Metal.MTLSizeMake(*grid), Metal.MTLSizeMake(*L["threads_per_threadgroup"])
    if L["dispatch_kind"] == "threads":
        enc.dispatchThreads_threadsPerThreadgroup_(g, t)
    else:
        enc.dispatchThreadgroups_threadsPerThreadgroup_(g, t)
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    err = cb.error()
    return {"error": int(err.code()) if err is not None else None,
            "logs": [str(x) for x in (cb.logs() or [])],
            "hashes": {k: hashlib.sha256(bytes(mv[:n])).hexdigest() for k, (_, mv, n) in bufs.items()},
            "pad_changed": sorted(k for k, (_, mv, n) in bufs.items()
                                  if pad and bytes(mv[n:n + pad]) != bytes([fill]) * pad)}


def child(mode, grid):
    import Metal
    L = json.loads((HERE / "launch.json").read_text())
    dev = Metal.MTLCreateSystemDefaultDevice()
    queue = dev.newCommandQueue()
    try:
        pso = _pipeline(Metal, dev, _library(Metal, dev, L["code"]), L)
    except RuntimeError as e:
        print(json.dumps({"cannot": str(e)}))
        return
    if mode == "validation":
        runs = [_run(Metal, dev, queue, pso, L, grid)]
        # the validation layer writes its reports to stderr after the command buffer completed
        cb = queue.commandBuffer()
        cb.commit()
        cb.waitUntilCompleted()
        time.sleep(0.5)
    else:
        runs = {"repeat": [_run(Metal, dev, queue, pso, L, grid) for _ in range(3)]
                if "repeat" in L["checks"] else [],
                "neighbour": [_run(Metal, dev, queue, pso, L, grid, PAD, f) for f in FILLS]
                if "neighbour" in L["checks"] else []}
    sys.stderr.flush()
    print(json.dumps({"runs": runs}), flush=True)


# ----------------------------------------------------------------------------- the checks (parent)

def _child(mode, grid, env=None):
    try:
        p = subprocess.run([sys.executable, str(HERE / "run.py"), "--child", mode, json.dumps(grid)],
                           capture_output=True, text=True, timeout=TIMEOUT, env={**os.environ, **(env or {})})
    except subprocess.TimeoutExpired:
        cannot_run(f"the {mode} run did not end within {TIMEOUT} s")
    out = p.stdout.strip().splitlines()
    try:
        res = json.loads(out[-1]) if out else {}
    except ValueError:
        res = {}
    if "cannot" in res:
        cannot_run(res["cannot"])
    return res, p.stderr


def _invalid(msgs):
    """(kind, address space, message) of each invalid load or store reported."""
    out = []
    for m in msgs:
        for g in INVALID.finditer(m):
            out.append(("oob-write" if g.group(1) == "store" else "oob-read",
                        g.group(2) + (f"/{g.group(3)}" if g.group(3) else ""), m.strip()[:300]))
    return out


def _errors(check, runs):
    return [{"check": check, "kind": "gpu-error", "where": PROGRAM_ERRORS[r["error"]],
             "detail": f"the command buffer failed: {PROGRAM_ERRORS[r['error']]}"}
            for r in runs if r["error"] in PROGRAM_ERRORS][:1]


def observe(L, grid):
    """What the checks of L["checks"] saw on this machine: a list of symptoms."""
    seen = []
    if "validation" in L["checks"]:
        res, err = _child("validation", grid, VALIDATION_ENV)
        runs = res.get("runs") or []
        msgs = [m for r in runs for m in r["logs"]] + err.splitlines()
        found = {(k, s): m for k, s, m in _invalid(msgs)}
        if not runs and not found:
            cannot_run("the run under validation stopped:\n" + err[-2000:])
        seen += [{"check": "validation", "kind": k, "where": s, "detail": m} for (k, s), m in found.items()]
        seen += _errors("validation", runs)
    if {"repeat", "neighbour"} & set(L["checks"]):
        res, err = _child("plain", grid)
        if "runs" not in res:
            cannot_run("the run stopped:\n" + err[-2000:])
        rep, nb = res["runs"]["repeat"], res["runs"]["neighbour"]
        failed = _errors("repeat", rep) + _errors("neighbour", nb)
        seen += failed[:1]
        racy = any(r["hashes"] != rep[0]["hashes"] for r in rep)
        if racy and not failed:
            seen.append({"check": "repeat", "kind": "race", "where": "",
                         "detail": "three runs with the same inputs gave different results: "
                                   + ", ".join(k for k in rep[0]["hashes"]
                                               if any(r["hashes"][k] != rep[0]["hashes"][k] for r in rep))})
        if nb and not failed:
            for name in sorted({n for r in nb for n in r["pad_changed"]}):
                seen.append({"check": "neighbour", "kind": "oob-write", "where": name,
                             "detail": f"the bytes after buffer {name} changed"})
            # a result that varies on its own (atomics: no repeat check; a race) can follow the
            # fills by chance: only a kernel the repeat check saw deterministic gives an oob-read
            a, b = [r["hashes"] for r in nb[0::2]], [r["hashes"] for r in nb[1::2]]
            if rep and not racy and a[0] == a[1] and b[0] == b[1] and a[0] != b[0]:
                seen.append({"check": "neighbour", "kind": "oob-read", "where": "",
                             "detail": "the result follows the bytes after the buffers (0x00 vs 0x47): "
                                       + ", ".join(k for k in a[0] if a[0][k] != b[0][k])})
    return seen


def main(argv):
    if argv[:1] == ["--child"]:
        return child(argv[1], json.loads(argv[2]))
    if os.environ.get("AIRLEAN_REPRO_DRY") == "1":
        cannot_run("dry run (AIRLEAN_REPRO_DRY=1)")
    sys.excepthook = _uncaught
    L = json.loads((HERE / "launch.json").read_text())
    try:
        import Metal
    except ImportError as e:
        cannot_run(f"cannot import Metal ({e}): pip install pyobjc-framework-Metal")
    if Metal.MTLCreateSystemDefaultDevice() is None:
        cannot_run("no Metal GPU")
    grid = L["recorded_grid"] if "--recorded" in argv else L["grid"]
    seen = observe(L, grid)
    if "--observe" in argv:
        print(json.dumps(seen))
        return 0
    def said(k):
        return " ".join(x for x in k if x)
    print(f"{L['kernel']}: grid {grid}, threadgroup {L['threads_per_threadgroup']} ({L['dispatch_kind']})")
    for s in seen:
        print(f"  {said((s['check'], s['kind'], s['where']))}: {s['detail']}")
    print("observed: " + ("; ".join(said((s["check"], s["kind"], s["where"])) for s in seen) or "nothing"))
    print("expected: " + ("; ".join(said(e) for e in L["expect"] if e[0] != "interpreter")
                         or "nothing (the export saw nothing on the GPU)"))
    for f in L["interpreter"]:
        print(f"AIRLean's interpreter also found: {f['tier'].upper()} {f['kind']} at AIR line {f['line']}")
    print("REPRODUCED" if seen else "NOT REPRODUCED", flush=True)
    return REPRODUCED if seen else NOT_REPRODUCED


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
