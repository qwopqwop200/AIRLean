"""Minimal PyObjC Metal harness for hardware probes (research only).

Gpu().run(src, kernel, grid, tg, bufs, ...) compiles MSL source (cached), binds numpy arrays
(or byte sizes) as MTLBuffers, dispatches once and returns the buffers' contents as numpy
arrays of the input dtypes, plus status / error / GPU time.

Probes that need Metal shader validation or that may hang the GPU run in a subprocess via
`run_isolated(module, func, validation=..., timeout=...)`.
"""
from __future__ import annotations

import ctypes
import json
import os
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]


@dataclass
class Out:
    status: str
    bufs: list = field(default_factory=list)
    error: str = ""
    gpu_s: float = 0.0
    logs: list = field(default_factory=list)

    @property
    def ok(self):
        return self.status == "ok"


class Gpu:
    def __init__(self):
        import Metal
        self.M = Metal
        self.dev = Metal.MTLCreateSystemDefaultDevice()
        if self.dev is None:
            raise RuntimeError("no Metal device")
        self.q = self.dev.newCommandQueue()
        self._libs = {}
        self._psos = {}

    # ------------------------------------------------------------------ compile
    def lib(self, src: str, fast: bool = False, std: str | None = None):
        std = std or "3.2"   # bfloat, coherent(device), thread_scope need Metal 3.1/3.2
        key = (src, fast, std)
        if key in self._libs:
            return self._libs[key]
        M = self.M
        o = M.MTLCompileOptions.new()
        if hasattr(o, "setMathMode_"):
            o.setMathMode_(M.MTLMathModeFast if fast else M.MTLMathModeSafe)
        else:
            o.setFastMathEnabled_(fast)
        if std:
            maj, mnr = std.split(".")
            o.setLanguageVersion_((int(maj) << 16) | int(mnr))
        lib, err = self.dev.newLibraryWithSource_options_error_(src, o, None)
        if lib is None:
            raise RuntimeError(f"compile failed: {err}")
        self._libs[key] = lib
        return lib

    def pso(self, src, kernel, fast=False, std=None, consts=None):
        key = (src, kernel, fast, std, json.dumps(consts, sort_keys=True, default=str))
        if key in self._psos:
            return self._psos[key]
        lib = self.lib(src, fast, std)
        if consts:
            M = self.M
            cv = M.MTLFunctionConstantValues.new()
            keep = []
            for idx, (val, dt) in consts.items():
                raw = np.array([val], dtype=dt).tobytes()
                b = ctypes.create_string_buffer(raw, len(raw))
                keep.append(b)
                mt = {np.uint32: M.MTLDataTypeUInt, np.int32: M.MTLDataTypeInt,
                      np.bool_: M.MTLDataTypeBool, np.float32: M.MTLDataTypeFloat}[dt]
                cv.setConstantValue_type_atIndex_(ctypes.addressof(b), mt, int(idx))
            fn, err = lib.newFunctionWithName_constantValues_error_(kernel, cv, None)
        else:
            fn = lib.newFunctionWithName_(kernel)
            err = None
        if fn is None:
            raise RuntimeError(f"no function {kernel}: {err}")
        p, err = self.dev.newComputePipelineStateWithFunction_error_(fn, None)
        if p is None:
            raise RuntimeError(f"pipeline failed: {err}")
        self._psos[key] = p
        return p

    # ------------------------------------------------------------------ buffers
    def buffer(self, arr_or_size):
        M = self.M
        if isinstance(arr_or_size, int):
            n = max(arr_or_size, 4)
            b = self.dev.newBufferWithLength_options_(n, M.MTLResourceStorageModeShared)
            mv = b.contents().as_buffer(n)
            mv[:] = bytes(n)
            return b
        a = np.ascontiguousarray(arr_or_size)
        n = max(a.nbytes, 4)
        b = self.dev.newBufferWithLength_options_(n, M.MTLResourceStorageModeShared)
        b.contents().as_buffer(n)[:a.nbytes] = a.tobytes()
        return b

    @staticmethod
    def read(b, dtype, count=None, offset=0):
        n = b.length()
        raw = bytes(b.contents().as_buffer(n))
        a = np.frombuffer(raw, dtype=dtype, offset=offset)
        return a[:count] if count is not None else a

    # ------------------------------------------------------------------ dispatch
    def run(self, src, kernel, grid, tg, bufs, *, kind="threads", fast=False, std=None,
            tgmem=None, consts=None, timeout=20.0, offsets=None, mtl_bufs=None, setbytes=None,
            repeat=1, use_resources=()):
        """bufs: list of numpy arrays / int sizes (bound at index i), or None to skip.
        mtl_bufs: optional {index: MTLBuffer} overriding (e.g. heap placed buffers).
        Returns Out with numpy arrays (same dtype as the input arrays, uint8 for sizes)."""
        M = self.M
        try:
            p = self.pso(src, kernel, fast, std, consts)
        except Exception as e:
            return Out("compile_error", error=str(e))
        mb, dts = [], []
        for i, a in enumerate(bufs):
            if mtl_bufs and i in mtl_bufs:
                mb.append(mtl_bufs[i]); dts.append(np.uint8)
            elif a is None:
                mb.append(None); dts.append(None)
            else:
                mb.append(self.buffer(a))
                dts.append(np.uint8 if isinstance(a, int) else np.asarray(a).dtype)
        t_total = 0.0
        for _ in range(repeat):
            desc = M.MTLCommandBufferDescriptor.new()
            desc.setErrorOptions_(M.MTLCommandBufferErrorOptionEncoderExecutionStatus)
            cb = self.q.commandBufferWithDescriptor_(desc)
            enc = cb.computeCommandEncoder()
            enc.setComputePipelineState_(p)
            for i, b in enumerate(mb):
                if b is not None:
                    enc.setBuffer_offset_atIndex_(b, (offsets or {}).get(i, 0), i)
            for idx, data in (setbytes or {}).items():
                enc.setBytes_length_atIndex_(data, len(data), idx)
            for r in use_resources:
                enc.useResource_usage_(r, M.MTLResourceUsageRead | M.MTLResourceUsageWrite)
            for idx, ln in (tgmem or {}).items():
                enc.setThreadgroupMemoryLength_atIndex_(int(ln), int(idx))
            g = M.MTLSizeMake(*(tuple(grid) + (1,) * (3 - len(grid))))
            t = M.MTLSizeMake(*(tuple(tg) + (1,) * (3 - len(tg))))
            if kind == "threads":
                enc.dispatchThreads_threadsPerThreadgroup_(g, t)
            else:
                enc.dispatchThreadgroups_threadsPerThreadgroup_(g, t)
            enc.endEncoding()
            cb.commit()
            t0 = time.monotonic()
            while cb.status() < M.MTLCommandBufferStatusCompleted:
                if time.monotonic() - t0 > timeout:
                    return Out("timeout", error=f"> {timeout}s")
                time.sleep(0.0002)
            err = cb.error()
            if err is not None or cb.status() == M.MTLCommandBufferStatusError:
                txt = str(err.localizedDescription()) if err is not None else "error"
                ui = err.userInfo() if err is not None else None
                code = int(err.code()) if err is not None else -1
                outs = [self.read(b, dt) if b is not None else None for b, dt in zip(mb, dts)]
                return Out("gpu_error", bufs=outs, error=f"code={code} {txt} {ui}")
            t_total += float(cb.GPUEndTime() - cb.GPUStartTime())
        outs = [self.read(b, dt) if b is not None else None for b, dt in zip(mb, dts)]
        return Out("ok", bufs=outs, gpu_s=t_total / repeat)


_GPU = None


def gpu() -> Gpu:
    global _GPU
    if _GPU is None:
        _GPU = Gpu()
    return _GPU


# ---------------------------------------------------------------------- isolation
def run_isolated(module: str, func: str, *, validation=False, timeout=120, args=None):
    """Run eval.research.probes.<module>.<func>(**args) in a fresh process. Returns its JSON result
    (or {"status": "...", "stderr": ...} on crash / timeout)."""
    env = dict(os.environ)
    env.pop("DYLD_INSERT_LIBRARIES", None)
    if validation:
        env.update(MTL_SHADER_VALIDATION="1", MTL_DEBUG_LAYER="1",
                   MTL_DEBUG_LAYER_ERROR_MODE="nslog",
                   MTL_SHADER_VALIDATION_REPORT_TO_STDERR="1")
    env["PYTHONPATH"] = os.pathsep.join((str(REPO), str(REPO / "tests"))) + os.pathsep + env.get("PYTHONPATH", "")
    code = (f"import json,sys; from eval.research.probes import {module} as m; "
            f"r = m.{func}(**json.loads(sys.argv[1])); "
            f"print('@@RESULT@@' + json.dumps(r, default=str))")
    t0 = time.monotonic()
    try:
        p = subprocess.run([sys.executable, "-c", code, json.dumps(args or {})], env=env,
                           cwd=str(REPO), capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired as e:
        se = e.stderr.decode(errors="replace") if isinstance(e.stderr, bytes) else (e.stderr or "")
        return {"status": "process_timeout", "stderr": _val_lines(se)}
    res = None
    for line in p.stdout.splitlines():
        if line.startswith("@@RESULT@@"):
            res = json.loads(line[len("@@RESULT@@"):])
    if res is None:
        return {"status": f"process_exit_{p.returncode}", "stderr": p.stderr[-3000:],
                "elapsed_s": round(time.monotonic() - t0, 2)}
    if validation:
        res["validation_stderr"] = _val_lines(p.stderr)
    return res


def _val_lines(text):
    keep = []
    for ln in text.splitlines():
        s = ln.strip()
        if any(k in s for k in ("Invalid", "out of bounds", "Validation", "MTLDebug",
                                "failed assertion", "error", "Error")) and \
                "Validation Enabled" not in s:
            keep.append(s[:400])
    return keep[:40]
