"""Check one Metal kernel without writing a program.

`airlean kernel FILE.metal --kernel NAME --grid X,Y,Z --threadgroup X,Y,Z --buf name=4096:float32`
builds one launch from the source and the buffers, then runs it through the same stages as a
recorded launch (stage A on the GPU, stage B in the interpreter, every threadgroup). The
grid counts threads (dispatchThreads), as in mx.fast.metal_kernel and torch.mps.compile_shader.

The framework helpers check one call of a kernel made with MLX or PyTorch: they run that call
in a new process under `airlean check` and return its findings document.

    k = airlean.kernel.metal_kernel(name="diff", input_names=["inp"], ...)   # mx.fast.metal_kernel
    k(inputs=[x], grid=..., ...)              # runs as usual
    doc = k.check(inputs=[x], grid=..., ...)  # this call, checked: doc["exit_code"], doc["findings"]

    lib = airlean.kernel.compile_shader(source)   # torch.mps.compile_shader
    lib.diff(y, x)
    doc = lib.check("diff", y, x)
"""
from __future__ import annotations

import json
import math
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from .dispatch import BufferBinding, Dispatch
from .errors import ToolError, UsageError

# numpy dtype of each --buf dtype; bfloat16 is kept as the top half of a float32
DTYPES = ("float32", "float16", "bfloat16", "int8", "uint8", "int16", "uint16", "int32", "uint32",
          "int64", "uint64", "bool")
FILLS = "a number, arange or rand"


def dims(s: str) -> tuple:
    """'4096', '64,64' or '64x64x1' -> a 3-tuple of positive ints (missing ones are 1)."""
    try:
        v = [int(x) for x in re.split(r"[,x]", s.strip())]
    except ValueError:
        raise UsageError(f"bad size {s!r}: give up to three positive integers, e.g. 64,64") from None
    if not 1 <= len(v) <= 3 or min(v) < 1:
        raise UsageError(f"bad size {s!r}: give up to three positive integers, e.g. 64,64")
    return tuple(v + [1] * (3 - len(v)))


def buffer_bytes(spec: str) -> tuple[str, bytes]:
    """--buf NAME=SHAPE:DTYPE[:FILL] or NAME=FILE.npy -> (NAME, the buffer's bytes). FILL is a
    number (every element), arange (0, 1, 2, ...) or rand (seeded, in [0, 1) for floats and
    [0, 100) for integers); the default is 0."""
    import numpy as np
    name, eq, rest = spec.partition("=")
    if not eq or not name:
        raise UsageError(f"bad --buf {spec!r}: give NAME=SHAPE:DTYPE[:FILL] or NAME=FILE.npy")
    if rest.endswith(".npy"):
        try:
            return name, np.ascontiguousarray(np.load(rest, allow_pickle=False)).tobytes()
        except (OSError, ValueError) as e:
            raise UsageError(f"--buf {name}: cannot read {rest}: {e}") from None
    shape, _, rest = rest.partition(":")
    dtype, _, fill = rest.partition(":")
    if dtype not in DTYPES:
        raise UsageError(f"--buf {name}: unknown dtype {dtype!r} (dtypes: {', '.join(DTYPES)})")
    if not shape:
        raise UsageError(f"--buf {name}: no shape, e.g. {name}=4096:{dtype}")
    n = math.prod(dims(shape))
    work = "float32" if dtype == "bfloat16" else dtype
    if fill in ("", "0"):
        a = np.zeros(n, work)
    elif fill == "arange":
        a = np.arange(n).astype(work)
    elif fill == "rand":
        rng = np.random.default_rng(0)
        a = (rng.random(n) if np.dtype(work).kind == "f" else rng.integers(0, 100, n)).astype(work)
    else:
        try:
            a = np.full(n, float(fill) if np.dtype(work).kind == "f" else int(fill), work)
        except (ValueError, OverflowError):
            raise UsageError(f"--buf {name}: bad fill {fill!r} ({FILLS})") from None
    if dtype == "bfloat16":
        a = (a.view(np.uint32) >> 16).astype(np.uint16)
    return name, a.tobytes()


def buffer_slots(ll, kernel: str) -> dict:
    """{argument name: [[buffer(i)]] slot} of `kernel`'s used buffer arguments in AIR file `ll`;
    UsageError for arguments a launch built here cannot bind (threadgroup memory, textures)."""
    from . import airinfo
    from .errors import Unsupported
    try:
        info = airinfo.kernel(ll, kernel)
    except Unsupported as e:
        raise UsageError(f"no kernel {kernel!r} in the source ({e})") from None
    out = {}
    for a in info["args"]:
        if a["unused"] or a["kind"] == "builtin":
            continue
        if a["kind"] != "buffer":
            raise UsageError(f"argument {a['name']!r} of {kernel} is a {a['kind']} argument; `airlean kernel` "
                             f"binds only buffers")
        out[a["name"] or str(a["location_index"])] = a["location_index"]
    return out


# MTLCompileOptions' default math mode is fast, for source compiled at run time
COMPILE_OPTIONS = {"mathMode": 2}


def build_dispatch(path, kernel: str, grid: tuple, threadgroup: tuple, bufs: list) -> Dispatch:
    """The launch `airlean kernel` checks: `kernel` of the Metal source file `path` over `grid`
    threads, with the buffers `bufs` ([(name or slot, bytes)]) bound by name or slot number."""
    from .air.compile import CompileError, compile_metal
    from .pipeline import compile_flags_for_options, missing_tool
    try:
        text = Path(path).read_text()
    except (OSError, UnicodeDecodeError) as e:
        raise UsageError(f"cannot read {path}: {e}") from None
    std, fast, extra = compile_flags_for_options(COMPILE_OPTIONS)
    try:
        ll = compile_metal(text=text, std=std, fast_math=fast, extra_flags=extra)
    except CompileError as e:
        tool = missing_tool(e)
        if tool:
            raise ToolError(f"the Metal toolchain is missing: `{tool}` cannot be run") from e
        raise UsageError(f"{path} does not compile:\n{getattr(e, 'stderr', '') or e}") from None
    slots = buffer_slots(ll, kernel)
    given = {}
    for name, data in bufs:
        slot = int(name) if name.isdigit() else slots.get(name)
        if slot is None or (name.isdigit() and slot not in slots.values()):
            raise UsageError(f"{kernel} has no buffer argument {name!r} (its buffers: "
                             f"{', '.join(f'{n} [[buffer({i})]]' for n, i in slots.items())})")
        given[slot] = data
    missing = [f"{n} [[buffer({i})]]" for n, i in slots.items() if i not in given]
    if missing:
        raise UsageError(f"no --buf for {', '.join(missing)}")
    if not given:
        raise UsageError(f"{kernel} has no buffer arguments to check")
    from .cli import shown_path
    return Dispatch(
        kernel=kernel, library_kind="source", source=text, compile_options=dict(COMPILE_OPTIONS),
        dispatch_kind="threads", grid=grid, threads_per_threadgroup=threadgroup,
        buffers=[BufferBinding(index=i, length=len(b), buffer_id=f"buf{i}", alloc_length=len(b),
                               data=b, data_valid=True) for i, b in sorted(given.items())],
        origin=f"airlean kernel {Path(path).name}",
        # findings name lines of FILE (pipeline.place_in_source)
        extra={"source_origin": {"file": shown_path(path), "file_line": 1, "source_line": 1,
                                 "lines": text.count("\n") + 1}})


# --------------------------------------------------------------------------- framework helpers
# The checked call runs in a new process under `airlean check`, from a script that imports only
# the framework: arrays travel in an .npz file, everything else in JSON.

_CHILD = r'''
import json, sys
import numpy as np
d = sys.argv[1]
spec = json.load(open(d + "/spec.json"))
arrays = np.load(d + "/arrays.npz")
if spec["lib"] == "mlx":
    import mlx.core as mx
    def val(v):
        if isinstance(v, dict) and "array" in v:
            a = arrays[v["array"]]
            return mx.array(a).view(mx.bfloat16) if v["dtype"] == "bfloat16" else mx.array(a)
        if isinstance(v, dict) and "dtype" in v:
            return getattr(mx, v["dtype"])
        if isinstance(v, list):
            return [val(x) for x in v]
        return v
    kernel = mx.fast.metal_kernel(**spec["make"])
    out = kernel(**{k: val(v) for k, v in spec["call"].items()})
    mx.eval(out)
else:
    import torch
    def val(v):
        if isinstance(v, dict) and "array" in v:
            t = torch.from_numpy(arrays[v["array"]])
            return (t.view(torch.bfloat16) if v["dtype"] == "bfloat16" else t).to("mps")
        return v
    lib = torch.mps.compile_shader(spec["make"]["source"])
    getattr(lib, spec["name"])(*[val(v) for v in spec["args"]],
                               **{k: val(v) for k, v in spec["call"].items()})
    torch.mps.synchronize()
'''


def _array(x, arrays: dict) -> dict:
    """An array argument as JSON; its contents go to `arrays` (saved as .npz). Views are copied
    contiguous: the checked call sees the same values, not the same strides."""
    import numpy as np
    key = f"a{len(arrays)}"
    mod = type(x).__module__.split(".")[0]
    dtype = str(x.dtype).rsplit(".", 1)[-1]
    if mod == "torch":
        x = x.detach().cpu().contiguous()
        a = x.view(__import__("torch").int16).numpy() if dtype == "bfloat16" else x.numpy()
    elif mod == "mlx":
        import mlx.core as mx
        a = np.array(x.view(mx.int16) if dtype == "bfloat16" else x)
    else:
        a = np.asarray(x)
    arrays[key] = np.ascontiguousarray(a)
    return {"array": key, "dtype": dtype}


def _plain(v, arrays: dict):
    """Arguments as JSON: arrays (_array), dtypes as {"dtype": name}, lists and scalars as is."""
    if hasattr(v, "shape") and hasattr(v, "dtype"):
        return _array(v, arrays)
    if type(v).__name__ == "Dtype":          # mlx.core.Dtype
        return {"dtype": str(v).rsplit(".", 1)[-1]}
    if isinstance(v, (list, tuple)):
        return [_plain(x, arrays) for x in v]
    if v is None or isinstance(v, (bool, int, float, str)):
        return v
    raise TypeError(f"cannot pass {type(v).__name__} to the checked call")


def check_call(spec: dict, arrays: dict, kernels: str, timeout: float | None = None) -> dict:
    """Run one framework call (spec, as _CHILD reads it) under `airlean check --kernel KERNELS`
    in a new process; its findings document (docs/schema/findings-v1.json)."""
    import numpy as np
    with tempfile.TemporaryDirectory(prefix="airlean-kernel-") as d:
        Path(d, "spec.json").write_text(json.dumps(spec))
        np.savez(Path(d, "arrays.npz"), **arrays)
        Path(d, "child.py").write_text(_CHILD)
        doc = Path(d, "findings.json")
        cmd = [sys.executable, "-m", "airlean.cli", "check", "-q", "--json", str(doc),
               "--kernel", kernels, "--", sys.executable, str(Path(d, "child.py")), d]
        code, out = _run(cmd, timeout, env={**os.environ, "PYTHONPATH": os.pathsep.join(
            [str(Path(__file__).resolve().parents[1]), os.environ.get("PYTHONPATH", "")])})
        if not doc.exists():
            raise ToolError(f"`airlean check` of the call failed (exit {code}): {out.strip()[-2000:]}")
        return json.loads(doc.read_text())


def _run(cmd: list, timeout: float | None, env: dict) -> tuple:
    """(exit code, stderr or else stdout) of `cmd`. After `timeout` seconds it gets SIGTERM, on
    which `airlean check` stops the program it records and its workers (SIGKILL of `airlean
    check` alone would leave them running), SIGKILL 30 s later; then subprocess.TimeoutExpired
    is raised."""
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         errors="replace", env=env)
    try:
        out, err = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        p.terminate()
        try:
            p.communicate(timeout=30)
        except subprocess.TimeoutExpired:
            p.kill()
            p.communicate()
        raise
    return p.returncode, err or out


class MetalKernel:
    """mx.fast.metal_kernel(**make) that can also check one call (check()). Calling it runs
    the MLX kernel as usual."""

    def __init__(self, **make):
        self.make = make
        self._kernel = None

    def __call__(self, **call):
        if self._kernel is None:
            import mlx.core as mx
            self._kernel = mx.fast.metal_kernel(**self.make)
        return self._kernel(**call)

    def check(self, timeout: float | None = None, **call) -> dict:
        """The findings document of `airlean check` on this one call, made in a new process
        with copies of the inputs."""
        arrays: dict = {}
        spec = {"lib": "mlx", "make": {k: _plain(v, arrays) for k, v in self.make.items()},
                "call": {k: _plain(v, arrays) for k, v in call.items()}}
        return check_call(spec, arrays, f"custom_kernel_{self.make['name']}*", timeout)


class ShaderLibrary:
    """torch.mps.compile_shader(source) that can also check one call (check()). Its kernels
    are called as usual: lib.NAME(*args, **kw)."""

    def __init__(self, source: str):
        self.source = source
        self._lib = None

    def __getattr__(self, name: str):
        if name.startswith("_"):
            raise AttributeError(name)
        if self._lib is None:
            import torch
            self._lib = torch.mps.compile_shader(self.source)
        return getattr(self._lib, name)

    def check(self, name: str, *args, timeout: float | None = None, **call) -> dict:
        """The findings document of `airlean check` on the one call lib.NAME(*args, **call),
        made in a new process with copies of the tensors."""
        arrays: dict = {}
        spec = {"lib": "torch", "make": {"source": self.source}, "name": name,
                "args": [_plain(v, arrays) for v in args],
                "call": {k: _plain(v, arrays) for k, v in call.items()}}
        return check_call(spec, arrays, name, timeout)


def metal_kernel(**make) -> MetalKernel:
    """Use like mx.fast.metal_kernel (same arguments)."""
    return MetalKernel(**make)


def compile_shader(source: str) -> ShaderLibrary:
    """Use like torch.mps.compile_shader."""
    return ShaderLibrary(source)
