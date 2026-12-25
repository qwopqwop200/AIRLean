"""Loaded as `sitecustomize` in Python processes started by the recorder with tensor extents on
(`airlean.recorder.record(..., extents=True)` puts this folder first on PYTHONPATH).

After `import torch` finishes, installs `_airlean_torch_extents.py` from this folder (a dispatch
mode that reports PyTorch storage extents to the recorder dylib, and the arrays of
`torch.mps.compile_shader` kernels); after `import mlx.core`, `_airlean_mlx_kernels.py` (the
arrays of `mx.fast.metal_kernel` kernels). Both also write Python call-site marks (`airlean:at`)
using the built-in `_airlean_site` helper module registered here. Then imports the `sitecustomize`
this one shadows, if there is one, so the recorded program's environment is otherwise unchanged.

This folder is the only thing the recorder adds to the program's path, and nothing here imports
`airlean`: a program with its own `airlean`, `dispatch` or `pipeline` module runs unchanged.
"""
import importlib.util
import json
import os
import sys
import sysconfig
import types

_HERE = os.path.dirname(os.path.abspath(__file__))


def _make_site_module():
    """Build the stdlib-only `_airlean_site` helper module for Python call-site marks."""
    mod = types.ModuleType("_airlean_site")
    prefix = b"airlean:at "
    skip_dirs = [_HERE + os.sep]
    for k in ("stdlib", "platstdlib"):
        p = sysconfig.get_paths().get(k)
        if p:
            skip_dirs.append(os.path.join(os.path.realpath(p), ""))
            skip_dirs.append(os.path.join(p, ""))
    skip_t = tuple(skip_dirs)
    abs_cache = {}

    def skip(path: str) -> None:
        nonlocal skip_t
        for p in {path, os.path.realpath(path)}:
            skip_dirs.append(os.path.join(p, ""))
        skip_t = tuple(skip_dirs)

    def caller(depth: int = 2):
        f = sys._getframe(depth)
        while f is not None:
            fn = f.f_code.co_filename
            if not fn.startswith(skip_t) and not fn.startswith("<frozen"):
                if not fn.startswith("<"):
                    a = abs_cache.get(fn)
                    if a is None:
                        a = abs_cache[fn] = os.path.abspath(fn)
                    fn = a
                return f"{fn}:{f.f_lineno}"
            f = f.f_back
        return None

    def write(mark, lo: int, hi: int, **fields) -> None:
        try:
            rec = {"lo": lo, "hi": hi, "at": caller(3)}
            rec.update((k, v) for k, v in fields.items() if v is not None)
            mark(prefix + json.dumps(rec, separators=(",", ":")).encode())
        except Exception:  # noqa: BLE001 - never change the program's behaviour
            pass

    mod.PREFIX = prefix
    mod.skip = skip
    mod.caller = caller
    mod.write = write
    return mod


class _ImportHook:
    """One-shot meta path finder: wraps the loader of module `name` so that the hook file
    `path` is installed as soon as the module has been executed."""

    def __init__(self, name, path):
        self.name, self.path = name, path

    def find_spec(self, name, path=None, target=None):
        if name != self.name:
            return None
        try:
            sys.meta_path.remove(self)
        except ValueError:
            pass
        spec = importlib.util.find_spec(name)
        if spec is None or spec.loader is None or not hasattr(spec.loader, "exec_module"):
            return spec
        orig = spec.loader.exec_module

        def exec_module(module):
            orig(module)
            _install(self.path)
        spec.loader.exec_module = exec_module
        return spec


def _load(file):
    """Module `file` of this folder, loaded by path (the program may have changed sys.path)."""
    spec = importlib.util.spec_from_file_location(file[:-3], os.path.join(_HERE, file))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _install(file):
    """Load hook file `file` and install it; any failure only turns it off."""
    if "_airlean_site" not in sys.modules:
        try:
            sys.modules["_airlean_site"] = _make_site_module()
        except Exception as e:  # noqa: BLE001
            sys.modules["_airlean_site"] = None
            sys.stderr.write(f"[mtlrec] Python call sites disabled: {type(e).__name__}: {e}\n")
    try:
        mod = _load(file)
    except Exception as e:  # noqa: BLE001
        sys.stderr.write(f"[mtlrec] {file} disabled: {type(e).__name__}: {e}\n")
        return
    mod.install_safely()


if os.environ.get("MTLREC_TORCH_EXTENTS") == "1":
    for _name, _file in (("torch", "_airlean_torch_extents.py"), ("mlx.core", "_airlean_mlx_kernels.py")):
        if _name in sys.modules:
            _install(_file)
        else:
            sys.meta_path.insert(0, _ImportHook(_name, _file))


def _chain():
    """Import the sitecustomize this one shadows with this folder off sys.path, then put the
    folder back where it was; the path changes the other one makes stay."""
    here = [i for i, p in enumerate(sys.path) if os.path.abspath(p or ".") == _HERE]
    mod = sys.modules.pop("sitecustomize", None)
    try:
        sys.path[:] = [p for p in sys.path if os.path.abspath(p or ".") != _HERE]
        import sitecustomize  # noqa: F401  (the one this file shadows, if any)
    except ImportError:
        pass
    finally:
        for i in here:
            sys.path.insert(i, _HERE)
        if mod is not None:
            sys.modules["sitecustomize"] = mod


_chain()
