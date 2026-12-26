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
import contextlib
import importlib.util
import json
import os
import site as _site_mod
import sys
import sysconfig
import threading
import types

_HERE = os.path.dirname(os.path.abspath(__file__))
_install_lock = threading.Lock()
_installed_files: set[str] = set()
_file_locks: dict[str, threading.Lock] = {}


def _dir_prefixes(paths) -> tuple[str, ...]:
    return tuple(dict.fromkeys(os.path.join(c, "") for p in paths if p for c in (p, os.path.realpath(p))))


def _make_site_module():
    mod = types.ModuleType("_airlean_site")
    prefix = b"airlean:at "
    paths = sysconfig.get_paths()
    pkg_skip_dirs = list(_dir_prefixes([_HERE]))
    pkg_skip_t = tuple(pkg_skip_dirs)
    stdlib_raw = [paths.get("stdlib"), paths.get("platstdlib")]
    stdlib_t = _dir_prefixes(stdlib_raw)
    site_raw = [
        paths.get("purelib"), paths.get("platlib"), *(os.path.join(p, "site-packages") for p in stdlib_raw if p)
    ]
    with contextlib.suppress(Exception):
        site_raw.extend(_site_mod.getsitepackages())
    with contextlib.suppress(Exception):
        if usp := _site_mod.getusersitepackages():
            site_raw.append(usp)
    site_t, skip_lock, abs_cache = _dir_prefixes(site_raw), threading.Lock(), {}

    def skip(path: str) -> None:
        nonlocal pkg_skip_t
        with skip_lock:
            pkg_skip_dirs.extend(p for p in _dir_prefixes([path]) if p not in pkg_skip_dirs)
            pkg_skip_t = tuple(pkg_skip_dirs)

    def caller(depth: int = 2):
        try:
            f = sys._getframe(depth)
        except ValueError:
            return None
        while f is not None:
            fn = f.f_code.co_filename
            in_stdlib = fn.startswith(stdlib_t) and not fn.startswith(site_t)
            if not fn.startswith("<frozen") and not fn.startswith(pkg_skip_t) and not in_stdlib:
                if not fn.startswith("<"):
                    fn = abs_cache.setdefault(fn, os.path.abspath(fn))
                return f"{fn}:{f.f_lineno}"
            f = f.f_back
        return None

    def write(mark, lo: int, hi: int, **fields) -> None:
        with contextlib.suppress(Exception):
            rec = {"lo": lo, "hi": hi, "at": caller(3), **{k: v for k, v in fields.items() if v is not None}}
            mark(prefix + json.dumps(rec, separators=(",", ":")).encode())

    mod.PREFIX, mod.skip, mod.caller, mod.write = prefix, skip, caller, write
    return mod


class _LoaderProxy:
    def __init__(self, orig_loader, hook):
        self._orig, self._hook = orig_loader, hook

    def create_module(self, spec):
        fn = getattr(self._orig, "create_module", None)
        return fn(spec) if fn is not None else None

    def exec_module(self, module):
        if getattr(module, "__loader__", None) is self:
            module.__loader__ = self._orig
        if (spec := getattr(module, "__spec__", None)) is not None and getattr(spec, "loader", None) is self:
            spec.loader = self._orig
        self._orig.exec_module(module)
        if getattr(module, "__name__", None) == self._hook.name:
            with contextlib.suppress(ValueError):
                sys.meta_path.remove(self._hook)
            _install(self._hook.path)

    def __getattr__(self, item):
        return getattr(self._orig, item)


class _ImportHook:
    def __init__(self, name, path):
        self.name, self.path, self._tls = name, path, threading.local()

    def find_spec(self, name, path=None, target=None):
        if name != self.name or getattr(self._tls, "active", False):
            return None
        try:
            idx = sys.meta_path.index(self)
        except ValueError:
            return None
        self._tls.active = True
        try:
            spec = next(
                (s for f in list(sys.meta_path[idx + 1 :])
                 if (fn := getattr(f, "find_spec", None)) and (s := fn(name, path, target)) is not None),
                None,
            )
        finally:
            self._tls.active = False
        if (
            spec is not None and spec.loader is not None
            and hasattr(spec.loader, "exec_module") and not isinstance(spec.loader, _LoaderProxy)
        ):
            spec.loader = _LoaderProxy(spec.loader, self)
        return spec


def _load(file):
    spec = importlib.util.spec_from_file_location(file[:-3], os.path.join(_HERE, file))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _install(file):
    with _install_lock:
        if "_airlean_site" not in sys.modules:
            try:
                sys.modules["_airlean_site"] = _make_site_module()
            except Exception as e:  # noqa: BLE001
                sys.modules["_airlean_site"] = None
                sys.stderr.write(f"[mtlrec] Python call sites disabled: {type(e).__name__}: {e}\n")
        flock = _file_locks.setdefault(file, threading.Lock())
    with flock:
        with _install_lock:
            if file in _installed_files:
                return
            _installed_files.add(file)
        try:
            mod = _load(file)
        except Exception as e:  # noqa: BLE001
            sys.stderr.write(f"[mtlrec] {file} disabled: {type(e).__name__}: {e}\n")
            return
        mod.install_safely()


def _is_here(p: str) -> bool:
    cand = p or "."
    try:
        return os.path.samefile(cand, _HERE)
    except OSError:
        return os.path.abspath(cand) == _HERE


if os.environ.get("MTLREC_TORCH_EXTENTS") == "1":
    for _name, _file in (("torch", "_airlean_torch_extents.py"), ("mlx.core", "_airlean_mlx_kernels.py")):
        if _name in sys.modules:
            _install(_file)
        elif not any(getattr(f, "name", None) == _name and type(f).__name__ == "_ImportHook" for f in sys.meta_path):
            sys.meta_path.insert(0, _ImportHook(_name, _file))


def _chain():
    here = [(i, p) for i, p in enumerate(sys.path) if _is_here(p)]
    mod = sys.modules.pop("sitecustomize", None)
    try:
        sys.path[:] = [p for p in sys.path if not _is_here(p)]
        import sitecustomize  # noqa: F401
    except ModuleNotFoundError as exc:
        if exc.name != "sitecustomize":
            raise
    finally:
        for i, p in here:
            sys.path.insert(i, p)
        if mod is not None and "sitecustomize" not in sys.modules:
            sys.modules["sitecustomize"] = mod


_chain()
