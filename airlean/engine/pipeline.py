"""End-to-end pipeline: recorded dispatches -> AIR -> interpreter/sanitizer -> GPU confirmation.

    record  (airlean.record)  : run a workload, capture every compute dispatch (Dispatch JSONL)
    locate  (this module)       : find the textual AIR of each dispatched kernel
                                  - AOT kernels (MLX mlx.metallib): index of .ll files compiled from
                                    the library's sources at the installed version
                                  - runtime-compiled kernels (Dispatch.source): compile the captured
                                    source with the captured options
    analyze (airlean.lean.stageb): run the dispatch in the Lean finder with UB checks
    confirm (airlean.gpu)     : replay findings on the real GPU (shader validation for memory
                                  errors) to promote DEFINITE -> CONFIRMED where observable
"""
from __future__ import annotations

import functools
import glob
import hashlib
import json
import os
import re
from collections import defaultdict
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path

from airlean.air.link import (  # noqa: F401
    _fc_llvm_const,
    _fc_scalar_const,
    _parse_define_sig,
    _specialize_linked_ll,
    _split_top_level,
    _stitched_ll,
    _strip_param_type,
    devirtualize,
    dynamic_libraries,
    link_visible,
    linked_ll_for_dispatch,
    needs_link,
)
from airlean.dispatch import (
    CONFIRMED,
    DEFINITE,
    SUSPECT,
    Dispatch,
    Finding,
    has_complete_function_tables,
    not_interpreted,
)
from airlean.engine.findings import merge_findings
from airlean.engine.telemetry import (
    RunTelemetry,
    classify_stop_reason,
    is_resource_limit_stop_reason,
)
from airlean.errors import ToolError
from airlean.lean.exe import Mismatch
from airlean.paths import OUT

_DEFINE_RE = re.compile(rb"^define [^@]*@([A-Za-z0-9_.$\-]+)\(", re.M)


# --------------------------------------------------------------------------- AIR location

class AirIndex:
    """Maps kernel (function) names to the .ll file that defines them."""

    def __init__(self, ll_dirs: Iterable[Path]):
        self.map: dict[str, Path] = {}
        self.built_for: dict[Path, str | None] = {}   # directory -> index_library()
        for d in ll_dirs:
            lib = index_library(Path(d))
            d = Path(d).resolve()
            self.built_for[d] = lib
            cache = d / "index.json"
            files = sorted(d.glob("*.ll"))
            sig = hashlib.sha1((f"{d}\0" + "".join(f"{f.name}:{f.stat().st_size}:{f.stat().st_mtime_ns}"
                                                   for f in files)).encode()).hexdigest()
            if cache.exists():
                try:
                    c = json.loads(cache.read_text())
                    if isinstance(c, dict) and c.get("sig") == sig and isinstance(c.get("map"), dict):
                        self.map.update({k: Path(v) for k, v in c["map"].items()})
                        continue
                except (OSError, json.JSONDecodeError, TypeError, ValueError):
                    pass
            m: dict[str, str] = {}
            for f in files:
                data = f.read_bytes()
                for name in _DEFINE_RE.findall(data):
                    m.setdefault(name.decode(), str(f))
            tmp = d / f".index.{os.getpid()}.tmp"
            try:
                tmp.write_text(json.dumps({"sig": sig, "map": m}))
                os.replace(tmp, cache)
            except OSError:
                tmp.unlink(missing_ok=True)
            self.map.update({k: Path(v) for k, v in m.items()})

    def find(self, kernel: str) -> Path | None:
        return self.map.get(kernel)


def index_library(ll_dir: Path) -> str | None:
    """The library an AIR index was built for, "mlx 0.32.4", from the layout `airlean setup
    --mlx-air` writes (<root>/mlx-<version>/ll); None for any other directory."""
    name, sep, version = ll_dir.parent.name.partition("-")
    return f"{name} {version}" if ll_dir.name == "ll" and sep and version else None


def library_version(path: str) -> str | None:
    """The Python package that installed a library file and its version, "mlx 0.32.4" for
    .../site-packages/mlx/lib/mlx.metallib (from site-packages/mlx-0.32.4.dist-info); None when
    there is no such package."""
    p = Path(path)
    for parent in p.parents:
        if parent.name in ("site-packages", "dist-packages"):
            top = p.relative_to(parent).parts[0]
            infos = list(parent.glob(f"{glob.escape(top)}-*.dist-info"))
            return f"{top} {infos[0].name[len(top) + 1:-len('.dist-info')]}" if len(infos) == 1 else None
    return None


_MATH_MODES = {0: "safe", 1: "relaxed", 2: "fast"}        # MTLMathMode
_FP32_FUNCS = {0: "fast", 1: "precise"}                    # MTLMathFloatingPointFunctions


def compile_flags_for_options(opts: dict) -> tuple[str | None, bool, list]:
    """Map recorded MTLCompileOptions to `xcrun metal` flags: (std, fast_math, extra_flags).

    The runtime options map one-to-one onto compiler flags: `mathMode` (0 safe, 1 relaxed,
    2 fast) -> -fmetal-math-mode=, `mathFloatingPointFunctions` (0 fast, 1 precise) ->
    -fmetal-math-fp32-functions=.  Both must be passed explicitly: -fno-fast-math alone also
    switches the fp32 functions to `precise`, so a library that sets mathMode=Safe but keeps
    the default fast fp32 functions (MLX) would otherwise get @air.fmod instead of the
    @air.fast_fmod that actually runs.  `languageVersion` is recorded as the packed
    MTLLanguageVersion integer ((major << 16) | minor); `languageVersionStr` is "major.minor"."""
    std = None
    lv = opts.get("languageVersionStr")
    if not lv:
        raw = opts.get("languageVersion") or opts.get("language_version")
        if isinstance(raw, int) and not isinstance(raw, bool) and raw > 0xffff:
            lv = f"{raw >> 16}.{raw & 0xffff}"
        elif raw:
            lv = str(raw).replace("v", "").replace("_", ".")
    if lv and re.fullmatch(r"\d+\.\d+", str(lv)):
        # before Metal 3 the standard names the platform: "metal2.3" is not one
        std = ("macos-metal" if int(str(lv).split(".")[0]) < 3 else "metal") + str(lv)
    extra: list = []
    mode = opts.get("mathMode")
    if isinstance(mode, str) and mode.lower() in ("safe", "relaxed", "fast"):
        mode = {"safe": 0, "relaxed": 1, "fast": 2}[mode.lower()]
    has_mode = isinstance(mode, int) and not isinstance(mode, bool) and mode in _MATH_MODES
    if has_mode:
        fast = mode == 2
        extra.append(f"-fmetal-math-mode={_MATH_MODES[mode]}")
    else:
        # Metal's default MTLCompileOptions (and options:nil) enables fast math.
        fast = bool(opts.get("fastMathEnabled", True))
    fp = opts.get("mathFloatingPointFunctions")
    if isinstance(fp, str) and fp.lower() in ("fast", "precise"):
        fp = {"fast": 0, "precise": 1}[fp.lower()]
    if isinstance(fp, int) and not isinstance(fp, bool) and fp in _FP32_FUNCS:
        extra.append(f"-fmetal-math-fp32-functions={_FP32_FUNCS[fp]}")
    elif has_mode:
        # Metal defaults mathFloatingPointFunctions to fast (0); -fno-fast-math alone would
        # otherwise switch fp32 functions to precise.
        extra.append("-fmetal-math-fp32-functions=fast")
    if opts.get("preserveInvariance"):
        extra.append("-fpreserve-invariance")
    opt_lvl = opts.get("optimizationLevel")
    if isinstance(opt_lvl, int) and not isinstance(opt_lvl, bool) and opt_lvl == 1:
        extra.append("-Os")
    return std, fast, extra


# --------------------------------------------------------------------------- Apple code

APPLE_AIR_ENV = "AIRLEAN_APPLE_AIR"   # "1": --apple-air (read by every stage and spawned worker)
APPLE_CODE = "Apple code"             # DispatchReport.how of an Apple dispatch left unanalysed
SEAL_NONCE_ENV = "AIRLEAN_SEAL_NONCE"  # optional per-session seal nonce propagated to Lean deciders


def apple_air() -> bool:
    """--apple-air was given: Apple code is disassembled and analysed. An
    environment variable, so that spawned interpreter workers and every stage that locates AIR
    (hazard, symbolic, diffexec) see it."""
    return os.environ.get(APPLE_AIR_ENV) == "1"


def seal_nonce() -> str | None:
    """Optional active per-session seal nonce (`AIRLEAN_SEAL_NONCE`), or None when unset."""
    return os.environ.get(SEAL_NONCE_ENV) or None


def _under_system(v) -> str | None:
    for p in [v] if isinstance(v, str) else (v or ()):
        if isinstance(p, str) and p.startswith("/System/"):
            return p
    return None


def apple_origin(d: Dispatch) -> str | None:
    """Why dispatch d runs Apple code, or None. Its library lies under /System/; or the image
    that created its library or pipeline lies there (`caller_image`: a path or a list of paths,
    written by the recorder); or its pipeline links, or its stitched library uses, functions
    from a library there (`linked_libraries`: the library path, or else the caller image, of
    each)."""
    if _under_system(d.library_path):
        return f"library {d.library_path}"
    ex = d.extra or {}
    img = _under_system(ex.get("caller_image"))
    if img:
        return f"library created by {img}"
    lib = _under_system(ex.get("linked_libraries"))
    if lib:
        return f"functions linked from {lib}"
    return None


def of_finding(f: Finding, table: dict):
    """The entry of `table` (keyed by Dispatch.key()) for the dispatch a finding names: its
    witness (tag_code) or, for inter-dispatch findings, details pid, epoch and seq / seq_a /
    seq_b / seq_p / seq_q / attributed_dispatches, the first found; None if there is none."""
    det = f.details or {}
    raw_seqs = [det.get(s) for s in ("seq", "seq_a", "seq_b", "seq_p", "seq_q")]
    raw_seqs.extend(a.get("seq") for a in (det.get("attributed_dispatches") or ()) if isinstance(a, dict))
    seqs = [s for s in raw_seqs if s is not None]
    keys = [f.witness] + [(det.get("pid"), det.get("epoch", 0), s) for s in seqs]
    hit = next((table[k] for k in keys if k in table), None)
    if hit is None and det.get("pid") is not None:
        # recordings of one process may carry pid 0 in the dispatches (hazard.check_recording)
        hit = next((table[(0, 0, s)] for s in seqs if (0, 0, s) in table), None)
    return hit


def cap_apple(findings, apple: dict) -> None:
    """Cap at SUSPECT every CONFIRMED or DEFINITE finding about a dispatch that runs Apple code:
    without source there is no root cause, the interpreter's
    model of Apple AIR is not checked, and a replay or a validated run cannot tell a fault from
    an internal contract of Apple's code (padding it allocates, buffers it sub-allocates).
    `apple` maps Dispatch.key() to apple_origin (of_finding). The tiers are verdictcheck's
    (findings.cap_strong)."""
    if not apple:
        return
    from airlean.engine.findings import cap_strong
    findings = list(findings)
    why = [of_finding(f, apple) for f in findings]
    for f, w, tier in zip(findings, why, cap_strong(findings, why)):
        if tier != f.tier:
            f.details = dict(f.details or {}, apple_code=w, apple_tier=f.tier)
            f.message += f" [{tier.upper()}: Apple code ({w}); {f.tier.upper()} is not given on Apple code]"
            f.tier = tier


# --------------------------------------------------------------------------- owner

_SAVED_LIB = re.compile(r"[0-9a-f]{24}\.metallib")    # a library the recorder saved from memory
_MLX_PRELUDE = "Auto generated source for mlx/backend/metal"


def owner(d: Dispatch) -> str:
    """Who wrote the code a dispatch runs, as far as the recording tells: an Apple framework,
    a library and its version, code a library generated, or the user's own kernel. A label for
    the reader; it never changes a tier."""
    why = apple_origin(d)
    if why:
        return f"Apple framework ({why})"
    if d.source:
        if d.kernel.startswith("custom_kernel_"):          # MLX names them custom_kernel_<name>
            return "your kernel (mx.fast.metal_kernel)"
        if d.origin.startswith("airlean kernel "):        # airlean.checks.kernel.build_dispatch
            return "your kernel"
        if d.kernel.startswith("generated_kernel"):        # Inductor's MPS backend
            return "generated code (torch.compile)"
        if _MLX_PRELUDE in d.source[:200]:
            return "generated code (MLX JIT)"
        # torch.mps.compile_shader, a library's own source (ggml), ...: the recording cannot tell
        return "runtime-compiled source"
    if not d.library_path:
        return "unknown"
    path = Path(d.library_path)
    if any(q.name in ("site-packages", "dist-packages") for q in path.parents):
        return f"library {_library_version(d.library_path) or path}"
    if path.parent.name == "libs" and _SAVED_LIB.fullmatch(path.name):
        # the image that passed the bytes (PyTorch: libtorch), when a Python package installed
        # it; else the library an aten op's call site names (the torch hook's mark)
        loader = (d.extra or {}).get("loader_image")
        version = (_library_version(loader) if isinstance(loader, str) else None) or \
            ((d.extra or {}).get("python") or {}).get("lib")
        return f"library {version}" if version else "library loaded from memory (owner not recorded)"
    return f"metallib {path}"     # yours, or an app's own library: the path says which


_library_version = functools.lru_cache(maxsize=None)(library_version)


def label_owners(findings, dispatches: dict) -> None:
    """Add details["owner"] (owner()) to each finding whose dispatch is in `dispatches`, a map
    of Dispatch.key() to Dispatch (of_finding), and details["python"], the Python line that
    launched it (d.extra["python"], airlean/record/reader.py), when the recording has one."""
    for f in findings:
        d = of_finding(f, dispatches)
        if d is not None:
            f.details = dict(f.details or {}, owner=owner(d))
            if (d.extra or {}).get("python"):
                f.details["python"] = d.extra["python"]


def missing_tool(e: Exception) -> str | None:
    """The toolchain command (`xcrun` or `xcrun metal`, ...) that could not be run, when that is
    why the toolchain wrapper (airlean.air.compile) raised `e`; None for a failed compile."""
    from airlean.air.compile import CompileError
    if not isinstance(e, CompileError):
        return None
    if isinstance(e.__cause__, FileNotFoundError):
        return "xcrun"
    cmd, err = getattr(e, "cmd", None) or [], getattr(e, "stderr", "") or ""
    if len(cmd) > 3 and cmd[0] == "xcrun" and ("unable to find utility" in err
                                               or "missing Metal Toolchain" in err):
        return f"xcrun {cmd[3]}"
    return None


def ll_for_dispatch(d: Dispatch, index: AirIndex | None,
                    prefer_index: bool = False) -> tuple[Path | None, str]:
    """Return (.ll path, how) for a dispatch, or (None, reason).

    prefer_index: look the kernel up in `index` first (used to analyse a recording against a
    different -- e.g. upstream-fixed -- build of the same library).
    Apple code (apple_origin) is located only with --apple-air."""
    if not apple_air():
        why = apple_origin(d)
        if why:
            return None, f"{APPLE_CODE} ({why}): analysed only with --apple-air"
    if prefer_index and index is not None:
        p = index.find(d.kernel)
        if p is not None:
            return p, "aot-index"
    if d.source:
        from airlean.air.compile import compile_runtime_metal, std_supported
        opts = d.compile_options or {}
        std, fast, extra = compile_flags_for_options(opts)
        if std and not std_supported(std):
            std = None
        defines = opts.get("preprocessorMacros") or None
        try:
            return compile_runtime_metal(text=d.source, std=std, fast_math=fast, defines=defines,
                                         extra_flags=extra,
                                         out_dir=OUT / "cache" / "jit"), "compiled-captured-source"
        except (ToolError, Mismatch):
            raise
        except Exception as e:  # noqa: BLE001
            tool = missing_tool(e)
            if tool:
                # not this kernel's fault: every recorded source would fail the same way
                raise ToolError(f"the Metal toolchain is missing: `{tool}` cannot be run "
                                f"(install Xcode, then `xcodebuild -downloadComponent "
                                f"MetalToolchain`)") from e
            return None, f"compile failed: {e}"
    # Prefer the exact AIR that shipped: extract the function from the .metallib it came from.
    why = ""
    if d.library_path and str(d.library_path).endswith(".metallib") and Path(d.library_path).exists():
        try:
            from airlean.air.compile import ll_from_metallib
            return ll_from_metallib(d.library_path, d.kernel,
                                    out_dir=OUT / "cache" / "metallib_ll"), "shipped-metallib"
        except (ToolError, Mismatch):
            raise
        except Exception as e:  # noqa: BLE001 - fall back to the source-built index
            why = f"metallib extract failed: {e}"
    if index is not None:
        p = index.find(d.kernel)
        if p is not None:
            # matching by kernel name is right only for the library version that ran
            built = index.built_for.get(p.parent)
            ran = library_version(d.library_path) if d.library_path else None
            if built is None or built != ran:
                return None, (f"AIR index is for another version (index: {built or 'unknown'}, "
                              f"recorded library: {ran or 'unknown'})")
            return p, "aot-index"
    return None, why or "kernel not found in AIR index"


# --------------------------------------------------------------------------- analysis

@dataclass
class DispatchReport:
    dispatch: Dispatch
    ll: str | None
    how: str
    findings: list[Finding] = field(default_factory=list)
    unsupported: str | None = None
    error: str | None = None
    steps: int = 0
    tgs: tuple[int, int] = (0, 0)   # (threadgroups the interpreter ran, threadgroups in the grid)
    time_limited: bool = False      # the time limit or a thread's step budget stopped the run
                                    # before every threadgroup
    symb_findings: list[Finding] = field(default_factory=list)
    symb_error: str | None = None
    elapsed: float = 0.0
    cached: bool = False
    stop_reason: str = "ok"
    telemetry: dict | None = None


def report_stop_reason(rep: DispatchReport) -> str:
    """Advisory canonical stop-reason code for a DispatchReport (telemetry only)."""
    if rep.how == APPLE_CODE:
        return "apple_code"
    if rep.time_limited:
        return "time_limit"
    if rep.unsupported:
        return classify_stop_reason(rep.unsupported)
    if rep.error:
        return classify_stop_reason(rep.error)
    if rep.how == "not modelled":
        return "unsupported_construct"
    if rep.ll is None and rep.how not in (
        "", "ok", "sem", "test", "aot-index", "shipped-metallib",
        "compiled-captured-source", "linked",
    ):
        return classify_stop_reason(rep.how)
    return "ok"


def code_id(d: Dispatch) -> str:
    """Identity of the code a dispatch runs: JIT compilers reuse kernel names for different
    sources (torch.compile emits `generated_kernel_0` for every graph). Compile options
    (macros, math mode, language version, dynamic libraries), linked functions, and preloaded
    dynamic libraries also change the code that runs."""
    cid = ("src:" + hashlib.sha1(d.source.encode()).hexdigest()[:16] if d.source
           else f"lib:{d.library_path or ''}")
    if d.compile_options:
        opts = json.dumps(d.compile_options, sort_keys=True, default=str)
        cid += "+opts:" + hashlib.sha1(opts.encode()).hexdigest()[:16]
    ex = d.extra or {}
    if ex.get("linked_functions"):
        spec = json.dumps([ex["linked_functions"], ex.get("linked_groups")], sort_keys=True)
        cid += "+linked:" + hashlib.sha1(spec.encode()).hexdigest()[:16]
    if ex.get("preloaded_libraries"):
        pre = json.dumps(ex["preloaded_libraries"], sort_keys=True, default=str)
        cid += "+pre:" + hashlib.sha1(pre.encode()).hexdigest()[:16]
    if ex.get("function_tables"):
        ft = json.dumps(ex["function_tables"], sort_keys=True, default=str)
        cid += "+ft:" + hashlib.sha1(ft.encode()).hexdigest()[:16]
    return cid


def tag_code(findings, d: Dispatch):
    """Tie findings to the dispatch that showed them: its code identity (part of
    Finding.key()) and its key as the witness (which copy wins when findings merge)."""
    cid = code_id(d)
    for f in findings:
        f.details = dict(f.details or {})
        f.details.setdefault("code", cid)
        if f.witness is None:
            f.witness = d.key()
    return findings


TEX_SIG_KEYS = ("type", "pixel_format", "width", "height", "depth", "mipmap_levels", "array_length",
                "buffer_offset", "bytes_per_row")


def launch_signature(d: Dispatch) -> tuple:
    """Dispatches with the same kernel and the same scalar arguments/launch shape are
    analysed once."""
    # The code identity is part of the key: JIT compilers reuse kernel names for different
    # sources (torch.compile emits `generated_kernel_0` for every graph).
    sorted_bufs = sorted(d.buffers, key=lambda b: b.index)
    alias_map: dict[str, int] = {}

    def _alias_id(bid: str | None) -> int | None:
        if not bid:
            return None
        return alias_map.setdefault(bid, len(alias_map))

    def _opt_int_key(v: int | None) -> tuple[int, int]:
        return (0, 0) if v is None else (1, int(v))

    bufs_sig = tuple((b.index, b.length, b.offset, b.alloc_length, b.logical_length, _alias_id(b.buffer_id))
                     for b in sorted_bufs)
    sorted_res = sorted(
        getattr(d, "resources", None) or (),
        key=lambda r: (r.length, r.offset, _opt_int_key(r.alloc_length), _opt_int_key(r.logical_length)),
    )
    res_sig = tuple(sorted(
        ((r.length, r.offset, r.alloc_length, r.logical_length, _alias_id(r.buffer_id)) for r in sorted_res),
        key=lambda t: (t[0], t[1], _opt_int_key(t[2]), _opt_int_key(t[3]), _opt_int_key(t[4])),
    ))
    fix_list = []
    for f in (getattr(d, "pointer_fixups", None) or ()):
        buf_aid = _alias_id(f.get("buffer"))
        tgt_aid = _alias_id(f.get("target"))
        fix_list.append((
            f.get("in") or "",
            -1 if f.get("index") is None else int(f["index"]),
            buf_aid,
            0 if f.get("offset") is None else int(f["offset"]),
            tgt_aid,
            0 if f.get("target_offset") is None else int(f["target_offset"]),
        ))
    fix_sig = tuple(sorted(
        fix_list,
        key=lambda t: (t[0], t[1], _opt_int_key(t[2]), t[3], _opt_int_key(t[4]), t[5]),
    ))
    return (d.kernel, code_id(d), d.dispatch_kind, tuple(d.grid), tuple(d.threads_per_threadgroup),
            tuple(sorted((k, v) for k, v in d.threadgroup_memory.items())),
            tuple((b.index, b.data, b.attribute_stride) for b in sorted(d.bytes_args, key=lambda b: b.index)),
            bufs_sig,
            tuple(sorted(d.nil_buffers)),
            # buffers reached through pointers stored in memory, and where those pointers point
            res_sig,
            fix_sig,
            # tensor extents (PyTorch storages): the same launch over a smaller tensor in the
            # same-size MTLBuffer has more slack after it
            tuple((b.index, tuple(b.extent), b.extent_src)
                  for b in sorted_bufs if b.extent),
            tuple(sorted((k, json.dumps(v, sort_keys=True)) for k, v in d.function_constants.items())),
            # the bound textures (the recorder's TEX_SIG_KEYS)
            tuple(tuple(t.get(k) for k in ("index", *TEX_SIG_KEYS)) for t in (d.extra or {}).get("textures") or ()),
            # visible function tables bound to the encoder (after apply_function_tables)
            json.dumps((d.extra or {}).get("function_tables") or [], sort_keys=True, default=str),
            bool((d.extra or {}).get("table_changed")),
            # what the recorder could not capture (a Metal 4 address no buffer has): such a
            # launch is not analysed, so no analysed launch stands for it
            tuple(sorted(w for w in (d.origin or "").split() if w.endswith("(unsupported)"))),
            # render pipeline stage functions, draw parameters & stage buffer shapes
            _render_signature(d))


def _render_signature(d: Dispatch):
    render = (d.extra or {}).get("render")
    if not isinstance(render, dict):
        return None
    fns = tuple(
        (k, (render.get(k) or {}).get("kernel"), (render.get(k) or {}).get("library_path"),
         hashlib.sha256(str((render.get(k) or {}).get("source") or "").encode()).hexdigest()[:16],
         json.dumps((render.get(k) or {}).get("compile_options") or {}, sort_keys=True, default=str),
         json.dumps((render.get(k) or {}).get("function_constants") or {}, sort_keys=True, default=str))
        for k in ("vertex_function", "fragment_function", "object_function", "mesh_function")
        if isinstance(render.get(k), dict)
    )
    stage_bufs = tuple(
        (sk, tuple(
            (b.get("index"), b.get("length"), b.get("offset"), b.get("alloc_length"))
            for b in (render.get(sk) or ()) if isinstance(b, dict)
        ))
        for sk in ("vertex_buffers", "fragment_buffers", "object_buffers", "mesh_buffers")
    )
    stage_bytes = tuple(
        (sk, tuple(sorted(
            ((b.get("index"), b.get("data"), b.get("attribute_stride"))
             for b in (render.get(sk) or ()) if isinstance(b, dict)),
            key=lambda t: (-1 if t[0] is None else int(t[0]), "" if t[1] is None else str(t[1]),
                           -1 if t[2] is None else int(t[2])),
        )))
        for sk in ("vertex_bytes", "fragment_bytes", "object_bytes", "mesh_bytes")
    )
    ib = render.get("index_buffer")
    index_buf = (ib.get("length"), ib.get("offset"), ib.get("alloc_length")) if isinstance(ib, dict) else None
    obj_tpt = tuple(render["object_tpt"]) if isinstance(render.get("object_tpt"), (list, tuple)) else None
    return (
        render.get("draw_kind"), render.get("primitive_type"),
        render.get("vertex_start"), render.get("vertex_count"),
        render.get("instance_count"), render.get("base_vertex"), render.get("base_instance"),
        render.get("index_count"), render.get("index_type"),
        obj_tpt, index_buf,
        fns, stage_bufs, stage_bytes,
        json.dumps(render.get("vertex_descriptor"), sort_keys=True, default=str),
    )


def check_launch(d: Dispatch) -> list:
    """Static checks on the launch itself (host-side contract violations).

    Metal's thread position builtins are 32-bit: a grid whose thread count in any dimension
    exceeds 2^32-1 cannot be addressed and the launch is silently truncated (observed for MLX,
    upstream PR #4717). Lean finds the axes that lose threadgroups (verdictcheck `launch`,
    lean/AIRLean/Verdict/Select.lean `gridLossAxes`); Python words them."""
    from airlean.lean import verdict
    if d.dispatch_kind not in ("threads", "threadgroups"):
        return []
    grid, tpt = [int(x) for x in d.grid], [int(x) for x in d.threads_per_threadgroup]
    got = verdict.decide("the launch check", {"op": "launch", "grid": grid, "tpt": tpt,
                                               "kind": d.dispatch_kind, "kernel": d.kernel})
    # MEASURED on M4 (docs/apple-gpu.md 6): the thread count along the axis wraps modulo
    # 2^32, so only ceil((N mod 2^32) / T) threadgroups run along it, silently
    nonce = seal_nonce()
    return [Finding(
        kind="launch-limit", tier=x["tier"], kernel=d.kernel,
        message=(f"grid has {x['threads']} threads along {x['axis']} (> 2^32-1); thread positions "
                 f"are 32-bit and the GPU wraps the thread count modulo 2^32, so only "
                 f"{x['executed']} of {x['launched']} threadgroups along {x['axis']} execute "
                 f"(measured on Apple M4, no error is raised) and the rest of the output is never "
                 f"written"),
        dispatch_origin=d.origin,
        details=dict(source="launch", rule="grid-axis-wrap", grid=grid, tpt=tpt, kind=d.dispatch_kind,
                     threadgroups_executed=x["executed"], threadgroups_launched=x["launched"],
                     **({"nonce": nonce} if nonce else {})))
        for x in got["losses"]]


def analyze_dispatch(d: Dispatch, index: AirIndex | None, prefer_index: bool = False,
                     *, telemetry: RunTelemetry | None = None, **sem_kw) -> DispatchReport:
    from airlean.errors import Unsupported
    from airlean.lean import stageb as leanstageb

    tel = telemetry if telemetry is not None else RunTelemetry()

    def _finish(r: DispatchReport, stage_status: str) -> DispatchReport:
        r.stop_reason = report_stop_reason(r)
        tel.update_check("stage_b", stage_status)
        r.telemetry = tel.to_dict()
        return r

    apple = None if apple_air() else apple_origin(d)
    if apple:
        # without --apple-air: stage A only (GPU validation), no disassembly of Apple code
        rep = DispatchReport(dispatch=d, ll=None, how=APPLE_CODE)
        rep.unsupported = f"{APPLE_CODE} ({apple}): analysed only with --apple-air"
        return _finish(rep, "not_run")
    unsup_words = not_interpreted(d.origin, d)
    if unsup_words:
        # e.g. pipelines built with linked visible functions (Apple MPS internal kernels): their
        # behaviour depends on functions linked at pipeline creation, which the recorder and
        # the interpreter do not model. The GPU stage skips them too.
        rep0 = DispatchReport(dispatch=d, ll=None, how="not modelled")
        rep0.unsupported = "pipeline not modelled: " + " ".join(unsup_words)
        if d.dispatch_kind in ("threads", "threadgroups"):
            rep0.findings.extend(check_launch(d))
        return _finish(rep0, "not_run")
    if d.dispatch_kind not in ("threads", "threadgroups"):
        # an indirect dispatch whose arguments were not final at encode time: the grid is not
        # known, and running any other grid could invent or hide findings
        rep0 = DispatchReport(dispatch=d, ll=None, how="not modelled")
        rep0.unsupported = f"grid not known: {d.dispatch_kind} dispatch with GPU-written arguments"
        return _finish(rep0, "not_run")
    link_failed = False
    with tel.stage("locate_air"):
        ll, how = ll_for_dispatch(d, index, prefer_index)
        rep = DispatchReport(dispatch=d, ll=str(ll) if ll else None, how=how)
        rep.findings.extend(check_launch(d))
        if ll is None:
            rep.error = how
        elif needs_link(d):
            try:
                ll = link_visible(d, Path(ll))
            except Unsupported as e:
                rep.unsupported = f"linked functions: {e}"
                link_failed = True
            else:
                if (
                    str(ll) != rep.ll
                    or (d.extra or {}).get("linked_functions")
                    or (d.extra or {}).get("function_tables")
                ):
                    rep.ll, how = str(ll), "linked"     # its lines are no longer those of the source's compile
    if ll is None or link_failed:
        return _finish(rep, "not_run")
    origin_for_finding = (
        d.origin.replace("function-table(unsupported)", "function-table")
        if has_complete_function_tables(d) and "function-table(unsupported)" in (d.origin or "")
        else d.origin
    )
    ex = d.extra or {}
    table_invalidated = bool(ex.get("table_changed")) or any(
        isinstance(t, dict) and t.get("changed") for t in (ex.get("function_tables") or ())
    )

    def _finalize_finding(f: Finding) -> None:
        f.dispatch_origin = origin_for_finding
        if how == "linked":         # preview (findings.gate_preview)
            f.details = dict(f.details or {}, via="linked-pipeline")
        if (nonce := seal_nonce()):
            f.details = dict(f.details or {})
            f.details.setdefault("nonce", nonce)
        if table_invalidated and f.tier == DEFINITE:
            f.tier = SUSPECT
            f.details = dict(f.details or {}, table_changed=True)
            f.message += " [SUSPECT: visible function table changed after encoding (table-changed)]"

    try:
        from airlean.air.lint import float_cas_compare
        for f in float_cas_compare(Path(ll).read_text(), d.kernel):
            _finalize_finding(f)
            rep.findings.append(f)
    except OSError:
        pass
    from airlean.lean.exe import Mismatch
    res = None
    with tel.stage("stage_b") as st_b:
        try:
            # Lean parses what the kernel uses of the AIR (lean/AIRLean/IR/Kernel.lean): a kernel it
            # cannot parse is not analysed, with its reason
            res = leanstageb.run_dispatch(str(ll), d, **sem_kw)
        except Unsupported as e:
            rep.unsupported = f"sem: {e}"
            sr = report_stop_reason(rep)
            if is_resource_limit_stop_reason(sr):
                st_b.record_resource("limit", sr, str(e))
        except (ToolError, Mismatch):
            raise
        except MemoryError as e:
            rep.error = f"MemoryError: {e}"
            st_b.record_resource("oom", "oom", str(e))
        except TimeoutError as e:
            rep.error = f"TimeoutError: {e}"
            st_b.record_resource("timeout", "time_limit", str(e))
        except Exception as e:  # noqa: BLE001 - analysis must not crash the batch
            rep.error = f"{type(e).__name__}: {e}"
            sr = report_stop_reason(rep)
            if is_resource_limit_stop_reason(sr):
                kind = "oom" if sr == "oom" else ("timeout" if sr in ("time_limit", "solver_timeout") else "limit")
                st_b.record_resource(kind, sr, str(e))
    if res is None:
        return _finish(rep, "incomplete")
    with tel.stage("monitor"):
        if leanstageb.monitor_covers(res, d):
            leanstageb.monitor_said(res)    # the finder's run is the monitor's: no second run
        else:
            from airlean.lean import monitor as monitorlean
            monitorlean.check(str(ll), d, res, **sem_kw)   # Lean's monitor decides the DEFINITE ones
    rep.unsupported = res.unsupported
    rep.steps = res.steps
    tpg = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    rep.tgs = (len(set(res.threadgroups_run)), tpg[0] * tpg[1] * tpg[2])
    rep.time_limited = any(n.startswith(("time limit", "dispatch stopped")) for n in res.notes)
    for f in res.findings:
        _finalize_finding(f)
    rep.findings.extend(res.findings)
    if how == "compiled-captured-source" and any(f.line for f in rep.findings):
        place_in_source(rep.findings, d, ll)
    sr = report_stop_reason(rep)
    if rep.time_limited:
        tel.record_resource("timeout", "stage_b", "time_limit", "stage B time or step limit reached")
    elif is_resource_limit_stop_reason(sr):
        kind = "oom" if sr == "oom" else ("timeout" if sr in ("time_limit", "solver_timeout") else "limit")
        tel.record_resource(kind, "stage_b", sr, rep.unsupported or rep.error or "")
    if any(f.tier in (CONFIRMED, DEFINITE) for f in rep.findings):
        stage_status = "failed"
    elif rep.time_limited or rep.unsupported or rep.error or (rep.tgs[1] > 0 and rep.tgs[0] < rep.tgs[1]):
        stage_status = "incomplete"
    else:
        stage_status = "passed"
    return _finish(rep, stage_status)


def source_place(d: Dispatch, ll):
    """place(air_line) -> the source line of an AIR line of `ll`, for code compiled from the
    recorded source `d.source`: the line of that source, from the same compile with
    `-gline-tables-only`; the line of the Python file when the source came from there unchanged
    (d.extra["source_origin"], set by airlean/record/reader.py for kernels made with
    mx.fast.metal_kernel or torch.mps.compile_shader); None for a line without one. None when
    `d` has no recorded source or the mapping cannot be made."""
    from airlean.air.compile import compile_runtime_metal, source_lines, std_supported, without_line_markers
    if not d.source:
        return None
    opts = d.compile_options or {}
    std, fast, extra = compile_flags_for_options(opts)
    if std and not std_supported(std):
        std = None
    try:
        dbg = compile_runtime_metal(text=without_line_markers(d.source), std=std, fast_math=fast,
                                    defines=opts.get("preprocessorMacros") or None,
                                    extra_flags=[*extra, "-gline-tables-only"], out_dir=OUT / "cache" / "jit")
        lines = source_lines(ll, dbg)
    except (ToolError, Mismatch):
        raise
    except Exception:  # noqa: BLE001 - a finding without a source line is still a finding
        return None
    if not lines:
        return None
    o = (d.extra or {}).get("source_origin") or {}

    def place(air_line):
        n = lines.get(air_line) if air_line else None
        if not n:
            return None
        k = n - o.get("source_line", 0)
        if o and 0 <= k < o.get("lines", 0):
            return f"{o['file']}:{o['file_line'] + k}"
        return f"line {n} of the recorded source"
    return place


def place_in_source(findings: list, d: Dispatch, ll) -> None:
    """Set Finding.src of findings in code compiled from the recorded source (source_place)."""
    place = source_place(d, ll)
    for f in findings if place else ():
        src = place(f.line)
        if src:
            f.src = src


def analyze_all(dispatches: list, index: AirIndex | None, *, dedupe: bool = True,
                progress=None, prefer_index: bool = False,
                telemetry: RunTelemetry | None = None, **sem_kw) -> list:
    tel = telemetry if telemetry is not None else RunTelemetry()
    seen = set()
    reports = []
    for i, d in enumerate(dispatches):
        if dedupe:
            sig = launch_signature(d)
            if sig in seen:
                continue
            seen.add(sig)
        rep = analyze_dispatch(d, index, prefer_index, telemetry=tel, **sem_kw)
        reports.append(rep)
        if progress:
            progress(i, len(dispatches), rep)
        if i + 1 < len(dispatches):
            tel.maybe_gc()
    return reports


def record_stage_a_checks(gpu_checks: Iterable, telemetry: RunTelemetry) -> None:
    """Update `telemetry.checks["stage_a"]` from Stage A `GpuCheck` results.

    Any `GpuCheck` with `nondet_incomplete=True` or non-ok/non-validation replay status
    (`timeout`, `error`, `not-replayable`) marks `stage_a` as `"incomplete"` (unless already
    `"failed"` by a CONFIRMED/DEFINITE finding) and records a structured resource note when
    nondeterminism repeats exited early.
    """
    for chk in gpu_checks:
        findings = getattr(chk, "findings", None) or ()
        status = getattr(chk, "status", "")
        nondet_inc = bool(getattr(chk, "nondet_incomplete", False))
        nondet_why = str(getattr(chk, "nondet_reason", "") or "")
        if any(getattr(f, "tier", None) in (CONFIRMED, DEFINITE) for f in findings):
            telemetry.update_check("stage_a", "failed")
        elif nondet_inc or status in ("timeout", "error", "not-replayable"):
            telemetry.update_check("stage_a", "incomplete")
            if nondet_inc:
                low = nondet_why.lower()
                kind = "timeout" if ("deadline" in low or "timeout" in low) else "limit"
                sr = "time_limit" if kind == "timeout" else "interpreter_error"
                telemetry.record_resource(kind, "stage_a", sr, nondet_why or "nondeterminism repeats incomplete")
        elif status in ("ok", "validation", "duplicate", "duplicate-exact"):
            telemetry.update_check("stage_a", "passed")


def summarize(reports: list, *, telemetry: RunTelemetry | None = None,
              gpu_checks: Iterable | None = None) -> dict:
    counts = defaultdict(int)
    stop_reasons = defaultdict(int)
    for r in reports:
        if r.error:
            counts["error"] += 1
        elif r.unsupported:
            counts["unsupported"] += 1
        else:
            counts["analyzed"] += 1
        sr = getattr(r, "stop_reason", None)
        if not sr or (sr == "ok" and (r.error or r.unsupported or r.time_limited or r.how == APPLE_CODE)):
            sr = report_stop_reason(r)
        stop_reasons[sr] += 1
    # reports arrive in worker completion order: the merge picks the strongest tier, then the
    # smallest witness, so the result does not depend on that order
    findings = merge_findings(f for r in reports for f in r.findings)
    if telemetry is not None:
        if gpu_checks is not None:
            record_stage_a_checks(gpu_checks, telemetry)
        tel_dict = telemetry.to_dict()
        checks = dict(tel_dict["checks"])
    else:
        tel_agg = RunTelemetry(auto_gc=False)
        if gpu_checks is not None:
            record_stage_a_checks(gpu_checks, tel_agg)
        for r in reports:
            if any(f.tier in (CONFIRMED, DEFINITE) for f in r.findings):
                tel_agg.update_check("stage_b", "failed")
            elif r.time_limited or r.unsupported or r.error or (r.tgs[1] > 0 and r.tgs[0] < r.tgs[1]):
                tel_agg.update_check("stage_b", "incomplete")
            else:
                tel_agg.update_check("stage_b", "passed")
            if getattr(r, "symb_findings", None):
                if any(f.tier in (CONFIRMED, DEFINITE) for f in r.symb_findings):
                    tel_agg.update_check("stage_c", "failed")
                else:
                    tel_agg.update_check("stage_c", "passed")
            elif getattr(r, "symb_error", None):
                tel_agg.update_check("stage_c", "incomplete")
        tel_dict = tel_agg.to_dict()
        checks = dict(tel_dict["checks"])
    return {"counts": dict(counts),
            "findings": findings,
            "by_tier": {t: [f for f in findings if f.tier == t] for t in (CONFIRMED, DEFINITE, SUSPECT)},
            "stop_reasons": dict(stop_reasons),
            "checks": checks,
            "telemetry": tel_dict}
