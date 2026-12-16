"""End-to-end pipeline: recorded dispatches -> AIR -> interpreter/sanitizer -> GPU confirmation.

    record  (airlean.record)  : run a workload, capture every compute dispatch (Dispatch JSONL)
    locate  (this module)       : find the textual AIR of each dispatched kernel
                                  - AOT kernels (MLX mlx.metallib): index of .ll files compiled from
                                    the library's sources at the installed version
                                  - runtime-compiled kernels (Dispatch.source): compile the captured
                                    source with the captured options
    analyze (airlean.leanstageb): run the dispatch in the Lean finder with UB checks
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
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Optional

from .dispatch import CONFIRMED, DEFINITE, SUSPECT, Dispatch, Finding, not_interpreted
from .errors import ToolError
from .findings import merge_findings
from .paths import OUT

_DEFINE_RE = re.compile(rb"^define [^@]*@([A-Za-z0-9_.$\-]+)\(", re.M)


# --------------------------------------------------------------------------- AIR location

class AirIndex:
    """Maps kernel (function) names to the .ll file that defines them."""

    def __init__(self, ll_dirs: Iterable[Path]):
        self.map: dict[str, Path] = {}
        self.built_for: dict[Path, Optional[str]] = {}   # directory -> index_library()
        for d in ll_dirs:
            lib = index_library(Path(d))
            d = Path(d).resolve()
            self.built_for[d] = lib
            cache = d / "index.json"
            files = sorted(d.glob("*.ll"))
            sig = hashlib.sha1("".join(f"{f.name}:{f.stat().st_size}:{f.stat().st_mtime_ns}"
                                       for f in files).encode()).hexdigest()
            if cache.exists():
                c = json.loads(cache.read_text())
                if c.get("sig") == sig:
                    self.map.update({k: Path(v) for k, v in c["map"].items()})
                    continue
            m: dict[str, str] = {}
            for f in files:
                data = f.read_bytes()
                for name in _DEFINE_RE.findall(data):
                    m.setdefault(name.decode(), str(f))
            cache.write_text(json.dumps({"sig": sig, "map": m}))
            self.map.update({k: Path(v) for k, v in m.items()})

    def find(self, kernel: str) -> Optional[Path]:
        return self.map.get(kernel)


def index_library(ll_dir: Path) -> Optional[str]:
    """The library an AIR index was built for, "mlx 0.32.4", from the layout `airlean setup
    --mlx-air` writes (<root>/mlx-<version>/ll); None for any other directory."""
    name, sep, version = ll_dir.parent.name.partition("-")
    return f"{name} {version}" if ll_dir.name == "ll" and sep and version else None


def library_version(path: str) -> Optional[str]:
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


def compile_flags_for_options(opts: dict) -> tuple[Optional[str], bool, list]:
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
        if isinstance(raw, int) and raw > 0xffff:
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
    if isinstance(mode, int) and mode in _MATH_MODES:
        fast = mode == 2
        extra.append(f"-fmetal-math-mode={_MATH_MODES[mode]}")
    else:
        fast = bool(opts.get("fastMathEnabled", False))
    fp = opts.get("mathFloatingPointFunctions")
    if isinstance(fp, int) and fp in _FP32_FUNCS:
        extra.append(f"-fmetal-math-fp32-functions={_FP32_FUNCS[fp]}")
    return std, fast, extra


# --------------------------------------------------------------------------- Apple code (D4)

APPLE_AIR_ENV = "AIRLEAN_APPLE_AIR"   # "1": --apple-air (read by every stage and spawned worker)
APPLE_CODE = "Apple code"             # DispatchReport.how of an Apple dispatch left unanalysed


def apple_air() -> bool:
    """--apple-air was given: Apple code is disassembled and analysed. An
    environment variable, so that spawned interpreter workers and every stage that locates AIR
    (hazard, symbolic, diffexec) see it."""
    return os.environ.get(APPLE_AIR_ENV) == "1"


def _under_system(v) -> Optional[str]:
    for p in [v] if isinstance(v, str) else (v or ()):
        if isinstance(p, str) and p.startswith("/System/"):
            return p
    return None


def apple_origin(d: Dispatch) -> Optional[str]:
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
    seq_b, the first found; None if there is none."""
    det = f.details or {}
    seqs = [det.get(s) for s in ("seq", "seq_a", "seq_b")]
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
    from .findings import cap_strong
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
        if d.origin.startswith("airlean kernel "):        # airlean.kernel.build_dispatch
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
    launched it (d.extra["python"], airlean/recording.py), when the recording has one."""
    for f in findings:
        d = of_finding(f, dispatches)
        if d is not None:
            f.details = dict(f.details or {}, owner=owner(d))
            if (d.extra or {}).get("python"):
                f.details["python"] = d.extra["python"]


def missing_tool(e: Exception) -> Optional[str]:
    """The toolchain command (`xcrun` or `xcrun metal`, ...) that could not be run, when that is
    why the toolchain wrapper (airlean.air.compile) raised `e`; None for a failed compile."""
    from .air.compile import CompileError
    if not isinstance(e, CompileError):
        return None
    if isinstance(e.__cause__, FileNotFoundError):
        return "xcrun"
    cmd, err = getattr(e, "cmd", None) or [], getattr(e, "stderr", "") or ""
    if len(cmd) > 3 and cmd[0] == "xcrun" and ("unable to find utility" in err
                                               or "missing Metal Toolchain" in err):
        return f"xcrun {cmd[3]}"
    return None


def ll_for_dispatch(d: Dispatch, index: Optional[AirIndex],
                    prefer_index: bool = False) -> tuple[Optional[Path], str]:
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
        from .air.compile import compile_metal, std_supported
        opts = d.compile_options or {}
        std, fast, extra = compile_flags_for_options(opts)
        if std and not std_supported(std):
            std = None
        defines = opts.get("preprocessorMacros") or None
        try:
            return compile_metal(text=d.source, std=std, fast_math=fast, defines=defines,
                                 extra_flags=extra,
                                 out_dir=OUT / "cache" / "jit"), "compiled-captured-source"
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
            from .air.compile import ll_from_metallib
            return ll_from_metallib(d.library_path, d.kernel,
                                    out_dir=OUT / "cache" / "metallib_ll"), "shipped-metallib"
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
    ll: Optional[str]
    how: str
    findings: list = field(default_factory=list)
    unsupported: Optional[str] = None
    error: Optional[str] = None
    steps: int = 0
    tgs: tuple = (0, 0)             # (threadgroups the interpreter ran, threadgroups in the grid)
    time_limited: bool = False      # the time limit or a thread's step budget stopped the run
                                    # before every threadgroup


def code_id(d: Dispatch) -> str:
    """Identity of the code a dispatch runs: JIT compilers reuse kernel names for different
    sources (torch.compile emits `generated_kernel_0` for every graph). A pipeline with linked
    functions runs them too: the same kernel linked with other functions is other code."""
    cid = ("src:" + hashlib.sha1(d.source.encode()).hexdigest()[:16] if d.source
           else f"lib:{d.library_path or ''}")
    ex = d.extra or {}
    if ex.get("linked_functions"):
        spec = json.dumps([ex["linked_functions"], ex.get("linked_groups")], sort_keys=True)
        cid += "+linked:" + hashlib.sha1(spec.encode()).hexdigest()[:16]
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
    return (d.kernel, code_id(d), d.dispatch_kind, tuple(d.grid), tuple(d.threads_per_threadgroup),
            tuple(sorted((k, v) for k, v in d.threadgroup_memory.items())),
            tuple((b.index, b.data) for b in sorted(d.bytes_args, key=lambda b: b.index)),
            tuple((b.index, b.length, b.offset) for b in sorted(d.buffers, key=lambda b: b.index)),
            tuple(sorted(d.nil_buffers)),
            # buffers reached through pointers stored in memory, and where those pointers point
            tuple(sorted({(r.length, r.offset) for r in (getattr(d, "resources", None) or ())})),
            tuple(sorted((f.get("in"), f.get("index"), f.get("offset"), f.get("target_offset"))
                         for f in (getattr(d, "pointer_fixups", None) or ()))),
            # tensor extents (PyTorch storages): the same launch over a smaller tensor in the
            # same-size MTLBuffer has more slack after it
            tuple((b.index, tuple(b.extent), b.extent_src)
                  for b in sorted(d.buffers, key=lambda b: b.index) if b.extent),
            tuple(sorted((k, json.dumps(v, sort_keys=True)) for k, v in d.function_constants.items())),
            # the bound textures (the recorder's TEX_SIG_KEYS)
            tuple(tuple(t.get(k) for k in ("index", *TEX_SIG_KEYS)) for t in (d.extra or {}).get("textures") or ()),
            # what the recorder could not capture (a Metal 4 address no buffer has): such a
            # launch is not analysed, so no analysed launch stands for it
            tuple(sorted(w for w in (d.origin or "").split() if w.endswith("(unsupported)"))))


def check_launch(d: Dispatch) -> list:
    """Static checks on the launch itself (host-side contract violations).

    Metal's thread position builtins are 32-bit: a grid whose thread count in any dimension
    exceeds 2^32-1 cannot be addressed and the launch is silently truncated (observed for MLX,
    upstream PR #4717). Lean finds the axes that lose threadgroups (verdictcheck `launch`,
    lean/AIRLean/Verdict/Select.lean `gridLossAxes`); Python words them."""
    from . import verdict
    grid, tpt = [int(x) for x in d.grid], [int(x) for x in d.threads_per_threadgroup]
    got = verdict.decide("the launch check", {"op": "launch", "grid": grid, "tpt": tpt,
                                               "kind": d.dispatch_kind, "kernel": d.kernel})
    # MEASURED on M4 (docs/apple-gpu.md 6, C7): the thread count along the axis wraps modulo
    # 2^32, so only ceil((N mod 2^32) / T) threadgroups run along it, silently
    return [Finding(
        kind="launch-limit", tier=x["tier"], kernel=d.kernel,
        message=(f"grid has {x['threads']} threads along {x['axis']} (> 2^32-1); thread positions "
                 f"are 32-bit and the GPU wraps the thread count modulo 2^32, so only "
                 f"{x['executed']} of {x['launched']} threadgroups along {x['axis']} execute "
                 f"(measured on Apple M4, no error is raised) and the rest of the output is never "
                 f"written"),
        dispatch_origin=d.origin,
        details=dict(source="launch", rule="grid-axis-wrap", grid=grid, tpt=tpt, kind=d.dispatch_kind,
                     threadgroups_executed=x["executed"], threadgroups_launched=x["launched"]))
        for x in got["losses"]]


# a function the kernel calls but does not define: `declare ... @NAME(...) ... section
# "air.externally_defined"`; a linked function's declaration is named "<function>.<marker>"
_EXTERNAL = re.compile(r'^declare [^@\n]*@(")?((?(1)[^"]+|[^(\s]+))(?(1)")\(.*section "air\.externally_defined"', re.M)


_DEFINED = re.compile(r"^define [^@\n]*@([\w.$]+)\(", re.M)


def _same_library(d: Dispatch, e: dict) -> bool:
    """Linked function entry `e` comes from the library of dispatch d's kernel."""
    if e.get("source") is not None:
        return e["source"] == d.source and (e.get("compile_options") or {}) == (d.compile_options or {})
    return bool(e.get("library_path")) and e.get("library_path") == d.library_path


def link_visible(d: Dispatch, ll: Path) -> Path:
    """The kernel's AIR `ll` joined with the linked functions it calls:
    each external declaration `@X.<marker>` is bound to the definition of X from the AIR of X's
    recorded library (d.extra["linked_functions"]), joined by metal-link, or to the module's own
    definition of X when X is linked from the kernel's own library. A declaration of a function
    the pipeline does not link (one another kernel of the library calls) stays: the interpreter
    stops if the kernel calls it. Functions of Apple's libraries are disassembled only with
    --apple-air. Raises Unsupported when a linked function comes from a stitched or
    DAG library, is specialised under another name or has function constants (the interpreter
    specialises the kernel's own constants only), or when the module defines X and the pipeline
    links an X from another library.

    Calls through the recorded visible function tables (d.extra["function_tables"]) become
    direct calls of the linked functions their entries name (`devirtualize`), and calls of
    functions the module only declares are bound to their definitions in the recorded dynamic
    libraries (`dynamic_libraries`), as linked functions are."""
    from .errors import Unsupported
    from .air.compile import CompileError, _run, ll_from_metallib
    text = ll.read_text()
    refs = {}                           # declared symbol -> linked function name
    for quoted, sym in _EXTERNAL.findall(text):
        if quoted:
            raise Unsupported("a linked function with a quoted name")
        if "." in sym:                  # other externals (tensor operations) are left to the interpreter
            refs[sym] = sym.partition(".")[0]
    entries = {e.get("name"): e for e in (d.extra or {}).get("linked_functions") or ()}
    refs = {sym: n for sym, n in refs.items() if n in entries}
    called = {}
    if (d.extra or {}).get("function_tables"):
        text, called = devirtualize(text, d.kernel, d.extra["function_tables"])
        for n in called:
            if n not in entries:
                raise Unsupported(f"function table entry {n} is not a linked function of the pipeline")
    names = sorted(set(refs.values()) | set(called))
    own = set(_DEFINED.findall(text))
    parts = []
    for n in names:
        e = entries[n]
        if e.get("library_origin") in ("stitched", "dag") or e.get("stitched") or "dag_functions" in e:
            raise Unsupported(f"{n} comes from a {e.get('library_origin') or 'stitched'} library")
        if e.get("function"):
            raise Unsupported(f"{n} specialises {e['function']} under another name")
        if e.get("function_constants"):
            raise Unsupported(f"{n} is specialised with function constants")
        if n in own:
            if not _same_library(d, e):
                raise Unsupported(f"{n} is defined in the kernel's library and linked from another")
            continue
        try:
            p = _library_ll(e, n, ll_from_metallib)
        except (CompileError, KeyError) as ex:
            raise Unsupported(f"the AIR of {n}: {ex}") from None
        if "!air.function_constants" in Path(p).read_text():
            raise Unsupported(f"the library of {n} has function constants")
        parts.append(p)
    parts += _dylib_parts(d, text, parts)
    if not names and not parts:
        return ll
    out_dir = OUT / "cache" / "linked"
    out_dir.mkdir(parents=True, exist_ok=True)
    for sym, n in refs.items():
        if n in own:                    # the reference's declaration would redefine n
            text = re.sub(rf"^declare [^@\n]*@{re.escape(sym)}\(.*\n", "", text, flags=re.M)
        text = re.sub(rf"@{re.escape(sym)}(?![\w.$])", f"@{n}", text)
    key = hashlib.sha1("\0".join([text, *(str(p) for p in parts)]).encode()).hexdigest()[:20]
    out = out_dir / f"{key}.ll"
    if out.exists():
        return out
    src, tmp = (out_dir / f"{key}.{os.getpid()}.{x}.ll" for x in ("in", "out"))
    src.write_text(text)
    try:
        if parts:
            _run("metal-link", ["-S", str(src), "--only-needed", *map(str, parts), "-o", str(tmp)],
                 reads=[Path(p).parent for p in parts] + [out_dir], writes=[out_dir])
        else:
            os.replace(src, tmp)
        _check_called(tmp.read_text(), called)
        os.replace(tmp, out)        # whole, for parallel workers
    except CompileError as ex:
        raise Unsupported(f"metal-link: {(ex.stderr or str(ex)).strip()[:200]}") from None
    finally:
        src.unlink(missing_ok=True)
        tmp.unlink(missing_ok=True)
    return out


def _library_ll(e: dict, n: str, ll_from_metallib) -> Path:
    """The AIR of function `n` of the recorded library `e` (a linked function's or a dynamic
    library's provenance): its source compiled with its options, or the function taken from
    its metallib file. Unsupported when neither is there; CompileError, KeyError."""
    from .errors import Unsupported
    from .air.compile import compile_metal, std_supported
    path = e.get("library_path")
    if e.get("source"):
        opts = e.get("compile_options") or {}
        std, fast, extra = compile_flags_for_options(opts)
        if std and not std_supported(std):
            std = None
        return compile_metal(text=e["source"], std=std, fast_math=fast,
                             defines=opts.get("preprocessorMacros") or None, extra_flags=extra,
                             out_dir=OUT / "cache" / "jit")
    if isinstance(path, str) and path.endswith(".metallib") and Path(path).exists():
        if _under_system(path) and not apple_air():
            raise Unsupported(f"{n} is Apple code: linked only with --apple-air")
        if e.get("library_origin") == "newDynamicLibraryWithURL":
            path = _dylib_metallib(path)
        return ll_from_metallib(path, n, out_dir=OUT / "cache" / "metallib_ll")
    raise Unsupported(f"the library of {n} was not recorded or is gone")


def _dylib_metallib(path: str) -> Path:
    """The metallib inside a serialized MTLDynamicLibrary file (a fat binary, magic 0xcbfebabe,
    whose slices are the metallib and the GPU's machine code), written once to out/cache/dylib. Unsupported
    when there is none, or with --untrusted (only the recording's libs/ folder may be read)."""
    import struct
    from . import sandbox
    from .errors import Unsupported
    if sandbox.untrusted():
        raise Unsupported("a dynamic library file is read only without --untrusted")
    data = Path(path).read_bytes()
    if data[:4] == b"MTLB":
        return Path(path)
    if data[:4] not in (b"\xca\xfe\xba\xbe", b"\xcb\xfe\xba\xbe"):     # big-endian fat headers
        raise Unsupported(f"{path} is not a dynamic library file")
    for k in range(struct.unpack(">I", data[4:8])[0]):
        _ct, _cs, off, size, _al = struct.unpack(">5I", data[8 + 20 * k:28 + 20 * k])
        if data[off:off + 4] == b"MTLB":
            out = OUT / "cache" / "dylib" / f"{hashlib.sha256(data).hexdigest()[:24]}.metallib"
            if not out.exists():
                out.parent.mkdir(parents=True, exist_ok=True)
                tmp = out.with_suffix(f".{os.getpid()}.tmp")
                tmp.write_bytes(data[off:off + size])
                os.replace(tmp, out)
            return out
    raise Unsupported(f"{path} holds no metallib")


# a function the module declares and no library of the kernel's defines: `declare ... @NAME(`
_DECLARED = re.compile(r"^declare [^@\n]*@([\w.$]+)\(", re.M)


def dynamic_libraries(d: Dispatch) -> list:
    """The recorded dynamic libraries the kernel's code may call (MTLCompileOptions.libraries of
    the kernel's library, and theirs, then the pipeline's preloadedLibraries), each once."""
    out, todo = [], [*((d.compile_options or {}).get("libraries") or ()),
                     *((d.extra or {}).get("preloaded_libraries") or ())]
    seen = set()
    while todo:
        lib = todo.pop(0)
        if not isinstance(lib, dict):
            continue
        key = json.dumps(lib, sort_keys=True)
        if key in seen:
            continue
        seen.add(key)
        out.append(lib)
        todo += (lib.get("compile_options") or {}).get("libraries") or ()
    return out


def _dylib_parts(d: Dispatch, text: str, linked: list) -> list:
    """The AIR files of the dynamic libraries that define the functions the module `text` (and
    the `linked` AIR files) declare but do not define, transitively. A function two of them
    define, or a library the recording does not describe, is Unsupported; a function none of
    them defines stays declared (the interpreter stops at its call)."""
    from .errors import Unsupported
    from .air.compile import CompileError, ll_from_metallib

    def needed(t: str) -> set:
        return set(_DECLARED.findall(t)) - set(_DEFINED.findall(t))

    libs = dynamic_libraries(d)
    want = {n for t in [text, *(Path(p).read_text() for p in linked)] for n in needed(t)
            if not n.startswith(("air.", "llvm.", "airlean."))}
    if not libs or not want:
        return []
    if any(lib.get("unknown") for lib in libs):
        raise Unsupported("a dynamic library the recorder could not describe")
    lls = {}                            # (library number, function) -> (AIR file, its text)
    for k, lib in enumerate(libs):
        if lib.get("source"):           # the whole library
            try:
                p = _library_ll(lib, lib.get("install_name") or "a dynamic library", ll_from_metallib)
            except CompileError as ex:
                raise Unsupported(f"the AIR of dynamic library {lib.get('install_name')}: {ex}") from None
            lls[k, None] = (p, p.read_text())
    parts, done = [], set()
    while want - done:
        n = min(want - done)
        done.add(n)
        for k, lib in enumerate(libs):
            if (k, None) not in lls:    # a dynamic library loaded from its file: function by function
                try:
                    p = _library_ll(lib, n, ll_from_metallib)
                    lls[k, n] = (p, p.read_text())
                except (CompileError, KeyError, Unsupported):
                    pass
        hits = [key for key, (_p, t) in lls.items() if key[1] in (None, n)
                and re.search(rf"^define [^@\n]*@{re.escape(n)}\(", t, re.M)]
        if len(hits) > 1:
            raise Unsupported(f"{n} is defined in more than one dynamic library")
        if hits and lls[hits[0]][0] not in parts:
            parts.append(lls[hits[0]][0])
            want |= {m for m in needed(lls[hits[0]][1]) if not m.startswith(("air.", "llvm."))}
    return parts


def devirtualize(text: str, kernel: str, tables: list) -> tuple:
    """(text, callees): the module `text` with the kernel's calls through the visible function
    tables `tables` (the dispatch's `function_tables`: {index, size, entries}) made a switch of
    direct calls, and {function name: (return type, [parameter types])} of the functions it now
    calls. Lean rewrites (verdictcheck `devirtualize`, lean/AIRLean/IR/Devirt.lean); Unsupported
    with its reason when it cannot (a recorded entry that is not a function name, a function
    called with two types, a call with no entry set)."""
    from . import verdict
    from .errors import Unsupported
    a = verdict.decide("the calls through visible function tables",
                       {"op": "devirtualize", "text": text, "kernel": kernel, "tables": tables})
    if a.get("unsupported"):
        raise Unsupported(a["unsupported"])
    return a["text"], {n: (ret, ps) for n, ret, ps in a["called"]}


def _check_called(text: str, called: dict) -> None:
    """Unsupported unless each function a function table call now calls (name -> (return type,
    parameter types)) is defined in `text` with that type (verdictcheck `devirt_check`)."""
    from . import verdict
    from .errors import Unsupported
    a = verdict.decide("the calls through visible function tables", {
        "op": "devirt_check", "text": text, "called": [[n, ret, ps] for n, (ret, ps) in called.items()]})
    if a.get("unsupported"):
        raise Unsupported(a["unsupported"])


def analyze_dispatch(d: Dispatch, index: Optional[AirIndex], prefer_index: bool = False,
                     **sem_kw) -> DispatchReport:
    from .errors import Unsupported
    from . import leanstageb

    apple = None if apple_air() else apple_origin(d)
    if apple:
        # without --apple-air: stage A only (GPU validation), no disassembly of Apple code
        rep = DispatchReport(dispatch=d, ll=None, how=APPLE_CODE)
        rep.unsupported = f"{APPLE_CODE} ({apple}): analysed only with --apple-air"
        return rep
    if not_interpreted(d.origin):
        # e.g. pipelines built with linked visible functions (Apple MPS internal kernels): their
        # behaviour depends on functions linked at pipeline creation, which the recorder and
        # the interpreter do not model. The GPU stage skips them too.
        rep0 = DispatchReport(dispatch=d, ll=None, how="not modelled")
        rep0.unsupported = "pipeline not modelled: " + " ".join(not_interpreted(d.origin))
        rep0.findings.extend(check_launch(d))
        return rep0
    if d.dispatch_kind not in ("threads", "threadgroups"):
        # an indirect dispatch whose arguments were not final at encode time: the grid is not
        # known, and running any other grid could invent or hide findings
        rep0 = DispatchReport(dispatch=d, ll=None, how="not modelled")
        rep0.unsupported = f"grid not known: {d.dispatch_kind} dispatch with GPU-written arguments"
        return rep0
    ll, how = ll_for_dispatch(d, index, prefer_index)
    rep = DispatchReport(dispatch=d, ll=str(ll) if ll else None, how=how)
    rep.findings.extend(check_launch(d))
    if ll is None:
        rep.error = how
        return rep
    try:
        from .air.lint import float_cas_compare
        for f in float_cas_compare(Path(ll).read_text(), d.kernel):
            f.dispatch_origin = d.origin
            rep.findings.append(f)
    except OSError:
        pass
    if (d.extra or {}).get("linked_functions") or dynamic_libraries(d):
        try:
            ll = link_visible(d, Path(ll))
        except Unsupported as e:
            rep.unsupported = f"linked functions: {e}"
            return rep
        if str(ll) != rep.ll or (d.extra or {}).get("linked_functions"):
            rep.ll, how = str(ll), "linked"     # its lines are no longer those of the source's compile
    try:
        # Lean parses what the kernel uses of the AIR (lean/AIRLean/IR/Kernel.lean): a kernel it
        # cannot parse is not analysed, with its reason
        res = leanstageb.run_dispatch(str(ll), d, **sem_kw)
    except Unsupported as e:
        rep.unsupported = f"sem: {e}"
        return rep
    except Exception as e:  # noqa: BLE001 - analysis must not crash the batch
        rep.error = f"{type(e).__name__}: {e}"
        return rep
    if leanstageb.monitor_covers(res, d):
        leanstageb.monitor_said(res)    # the finder's run is the monitor's: no second run
    else:
        from . import monitorlean
        monitorlean.check(str(ll), d, res, **sem_kw)   # Lean's monitor decides the DEFINITE ones
    rep.unsupported = res.unsupported
    rep.steps = res.steps
    tpg = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    rep.tgs = (len(set(res.threadgroups_run)), tpg[0] * tpg[1] * tpg[2])
    rep.time_limited = any(n.startswith(("time limit", "dispatch stopped")) for n in res.notes)
    for f in res.findings:
        f.dispatch_origin = d.origin
        if how == "linked":         # preview (findings.gate_preview)
            f.details = dict(f.details or {}, via="linked-pipeline")
    rep.findings.extend(res.findings)
    if how == "compiled-captured-source" and any(f.line for f in rep.findings):
        place_in_source(rep.findings, d, ll)
    return rep


def source_place(d: Dispatch, ll):
    """place(air_line) -> the source line of an AIR line of `ll`, for code compiled from the
    recorded source `d.source`: the line of that source, from the same compile with
    `-gline-tables-only`; the line of the Python file when the source came from there unchanged
    (d.extra["source_origin"], set by airlean/recording.py for kernels made with
    mx.fast.metal_kernel or torch.mps.compile_shader); None for a line without one. None when
    `d` has no recorded source or the mapping cannot be made."""
    from .air.compile import compile_metal, source_lines, std_supported, without_line_markers
    if not d.source:
        return None
    opts = d.compile_options or {}
    std, fast, extra = compile_flags_for_options(opts)
    if std and not std_supported(std):
        std = None
    try:
        dbg = compile_metal(text=without_line_markers(d.source), std=std, fast_math=fast,
                            defines=opts.get("preprocessorMacros") or None,
                            extra_flags=[*extra, "-gline-tables-only"], out_dir=OUT / "cache" / "jit")
        lines = source_lines(ll, dbg)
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


def analyze_all(dispatches: list, index: Optional[AirIndex], *, dedupe: bool = True,
                progress=None, prefer_index: bool = False, **sem_kw) -> list:
    seen = set()
    reports = []
    for i, d in enumerate(dispatches):
        if dedupe:
            sig = launch_signature(d)
            if sig in seen:
                continue
            seen.add(sig)
        reports.append(analyze_dispatch(d, index, prefer_index, **sem_kw))
        if progress:
            progress(i, len(dispatches), reports[-1])
    return reports


def summarize(reports: list) -> dict:
    counts = defaultdict(int)
    for r in reports:
        if r.error:
            counts["error"] += 1
        elif r.unsupported:
            counts["unsupported"] += 1
        else:
            counts["analyzed"] += 1
    # reports arrive in worker completion order: the merge picks the strongest tier, then the
    # smallest witness, so the result does not depend on that order
    findings = merge_findings(f for r in reports for f in r.findings)
    return {"counts": dict(counts),
            "findings": findings,
            "by_tier": {t: [f for f in findings if f.tier == t] for t in (CONFIRMED, DEFINITE, SUSPECT)}}
