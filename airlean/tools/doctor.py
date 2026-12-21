"""`airlean doctor`: can AIRLean run on this machine, and can its results be trusted here?

Each check prints ok, warn or fail and, unless ok, one line of what to do. Exit 0 when no check
failed, 4 when one did. The checks: the Metal toolchain tools the stages run, the GPU and its
family, whether this GPU family and macOS version are a build AIRLean was tested on, the
recorder build, which Lean executables decide (airlean.lean.exe), and with --probes the per-run
canaries (airlean/gpu/canary.py).
"""
from __future__ import annotations

import functools
import platform
import subprocess
from dataclasses import dataclass

from airlean.errors import OK as EXIT_OK
from airlean.errors import TOOL
from airlean.hw.registry import MEASURED_RULES, profile_for, tested_builds

OK, WARN, FAIL = "ok", "warn", "fail"

# The builds (GPU family, macOS major.minor, OS build, chip) with committed hardware profiles
# under `airlean/hw/profiles/*.json` (synced into `lean/AIRLean/Verdict/HwProfiles.lean` and
# `docs/compat.md` by `scripts/sync_hw_profiles.py`).
TESTED = tested_builds()

TOOLS = ("metal", "metal-as", "metal-opt", "metallib")    # what airlean.air.compile runs

INSTALL_TOOLCHAIN = "install Xcode, then run `xcodebuild -downloadComponent MetalToolchain`"


@dataclass
class Check:
    status: str         # OK, WARN or FAIL
    what: str
    detail: str = ""
    fix: str = ""       # one line of what to do (not for OK)

    def lines(self) -> list:
        out = [f"{self.status:<4}  {self.what}" + (f": {self.detail}" if self.detail else "")]
        return out + ([f"      fix: {self.fix}"] if self.fix and self.status != OK else [])


def _last_line(text: str) -> str:
    lines = [x.strip() for x in (text or "").splitlines() if x.strip()]
    return lines[-1][:300] if lines else ""


def _xcrun(*args) -> subprocess.CompletedProcess:
    return subprocess.run(["xcrun", "-sdk", "macosx", *args], capture_output=True, text=True,
                          timeout=120)


def toolchain() -> Check:
    what = "Metal toolchain"
    try:
        missing = [t for t in TOOLS if _xcrun("--find", t).returncode != 0]
        r = None if missing else _xcrun("metal", "--version")
    except (OSError, subprocess.SubprocessError) as e:
        return Check(FAIL, what, f"cannot run xcrun ({e})", INSTALL_TOOLCHAIN)
    if missing:
        return Check(FAIL, what, f"not found: {', '.join(missing)}", INSTALL_TOOLCHAIN)
    if r.returncode != 0:
        return Check(FAIL, what, f"`metal --version` failed: {_last_line(r.stderr or r.stdout)}",
                     INSTALL_TOOLCHAIN)
    lines = (r.stdout.strip() or r.stderr.strip()).splitlines()
    return Check(OK, what, lines[0].strip() if lines else "")


@functools.lru_cache(maxsize=1)
def device() -> tuple:
    """(name, family) of the default Metal device; family is the highest AppleN it supports,
    None for a GPU that is not Apple's. Raises RuntimeError when there is no device."""
    try:
        import Metal
        dev = Metal.MTLCreateSystemDefaultDevice()
    except Exception as e:  # noqa: BLE001 - PyObjC missing or broken
        raise RuntimeError(f"PyObjC's Metal bindings do not load ({type(e).__name__}: {e})") from e
    if dev is None:
        raise RuntimeError("MTLCreateSystemDefaultDevice() returned no device")
    fams = [n for n in range(1, 16) if hasattr(Metal, f"MTLGPUFamilyApple{n}")
            and dev.supportsFamily_(getattr(Metal, f"MTLGPUFamilyApple{n}"))]
    return str(dev.name()), (f"Apple{max(fams)}" if fams else None)


def gpu() -> Check:
    what = "GPU"
    try:
        name, family = device()
    except RuntimeError as e:
        return Check(FAIL, what, str(e), "run on a Mac with an Apple silicon GPU, with PyObjC "
                                         "installed (pip install pyobjc-framework-Metal)")
    if family is None:
        return Check(FAIL, what, f"{name} is not an Apple GPU family",
                     "run on a Mac with an Apple silicon GPU: AIRLean models only those")
    return Check(OK, what, f"{name}, GPU family {family}")


def macos() -> str:
    return ".".join(platform.mac_ver()[0].split(".")[:2])


@functools.lru_cache(maxsize=1)
def macos_build() -> str:
    """macOS build string (e.g. '26B123'), or '' when unavailable."""
    for cmd in (["sysctl", "-n", "kern.osversion"], ["sw_vers", "-buildVersion"]):
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=10)
            if r.returncode == 0 and r.stdout.strip():
                return r.stdout.strip()
        except (OSError, subprocess.SubprocessError):
            continue
    return ""


@functools.lru_cache(maxsize=1)
def _ctypes_device() -> tuple[str, str | None] | None:
    """Query the default Metal device via ctypes when PyObjC is not installed (e.g. target venvs)."""
    if platform.system() != "Darwin":
        return None
    try:
        import ctypes
        objc = ctypes.CDLL("/usr/lib/libobjc.A.dylib")
        metal = ctypes.CDLL("/System/Library/Frameworks/Metal.framework/Metal")
        objc.sel_registerName.argtypes = [ctypes.c_char_p]
        objc.sel_registerName.restype = ctypes.c_void_p
        metal.MTLCreateSystemDefaultDevice.restype = ctypes.c_void_p
        dev = metal.MTLCreateSystemDefaultDevice()
        if not dev:
            return None
        try:
            msg_id = ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p)(("objc_msgSend", objc))
            msg_cstr = ctypes.CFUNCTYPE(ctypes.c_char_p, ctypes.c_void_p, ctypes.c_void_p)(("objc_msgSend", objc))
            msg_bool_i = ctypes.CFUNCTYPE(
                ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_long
            )(("objc_msgSend", objc))
            nsname = msg_id(dev, objc.sel_registerName(b"name"))
            raw = msg_cstr(nsname, objc.sel_registerName(b"UTF8String")) if nsname else None
            name = raw.decode("utf-8", errors="replace") if raw else ""
            sel_sf = objc.sel_registerName(b"supportsFamily:")
            # MTLGPUFamilyApple1 = 1001 .. MTLGPUFamilyApple15 = 1015
            fams = [n for n in range(1, 16) if msg_bool_i(dev, sel_sf, 1000 + n)]
            return name, (f"Apple{max(fams)}" if fams else None)
        finally:
            msg_void = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p)(("objc_msgSend", objc))
            msg_void(dev, objc.sel_registerName(b"release"))
    except Exception:  # noqa: BLE001
        return None


def _host_device() -> tuple[str, str | None]:
    """(name, family) via PyObjC Metal if available, falling back to ctypes Metal."""
    try:
        return device()
    except RuntimeError:
        fb = _ctypes_device()
        if fb is not None:
            return fb
        raise


def current_build() -> tuple[str, str, str, str]:
    """(GPU family, macOS major.minor, OS build, chip) of this machine."""
    try:
        name, family = _host_device()
    except RuntimeError:
        name, family = "", None
    return (family or "", macos(), macos_build(), name or "")


def _fmt_build(family: str | None, mac: str, build: str, chip: str) -> str:
    hw = f"{family} ({chip})" if (family and chip) else (family or chip or "unknown GPU")
    os_part = f"macOS {mac or 'unknown'}" + (f" ({build})" if build else "")
    return f"{hw} on {os_part}"


def tested_build() -> Check:
    what = "tested build"
    try:
        name, family = _host_device()
    except RuntimeError:
        name, family = "unknown GPU", None
    mac, bld = macos(), macos_build()
    here = _fmt_build(family, mac, bld, name)
    if (family, mac, bld, name) in TESTED:
        prof = profile_for(family or "", mac, bld, name)
        if prof is not None and not prof.is_full:
            return Check(
                OK, what,
                f"{here} (partial profile: {len(prof.verified_rules)}/{len(MEASURED_RULES)} measured rules)",
            )
        return Check(OK, what, here)
    tested = ", ".join(_fmt_build(f, v, b, c) for f, v, b, c in sorted(TESTED))
    return Check(WARN, what, f"{here} is not a build AIRLean was tested on ({tested})",
                 "run `airlean doctor --probes`; if a probe fails, do not trust the results "
                 "on this build")


def untested_warning() -> str | None:
    """`check`'s one line on a build AIRLean was not tested on, else None."""
    c = tested_build()
    return None if c.status == OK else (f"airlean: warning: {c.detail}; verdicts are not "
                                        f"validated here (docs/compat.md)")


def recorder() -> Check:
    from airlean.record.recorder import RecorderError, ensure_built
    what = "recorder build"
    try:
        path = ensure_built()
    except (RecorderError, OSError) as e:
        return Check(FAIL, what, _last_line(str(e)),
                     "install the command line tools (`xcode-select --install`) so that clang "
                     "can build airlean/record/interpose.m")
    return Check(OK, what, str(path))


def lean() -> list:
    """The Lean executables that decide (airlean.lean.exe.EXES): a failure for each one that is
    not built or is stale, since a run that needs it stops (exit 4)."""
    from airlean.lean import exe as leanexe
    what = "Lean deciders"
    if not leanexe.LEAN.is_dir():
        return [Check(FAIL, what, f"no {leanexe.LEAN}: this installation was built from sdist without "
                                  "the bundled Lean executables (only the macOS arm64 wheel carries them)",
                      "install the macOS 15+ Apple silicon wheel (`pip install --only-binary airlean airlean`), "
                      "or clone the repo, install elan (https://github.com/leanprover/elan), and run "
                      "`airlean setup --lean`")]
    whys = {name: leanexe.stale(name) for name in leanexe.EXES}
    ok = [n for n, why in whys.items() if not why]
    src_hash = leanexe.sources_hash()[:12]
    summary_status = OK if len(ok) == len(whys) else FAIL
    out = [Check(summary_status, what, f"{len(ok)} of {len(whys)} built and current (sources sha256:{src_hash})"
                 + (f" ({', '.join(ok)})" if ok else ""))]
    for name, why in whys.items():
        if why:
            out.append(Check(FAIL, f"Lean decider {name}", f"{why}: runs that need it ({leanexe.EXES[name]}) "
                                                           f"stop with exit 4", f"run `{leanexe.FIX}`"))
    return out


def cadical_check() -> Check:
    """CaDiCaL SAT solver used by `airlean prove` and `--symbolic` (proofs checked in Lean)."""
    from airlean.lean import exe as leanexe
    path, src, sha = leanexe.cadical_info()
    if not path:
        return Check(
            WARN, "CaDiCaL (SAT solver)",
            "not found (bundled wheel binary, `elan which cadical`, or PATH)",
            "install the macOS arm64 wheel or elan so `airlean prove` and `--symbolic` can run",
        )
    return Check(OK, "CaDiCaL (SAT solver)", f"{src}: {path} (sha256:{sha[:12]})")


def sandbox_check() -> Check:
    """macOS Seatbelt sandbox availability for `--untrusted` isolation."""
    import shutil
    from pathlib import Path
    sb = shutil.which("sandbox-exec") or "/usr/bin/sandbox-exec"
    if not Path(sb).exists():
        return Check(WARN, "untrusted sandbox", "sandbox-exec not found",
                     "`--untrusted` requires macOS `/usr/bin/sandbox-exec`")
    try:
        r = subprocess.run([sb, "-p", "(version 1)(allow default)", "/usr/bin/true"],
                           capture_output=True, text=True, timeout=10)
    except (OSError, subprocess.SubprocessError) as e:
        return Check(WARN, "untrusted sandbox", f"sandbox-exec probe failed: {e}",
                     "check macOS permissions if using `--untrusted`")
    if r.returncode != 0:
        return Check(WARN, "untrusted sandbox", f"sandbox-exec returned {r.returncode}: {_last_line(r.stderr)}",
                     "check macOS permissions if using `--untrusted`")
    return Check(OK, "untrusted sandbox", f"{sb} (Seatbelt profile OK)")


def _packed_numeric_probe() -> tuple[list[str], str]:
    """Quick Metal 4.1 packed numeric check (skipped cleanly on older toolchains)."""
    import numpy as np

    from airlean.air.compile import std_supported

    try:
        from eval.research.harness import gpu
        from eval.research.probes.packed import PACKED_SRC, _ref_e4m3_bits
    except ModuleNotFoundError as exc:  # eval/research/ not bundled in wheel installs
        if exc.name == "eval" or (exc.name or "").startswith("eval.research"):
            return [], "skipped (source checkout only)"
        raise
    g = gpu()
    r = g.run(PACKED_SRC, "unpack_e4m3", (64,), (64,),
              [np.arange(256, dtype=np.uint8), np.zeros(256, np.uint32)], std="4.1")
    if r.status == "compile_error" and not std_supported("4.1"):
        return [], "skipped (toolchain predates Metal 4.1)"
    if not r.ok:
        return [f"packed FP8 E4M3 probe failed: {r.status}: {r.error[:200]}"], ""
    got = [int(x) for x in r.bufs[1]]
    mism = [i for i in range(256) if got[i] != _ref_e4m3_bits(i)]
    if mism:
        return [f"FP8 E4M3 unpack mismatch on {len(mism)}/256 byte(s) (first: 0x{mism[0]:02x})"], ""
    return [], ""


def probes() -> list:
    """The per-run canaries (airlean/gpu/canary.py), here and now: the GPU validation layer must
    report a planted out-of-bounds write, the ordering checker a planted race, and on Metal 4.1
    hosts FP8 E4M3 packed numeric unpack must match OCP E4M3FN."""
    from airlean.gpu import canary
    out = []
    for what, run, fix in (
            ("probe: GPU validation", canary.validation_failures,
             "do not set MTL_SHADER_VALIDATION* or MTL_DEBUG_LAYER* yourself; if it still fails, "
             "use --no-gpu and report it"),
            ("probe: ordering checker", canary.ordering_checks,
             "a bug in AIRLean: use --no-hazard and report it"),
            ("probe: Stage B evaluator", canary.stageb_failures,
             "a bug in AIRLean or its Lean binaries: rebuild with `airlean setup --lean`"),
            ("probe: Metal 4.1 packed FP8", _packed_numeric_probe,
             "run `python3 eval/research/run_probes.py --compare packed` to inspect packed numeric drift")):
        detail = ""
        try:
            res = run()
            if isinstance(res, tuple):
                missed, detail = res
            else:
                missed = res
        except Exception as e:  # noqa: BLE001 - a probe that cannot run has failed
            missed = [f"could not run: {type(e).__name__}: {e}"]
        out.append(Check(FAIL, what, _last_line("; ".join(missed)), fix) if missed else Check(OK, what, detail))
    return out


def collect(with_probes: bool = False) -> tuple[list[Check], int]:
    """Run all checks and return `(checks, exit_code)` without printing."""
    checks: list[Check] = []
    for check in (toolchain, gpu, tested_build, recorder, lean, cadical_check, sandbox_check,
                  *([probes] if with_probes else [])):
        got = check()
        checks.extend(got if isinstance(got, list) else [got])
    n_fail = sum(c.status == FAIL for c in checks)
    return checks, (TOOL if n_fail else EXIT_OK)


def to_document(checks: list[Check], code: int) -> dict:
    """Build the schema-v1 `airlean-doctor` JSON document (docs/schema/doctor-v1.json)."""
    from airlean import __version__
    fam, mac, bld, chip = current_build()
    n_fail = sum(c.status == FAIL for c in checks)
    n_warn = sum(c.status == WARN for c in checks)
    return {
        "schema": "airlean-doctor",
        "schema_version": 1,
        "airlean_version": __version__,
        "exit_code": int(code),
        "passed": n_fail == 0,
        "failed_count": n_fail,
        "warning_count": n_warn,
        "build": {
            "gpu_family": fam or None,
            "macos": mac or None,
            "macos_build": bld or None,
            "chip": chip or None,
        },
        "checks": [
            {"status": c.status, "what": c.what, "detail": c.detail, "fix": c.fix}
            for c in checks
        ],
    }


def run(with_probes: bool = False) -> int:
    """Run the checks, printing each as it ends; exit 0, or 4 when a check failed."""
    checks = []
    for check in (toolchain, gpu, tested_build, recorder, lean, cadical_check, sandbox_check,
                  *([probes] if with_probes else [])):
        got = check()
        for c in got if isinstance(got, list) else [got]:
            print("\n".join(c.lines()), flush=True)
            checks.append(c)
    n_fail, n_warn = (sum(c.status == s for c in checks) for s in (FAIL, WARN))
    print(f"{n_fail} failed, {n_warn} warning(s)" if n_fail or n_warn else "all checks passed")
    return TOOL if n_fail else EXIT_OK
