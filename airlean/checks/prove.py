"""`airlean prove`: prove that a kernel meets a Lean-checked specification (docs/analyses.md#prove-mode-airlean-prove).

The kernel is compiled to AIR as `airlean kernel` compiles it (`kernel.COMPILE_OPTIONS`), and
`proveCheck` (`airlean-bin`) decides the specification over the AIR: `proved` (with a checked LRAT
certificate), `refuted` (with inputs on which the Lean semantics faults or breaks an `ensure`)
or `unknown`. A refutation that ends with wrong output is replayed on the GPU when asked: the
GPU's output buffers are compared with the Lean semantics' (`gpu` in the result).
"""

from __future__ import annotations

import base64
import hashlib
import json
import os
import signal
import subprocess
from collections.abc import Sequence
from pathlib import Path

from airlean.errors import ToolError, UsageError
from airlean.lean import exe as leanexe

# exit status of `airlean prove` (partial is never 0 / proved)
EXIT = {"proved": 0, "refuted": 1, "unknown": 3, "partial": 3}
CERT_MANIFEST_SCHEMA = "airlean.checks.prove.cert/v1"


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _parse_defines(defines: Sequence[str] | None) -> dict[str, str]:
    if not defines:
        return {}
    from airlean.checks.kernel import parse_define
    out: dict[str, str] = {}
    for spec in defines:
        name, val = parse_define(spec)
        out[name] = "1" if val is None else val
    return out


def _parse_fcs(fcs: Sequence[str] | None) -> tuple[dict[str, dict], list[str]]:
    """Return (parsed_fcs_by_index, cli_args_for_proveCheck)."""
    if not fcs:
        return {}, []
    from airlean.checks.kernel import parse_fc
    parsed: dict[str, dict] = {}
    cli: list[str] = []
    for spec in fcs:
        idx, entry = parse_fc(spec)
        parsed[idx] = entry
        raw_hex = base64.b64decode(entry["raw"]).hex()
        cli += ["--fc", f"{idx}={raw_hex}"]
    return parsed, cli


def _compile_options(defines: dict[str, str]) -> dict:
    from airlean.checks.kernel import COMPILE_OPTIONS
    opts = dict(COMPILE_OPTIONS)
    if defines:
        opts["preprocessorMacros"] = dict(sorted(defines.items()))
    return opts


def require() -> str:
    """The path of proveCheck; ToolError (exit 4) unless it is built from the current Lean
    sources (airlean.lean.exe) and the project's CaDiCaL is there."""
    exe = leanexe.require("proveCheck", "airlean prove")
    if not leanexe.cadical():
        raise ToolError("airlean prove needs CaDiCaL: `elan which cadical` failed in lean/")
    return str(exe)


def air_of(source: Path, *, defines: dict[str, str] | None = None) -> Path:
    """The AIR text of a .metal file (compiled as `airlean kernel` does), or a .ll as it is."""
    if source.suffix == ".ll":
        if defines:
            raise UsageError("-D/--define applies only to .metal sources, not precompiled .ll")
        return source
    from airlean.air.compile import CompileError, compile_metal
    from airlean.engine.pipeline import compile_flags_for_options
    opts = _compile_options(defines or {})
    std, fast, extra = compile_flags_for_options(opts)
    try:
        return compile_metal(source, std=std, fast_math=fast, defines=defines or None, extra_flags=extra)
    except CompileError as e:
        raise UsageError(f"{source} does not compile:\n{getattr(e, 'stderr', '') or e}") from None


def _cert_provenance(source: Path, spec: Path, ll: Path, defines: dict[str, str],
                     parsed_fcs: dict[str, dict], mode: str,
                     *, equiv_source: Path | None = None, equiv_ll: Path | None = None,
                     kernel2: str | None = None) -> dict:
    fcs_norm = {
        idx: {
            "type": entry["type"],
            "value": entry["value"],
            "raw_hex": base64.b64decode(entry["raw"]).hex(),
        }
        for idx, entry in sorted(parsed_fcs.items(), key=lambda kv: int(kv[0]))
    }
    prov = {
        "schema": CERT_MANIFEST_SCHEMA,
        "mode": mode,
        "source_kind": "ll" if source.suffix == ".ll" else "metal",
        "source_sha256": _sha256_file(source),
        "spec_sha256": _sha256_file(spec),
        "air_sha256": _sha256_file(ll),
        "defines": dict(sorted(defines.items())),
        "function_constants": fcs_norm,
        "compile_options": _compile_options(defines) if source.suffix != ".ll" else {},
    }
    if equiv_source is not None and equiv_ll is not None:
        prov["equiv_source_kind"] = "ll" if equiv_source.suffix == ".ll" else "metal"
        prov["equiv_source_sha256"] = _sha256_file(equiv_source)
        prov["equiv_air_sha256"] = _sha256_file(equiv_ll)
        prov["kernel2"] = kernel2 or ""
    return prov


def _collect_cert_artifacts(cert_dir: Path) -> dict[str, str]:
    artifacts: dict[str, str] = {}
    for name in ("formula.cnf", "proof.lrat"):
        p = cert_dir / name
        if p.is_file():
            artifacts[name] = _sha256_file(p)
    slices_dir = cert_dir / "slices"
    if slices_dir.is_dir():
        for p in sorted(slices_dir.iterdir()):
            if p.is_file():
                artifacts[f"slices/{p.name}"] = _sha256_file(p)
    return artifacts


def _prune_stale_cert_artifacts(cert_dir: Path, result: dict) -> None:
    """Remove stale certificate artifacts from prior runs in a different proof mode."""
    import shutil
    mode = result.get("mode")
    if mode is None:
        if result.get("slices") is not None:
            mode = "sliced"
        elif (cert_dir / "slices").is_dir() and not (cert_dir / "formula.cnf").is_file():
            mode = "sliced"
        else:
            mode = "single"
    slices_dir = cert_dir / "slices"
    if mode == "single":
        if slices_dir.is_dir():
            shutil.rmtree(slices_dir, ignore_errors=True)
    elif mode == "sliced":
        for name in ("formula.cnf", "proof.lrat"):
            (cert_dir / name).unlink(missing_ok=True)
        n_slices = int(result.get("slices", 0) or 0)
        if slices_dir.is_dir():
            for p in list(slices_dir.iterdir()):
                stem = p.name.split(".", 1)[0]
                if stem.isdigit() and int(stem) >= n_slices:
                    if p.is_dir():
                        shutil.rmtree(p, ignore_errors=True)
                    else:
                        p.unlink(missing_ok=True)
    elif mode == "trivial":
        for name in ("formula.cnf", "proof.lrat"):
            (cert_dir / name).unlink(missing_ok=True)
        if slices_dir.is_dir():
            shutil.rmtree(slices_dir, ignore_errors=True)


def _write_cert_manifest(cert_dir: Path, source: Path, spec: Path, ll: Path,
                         defines: dict[str, str], parsed_fcs: dict[str, dict], result: dict,
                         *, equiv_source: Path | None = None, equiv_ll: Path | None = None,
                         kernel2: str | None = None) -> Path:
    mode = result.get("mode") or ("sliced" if (cert_dir / "slices").is_dir() else "single")
    manifest = _cert_provenance(source, spec, ll, defines, parsed_fcs, mode,
                                equiv_source=equiv_source, equiv_ll=equiv_ll, kernel2=kernel2)
    manifest["kernel"] = result.get("kernel", "")
    if "slices" in result:
        manifest["slices"] = result["slices"]
    manifest["artifacts"] = _collect_cert_artifacts(cert_dir)
    path = cert_dir / "manifest.json"
    path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    return path


def _verify_cert_manifest(cert_dir: Path, source: Path, spec: Path, ll: Path,
                          defines: dict[str, str], parsed_fcs: dict[str, dict],
                          *, equiv_source: Path | None = None, equiv_ll: Path | None = None,
                          kernel2: str | None = None) -> str | None:
    """Return an error string if `cert_dir/manifest.json` is missing or fails provenance checks, else None."""
    mpath = cert_dir / "manifest.json"
    if not mpath.is_file():
        return "certificate manifest rejected: missing manifest.json"
    try:
        saved = json.loads(mpath.read_text())
    except (OSError, json.JSONDecodeError) as e:
        return f"certificate manifest rejected: cannot read manifest.json ({e})"
    if not isinstance(saved, dict) or saved.get("schema") != CERT_MANIFEST_SCHEMA:
        return "certificate manifest rejected: unknown or malformed manifest schema"
    mode = str(saved.get("mode", "single"))
    want = _cert_provenance(source, spec, ll, defines, parsed_fcs, mode,
                            equiv_source=equiv_source, equiv_ll=equiv_ll, kernel2=kernel2)
    want_kernel, _, _, _ = spec_launch(spec)
    if saved.get("kernel") != want_kernel:
        return "certificate manifest rejected: kernel does not match the current spec"
    fields = ["spec_sha256", "air_sha256", "source_sha256", "defines", "function_constants",
              "compile_options", "equiv_source_sha256", "equiv_air_sha256", "kernel2"]
    for field in fields:
        if saved.get(field) != want.get(field):
            return f"certificate manifest rejected: {field} does not match the current inputs"
    saved_arts = saved.get("artifacts")
    if not isinstance(saved_arts, dict):
        return "certificate manifest rejected: missing artifacts table"
    cur_arts = _collect_cert_artifacts(cert_dir)
    if saved_arts != cur_arts:
        return "certificate manifest rejected: certificate artifact checksum mismatch"
    return None


def prove(source, spec, *, timeout: int = 60, samples: int = 16, seed: int = 1,
          cert: str | None = None, check_cert: str | None = None,
          defines: Sequence[str] | None = None, fcs: Sequence[str] | None = None,
          jobs: int | None = None, slice_goals: bool | None = None,
          use_cache: bool = True, cache_dir: str | Path | None = None,
          conflicts: int | None = None, only: Sequence[str] | None = None,
          max_unroll: int | None = None, equiv: str | Path | None = None,
          kernel2: str | None = None, uncompared: Sequence[str] | None = None,
          equiv_tier: str = "bit-exact", atol: float | None = None,
          rtol: float | None = None) -> dict:
    """proveCheck's result for the kernel of `source` (.metal or AIR .ll) and the spec file.
    When `equiv` is given, proves equivalence between `source` and `equiv` under `spec`
    (`equiv_tier`: `'bit-exact'` default, opt-in `'ideal-real'`, or opt-in `'bounded-error'`)."""
    if cert and check_cert:
        raise UsageError("--cert and --check-cert cannot be used together")
    if equiv_tier not in ("bit-exact", "ideal-real", "bounded-error"):
        raise UsageError(
            f"invalid --equiv-tier {equiv_tier!r} (expected 'bit-exact', 'ideal-real', or 'bounded-error')"
        )
    if equiv_tier != "bit-exact" and equiv is None:
        raise UsageError("--equiv-tier requires --equiv")
    exe = require()
    src_path = Path(source)
    spec_path = Path(spec)
    defs = _parse_defines(defines)
    parsed_fcs, fc_args = _parse_fcs(fcs)
    ll = air_of(src_path, defines=defs)
    eq_src = Path(equiv) if equiv is not None else None
    eq_ll = air_of(eq_src, defines=defs) if eq_src is not None else None
    if check_cert:
        err = _verify_cert_manifest(Path(check_cert), src_path, spec_path, ll, defs, parsed_fcs,
                                    equiv_source=eq_src, equiv_ll=eq_ll, kernel2=kernel2)
        if err:
            kname, _, _, _ = spec_launch(spec_path)
            return {"status": "unknown", "kernel": kname, "reason": err}
    n_jobs = max(1, int(jobs)) if jobs is not None else min(4, os.cpu_count() or 1)
    args = [exe, str(spec_path), str(ll), "--cadical", leanexe.cadical(), "--timeout", str(timeout),
            "--samples", str(samples), "--seed", str(seed), "--jobs", str(n_jobs)]
    if eq_ll is not None:
        args += ["--equiv", str(eq_ll)]
        if equiv_tier != "bit-exact":
            args += ["--equiv-tier", equiv_tier]
        if equiv_tier == "bounded-error":
            if atol is not None:
                args += ["--atol", repr(float(atol))]
            if rtol is not None:
                args += ["--rtol", repr(float(rtol))]
    if kernel2 is not None:
        args += ["--kernel2", str(kernel2)]
    for buf in (uncompared or ()):
        args += ["--uncompared", str(buf)]
    if conflicts is not None:
        args += ["--conflicts", str(int(conflicts))]
    if max_unroll is not None:
        args += ["--max-unroll", str(int(max_unroll))]
    for pat in (only or ()):
        args += ["--only", str(pat)]
    if slice_goals is True:
        args.append("--slice")
    elif slice_goals is False:
        args.append("--no-slice")
    args += fc_args
    if cert:
        args += ["--cert", str(cert)]
    if check_cert:
        args += ["--check-cert", str(check_cert)]
    elif use_cache and not os.environ.get("AIRLEAN_PROVE_NO_CACHE"):
        from airlean import paths
        cdir = Path(cache_dir) if cache_dir is not None else paths.cache("prove_lrat")
        cdir.mkdir(parents=True, exist_ok=True)
        args += ["--cache-dir", str(cdir)]
    from airlean.engine import sandbox
    wall = max(int(timeout) * 4 + 30, 60)
    proc = subprocess.Popen(
        args,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
        env=sandbox.scrub_env({"LEAN_ABORT_ON_PANIC": "1"}, allow_airlean=True),
        preexec_fn=sandbox.rlimit_preexec(cpu_seconds=wall * n_jobs, fsize_bytes=sandbox.UNTRUSTED_FSIZE_LIMIT),
    )
    try:
        stdout, stderr = proc.communicate(timeout=wall)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        except OSError:
            proc.kill()
        try:
            proc.communicate(timeout=5)
        except Exception:  # noqa: BLE001 - best-effort reap after SIGKILL
            proc.kill()
            proc.wait()
        raise ToolError(f"proveCheck timed out after {wall}s") from None
    except BaseException:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except OSError:
            pass
        proc.wait()
        raise
    if (
        equiv_tier == "bounded-error"
        and proc.returncode == 2
        and not stdout.strip()
        and ("invalid --equiv-tier" in stderr or "unknown or incomplete option" in stderr)
    ):
        kname, _, _, _ = spec_launch(spec_path)
        first_err = stderr.splitlines()[0] if stderr.strip() else "unsupported"
        return {
            "status": "unknown",
            "kernel": kname,
            "kernel2": kernel2 or kname,
            "equiv": True,
            "equiv_tier": "bounded-error",
            "atol": atol,
            "rtol": rtol,
            "reason": f"proveCheck does not support formal --equiv-tier bounded-error ({first_err})",
        }
    try:
        doc = json.loads(stdout)
    except json.JSONDecodeError:
        raise ToolError(f"proveCheck: {stdout[-500:]} {stderr[-500:]}") from None
    if cert and not check_cert and doc.get("status") == "proved":
        cert_dir = Path(cert)
        if cert_dir.is_dir():
            _prune_stale_cert_artifacts(cert_dir, doc)
            mpath = _write_cert_manifest(cert_dir, src_path, spec_path, ll, defs, parsed_fcs, doc,
                                         equiv_source=eq_src, equiv_ll=eq_ll, kernel2=kernel2)
            doc["manifest"] = str(mpath)
    return doc


def prove_equiv(source1, source2, spec, *, kernel2: str | None = None,
                equiv_tier: str = "bit-exact", **kwargs) -> dict:
    """Prove equivalence between `source1` and `source2` under `spec`
    (`equiv_tier`: `'bit-exact'` default or opt-in `'ideal-real'`)."""
    return prove(source1, spec, equiv=source2, kernel2=kernel2, equiv_tier=equiv_tier, **kwargs)


def spec_launch(spec_path) -> tuple[str, tuple, tuple, dict]:
    """(kernel, grid, threadgroup, {threadgroup slot: bytes}) of a spec file."""
    kernel, grid, tg, tgmem = "", (1, 1, 1), (1, 1, 1), {}
    try:
        lines = Path(spec_path).read_text(encoding="utf-8").splitlines()
    except OSError as exc:
        raise UsageError(f"cannot read spec file {spec_path}: {exc}") from exc
    for lineno, line in enumerate(lines, 1):
        words = line.split("#")[0].split()
        if not words:
            continue
        try:
            if words[0] == "kernel":
                if len(words) < 2:
                    raise UsageError(f"{spec_path}:{lineno}: `kernel` requires a kernel name")
                kernel = words[1]
            elif words[0] in ("grid", "threadgroup"):
                if len(words) < 2 or len(words) > 4:
                    raise UsageError(f"{spec_path}:{lineno}: `{words[0]}` expects 1 to 3 integer dimensions")
                dims = (tuple(int(w) for w in words[1:]) + (1, 1))[:3]
                grid, tg = (dims, tg) if words[0] == "grid" else (grid, dims)
            elif words[0] == "threadgroup_memory":
                if len(words) < 3:
                    raise UsageError(f"{spec_path}:{lineno}: `threadgroup_memory` requires slot and byte size")
                tgmem[words[1]] = int(words[2])
        except ValueError as exc:
            raise UsageError(f"{spec_path}:{lineno}: invalid integer in `{words[0]}`: {exc}") from exc
    return kernel, grid, tg, tgmem


def gpu_replay(source, spec, result: dict, *, defines: Sequence[str] | None = None,
               fcs: Sequence[str] | None = None, equiv=None, kernel2: str | None = None) -> str:
    """Run a `wrong result` or `equiv-mismatch` counterexample on the GPU: `confirmed` when every
    buffer the GPU returns equals the Lean semantics' output (and, for `equiv-mismatch`, both
    kernels' GPU outputs diverge on `diff_buffers`), else which differ."""
    if os.environ.get("AIRLEAN_NO_GPU"):
        return "not run: AIRLEAN_NO_GPU is set"
    cex = result.get("counterexample") or {}
    kind = cex.get("kind")
    if kind not in ("wrong result", "equiv-mismatch"):
        return "not applicable: the counterexample is a fault"
    src_path = Path(source)
    if src_path.suffix != ".metal":
        return "not applicable: no Metal source"
    eq_path = Path(equiv) if equiv is not None else None
    if kind == "equiv-mismatch":
        if eq_path is None:
            return "not applicable: equivalence replay requires --equiv Metal source"
        if eq_path.suffix != ".metal":
            return "not applicable: equivalence replay requires .metal source for --equiv"
    from airlean.dispatch import BufferBinding, Dispatch
    from airlean.gpu.runner import run_on_gpu
    defs = _parse_defines(defines)
    parsed_fcs, _ = _parse_fcs(fcs)
    kernel, grid, tg, tgmem = spec_launch(spec)
    ins = {b["slot"]: bytes.fromhex(b["hex"]) for b in cex["inputs"].values()}
    compile_opts = _compile_options(defs)

    def _mk_dispatch(path: Path, kname: str) -> Dispatch:
        # the launch `airlean kernel` builds, with the spec's threadgroup memory
        return Dispatch(
            kernel=kname, library_kind="source", source=path.read_text(),
            compile_options=dict(compile_opts), function_constants=dict(parsed_fcs),
            dispatch_kind="threads", grid=grid,
            threads_per_threadgroup=tg, threadgroup_memory=dict(tgmem), origin="airlean prove",
            buffers=[BufferBinding(index=i, length=len(b), buffer_id=f"buf{i}",
                                   alloc_length=len(b), data=b, data_valid=True)
                     for i, b in sorted(ins.items())],
        )

    if kind == "equiv-mismatch":
        assert eq_path is not None
        outs1 = {b["slot"]: bytes.fromhex(b["hex"]) for b in (cex.get("outputs1") or {}).values()}
        outs2 = {b["slot"]: bytes.fromhex(b["hex"]) for b in (cex.get("outputs2") or {}).values()}
        k2 = kernel2 or result.get("kernel2") or kernel
        g1 = run_on_gpu(_mk_dispatch(src_path, kernel))
        if g1.status != "ok":
            return f"not run: kernel1={g1.status}"
        g2 = run_on_gpu(_mk_dispatch(eq_path, k2))
        if g2.status != "ok":
            return f"not run: kernel2={g2.status}"
        diff = [f"kernel1 buffer({i})" for i, want in sorted(outs1.items())
                if bytes(g1.buffers_out.get(i, b"")) != want]
        diff += [f"kernel2 buffer({i})" for i, want in sorted(outs2.items())
                 if bytes(g2.buffers_out.get(i, b"")) != want]
        if not outs1:
            diff.append("missing outputs1")
        if not outs2:
            diff.append("missing outputs2")
        name_to_slot: dict[str, int] = {}
        for tbl in (cex.get("inputs"), cex.get("outputs1"), cex.get("outputs2")):
            if isinstance(tbl, dict):
                for name, b in tbl.items():
                    if isinstance(b, dict) and "slot" in b:
                        name_to_slot[name] = int(b["slot"])
        diff_bufs = list(cex.get("diff_buffers") or [])
        if not diff_bufs:
            diff.append("no diff_buffers in counterexample")
        else:
            diverged = any(
                (slot := name_to_slot.get(name)) is not None
                and bytes(g1.buffers_out.get(slot, b"")) != bytes(g2.buffers_out.get(slot, b""))
                for name in diff_bufs
            )
            if not diverged:
                diff.append("no GPU divergence on diff_buffers (" + ", ".join(str(n) for n in diff_bufs) + ")")
    else:
        outs = {b["slot"]: bytes.fromhex(b["hex"]) for b in cex["outputs"].values()}
        g = run_on_gpu(_mk_dispatch(src_path, kernel))
        if g.status != "ok":
            return f"not run: {g.status}"
        diff = [f"buffer({i})" for i, want in sorted(outs.items())
                if bytes(g.buffers_out.get(i, b"")) != want]
    return "confirmed" if not diff else "differs: " + ", ".join(diff)


def decode_buffer_hex(hex_str: str, ty: str, *, max_elems: int = 8) -> tuple[list, bool]:
    """Decode little-endian `hex_str` into typed scalar values according to Metal/spec type `ty`.
    Returns `(values, truncated)` where `values` is empty if `ty` is unknown or `hex_str` is invalid."""
    import struct
    try:
        raw = bytes.fromhex(hex_str)
    except ValueError:
        return [], False
    t = (ty or "").strip().lower()
    if t in ("bf16", "bfloat", "bfloat16"):
        n_all = len(raw) // 2
        n = min(n_all, max_elems)
        vals = [struct.unpack("<f", b"\x00\x00" + raw[2 * i:2 * i + 2])[0] for i in range(n)]
        return vals, n_all > n
    fmt_map = {
        "f32": ("<f", 4), "float": ("<f", 4), "float32": ("<f", 4),
        "f16": ("<e", 2), "half": ("<e", 2), "float16": ("<e", 2),
        "f64": ("<d", 8), "double": ("<d", 8), "float64": ("<d", 8),
        "i32": ("<i", 4), "int": ("<i", 4), "int32": ("<i", 4),
        "u32": ("<I", 4), "uint": ("<I", 4), "uint32": ("<I", 4),
        "i64": ("<q", 8), "long": ("<q", 8), "int64": ("<q", 8),
        "u64": ("<Q", 8), "ulong": ("<Q", 8), "uint64": ("<Q", 8),
        "i16": ("<h", 2), "short": ("<h", 2), "int16": ("<h", 2),
        "u16": ("<H", 2), "ushort": ("<H", 2), "uint16": ("<H", 2),
        "i8": ("<b", 1), "char": ("<b", 1), "int8": ("<b", 1),
        "u8": ("<B", 1), "uchar": ("<B", 1), "uint8": ("<B", 1),
        "bool": ("<?", 1),
    }
    spec = fmt_map.get(t)
    if spec is None:
        return [], False
    fmt, sz = spec
    n_all = len(raw) // sz
    n = min(n_all, max_elems)
    vals = [struct.unpack_from(fmt, raw, i * sz)[0] for i in range(n)]
    return vals, n_all > n


def _fmt_decoded_buf(b: dict) -> str:
    vals, trunc = decode_buffer_hex(str(b.get("hex", "")), str(b.get("type", "")))
    if not vals:
        return ""
    parts = [f"{v:.6g}" if isinstance(v, float) else str(v) for v in vals]
    if trunc:
        parts.append("...")
    return "  [" + ", ".join(parts) + "]"


def assurance_badge(r: dict) -> str:
    """Fail-closed assurance badge for a `prove` result dict.

    Reserves `[OK]` for non-vacuous, zero-warning, bit-exact `proved` results;
    `[WARN]` when `vacuous` or `weak_spec_warning` / `warning` is present;
    `[SCOPED]` for `unknown`, `partial`, or non-bit-exact equivalence tiers;
    `[FAIL]` for `refuted`, `error`, or unrecognized statuses.
    """
    st = str(r.get("status", "error"))
    if st in ("refuted", "error"):
        return "[FAIL]"
    vac = r.get("vacuous")
    if vac is True or vac == "unknown" or r.get("weak_spec_warning") or r.get("warning"):
        return "[WARN]"
    if st in ("unknown", "partial"):
        return "[SCOPED]"
    if st == "proved":
        if r.get("equiv_tier") not in (None, "", "bit-exact"):
            return "[SCOPED]"
        return "[OK]"
    return "[FAIL]"


def render(source, spec, r: dict) -> str:
    """A short text report of a result, with fail-closed assurance badge and terminal sanitization."""
    from airlean.cli.formatting import sanitize_inline

    st = sanitize_inline(str(r.get("status", "error")))
    badge = assurance_badge(r)
    lines = [
        f"{badge} {st.upper()}: {sanitize_inline(str(r.get('kernel', '')))} "
        f"({sanitize_inline(str(source))}, {sanitize_inline(str(spec))})"
    ]
    if r.get("status", "error") in ("unknown", "error", "partial"):
        if r.get("reason"):
            lines.append(f"  reason: {sanitize_inline(str(r.get('reason', '')))}")
        if r.get("status") == "partial":
            sel = r.get("selected_slices", 0)
            tot = r.get("total_slices", 0)
            lines.append(f"  slices: {sel}/{tot} checked (--only filter; not a full proof)")
    if r.get("status") == "proved":
        c = r.get("certificate")
        lines.append(
            f"  certificate: {sanitize_inline(str(c))}" if c else "  certificate: checked, not saved (--cert DIR)"
        )
    if r.get("vacuous"):
        warn_msg = r.get("warning", "precondition (requires) is unsatisfiable (vacuous)")
        lines.append(f"  WARNING: {sanitize_inline(str(warn_msg))}")
    if r.get("weak_spec_warning"):
        lines.append(f"  WARNING: {sanitize_inline(str(r['weak_spec_warning']))}")
    cex = r.get("counterexample")
    if cex:
        if cex["kind"] == "fault":
            lines.append(f"  fault: {sanitize_inline(str(cex['fault']))}")
            for o in cex.get("obligations", []):
                lines.append(f"  broken: {sanitize_inline(str(o))}")
        elif cex["kind"] == "equiv-mismatch":
            diffs = ", ".join(sanitize_inline(str(x)) for x in cex.get("diff_buffers", []))
            lines.append(f"  equiv mismatch in buffers: {diffs}")
        elif cex["kind"] == "ideal-real-mismatch":
            buf = sanitize_inline(str(cex.get("buffer", "")))
            elem = sanitize_inline(str(cex.get("element", "")))
            lines.append(f"  ideal-real algebraic mismatch at {buf}[{elem}]")
        else:
            for f in cex.get("failed", []):
                lines.append(f"  fails: ensure {sanitize_inline(str(f))}")
        lines.append(f"  found by: {sanitize_inline(str(cex['origin']))}")
        if r.get("symbolic"):
            lines.append(f"  not modelled symbolically: {sanitize_inline(str(r['symbolic']))}")
        for name, b in (cex.get("inputs") or {}).items():
            hx = sanitize_inline(str(b["hex"]))
            lines.append(f"  input {sanitize_inline(str(name))} ({sanitize_inline(str(b['type']))}): {hx[:64]}"
                         f"{'...' if len(hx) > 64 else ''}{_fmt_decoded_buf(b)}")
        for name, b in (cex.get("outputs") or {}).items():
            hx = sanitize_inline(str(b["hex"]))
            lines.append(f"  output {sanitize_inline(str(name))} ({sanitize_inline(str(b['type']))}): {hx[:64]}"
                         f"{'...' if len(hx) > 64 else ''}{_fmt_decoded_buf(b)}")
        for name, b in (cex.get("outputs1") or {}).items():
            hx = sanitize_inline(str(b["hex"]))
            lines.append(f"  output1 {sanitize_inline(str(name))} ({sanitize_inline(str(b['type']))}): {hx[:64]}"
                         f"{'...' if len(hx) > 64 else ''}{_fmt_decoded_buf(b)}")
        for name, b in (cex.get("outputs2") or {}).items():
            hx = sanitize_inline(str(b["hex"]))
            lines.append(f"  output2 {sanitize_inline(str(name))} ({sanitize_inline(str(b['type']))}): {hx[:64]}"
                         f"{'...' if len(hx) > 64 else ''}{_fmt_decoded_buf(b)}")
    if "gpu" in r:
        lines.append(f"  gpu: {sanitize_inline(str(r['gpu']))}")
    t = r.get("times")
    if t:
        lines.append("  times (ms): " + ", ".join(f"{sanitize_inline(str(k[:-3]))} {v}" for k, v in t.items()
                                                 if k.endswith("_ms")))
    return "\n".join(lines)


def cmd_prove(a) -> int:
    """`airlean prove SOURCE SPEC`: exit 0 proved, 1 refuted, 3 unknown/partial (2 usage, 4 tool)."""
    slice_goals = True if getattr(a, "slice", False) else (False if getattr(a, "no_slice", False) else None)
    r = prove(a.source, a.spec, timeout=a.timeout, samples=a.samples, seed=a.seed, cert=a.cert,
              check_cert=a.check_cert, defines=getattr(a, "defines", None),
              fcs=getattr(a, "fcs", None), jobs=getattr(a, "jobs", None), slice_goals=slice_goals,
              use_cache=not getattr(a, "no_cache", False),
              conflicts=getattr(a, "conflicts", None),
              only=getattr(a, "only", None),
              max_unroll=getattr(a, "max_unroll", None),
              equiv=getattr(a, "equiv", None),
              kernel2=getattr(a, "kernel2", None),
              uncompared=getattr(a, "uncompared", None),
              equiv_tier=getattr(a, "equiv_tier", "bit-exact"))
    if r.get("status") == "error":
        raise UsageError(r.get("reason", "proveCheck failed"))
    if a.gpu and r.get("status") == "refuted":
        r["gpu"] = gpu_replay(a.source, a.spec, r, defines=getattr(a, "defines", None),
                              fcs=getattr(a, "fcs", None),
                              equiv=getattr(a, "equiv", None),
                              kernel2=getattr(a, "kernel2", None))
    if a.json == "-":
        import sys
        getattr(a, "json_to", sys.stdout).write(json.dumps(r, indent=1) + "\n")
    elif a.json:
        Path(a.json).write_text(json.dumps(r, indent=1) + "\n")
    print(render(a.source, a.spec, r))
    return EXIT.get(r.get("status"), 3)


class SpecBuilder:
    """Fluent Kani-style builder for `airlean prove` `.spec` files.

    Example::

        res = (
            SpecBuilder("add_u32")
            .grid(8)
            .threadgroup(8)
            .buf("a", 0, "u32", 8)
            .buf("b", 1, "u32", 8)
            .buf("out", 2, "u32", 8)
            .ensure("for i in 0..8: out[i] == a[i] + b[i]")
            .prove("add.metal")
        )
    """

    def __init__(self, kernel: str) -> None:
        if not kernel or any(ch.isspace() for ch in kernel):
            raise UsageError(f"SpecBuilder: invalid kernel name {kernel!r}")
        self._kernel = kernel
        self._grid: tuple[int, ...] = (1,)
        self._tg: tuple[int, ...] = (1,)
        self._consts: list[tuple[str, int]] = []
        self._buffers: list[tuple[int, str, str, int | None, object | None]] = []
        self._tgmem: list[tuple[int, int]] = []
        self._requires: list[str] = []
        self._ensures: list[str] = []
        self._properties: list[tuple[str, str]] = []
        self._aliases: list[tuple[str, str, int]] = []
        self._allow_noop: bool = False
        self._ensure_written: list[tuple[str, int, int]] = []
        self._witnesses: list[tuple[str, int, int]] = []

    @staticmethod
    def _trim_dims(dims: Sequence[int]) -> tuple[int, ...]:
        out = [int(d) for d in dims]
        while len(out) > 1 and out[-1] == 1:
            out.pop()
        return tuple(out)

    @classmethod
    def from_dispatch(
        cls,
        dispatch,
        *,
        name_map: dict[int, str] | None = None,
        dtypes: dict[int, str] | None = None,
    ) -> SpecBuilder:
        """Construct a `SpecBuilder` directly from an `airlean.dispatch.Dispatch`."""
        import math
        import struct

        spec_ty_bytes = {
            "u8": 1, "i8": 1,
            "u16": 2, "i16": 2, "f16": 2, "bf16": 2,
            "u32": 4, "i32": 4, "f32": 4,
            "u64": 8, "i64": 8,
        }
        int_fmt = {
            "u8": "<B", "i8": "<b",
            "u16": "<H", "i16": "<h",
            "u32": "<I", "i32": "<i",
            "u64": "<Q", "i64": "<q",
        }
        names = name_map or {}
        tys = dtypes or {}

        sb = cls(dispatch.kernel)
        sb.grid(*cls._trim_dims(dispatch.threads_per_grid()))
        sb.threadgroup(*cls._trim_dims(dispatch.threads_per_threadgroup))

        seen_slots: set[int] = set()
        for b in sorted(dispatch.buffers, key=lambda x: x.index):
            slot = int(b.index)
            seen_slots.add(slot)
            name = names.get(slot, f"buf{slot}")
            ty = tys.get(slot, "u8")
            elem_bytes = spec_ty_bytes.get(ty)
            if elem_bytes is None:
                raise UsageError(f"SpecBuilder.from_dispatch: unknown dtype {ty!r} for buffer slot {slot}")
            nbytes = b.logical_length if (b.logical_length is not None and 0 < b.logical_length <= b.length) else b.length
            if nbytes <= 0 or nbytes % elem_bytes != 0:
                raise UsageError(
                    f"SpecBuilder.from_dispatch: buffer slot {slot} length {nbytes} is not a positive multiple "
                    f"of {ty} ({elem_bytes} bytes)"
                )
            sb.buf(name, slot, ty, nbytes // elem_bytes)

        for bb in sorted(getattr(dispatch, "bytes_args", ()) or (), key=lambda x: x.index):
            slot = int(bb.index)
            if slot in seen_slots:
                continue
            seen_slots.add(slot)
            name = names.get(slot, f"buf{slot}")
            ty = tys.get(slot, "u8")
            elem_bytes = spec_ty_bytes.get(ty)
            if elem_bytes is None:
                raise UsageError(f"SpecBuilder.from_dispatch: unknown dtype {ty!r} for bytes slot {slot}")
            raw = bytes(bb.data)
            nbytes = len(raw)
            if nbytes <= 0 or nbytes % elem_bytes != 0:
                raise UsageError(
                    f"SpecBuilder.from_dispatch: bytes slot {slot} length {nbytes} is not a positive multiple "
                    f"of {ty} ({elem_bytes} bytes)"
                )
            count = nbytes // elem_bytes
            fixed: object | None = None
            if ty in int_fmt:
                vals = [struct.unpack_from(int_fmt[ty], raw, i * elem_bytes)[0] for i in range(count)]
                fixed = vals[0] if count == 1 else vals
            elif ty in ("f32", "f16", "bf16"):
                vals_f, _ = decode_buffer_hex(raw.hex(), ty, max_elems=count)
                if len(vals_f) == count and all(math.isfinite(float(v)) for v in vals_f):
                    fmt_vals = [repr(float(v)) for v in vals_f]
                    fixed = fmt_vals[0] if count == 1 else fmt_vals
            sb.buf(name, slot, ty, count, fixed=fixed)

        for slot_k, nbytes in sorted((int(k), int(v)) for k, v in (dispatch.threadgroup_memory or {}).items()):
            if nbytes > 0:
                sb.tgmem(slot_k, nbytes)
        return sb

    @classmethod
    def from_reference(
        cls,
        fn_source: str,
        inputs: dict[str, tuple[int, str, int]],
        *,
        kernel: str,
        grid,
        threadgroup,
        **kwargs,
    ) -> SpecBuilder:
        """Build a `SpecBuilder` by capturing a Python/NumPy/torch reference inside an isolated
        subprocess (`airlean.checks.refcapture.capture_reference`) and cross-checking on concrete
        random samples before returning."""
        from airlean.checks.refcapture import capture_reference
        res = capture_reference(
            fn_source,
            inputs,
            kernel=kernel,
            grid=grid,
            threadgroup=threadgroup,
            **kwargs,
        )
        return res.spec

    def grid(self, x: int, y: int | None = None, z: int | None = None) -> SpecBuilder:
        dims = [int(x)]
        if y is not None:
            dims.append(int(y))
        if z is not None:
            dims.append(int(z))
        if any(d <= 0 for d in dims):
            raise UsageError(f"SpecBuilder.grid: dimensions must be positive, got {dims}")
        self._grid = tuple(dims)
        return self

    def threadgroup(self, x: int, y: int | None = None, z: int | None = None) -> SpecBuilder:
        dims = [int(x)]
        if y is not None:
            dims.append(int(y))
        if z is not None:
            dims.append(int(z))
        if any(d <= 0 for d in dims):
            raise UsageError(f"SpecBuilder.threadgroup: dimensions must be positive, got {dims}")
        self._tg = tuple(dims)
        return self

    def const(self, name: str, value: int) -> SpecBuilder:
        self._consts.append((name, int(value)))
        return self

    def buf(self, name: str, slot: int, ty: str, count: int | None = None, *,
            fixed: object | None = None) -> SpecBuilder:
        if count is not None and int(count) <= 0:
            raise UsageError(f"SpecBuilder.buf: count must be positive, got {count}")
        self._buffers.append((int(slot), name, ty, None if count is None else int(count), fixed))
        return self

    def tgmem(self, slot: int, nbytes: int) -> SpecBuilder:
        if int(nbytes) <= 0:
            raise UsageError(f"SpecBuilder.tgmem: nbytes must be positive, got {nbytes}")
        self._tgmem.append((int(slot), int(nbytes)))
        return self

    def require(self, expr: str) -> SpecBuilder:
        self._requires.append(expr.strip())
        return self

    def ensure(self, expr: str) -> SpecBuilder:
        self._ensures.append(expr.strip())
        return self

    def property(self, buf: str, prop: str) -> SpecBuilder:
        b = buf.strip()
        p = prop.strip()
        if not b or any(ch.isspace() for ch in b):
            raise UsageError(f"SpecBuilder.property: invalid buffer name {buf!r}")
        if not p:
            raise UsageError("SpecBuilder.property: property text must be non-empty")
        self._properties.append((b, p))
        return self

    def alias(self, view_buf: str, base_buf: str, byte_offset: int = 0) -> SpecBuilder:
        if int(byte_offset) < 0:
            raise UsageError(f"SpecBuilder.alias: byte_offset must be non-negative, got {byte_offset}")
        self._aliases.append((view_buf.strip(), base_buf.strip(), int(byte_offset)))
        return self

    def allow_noop(self, enabled: bool = True) -> SpecBuilder:
        self._allow_noop = bool(enabled)
        return self

    def ensure_written(self, buf: str, lo: int, hi: int) -> SpecBuilder:
        if int(lo) < 0 or int(hi) <= int(lo):
            raise UsageError(f"SpecBuilder.ensure_written: expected 0 <= lo < hi, got {lo}..{hi}")
        self._ensure_written.append((buf.strip(), int(lo), int(hi)))
        return self

    def witness(self, buf: str, idx: int, val: int) -> SpecBuilder:
        if int(idx) < 0:
            raise UsageError(f"SpecBuilder.witness: idx must be non-negative, got {idx}")
        self._witnesses.append((buf.strip(), int(idx), int(val)))
        return self

    @staticmethod
    def _fmt_fixed(val: object) -> str:
        if isinstance(val, (list, tuple)):
            return ", ".join(str(v) for v in val)
        return str(val)

    def render(self) -> str:
        lines = [
            f"kernel {self._kernel}",
            "grid " + " ".join(str(d) for d in self._grid),
            "threadgroup " + " ".join(str(d) for d in self._tg),
        ]
        for slot, name, ty, count, fixed in self._buffers:
            ty_spec = f"{ty}[{count}]" if count is not None else ty
            line = f"buffer {slot} {name} {ty_spec}"
            if fixed is not None:
                line += f" = {self._fmt_fixed(fixed)}"
            lines.append(line)
        for slot, nbytes in self._tgmem:
            lines.append(f"threadgroup_memory {slot} {nbytes}")
        for name, val in self._consts:
            lines.append(f"const {name} = {val}")
        for req in self._requires:
            lines.append(f"require {req}")
        for ens in self._ensures:
            lines.append(f"ensure {ens}")
        for buf, prop in self._properties:
            lines.append(f"property {buf} {prop}")
        for view_buf, base_buf, off in self._aliases:
            lines.append(f"alias {view_buf} = {base_buf} + {off}")
        if self._allow_noop:
            lines.append("allow_noop")
        for buf, lo, hi in self._ensure_written:
            lines.append(f"ensure_written {buf}[{lo}..{hi}]")
        for buf, idx, val in self._witnesses:
            lines.append(f"witness {buf}[{idx}] = {val}")
        return "\n".join(lines) + "\n"

    def write(self, path: str | Path) -> Path:
        p = Path(path)
        p.write_text(self.render())
        return p

    def prove(self, source: str | Path, *, gpu: bool = False, **kwargs) -> dict:
        """Write the spec to a temporary file and invoke `airlean.checks.prove.prove(...)`."""
        import tempfile
        with tempfile.TemporaryDirectory(prefix="airlean_spec_") as td:
            sp = Path(td) / f"{self._kernel}.spec"
            self.write(sp)
            r = prove(source, sp, **kwargs)
            if gpu and r.get("status") == "refuted":
                r["gpu"] = gpu_replay(
                    source, sp, r,
                    defines=kwargs.get("defines"),
                    fcs=kwargs.get("fcs"),
                    equiv=kwargs.get("equiv"),
                    kernel2=kwargs.get("kernel2"),
                )
            return r

    def prove_equiv(self, source1: str | Path, source2: str | Path, *,
                    kernel2: str | None = None, gpu: bool = False, **kwargs) -> dict:
        """Write the spec to a temporary file and prove bit-exact equivalence between
        `source1` and `source2`."""
        import tempfile
        with tempfile.TemporaryDirectory(prefix="airlean_spec_") as td:
            sp = Path(td) / f"{self._kernel}.spec"
            self.write(sp)
            r = prove_equiv(source1, source2, sp, kernel2=kernel2, **kwargs)
            if gpu and r.get("status") == "refuted":
                r["gpu"] = gpu_replay(
                    source1, sp, r,
                    defines=kwargs.get("defines"),
                    fcs=kwargs.get("fcs"),
                    equiv=source2,
                    kernel2=kernel2,
                )
            return r


def diff_output_footprints(declared: Sequence[int], written: Sequence[int]) -> dict:
    """Revolta two-pointer sorted merge diff of declared vs actually written output indices.

    Returns `{"unwritten": [...], "unexpected": [...], "exact": bool}` where:
    - `unwritten` lists sorted declared indices missing from `written`,
    - `unexpected` lists sorted written indices not in `declared`,
    - `exact` is True iff both lists are empty.
    """
    dec = sorted({int(x) for x in declared})
    wrt = sorted({int(x) for x in written})
    i = 0
    j = 0
    unwritten: list[int] = []
    unexpected: list[int] = []
    while i < len(dec) and j < len(wrt):
        if dec[i] == wrt[j]:
            i += 1
            j += 1
        elif dec[i] < wrt[j]:
            unwritten.append(dec[i])
            i += 1
        else:
            unexpected.append(wrt[j])
            j += 1
    if i < len(dec):
        unwritten.extend(dec[i:])
    if j < len(wrt):
        unexpected.extend(wrt[j:])
    return {
        "unwritten": unwritten,
        "unexpected": unexpected,
        "exact": not unwritten and not unexpected,
    }


def minimize_counterexample(
    model: dict[str, int],
    check_fn,
    *,
    max_steps: int = 32,
) -> dict[str, int]:
    """CrossHair/Alive2-style untrusted binary-search / greedy shrinking of integer counterexample
    inputs while `check_fn(candidate)` continues to refute.

    Every accepted candidate is checked by `check_fn`; never claims or promotes a proof verdict.
    """
    best = dict(model)
    budget = max(0, int(max_steps))
    if budget == 0 or not best:
        return best

    steps = 0
    for key in sorted(best.keys()):
        if steps >= budget:
            break
        val = best[key]
        if isinstance(val, bool) or not isinstance(val, int) or val == 0:
            continue

        # Greedy test of 0 first (drops irrelevant counterexample variables in 1 query).
        cand = dict(best)
        cand[key] = 0
        steps += 1
        if check_fn(cand):
            best = cand
            continue

        if val > 0:
            lo = 0
            hi = val
            while lo + 1 < hi and steps < budget:
                mid = (lo + hi) // 2
                cand = dict(best)
                cand[key] = mid
                steps += 1
                if check_fn(cand):
                    best = cand
                    hi = mid
                else:
                    lo = mid
        else:
            hi = val
            lo = 0
            while hi + 1 < lo and steps < budget:
                mid = hi + (lo - hi) // 2
                cand = dict(best)
                cand[key] = mid
                steps += 1
                if check_fn(cand):
                    best = cand
                    hi = mid
                else:
                    lo = mid

    return best


_POSTCONDITION_DIRECTIVES = frozenset({"ensure", "property", "ensure_written", "witness"})


def build_exit_vacuity_probe_spec(spec_text: str) -> str:
    """Build a Prusti-style exit-point vacuity probe spec by stripping postconditions and
    appending `ensure false`.

    If `prove` proves this probe spec, the kernel's exit point is unreachable under the given
    `require` preconditions (vacuous); if `prove` refutes it, the exit point is reachable.
    """
    kept: list[str] = []
    for line in spec_text.splitlines():
        head = line.split("#", 1)[0].strip()
        first = head.split(None, 1)[0] if head else ""
        if first in _POSTCONDITION_DIRECTIVES:
            continue
        kept.append(line)
    while kept and not kept[-1].strip():
        kept.pop()
    kept.append("ensure false")
    return "\n".join(kept) + "\n"


def build_postcondition_sat_probe_spec(spec_text: str) -> str:
    """Build a VerCors-style postcondition satisfiability probe spec.

    Extracts all `ensure <expr>` clauses and replaces them with a negated conjunction
    `ensure !(<e1> && <e2> ...)` (or `ensure false` if none exist) so a refutation witnesses
    an execution satisfying every postcondition.
    """
    kept: list[str] = []
    ensures: list[str] = []
    for line in spec_text.splitlines():
        head = line.split("#", 1)[0].strip()
        parts = head.split(None, 1) if head else []
        first = parts[0] if parts else ""
        if first == "ensure" and len(parts) == 2:
            ensures.append(parts[1].strip())
            continue
        if first in _POSTCONDITION_DIRECTIVES:
            continue
        kept.append(line)
    while kept and not kept[-1].strip():
        kept.pop()
    if ensures:
        conj = " && ".join(f"({e})" for e in ensures)
        kept.append(f"ensure !({conj})")
    else:
        kept.append("ensure false")
    return "\n".join(kept) + "\n"


def classify_induction_phase(entry_ok: bool, step_ok: bool) -> dict:
    """GPUVerify `SBASE`/`SSTEP` loop-invariant induction failure attribution."""
    e_ok = bool(entry_ok)
    s_ok = bool(step_ok)
    if e_ok and s_ok:
        phase = "proved"
        summary = "both base case (SBASE) and inductive step (SSTEP) hold"
    elif not e_ok and s_ok:
        phase = "base_case_failed"
        summary = "invariant fails on loop entry (SBASE)"
    elif e_ok and not s_ok:
        phase = "inductive_step_failed"
        summary = "invariant is not preserved across loop iteration (SSTEP)"
    else:
        phase = "both_failed"
        summary = "invariant fails both on entry (SBASE) and across loop iteration (SSTEP)"
    return {
        "phase": phase,
        "sbase": "ok" if e_ok else "failed",
        "sstep": "ok" if s_ok else "failed",
        "entry_ok": e_ok,
        "step_ok": s_ok,
        "proved": e_ok and s_ok,
        "summary": summary,
    }


def check_sometimes_verdict(witness_found: bool, exhaustive: bool) -> str:
    """Stateright three-valued existential `sometimes` verdict: `'satisfied' | 'violated' | 'unknown'`."""
    if witness_found:
        return "satisfied"
    if exhaustive:
        return "violated"
    return "unknown"
