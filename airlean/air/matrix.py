"""MSL version and SDK compile matrix (B15, built on #47 kernel-build-failed).

Compiles an MSL source file or text across a grid of Metal language standards
(`metal3.0` .. `metal4.1`), Apple device SDKs (`macosx`, `iphoneos`, ...), and
fast-math modes, optionally verifying emitted AIR (`verify_air`) and Lean's AIR
parser (`verdictcheck` `op="lint"`).

Matrix compilation failures can be exported as `kernel-build-failed` findings
through Lean's `verdictcheck` (`op="build-fail"`), so every finding tier stays
decided in Lean (`SUSPECT` for offline matrix probes where no recorded process
exited non-zero).
"""
from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional, Sequence, Union

from .. import verdict
from ..dispatch import DEFINITE, SUSPECT, Finding
from .compile import (CompileError, available_sdks, compile_metal, supported_stds,
                      toolchain_version, verify_air)

__all__ = ["MatrixTarget", "MatrixCell", "MatrixResult", "compile_matrix"]


@dataclass(frozen=True)
class MatrixTarget:
    std: str
    sdk: str = "macosx"
    fast_math: bool = False

    def label(self) -> str:
        fm = "fast-math" if self.fast_math else "strict-math"
        return f"{self.sdk}/{self.std}/{fm}"


@dataclass
class MatrixCell:
    target: MatrixTarget
    ok: bool
    ll_path: Optional[Path] = None
    error: str = ""
    first_error: str = ""
    air_verified: Optional[bool] = None
    air_parsed: Optional[bool] = None

    def to_dict(self) -> dict:
        return {
            "target": self.target.label(),
            "std": self.target.std,
            "sdk": self.target.sdk,
            "fast_math": self.target.fast_math,
            "ok": self.ok,
            "ll_path": str(self.ll_path) if self.ll_path else None,
            "first_error": self.first_error,
            "air_verified": self.air_verified,
            "air_parsed": self.air_parsed,
        }


@dataclass
class MatrixResult:
    toolchain: str
    cells: list[MatrixCell] = field(default_factory=list)

    @property
    def passed(self) -> list[MatrixCell]:
        return [c for c in self.cells if c.ok]

    @property
    def failed(self) -> list[MatrixCell]:
        return [c for c in self.cells if not c.ok]

    @property
    def divergent(self) -> bool:
        """True when some matrix targets compile cleanly and others fail."""
        return bool(self.passed) and bool(self.failed)

    def to_dict(self) -> dict:
        return {
            "toolchain": self.toolchain,
            "total": len(self.cells),
            "passed": len(self.passed),
            "failed": len(self.failed),
            "divergent": self.divergent,
            "cells": [c.to_dict() for c in self.cells],
        }

    def summary(self) -> str:
        lines = [f"MSL compile matrix ({self.toolchain}): {len(self.passed)}/{len(self.cells)} passed"]
        for c in self.cells:
            status = "OK" if c.ok else f"FAIL ({c.first_error[:120]})"
            extra = []
            if c.air_verified is not None:
                extra.append(f"verify={'ok' if c.air_verified else 'fail'}")
            if c.air_parsed is not None:
                extra.append(f"lean-parse={'ok' if c.air_parsed else 'fail'}")
            tail = f" [{' '.join(extra)}]" if extra else ""
            lines.append(f"  {c.target.label()}: {status}{tail}")
        return "\n".join(lines)

    def to_findings(self, source_label: str = "<msl>") -> list[Finding]:
        """Turn matrix compilation failures into Lean-decided `kernel-build-failed` findings.

        Because matrix probes compile offline (no recorded process exited non-zero),
        Lean's `verdictcheck` `build-fail` rule caps every matrix failure at SUSPECT.
        """
        out: list[Finding] = []
        for c in self.failed:
            api = f"metal -sdk {c.target.sdk} -std={c.target.std}"
            ans = verdict.decide("the MSL matrix build failure", {
                "op": "build-fail",
                "kernel": source_label,
                "library_path": source_label,
                "caller_image": "",
                "error": c.error,
                "name": source_label,
                "stderr_tail": "",
                "exit_code": 0,
            })
            tier = DEFINITE if str(ans.get("tier") or "").lower() == DEFINITE else SUSPECT
            why = str(ans.get("why") or "")
            msg = f"MSL matrix compile failed ({c.target.label()}): {c.first_error or 'compile error'}"
            if why:
                msg += f" [{why}]"
            out.append(Finding(
                kind="kernel-build-failed",
                tier=tier,
                kernel=source_label,
                dispatch_origin=f"matrix:{c.target.label()}",
                message=msg,
                details={
                    "source": "build-fail",
                    "build_kind": "matrix",
                    "api": api,
                    "std": c.target.std,
                    "sdk": c.target.sdk,
                    "fast_math": c.target.fast_math,
                    "toolchain": self.toolchain,
                    "error": c.error,
                    "exit_code": 0,
                    "apple": bool(ans.get("apple")),
                    "matched_exit": bool(ans.get("matched_exit")),
                    "lean": f"verified: verdictcheck build-fail ({why})",
                },
            ))
        return out


def _first_error_line(stderr: str) -> str:
    for line in stderr.splitlines():
        s = line.strip()
        if "error:" in s:
            return s
    for line in stderr.splitlines():
        s = line.strip()
        if s:
            return s
    return ""


def _lean_can_parse_air(ll_path: Path) -> bool:
    text = ll_path.read_text(errors="replace")
    (ans,) = verdict.ask([{"op": "lint", "text": text}])
    return "error" not in ans


def compile_matrix(
    path: Union[str, Path, None] = None,
    *,
    text: Optional[str] = None,
    stds: Optional[Sequence[str]] = None,
    sdks: Optional[Sequence[str]] = None,
    fast_math_modes: Sequence[bool] = (False,),
    include_dirs: Sequence[Union[str, Path]] = (),
    defines=None,
    extra_flags: Sequence[str] = (),
    verify_air_ir: bool = False,
    check_lean_parse: bool = False,
    out_dir: Optional[Union[str, Path]] = None,
) -> MatrixResult:
    """Compile MSL across `(sdk, std, fast_math)` targets supported by the local toolchain."""
    if (path is None) == (text is None):
        raise TypeError("compile_matrix: give exactly one of path and text=")

    chosen_sdks = list(sdks) if sdks is not None else available_sdks(("macosx",))
    if not chosen_sdks:
        chosen_sdks = ["macosx"]

    cells: list[MatrixCell] = []
    for sdk in chosen_sdks:
        sdk_stds = list(stds) if stds is not None else supported_stds(sdk=sdk)
        for std in sdk_stds:
            for fm in fast_math_modes:
                target = MatrixTarget(std=std, sdk=sdk, fast_math=bool(fm))
                try:
                    ll = compile_metal(
                        path,
                        text=text,
                        include_dirs=include_dirs,
                        defines=defines,
                        std=std,
                        fast_math=bool(fm),
                        extra_flags=extra_flags,
                        out_dir=out_dir,
                        sdk=sdk,
                    )
                except CompileError as exc:
                    err = exc.stderr or str(exc)
                    cells.append(MatrixCell(
                        target=target,
                        ok=False,
                        error=err,
                        first_error=_first_error_line(err),
                    ))
                    continue

                verified: Optional[bool] = None
                if verify_air_ir:
                    v_ok, _v_msg = verify_air(ll)
                    verified = bool(v_ok)
                parsed: Optional[bool] = None
                if check_lean_parse:
                    parsed = _lean_can_parse_air(ll)
                cells.append(MatrixCell(
                    target=target,
                    ok=True,
                    ll_path=ll,
                    air_verified=verified,
                    air_parsed=parsed,
                ))

    return MatrixResult(toolchain=toolchain_version(), cells=cells)
