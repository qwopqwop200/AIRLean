"""Rattle-inspired `--mutate-check` spec sanity gate backed by Lean `utilcmd`."""
from __future__ import annotations

import tempfile
from collections.abc import Callable
from dataclasses import field, make_dataclass
from pathlib import Path
from typing import Any

from airlean.errors import UsageError
from airlean.lean import corecmd

__all__ = ["MutantOutcome", "MutateCheckReport", "mutate_air_text", "mutate_check"]

MutantOutcome = make_dataclass(
    "MutantOutcome",
    [("name", str), ("status", str), ("killed", bool), ("reason", str, ""),
     ("result", dict[str, Any], field(default_factory=dict))],
    frozen=True,
    namespace={"to_dict": lambda self: {"name": self.name, "status": self.status,
                                        "killed": self.killed, "reason": self.reason}},
)
MutateCheckReport = make_dataclass(
    "MutateCheckReport",
    [("kernel", str), ("total_mutants", int), ("killed_mutants", list[MutantOutcome]),
     ("survived_mutants", list[MutantOutcome]), ("passed", bool)],
    frozen=True,
    namespace={"to_dict": lambda self: {
        "schema": "airlean-mutate-check", "schema_version": 1, "kernel": self.kernel, "passed": self.passed,
        "total_mutants": self.total_mutants, "killed_count": len(self.killed_mutants),
        "survived_count": len(self.survived_mutants),
        "killed_mutants": [m.to_dict() for m in self.killed_mutants],
        "survived_mutants": [m.to_dict() for m in self.survived_mutants],
    }},
)

def _extract_kernel_from_spec(spec_text: str) -> str:
    for raw in spec_text.splitlines():
        if len(parts := raw.split("#", 1)[0].strip().split()) >= 2 and parts[0] == "kernel":
            return parts[1]
    return ""

def mutate_air_text(
    air_text: str, *, kernel: str | None = None, max_mutants: int | None = None,
) -> list[tuple[str, str]]:
    req: dict[str, Any] = {"source": air_text, **({"kernel": kernel} if kernel is not None else {}),
                           **({"max_mutants": max_mutants} if max_mutants is not None else {})}
    ans = corecmd.ask("utilcmd", "mutate_gen", **req)
    return [(str(m["name"]), str(m["source"])) for m in (ans.get("mutants") or ())]

def mutate_check(
    ll_path: str | Path, spec_text: str | Path, *,
    prove_fn: Callable[[Path, Path], dict[str, Any]] | None = None,
    max_mutants: int = 8, timeout: int = 30, samples: int = 8,
) -> MutateCheckReport:
    from airlean.checks import prove as prove_mod

    src_path = Path(ll_path)
    if not src_path.is_file():
        raise UsageError(f"AIR/Metal source file not found: {ll_path}")
    if isinstance(spec_text, Path):
        if not spec_text.is_file():
            raise UsageError(f"spec file not found: {spec_text}")
        spec_body = spec_text.read_text(encoding="utf-8")
    elif isinstance(spec_text, str):
        p = Path(spec_text) if "\n" not in spec_text else None
        spec_body = p.read_text(encoding="utf-8") if p and p.is_file() else spec_text
    else:
        raise UsageError(f"spec_text must be a str or Path, got {type(spec_text).__name__}")
    if not spec_body.strip():
        raise UsageError("spec_text is empty")

    kernel = _extract_kernel_from_spec(spec_body)
    actual_ll = src_path if src_path.suffix == ".ll" else prove_mod.air_of(src_path)
    mutants = mutate_air_text(actual_ll.read_text(encoding="utf-8"), kernel=kernel or None, max_mutants=max_mutants)
    runner = prove_fn or (lambda m, s: prove_mod.prove(m, s, timeout=timeout, samples=samples, use_cache=False))
    killed, survived = [], []
    with tempfile.TemporaryDirectory(prefix="airlean-mutate-check-") as td:
        tdir = Path(td)
        spec_file = tdir / "check.spec"
        spec_file.write_text(spec_body, encoding="utf-8")
        for idx, (mname, mair) in enumerate(mutants):
            mut_file = tdir / f"mutant_{idx}.ll"
            mut_file.write_text(mair, encoding="utf-8")
            res = runner(mut_file, spec_file)
            status, ce = str(res.get("status", "unknown")), res.get("counterexample")
            reason = str(res.get("reason", "")) or (str(ce.get("kind", "")) if isinstance(ce, dict) else "")
            cls = corecmd.ask("utilcmd", "mutate_classify", status=status, reason=reason,
                              has_counterexample=isinstance(ce, dict), has_proof_refutation=(status == "refuted"))
            outcome = MutantOutcome(mname, status, bool(cls.get("killed")), reason, dict(res))
            (killed if outcome.killed else survived).append(outcome)
    return MutateCheckReport(kernel, len(mutants), killed, survived, bool(mutants) and not survived)
