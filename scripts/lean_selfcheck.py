#!/usr/bin/env python3
"""Dev-only fast-vs-reference Lean differential self-check & Herd7 ``strictskip`` ablation driver.

Implements two complementary developer diagnostics:
  1. LKV ``SelfCheck``-style differential comparison (``compare_fast_vs_ref``) that compares an
     optimized evaluator/checker against a reference evaluator/checker field-by-field over a suite
     of cases and reports exact field-level mismatches.
  2. Herd7 ``strictskip`` single-rule ablation (``run_strictskip_ablation``) that disables one
     named rule at a time in diagnostic mode to identify which rule enforces each verdict.
     Ablation output is strictly non-tiered and dev-only: it NEVER emits ``CONFIRMED`` or
     ``DEFINITE`` verdicts.

All CLI execution is guarded under ``if __name__ == "__main__":`` so this module is spawn-safe.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from collections.abc import Callable, Iterable, Sequence
from typing import Any

DIAGNOSTIC_TIER = "diagnostic"
FORBIDDEN_DIAGNOSTIC_TIERS = frozenset({"confirmed", "definite"})
DEFAULT_IGNORE_FIELDS = ("ms", "elapsed_ms", "wall_ms")

_UNSET = object()
_MISSING = object()


def _field_equal(a: Any, b: Any) -> bool:
    """Strict structural equality for verdict fields (distinguishes bool/int and NaN/signed zero)."""
    if a is _MISSING or b is _MISSING:
        return a is b
    if isinstance(a, bool) or isinstance(b, bool):
        return type(a) is type(b) and a == b
    if isinstance(a, float) and isinstance(b, float):
        if math.isnan(a) and math.isnan(b):
            return True
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if isinstance(a, dict) and isinstance(b, dict):
        if a.keys() != b.keys():
            return False
        return all(_field_equal(a[k], b[k]) for k in a)
    if isinstance(a, (list, tuple)) and isinstance(b, (list, tuple)):
        if len(a) != len(b):
            return False
        return all(_field_equal(x, y) for x, y in zip(a, b))
    return a == b


def _normalize_verdict(v: Any) -> dict[str, Any]:
    """Normalize an evaluator/checker return value to a field dictionary."""
    if isinstance(v, dict):
        return dict(v)
    return {"value": v}


def _display_val(v: Any) -> Any:
    return "<missing>" if v is _MISSING else v


def _case_id(case: Any, idx: int) -> str:
    if isinstance(case, dict):
        for key in ("id", "name", "case"):
            val = case.get(key)
            if isinstance(val, str) and val:
                return val
    return f"case-{idx}"


def compare_fast_vs_ref(
    cases: Iterable[Any],
    fast_fn: Callable[[Any], Any],
    ref_fn: Callable[[Any], Any],
    *,
    fields: Sequence[str] | None = None,
    ignore_fields: Sequence[str] = DEFAULT_IGNORE_FIELDS,
) -> dict[str, Any]:
    """Compare an optimized checker/evaluator (``fast_fn``) against a reference (``ref_fn``)
    field-by-field across ``cases``.

    Returns a dictionary with keys:
      - ``matches`` (``int``): number of cases where all compared fields agreed.
      - ``mismatches`` (``list[dict]``): detailed field-level diffs for disagreeing cases.
      - ``total`` (``int``): total number of evaluated cases.
      - ``ok`` (``bool``): ``True`` iff ``mismatches`` is empty.
    """
    ignored = frozenset(ignore_fields)
    matches = 0
    mismatches: list[dict[str, Any]] = []
    total = 0

    for idx, case in enumerate(cases):
        total += 1
        cid = _case_id(case, idx)
        fast_err: str | None = None
        ref_err: str | None = None
        fast_raw: Any = None
        ref_raw: Any = None

        try:
            fast_raw = fast_fn(case)
        except Exception as exc:  # noqa: BLE001
            fast_err = f"{type(exc).__name__}: {exc}"

        try:
            ref_raw = ref_fn(case)
        except Exception as exc:  # noqa: BLE001
            ref_err = f"{type(exc).__name__}: {exc}"

        if fast_err is not None or ref_err is not None:
            if fast_err == ref_err:
                matches += 1
            else:
                mismatches.append({
                    "id": cid,
                    "index": idx,
                    "diffs": {
                        "error": {"fast": fast_err, "ref": ref_err},
                    },
                })
            continue

        fast_d = _normalize_verdict(fast_raw)
        ref_d = _normalize_verdict(ref_raw)
        if fields is not None:
            keys = [k for k in fields if k not in ignored]
        else:
            keys = sorted((set(fast_d) | set(ref_d)) - ignored)

        diffs: dict[str, dict[str, Any]] = {}
        for k in keys:
            fv = fast_d.get(k, _MISSING)
            rv = ref_d.get(k, _MISSING)
            if not _field_equal(fv, rv):
                diffs[k] = {"fast": _display_val(fv), "ref": _display_val(rv)}

        if diffs:
            mismatches.append({
                "id": cid,
                "index": idx,
                "diffs": diffs,
            })
        else:
            matches += 1

    return {
        "matches": matches,
        "mismatches": mismatches,
        "total": total,
        "ok": len(mismatches) == 0,
    }


def _sanitize_diagnostic_value(val: Any) -> Any:
    """Strip any ``CONFIRMED`` / ``DEFINITE`` verdict tier tokens from diagnostic ablation data."""
    if isinstance(val, str):
        if val.strip().lower() in FORBIDDEN_DIAGNOSTIC_TIERS:
            return DIAGNOSTIC_TIER
        return val
    if isinstance(val, dict):
        out: dict[str, Any] = {}
        for k, v in val.items():
            if k == "tier" and isinstance(v, str) and v.strip().lower() in FORBIDDEN_DIAGNOSTIC_TIERS:
                out[k] = DIAGNOSTIC_TIER
            else:
                out[k] = _sanitize_diagnostic_value(v)
        return out
    if isinstance(val, list):
        return [_sanitize_diagnostic_value(x) for x in val]
    if isinstance(val, tuple):
        return [_sanitize_diagnostic_value(x) for x in val]
    return val


def _contains_forbidden_tier(obj: Any) -> bool:
    if isinstance(obj, str):
        return obj.strip().lower() in FORBIDDEN_DIAGNOSTIC_TIERS
    if isinstance(obj, dict):
        return any(_contains_forbidden_tier(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return any(_contains_forbidden_tier(x) for x in obj)
    return False


def run_strictskip_ablation(
    rules: list[str],
    eval_without_rule: Callable[[str | None], Any],
    *,
    baseline: Any = _UNSET,
) -> list[dict[str, Any]]:
    """Herd7 ``strictskip`` single-rule ablation diagnostic.

    Disables one named rule from ``rules`` at a time via ``eval_without_rule(rule)`` to identify
    which exact rule enforces the baseline verdict. Strictly dev-only and non-tiered: never emits
    ``CONFIRMED`` or ``DEFINITE`` anywhere in its returned records.
    """
    if baseline is _UNSET:
        try:
            raw_base = eval_without_rule(None)
        except (KeyError, TypeError, ValueError):
            raw_base = _MISSING
    else:
        raw_base = baseline

    has_base = raw_base is not _MISSING
    sanitized_base = None if not has_base else _sanitize_diagnostic_value(raw_base)
    results: list[dict[str, Any]] = []

    for rule in rules:
        if not isinstance(rule, str) or not rule.strip():
            raise ValueError(f"strictskip rule name must be a non-empty str, got {rule!r}")
        raw_outcome = eval_without_rule(rule)
        changed = (not _field_equal(raw_outcome, raw_base)) if has_base else None
        sanitized_outcome = _sanitize_diagnostic_value(raw_outcome)
        row = {
            "rule": rule,
            "mode": "strictskip-ablation",
            "diagnostic_only": True,
            "tier": DIAGNOSTIC_TIER,
            "baseline": sanitized_base,
            "outcome": sanitized_outcome,
            "changed": changed,
            "enforces_verdict": bool(changed) if changed is not None else False,
        }
        if _contains_forbidden_tier(row):
            raise AssertionError(f"strictskip ablation must never emit CONFIRMED/DEFINITE: {row!r}")
        results.append(row)

    return results


def _run_self_test() -> dict[str, Any]:
    """Deterministic, GPU-free self-test verifying fast-vs-ref comparison and strictskip ablation."""
    cases = [
        {"id": "oob-write-neg1", "offset": -4, "size": 16, "in_bounds": False},
        {"id": "inbounds-store", "offset": 8, "size": 16, "in_bounds": True},
        {"id": "relu-neg-zero", "input_bits": 0x80000000, "fmax": True, "sign_bit": 0},
        {"id": "select-clean-arm", "poison_selected": False, "finding": None},
    ]

    def ref_eval(case: dict[str, Any]) -> dict[str, Any]:
        if "offset" in case:
            oob = case["offset"] < 0 or case["offset"] >= case["size"]
            return {
                "verdict": "oob-write" if oob else "clean",
                "offset": case["offset"],
                "size": case["size"],
                "ms": 12.4,
            }
        if "input_bits" in case:
            return {"verdict": "clean", "sign_bit": 0 if case["fmax"] else 1, "ms": 3.1}
        return {"verdict": "poison-use" if case["poison_selected"] else "clean", "ms": 1.0}

    def fast_eval_ok(case: dict[str, Any]) -> dict[str, Any]:
        out = dict(ref_eval(case))
        out["ms"] = 0.2  # ignored timing field
        return out

    def fast_eval_buggy(case: dict[str, Any]) -> dict[str, Any]:
        out = dict(ref_eval(case))
        if case["id"] == "oob-write-neg1":
            out["verdict"] = "clean"
        return out

    agree = compare_fast_vs_ref(cases, fast_eval_ok, ref_eval)
    if not agree["ok"] or agree["matches"] != len(cases) or agree["mismatches"]:
        raise AssertionError(f"agreeing self-check unexpectedly failed: {agree!r}")

    diverged = compare_fast_vs_ref(cases, fast_eval_buggy, ref_eval)
    if (
        diverged["ok"]
        or diverged["matches"] != len(cases) - 1
        or len(diverged["mismatches"]) != 1
        or diverged["mismatches"][0]["id"] != "oob-write-neg1"
        or "verdict" not in diverged["mismatches"][0]["diffs"]
    ):
        raise AssertionError(f"planted mismatch was not accurately detected: {diverged!r}")

    rules = [
        "release-acquire-hb",
        "device-fence-hb",
        "same-value-ww-benign",
        "threadgroup-barrier-space",
    ]

    # Model a message-passing litmus test synchronized solely by release-acquire atomics:
    # disabling `release-acquire-hb` flips the outcome from "ordered" to "race-exposed";
    # disabling any other rule leaves the outcome "ordered". Also feed a raw "CONFIRMED"
    # tier token to verify strict sanitization strips it to "diagnostic".
    def mp_eval_without(skipped: str | None) -> dict[str, Any]:
        if skipped == "release-acquire-hb":
            return {"status": "race-exposed", "tier": "CONFIRMED"}
        return {"status": "ordered", "tier": "DEFINITE"}

    ablation = run_strictskip_ablation(rules, mp_eval_without)
    enforcing = [row["rule"] for row in ablation if row["enforces_verdict"]]
    if enforcing != ["release-acquire-hb"]:
        raise AssertionError(f"expected ['release-acquire-hb'] to enforce verdict, got {enforcing!r}")
    for row in ablation:
        if row["tier"] != DIAGNOSTIC_TIER or not row["diagnostic_only"]:
            raise AssertionError(f"ablation row violated non-tiered invariant: {row!r}")
        if _contains_forbidden_tier(row):
            raise AssertionError(f"forbidden tier leaked into ablation row: {row!r}")

    return {
        "self_test": "ok",
        "agree_matches": agree["matches"],
        "planted_mismatches": len(diverged["mismatches"]),
        "ablation_rules": len(ablation),
        "ablation_enforcing": enforcing,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Dev-only Lean fast-vs-ref differential self-check & Herd7 strictskip ablation.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run deterministic GPU-free self-test of compare_fast_vs_ref and run_strictskip_ablation.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit JSON output.",
    )
    args = parser.parse_args(argv)

    if not args.self_test:
        parser.print_help()
        return 0

    summary = _run_self_test()
    if args.json:
        print(json.dumps(summary, sort_keys=True))
    else:
        print(
            f"lean_selfcheck self-test ok: "
            f"agree={summary['agree_matches']} "
            f"planted_mismatches={summary['planted_mismatches']} "
            f"ablation_rules={summary['ablation_rules']} "
            f"enforcing={','.join(summary['ablation_enforcing'])}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
