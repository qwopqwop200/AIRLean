"""Frozen public contract verification (`tests/contracts/api-v1.json`).

Verifies every frozen public Python symbol & signature, C recorder export in `interpose.m`,
all 43 CLI entries (root `airlean` + 42 subcommands) & flags directly against compiled Lean
`airlean-bin cli <cmd> --help`, and every `pytest --airlean*` option in `airlean/pytest_plugin.py`.
"""
from __future__ import annotations

import dataclasses
import importlib
import inspect
import json
import re
import subprocess
from pathlib import Path

from airlean.lean import exe as leanexe

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = json.loads((ROOT / "tests" / "contracts" / "api-v1.json").read_text(encoding="utf-8"))


def _resolve_python_symbol(dotted: str):
    parts = dotted.split(".")
    for split in range(len(parts), 0, -1):
        try:
            obj = importlib.import_module(".".join(parts[:split]))
            for attr in parts[split:]:
                obj = getattr(obj, attr)
            return obj
        except (ModuleNotFoundError, AttributeError):
            continue
    raise AssertionError(f"contract symbol not found: {dotted}")


def test_python_public_api_contract() -> None:
    for dotted, spec in CONTRACT["python"].items():
        obj = _resolve_python_symbol(dotted)
        if "value" in spec:
            assert obj == spec["value"], f"{dotted}: got {obj!r}, want {spec['value']!r}"
        if "members" in spec:
            if isinstance(obj, (set, frozenset)):
                missing = set(spec["members"]) - set(obj)
                assert not missing, f"{dotted}: missing members {sorted(missing)}"
            else:
                dc_fields = {f.name for f in dataclasses.fields(obj)} if dataclasses.is_dataclass(obj) else set()
                for member in spec["members"]:
                    assert hasattr(obj, member) or member in dc_fields, f"{dotted}: missing member {member}"
        if "params" in spec:
            sig = inspect.signature(obj)
            params = list(sig.parameters.values())
            got = [p.name for p in params]
            want = [p[0] for p in spec["params"]]
            assert got[:len(want)] == want, f"{dotted}: params mismatch got={got} want={want}"
            for extra in params[len(want):]:
                assert extra.default is not inspect.Parameter.empty, f"{dotted}: extra required param {extra.name}"


def test_c_recorder_exports_contract() -> None:
    src = (ROOT / "airlean" / "record" / "interpose.m").read_text(encoding="utf-8")
    for decl in CONTRACT["c"]:
        fn_name = re.search(r"\b(mtlrec_\w+)\s*\(", decl)
        assert fn_name is not None, f"bad C decl in contract: {decl}"
        assert fn_name.group(1) in src, f"missing C export {fn_name.group(1)} in interpose.m"


def test_native_lean_cli_flags_contract() -> None:
    """Every single CLI command and option flag in `api-v1.json` is served natively by `airlean-bin cli`."""
    bin_path = leanexe.require(leanexe.PROD_BIN, "contract test")
    flag_re = re.compile(r"(?<![\w-])(--?[A-Za-z][A-Za-z0-9-]*)")
    for cmd_str, expected_flags in CONTRACT["cli"].items():
        parts = cmd_str.split()[1:]
        proc = subprocess.run([str(bin_path), "cli", *parts, "--help"], capture_output=True, text=True, timeout=30)
        assert proc.returncode == 0, f"{cmd_str} --help failed (rc={proc.returncode}): {proc.stderr}"
        found = set(flag_re.findall(proc.stdout))
        missing = sorted(set(expected_flags) - found)
        assert not missing, f"{cmd_str} --help missing contract flags: {missing}\n{proc.stdout}"


def test_pytest_plugin_options_contract() -> None:
    src = (ROOT / "airlean" / "pytest_plugin.py").read_text(encoding="utf-8")
    for opt in CONTRACT["pytest"]:
        assert f'"{opt}"' in src, f"missing pytest option {opt} in airlean/pytest_plugin.py"
