"""Frozen contracts: the findings schema,
the recording format, the Python API and the recorder's exported C functions, the user
commands' flags, the exit codes and the gate snapshot format stay compatible with their frozen
versions. The policy is docs/compat.md#stability. GPU-free.

The frozen copies are in tests/contracts/. A test here fails on a change that would break a
reader or a caller of the frozen version: a key, name, parameter, flag or format feature
removed, a type or meaning changed, a parameter made required. Additions (a key, a finding
kind, a keyword argument with a default, a dataclass field with a default, a flag, a command)
pass without touching the frozen files. They are extended, by addition only, at a release:
`python tests/cli/test_contracts.py` prints the current API surface of tests/contracts/api-v1.json.
"""
from __future__ import annotations

import dataclasses
import importlib
import inspect
import json
import re
import sys
from pathlib import Path

import pytest

TESTS = Path(__file__).resolve().parents[1]
REPO = TESTS.parent
FROZEN = TESTS / "contracts"


# --------------------------------------------------------------------------- findings schema

def schema_breaks(old: dict, new: dict, where: str = "$") -> list[str]:
    """Where JSON Schema `new` is not a compatible extension of `old`: a reader written for
    `old` must read every document valid under `new`. So `new` keeps every property, required
    key, type, const and enum of `old`, and may add properties and required keys."""
    out = []
    for k in ("type", "const", "enum", "$ref"):
        if old.get(k) != new.get(k):
            out.append(f"{where}: {k} {old.get(k)!r} -> {new.get(k)!r}")
    out += [f"{where}: {k} no longer required" for k in old.get("required", []) if k not in new.get("required", [])]
    for k, sub in old.get("properties", {}).items():
        if k not in new.get("properties", {}):
            out.append(f"{where}.{k}: removed")
        else:
            out += schema_breaks(sub, new["properties"][k], f"{where}.{k}")
    for k in ("items", "additionalProperties"):
        if isinstance(old.get(k), dict):
            out += schema_breaks(old[k], new.get(k) or {}, f"{where}.{k}")
    for k, sub in old.get("$defs", {}).items():
        out += schema_breaks(sub, new.get("$defs", {}).get(k, {}), f"#/$defs/{k}")
    return out


AUX_SCHEMAS = (
    "doctor-v1.json",
    "explain-v1.json",
    "diff-v1.json",
    "stream-v1.json",
    "osv-v1.json",
    "diagnostics-v1.json",
    "recording-v2.json",
    "hw-profile-v1.json",
)


@pytest.mark.parametrize("name", AUX_SCHEMAS)
def test_auxiliary_schemas_extend_frozen_v1(name: str):
    old = json.loads((FROZEN / name).read_text())
    new = json.loads((REPO / "docs/schema" / name).read_text())
    assert isinstance(new.get("$id"), str) and new["$id"].endswith(f"/{name}")
    assert schema_breaks(old, new) == []


def test_findings_schema_extends_the_frozen_v1():
    old = json.loads((FROZEN / "findings-v1.json").read_text())
    new = json.loads((REPO / "docs/schema/findings-v1.json").read_text())
    assert isinstance(new.get("$id"), str) and new["$id"].endswith("/findings-v1.json")
    assert new["properties"]["schema_version"] == {"const": 1}
    assert schema_breaks(old, new) == []


def test_schema_check_sees_breaking_changes():
    old = json.loads((FROZEN / "findings-v1.json").read_text())
    new = json.loads(json.dumps(old))
    new["properties"]["zz_new"] = {"type": "string"}
    new["required"].append("zz_new")
    new["$defs"]["finding"]["properties"]["details"]["properties"]["zz"] = {"type": "object"}
    assert schema_breaks(old, new) == []                 # additions are compatible
    new["$defs"]["finding"]["properties"]["tier"]["enum"].append("performance")
    new["$defs"]["finding"]["required"].remove("group")
    del new["properties"]["coverage"]["properties"]["full"]
    new["properties"]["exit_code"]["type"] = "string"
    assert len(schema_breaks(old, new)) == 4


# --------------------------------------------------------------------------- Python API

POSITIONAL = ("positional_only", "positional_or_keyword")


def resolve(name: str):
    """The object of a dotted name, e.g. airlean.record.recorder.record or airlean.Analysis.bugs."""
    parts = name.split(".")
    for i in range(len(parts), 0, -1):
        try:
            obj = importlib.import_module(".".join(parts[:i]))
        except ModuleNotFoundError:
            continue
        for p in parts[i:]:
            obj = getattr(obj, p)
        return obj
    raise ImportError(name)


def params(obj) -> list:
    """[name, kind, default] per parameter. Only switch defaults (None, True, False) are kept;
    any other default is "...": tuning values (limits, worker counts) may change."""
    out = []
    for p in inspect.signature(obj).parameters.values():
        d = p.default
        default = None if d is p.empty else repr(d) if d is None or isinstance(d, bool) else "..."
        out.append([p.name, p.kind.name.lower(), default])
    return out


def fields(cls) -> list[str]:
    return [f.name for f in dataclasses.fields(cls)] if dataclasses.is_dataclass(cls) else []


def describe(name: str) -> dict:
    """What a caller relies on: a class's bases, public members and constructor (dataclasses),
    a function's parameters, a set's members, a constant's value."""
    obj = resolve(name)
    if inspect.isclass(obj):
        out = {"bases": [b.__name__ for b in obj.__mro__[1:] if b is not object],
               "members": sorted({m for m in vars(obj) if not m.startswith("_")} | set(fields(obj)))}
        if dataclasses.is_dataclass(obj):
            out["params"] = params(obj)
        return out
    if callable(obj):
        return {"params": params(obj)}
    if isinstance(obj, (set, frozenset, dict)):
        return {"members": sorted(obj)}
    return {"value": obj}


def methods(name: str) -> list[str]:
    """The public methods of class `name` (none for other objects)."""
    obj = resolve(name)
    if not inspect.isclass(obj):
        return []
    return [f"{name}.{m}" for m in sorted(vars(obj)) if not m.startswith("_") and m not in fields(obj)
            and callable(getattr(obj, m))]


def signature_breaks(old: list, new: list, dataclass: bool) -> list[str]:
    """How a call valid against `old` parameters can fail against `new`. Positional parameters
    keep their order, every parameter stays (a keyword-only one may become positional-or-keyword),
    a switch default stays, any default stays a default, and a new parameter has a default.
    Dataclass fields with a default are passed by keyword (docs/compat.md), so only the order
    of the fields without one counts."""
    def norm(ps):
        return [[n, "keyword_only" if dataclass and k == "positional_or_keyword" and d is not None else k, d]
                for n, k, d in ps]
    old, new = norm(old), norm(new)
    out = []
    pos_old = [n for n, k, _ in old if k in POSITIONAL]
    pos_new = [n for n, k, _ in new if k in POSITIONAL]
    if pos_new[:len(pos_old)] != pos_old:
        out.append(f"positional parameters {pos_old} -> {pos_new}")
    by_name = {n: (k, d) for n, k, d in new}
    for n, k, d in old:
        if n not in by_name:
            out.append(f"{n} removed")
            continue
        k2, d2 = by_name[n]
        if k2 != k and not (k == "keyword_only" and k2 == "positional_or_keyword"):
            out.append(f"{n}: {k} -> {k2}")
        if d is not None and (d2 is None or (d != "..." and d2 != d)):
            out.append(f"{n}: default {d} -> {d2}")
    old_names = {n for n, _, _ in old}
    out += [f"{n}: new and required" for n, k, d in new
            if n not in old_names and d is None and not k.startswith("var_")]
    return out


def api_breaks(old: dict, new: dict) -> list[str]:
    """How code written against describe() output `old` can break against `new`."""
    out = []
    if "value" in old and old["value"] != new.get("value"):
        out.append(f"value {old['value']!r} -> {new.get('value')!r}")
    for k in ("members", "bases"):
        out += [f"{k[:-1]} {m} removed" for m in old.get(k, []) if m not in new.get(k, [])]
    if "params" in old:
        out += signature_breaks(old["params"], new.get("params", []), dataclass="bases" in old)
    return out


def surface(names) -> dict:
    """describe() of every name and of the public methods of the classes among them."""
    names = set(names)
    names |= {m for n in list(names) for m in methods(n)}
    return {n: describe(n) for n in sorted(names)}


API = json.loads((FROZEN / "api-v1.json").read_text())


@pytest.mark.parametrize("name", sorted(API["python"]))
def test_python_api_is_compatible_with_v1(name):
    try:
        now = describe(name)
    except (ImportError, AttributeError):
        pytest.fail(f"{name} is gone")
    assert api_breaks(API["python"][name], now) == []


def test_no_exported_name_is_dropped():
    """No frozen top-level name leaves airlean.__all__ (docs/api.md); new names may join it."""
    import airlean
    frozen = {n.split(".")[1] for n in API["python"] if n.count(".") == 1 and n.startswith("airlean.")}
    assert sorted(frozen - set(airlean.__all__)) == []


def test_api_check_sees_breaking_changes():
    def f(a, b, *, c=None, d=1, **kw): ...
    old = {"params": params(f)}

    def g(a, b, e=False, *, c=None, d=2, f=None, **kw): ...      # a new defaulted parameter, a tuning default
    assert api_breaks(old, {"params": params(g)}) == []

    def h(b, a, *, c=True, e, **kw): ...
    assert api_breaks(old, {"params": params(h)}) == [
        "positional parameters ['a', 'b'] -> ['b', 'a']", "c: default None -> True", "d removed",
        "e: new and required"]
    assert api_breaks({"members": ["x", "y"], "value": 1}, {"members": ["y", "z"], "value": 2}) == [
        "value 1 -> 2", "member x removed"]


def test_dataclass_fields_with_defaults_may_be_added_anywhere():
    @dataclasses.dataclass
    class A:
        kind: str
        line: int = 0

    @dataclasses.dataclass
    class B:
        kind: str
        new: int = 0
        line: int = 0
    assert signature_breaks(params(A), params(B), dataclass=True) == []
    assert signature_breaks(params(A), params(B), dataclass=False) == [
        "positional parameters ['kind', 'line'] -> ['kind', 'new', 'line']"]


def test_recorder_exports_its_frozen_c_functions():
    """The functions of docs/api.md "The recorder's exported functions", by their C signature."""
    src = " ".join((REPO / "airlean/record/interpose.m").read_text().split())
    doc = " ".join((REPO / "docs/api.md").read_text().split())
    for sig in API["c"]:
        assert f'__attribute__((visibility("default"))) {sig}' in src, sig
        assert f"`{sig}`" in doc, sig


# --------------------------------------------------------------------------- command line

def user_commands() -> list[str]:
    """The user commands of `airlean --help` (developer commands are not part of the contract)."""
    from airlean import cli
    head = cli.__doc__.split("Developer commands")[0]
    return re.findall(r"^  ([a-z][a-z-]*) ", head, re.M)


def cli_flags() -> dict:
    """Option strings per command and sub-action of the parser: "airlean", "airlean rec info"."""
    import argparse

    from airlean import cli
    out = {}

    def walk(parser, name):
        acts = parser._actions
        out[name] = sorted(s for a in acts for s in a.option_strings)
        for a in acts:
            if isinstance(a, argparse._SubParsersAction):
                for sub, p in a.choices.items():
                    walk(p, f"{name} {sub}")
    walk(cli.build_parser(), "airlean")
    return out


def test_user_commands_keep_their_flags():
    now = cli_flags()
    for cmd, flags in API["cli"].items():
        assert cmd in now, f"command {cmd!r} removed"
        assert sorted(set(flags) - set(now[cmd])) == [], cmd


def test_every_user_command_is_frozen():
    assert [c for c in user_commands() if f"airlean {c}" not in API["cli"]] == []


def pytest_flags() -> list[str]:
    """The `--airlean*` command-line options registered by the pytest plugin."""
    from airlean import pytest_plugin

    opts: list[str] = []

    class _FakeGroup:
        def addoption(self, *names, **_kw):
            opts.extend(n for n in names if n.startswith("-"))

    class _FakeParser:
        def getgroup(self, *_a, **_kw):
            return _FakeGroup()

    pytest_plugin.pytest_addoption(_FakeParser())
    return sorted(opts)


def test_pytest_plugin_options_are_frozen():
    now = pytest_flags()
    assert sorted(set(API["pytest"]) - set(now)) == []
    assert sorted(set(now) - set(API["pytest"])) == []


# --------------------------------------------------------------------------- exit codes

def test_exit_codes_are_frozen():
    """Decision D1: the codes, their order of precedence and docs/usage.md#exit-codes's table."""
    from airlean import errors
    assert (errors.OK, errors.FINDINGS, errors.USAGE, errors.UNTRUSTED, errors.TOOL) == (0, 1, 2, 3, 4)
    doc = (REPO / "docs/usage.md").read_text().split("\n## Exit codes\n", 1)[1].split("\n## ", 1)[0]
    assert [int(c) for c in re.findall(r"^\| (\d) \|", doc, re.M)] == [2, 1, 4, 3, 0]


# --------------------------------------------------------------------------- recording format

FROZEN_RECORDING = {
    "format": "airlean-recording",
    "major": 2,
    "requires": {"snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"},
}


def test_recording_format_is_frozen():
    """The reader reads format 2 and every older version, and implements every `requires`
    feature a released recorder wrote. Every version in docs/recording-format.md's table has a
    recording in the corpus tests/fixtures/formats/, which test_recording.py reads."""
    from test_recording import FORMATS, VERSIONS

    from airlean.record import reader as recording
    assert recording.FORMAT == FROZEN_RECORDING["format"]
    assert int(recording.FORMAT_VERSION.split(".")[0]) >= FROZEN_RECORDING["major"]
    assert recording.FEATURES >= FROZEN_RECORDING["requires"]
    spec = (REPO / "docs/recording-format.md").read_text()
    assert f"specification of format {recording.FORMAT_VERSION}" in spec
    table = spec.split("## Versions")[1].split("\n## ")[0]
    versions = re.findall(r"^\| ([\d.]+) \|", table, re.M)
    assert recording.FORMAT_VERSION in versions
    assert sorted(f"v{v}" for v in versions) == sorted(p.name for p in FORMATS.iterdir() if p.is_dir()) \
        == sorted(VERSIONS)


# --------------------------------------------------------------------------- gate snapshots

TIERS = {"confirmed", "definite", "suspect"}
# key of a launch entry -> allowed types (docs/benchmark.md, "Snapshot format")
ENTRY = {"launch": (str,), "kernel": (str,), "status": (str, type(None)), "inputs_exact": (bool,),
         "not_analysed": (str, type(None)), "time_limited": (bool,), "findings": (list,),
         "nondeterministic": (list,), "definite_found": (bool,), "tier": (str, type(None)),
         "kind": (str, type(None)), "known": (str, type(None))}


def snapshot_errors(snap: dict) -> list[str]:
    """Where a golden or gate snapshot breaks format 1 (docs/benchmark.md#snapshot-format)."""
    out = []
    if snap.get("format", 1) != 1:
        out.append(f"format {snap['format']}")
    if not isinstance(snap.get("case"), str) or not isinstance(snap.get("launches"), list):
        return out + ["no case or launches"]
    names = [e.get("launch") for e in snap["launches"]]
    if len(set(names)) != len(names) or not all(isinstance(n, str) for n in names):
        out.append("launch names not unique strings")
    for e in snap["launches"]:
        out += [f"{e.get('launch')}: {k}" for k, v in e.items() if k in ENTRY and not isinstance(v, ENTRY[k])]
        for f in e.get("findings", []) + e.get("nondeterministic", []):
            if not ({"kind", "tier", "kernel", "line"} <= set(f) and f["tier"] in TIERS):
                out.append(f"{e['launch']}: finding {f}")
    return out


def test_committed_snapshots_have_format_1():
    files = [p for p in (REPO / "tests/golden").glob("*.json") if p.name != "ledger.json"]
    files += list((REPO / "tests/golden/gpu").glob("*.json"))
    assert len(files) > 50
    bad = {p.name: e for p in files if (e := snapshot_errors(json.loads(p.read_text())))}
    assert bad == {}


def test_snapshot_check_sees_a_broken_snapshot():
    good = {"case": "c", "launches": [{"launch": "case", "status": "detected", "time_limited": False},
                                      {"launch": "k", "findings": [{"kind": "race", "tier": "definite",
                                                                    "kernel": "k", "line": 3}]}]}
    assert snapshot_errors(good) == []
    assert snapshot_errors({**good, "format": 2}) == ["format 2"]
    bad = json.loads(json.dumps(good))
    bad["launches"][1]["findings"][0]["tier"] = "maybe"
    bad["launches"].append({"launch": "k", "time_limited": "no"})
    assert len(snapshot_errors(bad)) == 3


# --------------------------------------------------------------------------- M2 JSON output schemas

def test_m2_all_machine_json_schemas_validate_live_outputs(tmp_path):
    """Every machine-consumed JSON output (`diff`, `stream`, `osv`, `diagnostics`, `findings`,
    and PR #123/#127/#134 `recording-v2` lines) validates against its Draft 2020-12 JSON Schema."""
    import jsonschema

    from airlean.dispatch import DEFINITE, SUSPECT, Finding
    from airlean.record import stream
    from airlean.report import diagnostics, diff, osv

    schemas = REPO / "docs" / "schema"

    def _validate(schema_name: str, instance: dict) -> None:
        schema = json.loads((schemas / schema_name).read_text())
        jsonschema.Draft202012Validator.check_schema(schema)
        jsonschema.Draft202012Validator(schema).validate(instance)

    # 1. stream-v1 & findings-v1
    summary = stream.StreamSummary(
        segments_analysed=1,
        segments_dropped=1,
        dropped_reasons=[("seg2.jsonl", "rotated away")],
        findings=[Finding(kind="oob-read", tier=SUSPECT, kernel="k", message="oob", line=12,
                          details={"rule": "out-of-bounds", "source": "sem", "texture_race": False})],
        elapsed_s=0.42,
    )
    stream_doc = summary.to_dict()
    _validate("findings-v1.json", stream_doc)
    _validate("stream-v1.json", stream_doc)

    # 2. diff-v1
    old_doc = json.loads(json.dumps(stream_doc))
    new_doc = json.loads(json.dumps(stream_doc))
    new_doc["findings"][0]["tier"] = DEFINITE
    new_doc["findings"].append({**new_doc["findings"][0], "kernel": "k2", "kind": "race", "tier": SUSPECT})
    diff_doc = diff.diff_documents(old_doc, new_doc)
    _validate("diff-v1.json", diff_doc)

    # 3. osv-v1 (bundle, individual record, and offline check report)
    recs = osv.to_osv_records()
    assert recs, "expected at least one public OSV advisory"
    bundle_path = tmp_path / "osv_bundle.json"
    osv.export_feed(bundle_path, records=recs)
    _validate("osv-v1.json", json.loads(bundle_path.read_text()))
    _validate("osv-v1.json", recs[0])
    check_doc = osv.check_versions({"mlx": "0.32.4", "torch": "2.9.1"}, records=recs)
    _validate("osv-v1.json", check_doc)

    # 4. diagnostics-v1
    diag_doc = {
        "schema": "airlean-diagnostics",
        "schema_version": 1,
        "tiered": False,
        "diagnostics": [
            diagnostics.Diagnostic("gpu-timeout", "CB 1 timed out", {"cb": 1}).to_dict(),
            diagnostics.Diagnostic("resource-growth", "buffers grew", {"pid": 7}).to_dict(),
            diagnostics.Diagnostic("kernel-selection-nondeterminism", "order changed", {}).to_dict(),
            diagnostics.Diagnostic("zero-work-dispatch", "empty grid", {"seq": 1}).to_dict(),
            diagnostics.Diagnostic("threadgroup-underutilization", "1 thread per tg", {"seq": 2}).to_dict(),
            diagnostics.Diagnostic("command-buffer-fragmentation", "1 dispatch per cb", {"cbs": 10}).to_dict(),
        ],
    }
    _validate("diagnostics-v1.json", diag_doc)

    # 5. recording-v2 (PR #123/#127/#134 dispatch & event lines)
    rec_dispatch = {
        "fmt": 2,
        "kernel": "tex_kernel",
        "dispatch_kind": "threads",
        "grid": [8, 1, 1],
        "threads_per_threadgroup": [8, 1, 1],
        "buffers": [{"index": 0, "length": 64, "alloc_length": 64, "buffer_id": "b0", "resident": "use"}],
        "textures": [{"index": 0, "type": 2, "pixel_format": 125, "width": 8, "height": 1, "depth": 1,
                      "sparse": False, "buffer": "b0", "buffer_offset": 0, "bytes_per_row": 32}],
        "samplers": [{"index": 0}],
        "function_tables": [{"index": 1, "size": 2, "entries": ["fn_a", None]}],
        "preloaded_libraries": [{"install_name": "libfoo.metallib"}],
        "nil_buffers": [3],
        "indirect_args": {"buffer": "b0", "offset": 0},
        "icb_range_pending": {"call": 1, "cmd": 0},
    }
    _validate("recording-v2.json", rec_dispatch)
    for ev in (
        {"ev": "opaque_pass", "n": 1, "cb": 1, "kind": "render"},
        {"ev": "ml_dispatch", "n": 2, "cb": 1, "enc": 2},
        {"ev": "buffer_free", "n": 3, "uid": 99},
        {"ev": "allocator_reset", "n": 4, "uid": 10, "pending": [1]},
    ):
        _validate("recording-v2.json", ev)
    for meta in (
        {"phase": "start", "format": "airlean-recording", "format_version": "2.5",
         "requires": ["snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"],
         "commit_recheck": True, "dispatches": 0, "command_buffers": 0},
        {"phase": "cb-checked", "cb": 1},
    ):
        _validate("recording-v2.json", meta)


if __name__ == "__main__":       # the current surface, to extend tests/contracts/api-v1.json at a release
    sys.path.insert(0, str(REPO))
    import airlean
    names = (
        set(API["python"])
        | {f"airlean.{n}" for n in airlean.__all__}
        | {"airlean.errors.ToolError", "airlean.errors.FAIL_ON"}
    )
    user = {"airlean", *(f"airlean {c}" for c in user_commands())}
    cli = {c: f for c, f in cli_flags().items() if " ".join(c.split()[:2]) in user}
    text = json.dumps({"python": surface(names), "c": API["c"], "cli": cli, "pytest": pytest_flags()}, indent=1)
    print(re.sub(r"\[[^\[\]{}]*\]", lambda m: json.dumps(json.loads(m.group())), text))   # lists of scalars on one line
