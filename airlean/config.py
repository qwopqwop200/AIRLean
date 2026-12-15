"""The project's configuration file and the suppression file (docs/usage.md#configuration,
docs/usage.md#suppression-file).

Configuration: `airlean.toml`, or the `[tool.airlean]` table of `pyproject.toml`, in the
current folder or the nearest folder above it that has either file. Its keys are the long
options of `check` and `analyze` without the dashes; the command line overrides them.

Suppression: `[[suppress]]` rules, each with a reason, that mark findings as suppressed. A
suppressed finding is still printed and written to every output, marked, and does not count
for the exit status."""
from __future__ import annotations

import argparse
import os
import re
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

from .dispatch import KINDS
from .errors import UsageError
from .output import finding_fingerprint

COMMANDS = ("check", "analyze", "analyse")
NOT_SET_HERE = {"code", "out", "json", "report", "help", "debug"}  # per run, never from a file
SUPPRESS_FILE = ".airlean-suppress.toml"


def _toml(path: Path) -> dict:
    try:
        return tomllib.loads(path.read_text())
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        raise UsageError(f"{path}: {e}")


def find(start: Path | None = None):
    """(path, table) of the configuration, or None: the first folder from `start` (the current
    folder) upwards with an airlean.toml or a pyproject.toml decides."""
    start = Path.cwd() if start is None else start
    for d in (start, *start.parents):
        if (d / "airlean.toml").is_file():
            return d / "airlean.toml", _toml(d / "airlean.toml")
        if (d / "pyproject.toml").is_file():
            tool = _toml(d / "pyproject.toml").get("tool", {})
            t = tool.get("airlean") if isinstance(tool, dict) else None
            if t is not None and not isinstance(t, dict):
                raise UsageError(f"{d / 'pyproject.toml'}: tool.airlean is not a table")
            return (d / "pyproject.toml", t) if t is not None else None
    return None


class _FromConfig(list):
    """A repeatable option's value from the configuration: argparse appends what the command
    line gives to a copy of it, and the command line replaces it (Config.settle)."""


def _action(parser, key):
    return next((x for x in parser._actions if f"--{key}" in x.option_strings), None)


def _value(action, v):
    if isinstance(action, argparse._StoreTrueAction):
        if not isinstance(v, bool):
            raise ValueError("true or false")
        return v
    conv = action.type or str
    if isinstance(action, argparse._AppendAction):
        items = v if isinstance(v, list) else [v]
        if not all(isinstance(x, (str, int, float)) and not isinstance(x, bool) for x in items):
            raise ValueError("a string or a list of strings")
        return _FromConfig(conv(str(x)) for x in items)
    if not isinstance(v, (str, int, float)) or isinstance(v, bool) or not isinstance(action, argparse._StoreAction):
        raise ValueError("a string or a number")
    x = conv(str(v))
    if action.choices and x not in action.choices:
        raise ValueError(f"one of {', '.join(action.choices)}")
    return x


@dataclass
class Config:
    path: Path
    values: dict            # dest -> (key, value set as the default)

    def settle(self, a) -> None:
        """After parsing: a repeatable option given on the command line replaces the file's
        list instead of extending it; then print the configuration in effect (stderr)."""
        shown = []
        for dest, (key, v) in self.values.items():
            now = getattr(a, dest, v)
            if isinstance(v, _FromConfig) and now is not v:
                now = now[len(v):]
                setattr(a, dest, now)
            shown.append(f"{key}={_show(now)}")
        print(f"airlean: config {os.path.relpath(self.path)}: {' '.join(shown) or '(empty)'}", file=sys.stderr)


def _show(v) -> str:
    if isinstance(v, (frozenset, set)):
        return ",".join(sorted(v))
    if isinstance(v, list):
        return ",".join(":".join(x for x in i if x) if isinstance(i, tuple) else str(i) for i in v)
    return str(v).lower() if isinstance(v, bool) else str(v)


def apply(parser: argparse.ArgumentParser, argv: list):
    """Set the configuration as the defaults of the command `argv` runs (check or analyze):
    the Config, or None without one or for another command. UsageError for a bad file."""
    word = next((w for w in argv if not w.startswith("-")), None)
    if word not in COMMANDS:
        return None
    found = find()
    if found is None:
        return None
    path, table = found
    cmds = next(x for x in parser._actions if isinstance(x, argparse._SubParsersAction)).choices
    values = {}
    for key, v in table.items():
        own, other = _action(cmds[word], key), _action(cmds["check" if word != "check" else "analyze"], key)
        if key in NOT_SET_HERE or (own or other) is None:
            raise UsageError(f"{path}: unknown key {key!r}: the keys are the long options of check and "
                             f"analyze without the dashes, except {', '.join(sorted(NOT_SET_HERE))}")
        if own is None:
            continue        # an option of the other command (e.g. timeout for analyze)
        try:
            values[own.dest] = (key, _value(own, v))
        except (ValueError, TypeError, argparse.ArgumentTypeError) as e:
            raise UsageError(f"{path}: {key}: {e}")
    cmds[word].set_defaults(**{d: x for d, (_, x) in values.items()})
    return Config(path, values)


# --------------------------------------------------------------------------- suppression

@dataclass
class Rule:
    reason: str
    where: str                  # FILE rule N, for messages
    fingerprint: str | None = None
    kind: str | None = None
    kernel: str | None = None   # a regular expression for the whole kernel name
    library: str | None = None
    versions: str | None = None

    def matches(self, f) -> bool:
        if self.fingerprint and self.fingerprint != finding_fingerprint(f):
            return False
        if (self.kind and self.kind != f.kind) or (self.kernel and not re.fullmatch(self.kernel, f.kernel)):
            return False
        if self.library:
            m = re.fullmatch(r"library (\S+) (\S+)", (f.details or {}).get("owner") or "")
            return bool(m) and m[1] == self.library and in_range(m[2], self.versions)
        return True


RULE_KEYS = {"reason", "fingerprint", "kind", "kernel", "library", "versions"}


def load_suppressions(path: Path) -> list:
    """The rules of a suppression file; UsageError for a bad one."""
    rules = []
    for i, r in enumerate(_toml(path).get("suppress", []), 1):
        where = f"{path} rule {i}"
        if not isinstance(r, dict) or set(r) - RULE_KEYS or not all(isinstance(v, str) for v in r.values()):
            raise UsageError(f"{where}: a rule is a table of strings with the keys {', '.join(sorted(RULE_KEYS))}")
        if not r.get("reason", "").strip():
            raise UsageError(f"{where}: a rule needs a reason")
        if not r.get("fingerprint") and not (r.get("kind") and r.get("kernel")):
            raise UsageError(f"{where}: a rule needs a fingerprint, or a kind and a kernel")
        if r.get("kind") and r["kind"] not in KINDS:
            raise UsageError(f"{where}: unknown kind {r['kind']!r}")
        if bool(r.get("library")) != bool(r.get("versions")):
            raise UsageError(f"{where}: library and versions go together")
        try:
            re.compile(r.get("kernel", ""))
            in_range("0", r.get("versions"))
        except (re.error, ValueError) as e:
            raise UsageError(f"{where}: {e}")
        rules.append(Rule(where=where, **r))
    return rules


def in_range(version: str, spec: str | None) -> bool:
    """Whether `version` satisfies every clause of `spec` (">=0.32, <0.33"; operators >= <= >
    < == !=; numeric parts only). False for a version without a leading number."""
    if not spec:
        return True
    m = re.match(r"\d+(\.\d+)*", version)
    if not m:
        return False
    v = [int(x) for x in m[0].split(".")]
    for clause in spec.split(","):
        c = re.fullmatch(r"\s*(>=|<=|==|!=|>|<)\s*(\d+(?:\.\d+)*)\s*", clause)
        if not c:
            raise ValueError(f"bad version clause {clause.strip()!r} (e.g. >=0.32, <0.33)")
        w = [int(x) for x in c[2].split(".")]
        n = max(len(v), len(w))
        a, b = v + [0] * (n - len(v)), w + [0] * (n - len(w))
        if not {">=": a >= b, "<=": a <= b, "==": a == b, "!=": a != b, ">": a > b, "<": a < b}[c[1]]:
            return False
    return True


def suppression(path: str | None) -> tuple:
    """(file, rules) of the suppression file: `path`, else SUPPRESS_FILE in the current folder
    when it exists; (None, []) without one. UsageError for a missing `path` or a bad file."""
    p = Path(path) if path else Path(SUPPRESS_FILE)
    if not p.is_file():
        if path:
            raise UsageError(f"--suppress {path}: no such file")
        return None, []
    return p, load_suppressions(p)


def suppress(findings: list, path: str | None) -> tuple:
    """Mark the findings a rule of the suppression file (suppression()) matches: details.suppressed
    is the rule's reason. (file or None, findings marked)."""
    p, rules = suppression(path)
    marked = []
    for f in findings:
        r = next((r for r in rules if r.matches(f)), None)
        if r is not None:
            f.details = {**(f.details or {}), "suppressed": r.reason}
            marked.append(f)
    return p, marked
