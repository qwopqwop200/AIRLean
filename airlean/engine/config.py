"""Project configuration (`.airlean.toml` / `pyproject.toml`) and suppression rules (`.airlean-suppress.toml`)."""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
import tomllib
from dataclasses import dataclass
from datetime import date
from pathlib import Path

from airlean.dispatch import KINDS
from airlean.errors import ToolError, UsageError
from airlean.lean import corecmd

COMMANDS = ("check", "analyze", "analyse", "kernel", "stream")
SECTIONS = ("check", "analyze", "kernel", "stream")
NOT_SET_HERE = {"code", "out", "json", "report", "help", "debug", "config", "no-config"}
SUPPRESS_FILE = ".airlean-suppress.toml"
CONFIG_NAMES = (".airlean.toml", "airlean.toml")
RULE_KEYS = {"reason", "fingerprint", "kind", "kernel", "library", "versions", "expires"}
_VER_OPS = {">=": lambda a, b: a >= b, "<=": lambda a, b: a <= b, "==": lambda a, b: a == b,
            "!=": lambda a, b: a != b, ">": lambda a, b: a > b, "<": lambda a, b: a < b}


def _lean_toml_to_dict(doc: dict) -> dict | None:
    entries = doc.get("entries") or []
    if set(doc.get("sections") or []) - {e["section"] for e in entries}:
        return None
    out: dict = {}
    for e in entries:
        sec, k, v = e["section"], e["key"], e["value"]
        if not sec:
            out[k] = v
        elif e.get("is_array_table"):
            if not isinstance(arr := out.setdefault(sec, []), list):
                return None
            idx = int(e.get("table_idx", 0))
            arr.extend({} for _ in range(idx + 1 - len(arr)))
            arr[idx][k] = v
        else:
            cur = out
            for part in sec.split("."):
                if not isinstance(cur := cur.setdefault(part, {}), dict):
                    return None
            cur[k] = v
    return out


def _toml(path: Path) -> dict:
    try:
        text = path.read_text()
    except (OSError, UnicodeDecodeError) as e:
        raise UsageError(f"{path}: {e}") from e
    if path.name != "pyproject.toml":
        try:
            if (p := _lean_toml_to_dict(corecmd.ask("enginecmd", "config_parse", text=text)["doc"])) is not None:
                return p
        except ToolError:
            pass
    try:
        return tomllib.loads(text)
    except tomllib.TOMLDecodeError as e:
        raise UsageError(f"{path}: {e}") from e


def _pyproject_table(py: Path, *, required: bool) -> dict | None:
    tool = _toml(py).get("tool", {})
    t = tool.get("airlean") if isinstance(tool, dict) else None
    if t is None and not required:
        return None
    if not isinstance(t, dict):
        raise UsageError(f"{py}: {'no [tool.airlean] table' if required else 'tool.airlean is not a table'}")
    return t


def load_file(path: Path) -> tuple[Path, dict]:
    p = path.expanduser()
    if not p.is_file():
        raise UsageError(f"--config {path}: no such file")
    return (p, _pyproject_table(p, required=True)) if p.name == "pyproject.toml" else (p, _toml(p))


def find(start: Path | None = None):
    start = Path.cwd() if start is None else start
    for d in (start, *start.parents):
        for name in CONFIG_NAMES:
            if (cand := d / name).is_file():
                return cand, _toml(cand)
        if (py := d / "pyproject.toml").is_file() and (t := _pyproject_table(py, required=False)) is not None:
            return py, t
    return None


class _FromConfig(list):
    pass


def _action(parser, key):
    return next((x for x in parser._actions if f"--{key}" in x.option_strings), None)


def _value(action, v):
    if isinstance(action, argparse._StoreTrueAction):
        if isinstance(v, bool):
            return v
        raise ValueError("true or false")
    conv = action.type or str
    if isinstance(action, argparse._AppendAction):
        items = v if isinstance(v, list) else [v]
        if all(isinstance(x, (str, int, float)) and not isinstance(x, bool) for x in items):
            return _FromConfig(conv(str(x)) for x in items)
        raise ValueError("a string or a list of strings")
    if not isinstance(v, (str, int, float)) or isinstance(v, bool) or not isinstance(action, argparse._StoreAction):
        raise ValueError("a string or a number")
    x = conv(str(v))
    if action.choices and x not in action.choices:
        raise ValueError(f"one of {', '.join(action.choices)}")
    return x


def _show(v) -> str:
    if isinstance(v, (frozenset, set)):
        return ",".join(sorted(v))
    if isinstance(v, list):
        return ",".join(":".join(x for x in i if x) if isinstance(i, tuple) else str(i) for i in v)
    return str(v).lower() if isinstance(v, bool) else str(v)


@dataclass
class Config:
    path: Path
    values: dict

    def settle(self, a) -> None:
        shown = []
        for dest, (key, v) in self.values.items():
            now = getattr(a, dest, v)
            if isinstance(v, _FromConfig) and now is not v:
                now = now[len(v):]
                setattr(a, dest, now)
            shown.append(f"{key}={_show(now)}")
        print(f"airlean: config {os.path.relpath(self.path)}: {' '.join(shown) or '(empty)'}", file=sys.stderr)


def _extract_config_flags(argv: list) -> tuple[str | None, bool, str | None]:
    cfg_path, no_cfg, word, i = None, False, None, 0
    while i < len(argv) and (tok := argv[i]) != "--":
        if tok == "--no-config":
            no_cfg = True
        elif tok == "--config":
            if i + 1 >= len(argv):
                raise UsageError("--config requires a file path")
            cfg_path, i = argv[i + 1], i + 1
        elif tok.startswith("--config="):
            cfg_path = tok.split("=", 1)[1]
        elif word is None and not tok.startswith("-"):
            word = tok
        i += 1
    return cfg_path, no_cfg, word


def apply(parser: argparse.ArgumentParser, argv: list):
    cfg_path, no_cfg, word = _extract_config_flags(argv)
    if no_cfg or word not in COMMANDS:
        if not no_cfg and cfg_path:
            load_file(Path(cfg_path))
        return None
    if (found := load_file(Path(cfg_path)) if cfg_path else find()) is None:
        return None
    path, table = found
    cmds = next(x for x in parser._actions if isinstance(x, argparse._SubParsersAction)).choices
    canon, values = ("analyze" if word == "analyse" else word), {}
    if bad := next((k for k, v in table.items() if isinstance(v, dict) and k not in SECTIONS), None):
        raise UsageError(f"{path}: unknown section [{bad}] (expected one of {', '.join(SECTIONS)})")

    def _put(key: str, v, section: str | None) -> None:
        own = _action(cmds[word], key)
        if section is None:
            if canon in ("check", "analyze"):
                other = _action(cmds["check" if canon != "check" else "analyze"], key)
                if key in NOT_SET_HERE or (own or other) is None:
                    raise UsageError(f"{path}: unknown key {key!r}: long options of check/analyze (or [{canon}]), "
                                     f"except {', '.join(sorted(NOT_SET_HERE))}")
            if own is None or key in NOT_SET_HERE or (canon not in ("check", "analyze") and key == "kernel"):
                return
        elif key in NOT_SET_HERE or own is None:
            raise UsageError(f"{path}: [{section}] unknown key {key!r}")
        try:
            values[own.dest] = (key, _value(own, v))
        except (ValueError, TypeError, argparse.ArgumentTypeError) as e:
            raise UsageError(f"{path}: {f'[{section}] ' if section else ''}{key}: {e}") from e

    for sec, tbl in ((None, {k: v for k, v in table.items() if not isinstance(v, dict)}),
                     (canon, table.get(canon) if isinstance(table.get(canon), dict) else {})):
        for key, v in tbl.items():
            _put(key, v, sec)
    cmds[word].set_defaults(**{d: x for d, (_, x) in values.items()})
    return Config(path, values)


def _lean_fp(kind: str, kernel: str, src: str, line: int, air_anchor: str = "") -> str:
    return corecmd.ask("enginecmd", "fingerprint_finding", finding={
        "kind": kind, "kernel": kernel, "src": src, "line": int(line or 0), "air_anchor": air_anchor,
    })["fingerprint"]


@dataclass
class Rule:
    reason: str
    where: str
    fingerprint: str | None = None
    kind: str | None = None
    kernel: str | None = None
    library: str | None = None
    versions: str | None = None
    expires: date | None = None

    def expired(self, today: date | None = None) -> bool:
        return self.expires is not None and (today or date.today()) > self.expires

    def matches(self, f) -> bool:
        det = f.details or {}
        if self.fingerprint and self.fingerprint != _lean_fp(f.kind, f.kernel, f.src, f.line,
                                                           det.get("air_anchor") or ""):
            return False
        if (self.kind and self.kind != f.kind) or (self.kernel and not re.fullmatch(self.kernel, f.kernel)):
            return False
        if self.library:
            m = re.fullmatch(r"library (\S+) (\S+)", det.get("owner") or "")
            return bool(m) and m[1] == self.library and in_range(m[2], self.versions)
        return True


def _parse_expires(v, where: str) -> date:
    if type(v) is date:
        return v
    if isinstance(v, str) and re.fullmatch(r"\d{4}-\d{2}-\d{2}", v):
        try:
            return date.fromisoformat(v)
        except ValueError:
            pass
    raise UsageError(f"{where}: expires must be a YYYY-MM-DD date")


def load_suppressions(path: Path) -> list:
    data = _toml(path)
    if unknown := sorted(set(data) - {"suppress"}):
        raise UsageError(f"{path}: unknown top-level key(s) {', '.join(map(repr, unknown))} (expected [[suppress]])")
    if not isinstance(raw := data.get("suppress", []), list):
        raise UsageError(f"{path}: `suppress` must be an array of [[suppress]] tables")
    rules, keys_s = [], ", ".join(sorted(RULE_KEYS))
    for i, r in enumerate(raw, 1):
        where = f"{path} rule {i}"
        ne = {k: v for k, v in r.items() if k != "expires"} if isinstance(r, dict) else {}
        for bad, msg in (
            (not isinstance(r, dict) or bool(set(r) - RULE_KEYS), f"a rule is a table with the keys {keys_s}"),
            (not all(isinstance(v, str) for v in ne.values()),
             f"a rule is a table of strings (and optional expires date) with the keys {keys_s}"),
            (not ne.get("reason", "").strip(), "a rule needs a reason"),
            (not ne.get("fingerprint") and not (ne.get("kind") and ne.get("kernel")),
             "a rule needs a fingerprint, or a kind and a kernel"),
            (bool(ne.get("kind")) and ne["kind"] not in KINDS, f"unknown kind {ne.get('kind')!r}"),
            (bool(ne.get("library")) != bool(ne.get("versions")), "library and versions go together"),
        ):
            if bad:
                raise UsageError(f"{where}: {msg}")
        expires = _parse_expires(r["expires"], where) if "expires" in r else None
        try:
            re.compile(ne.get("kernel", ""))
            in_range("0", ne.get("versions"))
        except (re.error, ValueError) as e:
            raise UsageError(f"{where}: {e}") from e
        rules.append(Rule(where=where, expires=expires, **ne))
    return rules


def in_range(version: str, spec: str | None) -> bool:
    if not spec:
        return True
    if not (m := re.match(r"\d+(\.\d+)*", version)):
        return False
    v = [int(x) for x in m[0].split(".")]
    for clause in spec.split(","):
        if not (c := re.fullmatch(r"\s*(>=|<=|==|!=|>|<)\s*(\d+(?:\.\d+)*)\s*", clause)):
            raise ValueError(f"bad version clause {clause.strip()!r} (e.g. >=0.32, <0.33)")
        w = [int(x) for x in c[2].split(".")]
        n = max(len(v), len(w))
        if not _VER_OPS[c[1]](v + [0] * (n - len(v)), w + [0] * (n - len(w))):
            return False
    return True


def suppression(path: str | None) -> tuple:
    p = Path(path) if path else Path(SUPPRESS_FILE)
    if p.is_file():
        return p, load_suppressions(p)
    if path:
        raise UsageError(f"--suppress {path}: no such file")
    return None, []


def suppress(findings: list, path: str | None, *, today: date | None = None) -> tuple:
    p, rules = suppression(path)
    today = today or date.today()
    warnings = [f"suppression rule expired ({r.expires.isoformat()}): {r.where} ({r.reason})"
                for r in rules if r.expired(today)]
    active, matched, marked = [r for r in rules if not r.expired(today)], set(), []
    for f in findings:
        if (hit := next(((i, r) for i, r in enumerate(active) if r.matches(f)), None)) is not None:
            matched.add(hit[0])
            f.details = {**(f.details or {}), "suppressed": hit[1].reason}
            marked.append(f)
    warnings.extend(f"suppression rule matched 0 findings: {r.where} ({r.reason})"
                    for i, r in enumerate(active) if i not in matched)
    return p, marked, warnings


def format_rule(f, *, reason: str = "TODO: explain why this finding is accepted", expires: str | None = None) -> str:
    kind, kernel, src, line, det = (
        (f["kind"], f["kernel"], f.get("src", ""), f.get("line", 0), f.get("details") or {})
        if isinstance(f, dict) else (f.kind, f.kernel, f.src, f.line, f.details or {})
    )
    fp = _lean_fp(kind, kernel, src, line, det.get("air_anchor") or "")
    place = src or (f"AIR line {line}" if line else "")
    lines = ["[[suppress]]", f"# {kind} in {kernel}" + (f" ({place})" if place else ""),
             f"fingerprint = {json.dumps(fp)}"]
    if (m := re.fullmatch(r"library (\S+) (\S+)", det.get("owner") or "")) and (vm := re.match(r"\d+(?:\.\d+)*", m[2])):
        lines += [f"library = {json.dumps(m[1])}", f"versions = {json.dumps(f'=={vm[0]}')}"]
    if expires:
        lines.append(f"expires = {json.dumps(expires)}")
    return "\n".join([*lines, f"reason = {json.dumps(reason)}"]) + "\n"
