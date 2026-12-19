"""Every environment variable AIRLean reads is in the table of docs/usage.md ("Environment
variables"), and what that table says `check` / `record` do with two of them holds.
GPU-free."""
import re

from airlean.paths import REPO
from airlean.record import recorder

# reads: os.environ.get / os.environ[...] (not an assignment) / getenv / "X" in os.environ,
# and every quoted AIRLEAN_* / MTLREC_* name (constants such as pipeline.APPLE_AIR_ENV)
READS = [re.compile(r"""environ(?:\.get)?\s*[\(\[]\s*["'](\w+)["'](?!\s*\]\s*=[^=])"""),
         re.compile(r"""getenv\(\s*["'](\w+)["']"""),
         re.compile(r"""["'](\w+)["']\s+(?:not\s+)?in\s+os\.environ"""),
         re.compile(r"""["']((?:AIRLEAN|MTLREC)_[A-Z0-9_]+)["']""")]


def read_in_code() -> set:
    names = set()
    for p in (REPO / "airlean").rglob("*"):
        if p.suffix in (".py", ".m", ".c", ".h", ".sh"):
            text = p.read_text(errors="replace")
            names |= {m.group(1) for r in READS for m in r.finditer(text)}
    return names


def documented() -> str:
    text = (REPO / "docs/usage.md").read_text()
    return text.split("\n## Environment variables\n", 1)[1].split("\n## ", 1)[0]


def test_every_variable_read_is_documented():
    names = read_in_code()
    assert {"AIRLEAN_OUT", "MTLREC_EVENTS", "MTLREC_MAX_BYTES", "PATH"} <= names     # the scan works
    table = documented()
    missing = sorted(n for n in names if f"`{n}`" not in table)
    assert not missing, f"environment variables not in docs/usage.md 'Environment variables': {missing}"


def _record_env(monkeypatch, tmp_path, **kw) -> dict:
    """The environment record() gives the program (the program is not run)."""
    seen = {}

    def run_program(argv, env, **_):
        seen.update(env)
        (tmp_path / "r.jsonl.meta.jsonl").write_text("")
        return recorder.ProgramStatus(0)
    monkeypatch.setattr(recorder, "ensure_built", lambda force=False: tmp_path / "rec.dylib")
    monkeypatch.setattr(recorder, "check_interposable", lambda exe: exe)
    monkeypatch.setattr(recorder, "run_program", run_program)
    recorder.record("pass", tmp_path / "r.jsonl", **kw)
    return seen


def test_check_overwrites_mtlrec_events_and_max_bytes(monkeypatch, tmp_path):
    monkeypatch.setenv("MTLREC_EVENTS", "0")
    monkeypatch.setenv("MTLREC_MAX_BYTES", "5")
    monkeypatch.setenv("MTLREC_DEDUPE_N", "3")
    env = _record_env(monkeypatch, tmp_path)
    assert env["MTLREC_EVENTS"] == "1"
    assert env["MTLREC_MAX_BYTES"] == str(recorder.DEFAULT_MAX_BYTES)
    assert env["MTLREC_DEDUPE_N"] == "3"                     # passes through
    # AIRLEAN_RECORD_MAX_BYTES=0 (max_bytes=0): the interposer sees the user's own budget
    assert _record_env(monkeypatch, tmp_path, max_bytes=0)["MTLREC_MAX_BYTES"] == "5"

