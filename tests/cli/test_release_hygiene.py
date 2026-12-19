"""Grep checks on the committed tree for the public release. GPU-free."""
import io
import re
import subprocess
import tokenize


from airlean.paths import REPO


def ls_files(*patterns: str) -> list:
    out = subprocess.run(["git", "-C", str(REPO), "ls-files", *patterns], capture_output=True, text=True,
                         check=True).stdout
    return [REPO / p for p in out.split()]


def strings(path) -> list:
    """(line, text) of every string literal in a Python file; comments are not strings."""
    kinds = {tokenize.STRING, getattr(tokenize, "FSTRING_MIDDLE", tokenize.STRING)}
    toks = tokenize.generate_tokens(io.StringIO(path.read_text()).readline)
    return [(t.start[0], t.string) for t in toks if t.type in kinds]


# the tool and its tests read their inputs from the package or tests/fixtures, never from triage/
# (triage folders are per-bug notes and standalone repros; naming one in prose is fine)
TRIAGE_FILE = re.compile(r"(?<![\w-])triage/[\w.-]+/[\w.-]+\.[A-Za-z]\w*")
TRIAGE_JOIN = re.compile(r"""(/\s*|join\([^)]*)["']triage["']""")      # REPO / "triage", os.path.join(.., "triage")


# The developer commands that exist to run and describe the repros (airlean versions, facts, hunt)
# read triage/ on purpose; their tests use fake triage folders.
TRIAGE_TOOLS = {"versions.py", "facts.py", "test_facts.py", "test_hunt.py", "test_repro_contract.py", "test_release_hygiene.py"}


def test_tool_and_tests_do_not_read_triage():
    files = [p for p in ls_files("airlean/*.py", "tests/*.py") if p.name not in TRIAGE_TOOLS]
    bad = [f"{p.relative_to(REPO)}:{n}: {s[:80]}" for p in files for n, s in strings(p) if TRIAGE_FILE.search(s)]
    bad += [f"{p.relative_to(REPO)}: {m.group(0)}" for p in files for m in TRIAGE_JOIN.finditer(p.read_text())]
    assert not bad, "reads a file under triage/; copy it to tests/fixtures/:\n" + "\n".join(bad)


# committed text describes Apple's code at the level of behaviour
# and does not quote Apple's AIR. Kernel names a program sees through the Metal API (ndArrayIdentity)
# are fine; what only a disassembly shows is not: Apple-internal symbols and intrinsics, and IR
# fragments next to an Apple kernel.
APPLE_SYMBOL = re.compile(r"MTL_VISIBLE_FN_REF|air\.visible_function_reference|\b(?:prefix|postfix)Primary_"
                          r"|llvm\.agx\d|\bedgecheck\b")
APPLE_CONTEXT = re.compile(r"\bMPS|ndArray|NDArray|mmul_kernel|/System/")
IR_FRAGMENT = re.compile(r"<\d+ x (?:half|float|bfloat|i\d+)>|addrspace\(\d+\)|\balign[ -]\d+\b|\bi8\*")


def apple_air_quotes(files) -> list:
    bad = []
    for p in files:
        try:
            text = p.read_text()
        except (UnicodeDecodeError, IsADirectoryError, FileNotFoundError):
            continue
        bad += [f"{p.relative_to(REPO)}:{n}: {line[:100]}" for n, line in enumerate(text.splitlines(), 1)
                if APPLE_SYMBOL.search(line) or (APPLE_CONTEXT.search(line) and IR_FRAGMENT.search(line))]
    return bad


def test_no_apple_air_quotes():
    files = [p for p in ls_files() if p.name != "test_release_hygiene.py"]
    bad = apple_air_quotes(files)
    assert not bad, "quotes Apple AIR; describe the behaviour instead:\n" + "\n".join(bad)


# every action a workflow or AIRLean's own action uses is pinned by
# commit SHA, with the version in a comment for dependabot and readers
USES = re.compile(r"^\s*(?:-\s+)?uses:\s*(\S+)(.*)$", re.M)
PINNED = re.compile(r"[\w.-]+/[\w./-]+@[0-9a-f]{40}")


def test_workflow_actions_are_pinned_by_sha():
    files = [*(REPO / ".github" / "workflows").glob("*.y*ml"), REPO / "action.yml"]
    uses = [(p.name, ref, rest) for p in files for ref, rest in USES.findall(p.read_text())]
    assert any(name == "action.yml" for name, _, _ in uses)
    assert len(uses) >= 5
    bad = [f"{name}: {ref}" for name, ref, rest in uses
           if not ref.startswith("./") and not (PINNED.fullmatch(ref) and re.match(r"\s+#\s*v\d", rest))]
    assert not bad, "pin these by full commit SHA with a `# vX.Y.Z` comment:\n" + "\n".join(bad)
