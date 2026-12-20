"""Relative links in the committed Markdown files resolve: the file exists and, for a
`#anchor`, a heading of that file has that GitHub slug. GPU-free."""
import re
import subprocess
from urllib.parse import unquote

from airlean.paths import REPO

LINK = re.compile(r"!?\[[^\]]*\]\(\s*<?([^)\s>]+)>?(?:\s+\"[^\"]*\")?\s*\)")
CODE = re.compile(r"```.*?```|`[^`\n]*`", re.S)


def slug(heading: str) -> str:
    """GitHub's anchor for a heading: lower case, punctuation dropped, spaces to hyphens."""
    text = re.sub(r"[^\w\- ]", "", heading.strip().lower())
    return text.replace(" ", "-")


def anchors(text: str) -> set:
    out, seen = set(), {}
    for h in re.findall(r"^#{1,6}\s+(.*?)\s*#*$", re.sub(r"```.*?```", "", text, flags=re.S), re.M):
        s = slug(h)
        n = seen.get(s, 0)
        seen[s] = n + 1
        out.add(s if n == 0 else f"{s}-{n}")
    return out


def test_relative_links_resolve():
    files = subprocess.run(["git", "-C", str(REPO), "ls-files", "*.md"], capture_output=True,
                           text=True, check=True, timeout=120).stdout.split()
    assert files
    broken, cache = [], {}
    for name in files:
        src = REPO / name
        for target in LINK.findall(CODE.sub("", src.read_text())):
            if re.match(r"[a-z][a-z0-9+.-]*:", target):         # http:, https:, mailto:, ...
                continue
            path, _, frag = unquote(target).partition("#")
            dest = (src.parent / path).resolve() if path else src
            if not dest.exists():
                broken.append(f"{name}: {target} (no such file)")
            elif frag and dest.suffix == ".md":
                if dest not in cache:
                    cache[dest] = anchors(dest.read_text())
                if frag not in cache[dest]:
                    broken.append(f"{name}: {target} (no such heading)")
    assert broken == []


def test_slug():
    assert slug("Tier guards (`airlean/engine/findings.py`)") == "tier-guards-airleanenginefindingspy"
    assert slug("`airlean rec info` / `airlean rec validate`") == "airlean-rec-info--airlean-rec-validate"
    assert anchors("# A\n## A\n```\n# not a heading\n```\n") == {"a", "a-1"}
