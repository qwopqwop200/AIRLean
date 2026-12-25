"""CLI entrypoint (`airlean` / `python -m airlean`) delegating to compiled Lean 4 `airlean-bin cli`."""
from __future__ import annotations

import os
import subprocess
import sys

from airlean import lean as leanexe
from airlean.errors import TOOL, ToolError, UsageError


def main(argv: list[str] | None = None) -> int:
    """Run the compiled native Lean 4 AIRLean CLI (`airlean-bin cli <argv...>`)."""
    args = list(sys.argv[1:] if argv is None else argv)
    try:
        bin_path = leanexe.require(leanexe.PROD_BIN, "the native CLI")
    except ToolError as exc:
        print(f"airlean: tool failure: {exc}", file=sys.stderr)
        return TOOL
    except UsageError as exc:
        print(f"airlean: {exc}", file=sys.stderr)
        return 2
    env = dict(os.environ)
    env.setdefault("LEAN_ABORT_ON_PANIC", "1")
    proc = subprocess.run([str(bin_path), "cli", *args], env=env)
    return int(proc.returncode)


if __name__ == "__main__":
    raise SystemExit(main())
