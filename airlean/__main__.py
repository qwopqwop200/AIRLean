"""CLI entrypoint (`airlean` / `python -m airlean`) delegating to compiled Lean 4 `airlean-bin cli`."""
from __future__ import annotations

import os
import signal
import subprocess
import sys
import threading
from contextlib import suppress

from airlean import lean as leanexe
from airlean.errors import TOOL, UNTRUSTED, ToolError, UsageError

_RECORDING_SUBCMDS = frozenset({"record", "check", "nan-origin"})


def _fail(msg: str) -> int:
    print(f"airlean: tool failure: {msg}", file=sys.stderr)
    return TOOL


def main(argv: list[str] | None = None) -> int:
    """Run the compiled native Lean 4 AIRLean CLI (`airlean-bin cli <argv...>`)."""
    args = list(sys.argv[1:] if argv is None else argv)
    subcmd, sub_args, it = None, [], iter(args)
    for tok in it:
        if tok == "--config":
            next(it, None)
        elif not (tok.startswith("--config=") or tok in ("--debug", "--no-config")):
            if not tok.startswith("-"):
                rest = list(it)
                subcmd, sub_args = tok, rest[: rest.index("--")] if "--" in rest else rest
            break
    try:
        if subcmd == "setup" and "--lean" in sub_args and not ({"-h", "--help"} & set(sub_args)) and leanexe.CHECKOUT:
            if (built := leanexe.build()).returncode != 0:
                return _fail((built.stderr or built.stdout or f"lake build failed (exit {built.returncode})").strip())
        bin_path = leanexe.require(leanexe.PROD_BIN, "the native CLI")
        drop = ("DYLD_",) if subcmd in _RECORDING_SUBCMDS else ("DYLD_", "MTLREC_")
        env = {k: v for k, v in os.environ.items() if not k.startswith(drop) and k != "MTLREC_OUT"}
        env.setdefault("LEAN_ABORT_ON_PANIC", "1")
        proc = subprocess.Popen([str(bin_path), "cli", *args], env=env)
    except (ToolError, OSError) as exc:
        return _fail(str(exc))
    except UsageError as exc:
        print(f"airlean: {exc}", file=sys.stderr)
        return 2

    def _sig(s: signal.Signals) -> None:
        if proc.poll() is None:
            with suppress(OSError):
                proc.send_signal(s)

    is_main = threading.current_thread() is threading.main_thread()
    prev = signal.signal(signal.SIGTERM, lambda *_: _sig(signal.SIGTERM)) if is_main else None
    try:
        rc = proc.wait()
    except KeyboardInterrupt:
        _sig(signal.SIGINT)
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()
        return UNTRUSTED
    finally:
        if is_main and prev is not None:
            signal.signal(signal.SIGTERM, prev)
    if rc < 0:
        if -rc in (signal.SIGINT, signal.SIGTERM):
            return UNTRUSTED
        return _fail(f"{bin_path.name} terminated by signal {-rc}")
    return int(rc)


if __name__ == "__main__":
    raise SystemExit(main())
