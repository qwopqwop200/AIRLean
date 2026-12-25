"""In-process checks: `airlean.check(fn, *args)` and `with airlean.capture()` (docs/api.md).

Both record the GPU work of one piece of the running program into a recording of its own and
analyse it with analyze.run_pipeline, the pipeline of every entry point, when the piece ends.

The recorder must have been loaded when the process started (airlean.client.running): a
recorder loaded later misses the Metal objects made before it, and Python cannot load it into
itself. A process that is not recorded gets NotRecordedError, which says how to start it
under the recorder. Re-running the piece in a child process instead would need the function,
its arguments and the program's state to cross a process boundary; that is not done.

How a piece is recorded (client.rotate): MLX arrays among the arguments are evaluated and the
GPU synchronized (MLX and PyTorch, when imported), so the piece starts with no GPU work in
flight and its inputs are exact; the recorder moves to `<folder>/capture.jsonl` as a new
process image; after the piece (and, for check, the evaluation of fn's MLX results) the GPU
is synchronized again and the recorder moves to a scratch file, where whatever AIRLean's own
analysis does lands; the analysis runs paused (client.paused) with child processes started
without the recorder; then the recorder returns to the program's main recording as a new
image. The main recording gets a mark naming the piece's recording, and its coverage block
says that part went elsewhere (`Coverage.recorder` / `Coverage.recording` in `airlean.analyze`).
The folder is deleted afterwards unless keep.
"""
from __future__ import annotations

import os
import shutil
import sys
import tempfile
import warnings
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Any

from . import client

if TYPE_CHECKING:
    from .analyze import Analysis, Options
    from .dispatch import Finding

__all__ = ["check", "capture", "Capture", "NotRecordedError"]

NOT_RECORDED = (
    "this process is not recorded: AIRLean's recorder must be loaded when the program starts. "
    "Start it under the recorder: `eval \"$(airlean env)\"` in a shell, then run the program "
    "there; or `pytest --airlean` for tests; or check the whole program with "
    "`airlean check -- python PROGRAM` (docs/api.md)")

# environment variables that make a child process load the recorder or the Python hook:
# removed while AIRLean's own analysis starts its worker processes
RECORDER_VARS = ("DYLD_INSERT_LIBRARIES", "MTLREC_OUT", "MTLREC_TORCH_EXTENTS")


class NotRecordedError(RuntimeError):
    """check / capture in a process the recorder was not loaded into at its start."""


@dataclass
class Capture:
    """What `with capture() as cap` recorded: `analysis` is set when the block ends normally."""
    recording: Path
    analysis: Analysis | None = None

    @property
    def findings(self) -> list[Finding]:
        return self.analysis.findings if self.analysis is not None else []


def synchronize() -> None:
    """Wait for the GPU work MLX and PyTorch (MPS) have submitted, if they are imported."""
    mx = sys.modules.get("mlx.core")
    if mx is not None:
        mx.synchronize()
    torch = sys.modules.get("torch")
    if torch is not None and torch.backends.mps.is_available():
        torch.mps.synchronize()


def evaluate(*trees: Any) -> None:
    """Evaluate the MLX arrays in `trees` (nested lists, tuples and dicts), if MLX is imported:
    MLX is lazy, so an array's GPU work runs when it is evaluated."""
    mx = sys.modules.get("mlx.core")
    if mx is None:
        return
    from mlx.utils import tree_flatten
    dest: list[tuple[str, Any]] = []
    tree_flatten(list(trees), destination=dest)
    arrays = [v for _, v in dest if isinstance(v, mx.array)]
    if arrays:
        mx.eval(arrays)


def move(path: str | Path) -> None:
    """Synchronize and record into `path` from now on (client.rotate); children started later
    follow. Then synchronize again: MLX keeps an empty command buffer open after synchronizing,
    and its "cb" event is in the file left behind; committing it now means later work goes to
    command buffers created in this file (the hazard checker would not know their queue)."""
    resolved = str(Path(path).expanduser().resolve())
    synchronize()
    client.rotate(resolved)
    os.environ["MTLREC_OUT"] = resolved
    synchronize()


def begin(rec: Path) -> str:
    """Move the recorder to `rec` (move); return the recording it leaves."""
    if not client.running():
        raise NotRecordedError(NOT_RECORDED)
    main = os.environ.get("MTLREC_OUT")
    if not main:
        raise NotRecordedError("MTLREC_OUT is not set in os.environ: the recording to return to is unknown")
    main = str(Path(main).expanduser().resolve())
    move(rec)
    return main


def _inside(path_str: str | None, folder: Path) -> bool:
    """Whether `path_str` points inside `folder` (resolved for symlinks)."""
    if not path_str:
        return False
    try:
        return Path(path_str).resolve().is_relative_to(folder.resolve())
    except OSError:
        return False


def end(scratch: Path) -> None:
    """Move the recorder to `scratch`, so the piece's recording is complete."""
    move(scratch)


def default_options() -> Options:
    """Default `analyze.Options` (`workers=1`) passed by `check` and `capture` to the native
    `airlean-bin cli analyze` pipeline."""
    from .analyze import Options
    return Options(workers=1)


def analyse(rec: Path, options: Options | None = None) -> Analysis:
    """run_pipeline on recording `rec` (analyze.Analysis), paused, with child processes started
    without the recorder. A recording without launches is not clean: status.untrusted says so.
    options: analyze.Options (default_options())."""
    from .analyze import run_pipeline
    from .dispatch import load_jsonl
    saved = {
        k: os.environ.pop(k)
        for k in list(os.environ)
        if k in RECORDER_VARS or k.startswith(("DYLD_", "MTLREC_"))
    }
    try:
        with client.paused():
            ds = load_jsonl(str(rec))
            res = run_pipeline(ds, str(rec), options or default_options())
    finally:
        os.environ.update(saved)
    if not res.coverage.launches and not any(
        "no launches" in u.lower() or "nothing was recorded" in u.lower()
        for u in res.status.untrusted
    ):
        res.status.untrusted.append("nothing was recorded")
    return res


def new_folder(kind: str) -> Path:
    """A new private folder for the recordings of one piece, under <out>/recordings/KIND."""
    from .paths import recordings
    base = recordings(kind)
    base.mkdir(mode=0o700, parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(prefix=f"{os.getpid()}-", dir=base))


@contextmanager
def capture(options: Options | None = None, keep: bool = False) -> Iterator[Capture]:
    """Record the GPU work of the block and analyse it when the block ends normally; the
    analysis (analyze.Analysis) is then `cap.analysis`, its findings `cap.findings`. GPU work
    the block leaves unevaluated (lazy MLX arrays) is not part of it: evaluate the results
    inside the block. options: analyze.Options (default_options()); keep: keep the recording
    (`cap.recording`)."""
    if not client.running():
        raise NotRecordedError(NOT_RECORDED)
    raw_main = os.environ.get("MTLREC_OUT")
    main_before = str(Path(raw_main).expanduser().resolve()) if raw_main else None
    folder = new_folder("api")
    cap = Capture(folder / "capture.jsonl")
    try:
        main = begin(cap.recording)
    except BaseException:
        if main_before and _inside(os.environ.get("MTLREC_OUT"), folder):
            try:
                move(main_before)
            except Exception as e:  # noqa: BLE001 - best-effort restore; do not mask original begin() error
                warnings.warn(
                    f"airlean: failed to restore main recording {main_before} after begin() error: {e}",
                    RuntimeWarning,
                    stacklevel=2,
                )
        if not _inside(os.environ.get("MTLREC_OUT"), folder):
            shutil.rmtree(folder, ignore_errors=True)
        raise
    ok = False
    primary_exc: BaseException | None = None
    try:
        yield cap
        ok = True
    except BaseException as exc:
        primary_exc = exc
        raise
    finally:
        try:
            if ok:
                end(folder / "analysis.jsonl")
                cap.analysis = analyse(cap.recording, options)
        except BaseException as exc:
            primary_exc = exc
            raise
        finally:
            try:
                move(main)
            except Exception as e:  # noqa: BLE001 - do not mask primary body/analysis exception
                if primary_exc is None:
                    raise
                warnings.warn(
                    f"airlean: failed to restore main recording {main} during cleanup: {e}",
                    RuntimeWarning,
                    stacklevel=2,
                )
            finally:
                if not keep and not _inside(os.environ.get("MTLREC_OUT"), folder):
                    shutil.rmtree(folder, ignore_errors=True)


def check(
    fn: Callable[..., Any],
    *args: Any,
    options: Options | None = None,
    keep: bool = False,
    **kwargs: Any,
) -> Analysis:
    """Call fn(*args, **kwargs) with its GPU work recorded, and return the analysis of that work
    (analyze.Analysis: findings, coverage, status). MLX arrays among the arguments are evaluated
    first, and those in fn's result after it. An exception from fn propagates, unanalysed.
    `options` and `keep` are capture's, not fn's."""
    if not client.running():
        raise NotRecordedError(NOT_RECORDED)
    evaluate(args, kwargs)
    with capture(options=options, keep=keep) as cap:
        evaluate(fn(*args, **kwargs))
    assert cap.analysis is not None
    return cap.analysis
