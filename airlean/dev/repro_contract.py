"""The exit contract of every standalone repro.py (in AIRLean-bugs or $AIRLEAN_PRIVATE_BUGS).

  1  reproduced: the repro saw the bug's symptom
  0  not reproduced: the repro ran to the end and saw the right result
  2  cannot run: a library, the GPU or a needed version is missing, or the repro failed in a
     way that says nothing about the bug (an uncaught exception also gives 2, never 1)

A repro imports this module before anything that may touch the GPU, and exits 2 itself when the
import fails (a copy outside the checkout would otherwise die with exit 1, "reproduced"):

    import pathlib, sys
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))   # the AIRLean checkout
    try:
        from airlean.dev.repro_contract import cannot_run, need, reproduced
    except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
        print(f"CANNOT RUN: {e}", flush=True)
        sys.exit(2)

With AIRLEAN_REPRO_DRY=1 the import itself exits 2 (tests/targets/test_repro_contract.py runs every
repro that way). Only repros import this module: importing it changes sys.excepthook.
"""
import importlib
import os
import sys
import traceback

REPRODUCED, NOT_REPRODUCED, CANNOT_RUN = 1, 0, 2
DRY_ENV = "AIRLEAN_REPRO_DRY"
DRY_LINE = f"CANNOT RUN: dry run ({DRY_ENV}=1)"


def reproduced(cond, observed, expected):
    """Exit 1 if `cond`, else 0, after printing what was observed and what was expected."""
    print(f"observed: {observed}")
    print(f"expected: {expected}")
    print("REPRODUCED" if cond else "NOT REPRODUCED", flush=True)
    sys.exit(REPRODUCED if cond else NOT_REPRODUCED)


def cannot_run(why):
    """Exit 2: this run says nothing about the bug."""
    print(f"CANNOT RUN: {why}", flush=True)
    sys.exit(CANNOT_RUN)


def _gpu(top, mod):
    """Whether the GPU of library `top` is usable (None: the library has no GPU check here)."""
    if top == "mlx":
        return importlib.import_module("mlx.core").metal.is_available()
    if top == "torch":
        return mod.backends.mps.is_available()
    if top == "Metal":
        return mod.MTLCreateSystemDefaultDevice() is not None
    return None


def need(name):
    """import_module(name), or exit 2 when it is missing or its GPU backend is not available."""
    try:
        mod = importlib.import_module(name)
    except ImportError as e:
        cannot_run(f"cannot import {name}: {e}")
    top = name.split(".")[0]
    if _gpu(top, sys.modules[top]) is False:
        cannot_run(f"{top} sees no Metal GPU")
    return mod


def _uncaught(kind, value, tb):
    traceback.print_exception(kind, value, tb)
    print(f"CANNOT RUN: uncaught {kind.__name__}: {value}", flush=True)
    sys.stderr.flush()
    os._exit(CANNOT_RUN)        # sys.exit does not work in an excepthook; Python would exit 1


if os.environ.get(DRY_ENV) == "1":
    print(DRY_LINE, flush=True)
    sys.exit(CANNOT_RUN)
sys.excepthook = _uncaught
