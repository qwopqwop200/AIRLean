"""What a kernel's AIR declares, asked of Lean (verdictcheck `kernel`, `kernels`, `guard_site`,
lean/AIRLean/Verdict/AirInfo.lean, of what the kernel uses of the `.ll` file): Python parses no
AIR. The answers are kept per file, size, modification time and question by verdictcheck."""
from __future__ import annotations

from pathlib import Path


def kernel(ll, name: str) -> dict:
    """{args, function_constants, ext_globals, store_kind} of kernel `name` in AIR file `ll`:
    args [{index, kind, name, type_name, address_space, location_index, access, unused, elem}]
    in parameter order (elem: the float type, "int" or None of a buffer's element type);
    Unsupported with Lean's reason when it cannot read or parse the kernel."""
    from airlean.errors import Unsupported
    from airlean.lean import verdict
    a = verdict.decide("the kernel's arguments", {"op": "kernel", "ll": str(Path(ll).resolve()), "kernel": name})
    if not a["parsed"]:
        raise Unsupported(a["reason"])
    return a


def kernels(ll) -> list:
    """The kernel names of AIR file `ll`, in order; Unsupported when Lean cannot read it."""
    from airlean.errors import Unsupported
    from airlean.lean import verdict
    a = verdict.decide("the kernels of an AIR file", {"op": "kernels", "ll": str(Path(ll).resolve())})
    if "reason" in a:
        raise Unsupported(a["reason"])
    return a["kernels"]


def buffer_arg(info: dict, index: int):
    """The buffer argument of `info` (a `kernel` answer) bound at [[buffer(index)]], or None."""
    return next((a for a in info["args"] if a["kind"] == "buffer" and a["location_index"] == index), None)
