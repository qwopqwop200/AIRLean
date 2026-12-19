"""Turn the harness line protocol into per-case outcomes, classify them, deduplicate findings and
label rediscoveries of known bugs.

Outcome kinds (`Outcome.kind`):

    reported (bugs; MTL0 supports_op returned true for every node and the CPU ran the case):
      crash           the process died from a signal in the Metal phase, no GGML_ASSERT
      abort           GGML_ASSERT / GGML_ABORT in the Metal phase (file:line from the message);
                      reported whatever the CPU does with the layout
      compute-error   ggml_backend_graph_compute on Metal returned an error status
      wrong           Metal output differs from the CPU beyond the test-backend-ops tolerance, and
                      the CPU agrees with itself on ggml_cont() copies of the inputs
      stray-write     the guard tensor allocated after the output changed on Metal (not on CPU)
    not reported:
      ok, mtl-unsupported, cpu-unsupported, invalid (the ggml graph constructor asserted),
      cpu-failure (CPU aborted, crashed or failed, or left output elements unwritten that Metal
      wrote: no complete reference), cpu-inconsistent (CPU on the strided layout
      differs from CPU on contiguous copies), alloc-failure (Metal could not allocate the case's
      buffers), killed (SIGKILL / SIGTERM from outside, e.g. the system under memory pressure),
      timeout, no-result

A debug-layer run (MTL_DEBUG_LAYER=1) gives the same kinds with `debug_layer=True`.
"""
from __future__ import annotations

import json
import math
import re
from dataclasses import dataclass, field

from .cases import Case, parse_spec

REPORTED = ("crash", "abort", "compute-error", "wrong", "stray-write")

# ------------------------------------------------------------------ tolerances

# test-backend-ops (b13115) `test_generic_op::max_nmse_err`: the per-op tolerance its generic
# (--test-file) cases use; everything else gets the test_case default 1e-7.
GENERIC_NMSE = {"MUL_MAT": 5e-4, "MUL_MAT_ID": 5e-4, "OUT_PROD": 5e-4, "CONV_TRANSPOSE_2D": 5e-4,
                "IM2COL": 5e-4, "CONV_2D": 5e-4, "CONV_3D": 5e-4, "SET_ROWS": 5e-4, "CPY": 5e-4,
                "SOFT_MAX": 1e-6, "RWKV_WKV7": 5e-3, "FLASH_ATTN_EXT": 5e-4}
DEFAULT_NMSE = 1e-7

# Overrides of the dedicated test classes (test_conv_2d_dw, test_col2im_1d, test_rms_norm,
# test_swiglu_oai, test_ssm_scan, test_cpy, test_rope) that the generic table does not cover.
_CLASS_NMSE = {"CONV_2D_DW": 5e-4}

# test-backend-ops compares these as exact sets / exact values (max err 0)
EXACT_OPS = {"ARGMAX": 0.0, "COUNT_EQUAL": 0.0, "TOP_K": 0.0}
ROWSET_OPS = {"TOP_K"}


def parse_generic_tolerances(text: str) -> dict:
    """The `test_generic_op::max_nmse_err` switch of a test-backend-ops.cpp: {GGML op: nmse}. The
    FLASH_ATTN_EXT entry (a formula of the KV length) is returned as its base value."""
    m = re.search(r"struct test_generic_op\b.*?double max_nmse_err\(\) override \{(.*?)\n    \}", text, re.S)
    if not m:
        return {}
    out, pending = {}, []
    for line in m.group(1).splitlines():
        c = re.search(r"case GGML_OP_(\w+):", line)
        if c:
            pending.append(c.group(1))
        r = re.search(r"return ([0-9.eE+-]+)", line)
        if r and pending:
            for op in pending:
                out[op] = float(r.group(1))
            pending = []
        if "default:" in line:
            pending = []
    return out


def tolerance(case: Case, generic: dict | None = None) -> float:
    """NMSE tolerance test-backend-ops uses for this op (generic table, then the dedicated test
    classes' overrides that depend on the dtype)."""
    g = GENERIC_NMSE if generic is None else generic
    op = case.op
    t0 = case.srcs[0].type if case.srcs and case.srcs[0] is not None else "f32"
    if op in EXACT_OPS:
        return EXACT_OPS[op]
    if op == "FLASH_ATTN_EXT":
        kv = case.srcs[1].ne[1]
        return g.get(op, 5e-4) * max(1.0, kv / 20000.0)
    if op in g:
        return g[op]
    if op in _CLASS_NMSE:
        return _CLASS_NMSE[op]
    if op == "COL2IM_1D":
        return 1e-7 if t0 == "f32" else 5e-4
    if op == "RMS_NORM" and t0 == "bf16":
        return 1e-5
    if op in ("GLU", "GLU_SPLIT") and case.params and case.params[0] == "swiglu_oai" and t0 == "f16":
        return 5e-6
    if op == "UNARY" and case.params and case.params[0] == "gelu_quick" and t0 == "f32":
        return 1e-10      # test_unary: Metal computes f32 gelu_quick in f32
    if op in ("GLU", "GLU_SPLIT") and case.params and case.params[0] == "geglu_quick" and t0 == "f32":
        return 1e-10      # test_glu / test_glu_split, same reason
    if op == "ROPE":
        # test_rope: max(1e-7, (n_ctx * FLT_EPSILON)^2) with the default n_ctx 512
        return max(DEFAULT_NMSE, (512 * 1.1920929e-07) ** 2)
    return DEFAULT_NMSE


# ------------------------------------------------------------------ parsing the harness stream

@dataclass
class Record:
    """Everything the harness printed for one case."""
    index: int
    spec: str
    phases: list = field(default_factory=list)
    logs: list = field(default_factory=list)
    abort_msg: str = ""
    crash_sig: int = 0
    crash_bt: list = field(default_factory=list)
    result: dict | None = None
    cpu_check: dict | None = None    # CPU vs CPU-on-contiguous-copies, printed before Metal runs
    returncode: int | None = None    # set when the process died during this case
    timed_out: bool = False
    debug_layer: bool = False

    @property
    def last_phase(self) -> str:
        return self.phases[-1] if self.phases else ""


def parse_stream(lines, debug_layer: bool = False) -> list:
    """Records of the cases in a harness stdout (one process). The last record is left without
    a result if the process died during it."""
    recs, cur = [], None
    for ln in lines:
        ln = ln.rstrip("\n")
        if ln.startswith("BEGIN "):
            parts = ln.split(" ", 2)
            cur = Record(int(parts[1]), parts[2] if len(parts) > 2 else "", debug_layer=debug_layer)
            recs.append(cur)
        elif cur is None:
            continue
        elif ln.startswith("PHASE "):
            cur.phases.append(ln[6:].strip())
        elif ln.startswith("LOG "):
            if len(cur.logs) < 40:
                cur.logs.append(ln[4:])
        elif ln.startswith("SPEC_ERROR "):
            cur.abort_msg = cur.abort_msg or ln
        elif ln.startswith("ABORT_MSG "):
            cur.abort_msg = cur.abort_msg or ln[10:]
        elif ln.startswith("CRASH_SIG "):
            cur.crash_sig = int(ln.split()[1])
        elif ln.startswith("CRASH_BT "):
            cur.crash_bt.append(ln[9:])
        elif ln.startswith("CPUCHECK "):
            try:
                cur.cpu_check = json.loads(ln[9:])
            except json.JSONDecodeError:
                pass
        elif ln.startswith("RESULT "):
            try:
                cur.result = json.loads(ln[7:])
            except json.JSONDecodeError:
                cur.result = {"status": "bad-json", "raw": ln[7:300]}
    return recs


# ------------------------------------------------------------------ classification

@dataclass
class Outcome:
    index: int
    spec: str
    kind: str
    detail: str = ""
    location: str = ""      # file:line of the assert, or the crashing / failing kernel/function
    debug_layer: bool = False
    metrics: dict = field(default_factory=dict)
    cpu_consistent: bool | None = None   # None: all inputs contiguous (nothing to check) or unknown

    @property
    def reported(self) -> bool:
        return self.kind in REPORTED


# signals that come from outside (the harness cannot catch SIGKILL; its own timeout kill is
# recorded as timed_out): the system's memory-pressure kill is not a Metal crash
_KILL_SIGNALS = (9, 15)

_ABORT_RE = re.compile(r"^(?P<file>[^\s:]+\.(?:c|cpp|m|mm|h)):(?P<line>\d+): (?P<msg>.*)$")
_KERNEL_RE = re.compile(r"(?:base|name) = '([^']+)'|function '?(kernel_\w+)'?|(kernel_\w+)")


def abort_location(msg: str) -> tuple:
    """('ggml-metal-device.cpp:645', 'GGML_ASSERT(...) failed') from an abort message."""
    m = _ABORT_RE.match(msg.strip())
    if not m:
        return "", msg.strip()
    return f"{m.group('file').rsplit('/', 1)[-1]}:{m.group('line')}", m.group("msg").strip()


def kernel_from_logs(logs: list) -> str:
    for ln in logs:
        m = _KERNEL_RE.search(ln)
        if m:
            return next(g for g in m.groups() if g)
    return ""


def crash_function(bt: list) -> str:
    """The innermost ggml frame of a backtrace_symbols() trace (skips the signal handler)."""
    for fr in bt:
        if "on_signal" in fr or "_sigtramp" in fr:
            continue
        parts = fr.split()
        # "3   libggml-metal.0.dylib   0x...  ggml_metal_op_sum + 120"
        if len(parts) >= 4 and "ggml" in parts[1]:
            return f"{parts[1].split('.')[0]}:{parts[3]}"
    return ""


def _num(x) -> float:
    if isinstance(x, str):
        return math.inf if "inf" in x else math.nan
    return float(x) if x is not None else 0.0


def _differs(cmp: dict | None, tol: float) -> bool:
    """test-backend-ops verdict: a NaN or inf pattern mismatch, or NMSE above the tolerance."""
    if not cmp:
        return False
    if "size_mismatch" in cmp:
        return True
    if cmp.get("nan_mismatch", 0) or cmp.get("inf_mismatch", 0):
        return True
    nm = _num(cmp.get("nmse", 0.0))
    return nm > tol or math.isnan(nm)


def _cpu_consistent(chk: dict | None, tol: float, rowset: bool) -> bool | None:
    if not chk:
        return None
    cc = chk.get("cpu_vs_cpuref_rowsorted" if rowset else "cpu_vs_cpuref")
    return not _differs(cc, tol) and not chk.get("guard_cpu") and not chk.get("guard_cpuref")


def classify(rec: Record, case: Case | None = None, generic: dict | None = None) -> Outcome:
    case = case or parse_spec(rec.spec)
    return classify_record(rec, tolerance(case, generic), case.op in ROWSET_OPS)


def classify_record(rec: Record, tol: float, rowset: bool) -> Outcome:
    """classify() with the case's NMSE tolerance and whether its rows compare as sets (the
    form Lean's ggmlKind takes, airlean/lean/observed.py)."""
    o = Outcome(rec.index, rec.spec, "no-result", debug_layer=rec.debug_layer)
    o.cpu_consistent = _cpu_consistent(rec.cpu_check, tol, rowset)
    r = rec.result
    if rec.timed_out:
        o.kind, o.detail = "timeout", f"no result after phase {rec.last_phase!r}"
        return o
    if r is None:
        phase = rec.last_phase
        if phase == "build":
            # supports_op is checked in the build phase, after the graph is constructed; a death
            # here is the ggml constructor rejecting the shapes (or Metal init)
            o.kind = "invalid"
            o.location, o.detail = abort_location(rec.abort_msg) if rec.abort_msg else ("", "died while building")
            return o
        if phase in ("cpu", "cpuref"):
            o.kind = "cpu-failure"
            o.location, o.detail = abort_location(rec.abort_msg) if rec.abort_msg else ("", f"signal {rec.crash_sig}")
            return o
        if phase in ("mtl", "compare"):
            if rec.abort_msg:
                # supports_op accepted the node and the Metal backend then asserted: a bug
                # whatever the CPU does with this layout (CPU consistency decides wrong values,
                # not aborts)
                o.kind = "abort"
                o.location, o.detail = abort_location(rec.abort_msg)
                k = kernel_from_logs(rec.logs)
                if k:
                    o.detail += f" [{k}]"
                if o.cpu_consistent is False:
                    o.detail += " (the CPU result on this layout also differs from ggml_cont copies)"
                return o
            if o.cpu_consistent is False:
                # the CPU does not handle this layout either (its result on the strided input
                # differs from its result on ggml_cont copies): not a Metal-only defect
                o.kind = "cpu-inconsistent"
                o.detail = (f"cpu-inconsistent, not reported (Metal died at signal {rec.crash_sig}, but "
                            f"the CPU result on this layout differs from the CPU result on ggml_cont copies)")
                return o
            sig = rec.crash_sig or (-rec.returncode if rec.returncode and rec.returncode < 0 else 0)
            if not rec.crash_sig and sig in _KILL_SIGNALS:
                o.kind, o.detail = "killed", f"killed by signal {sig} in phase {phase!r} (not a crash)"
                return o
            o.kind = "crash"
            fn = crash_function(rec.crash_bt)
            k = kernel_from_logs(rec.logs)
            o.location = k or fn or f"signal {sig}"
            o.detail = f"signal {sig}" + (f" in {fn}" if fn else "") + (f"; log: {rec.logs[-1][:200]}" if rec.logs else "")
            return o
        o.detail = f"process ended in phase {phase!r} rc={rec.returncode}"
        return o
    st = r.get("status")
    if st == "mtl_unsupported":
        o.kind, o.detail = "mtl-unsupported", r.get("node", "")
        return o
    if st == "cpu_unsupported":
        o.kind, o.detail = "cpu-unsupported", r.get("node", "")
        return o
    if st in ("cpu_fail", "cpuref_fail"):
        o.kind, o.detail = "cpu-failure", r.get("why", "")
        return o
    if st == "mtl_fail" and r.get("why", "").startswith("buffer allocation failed"):
        o.kind, o.detail = "alloc-failure", r["why"]
        return o
    if st == "mtl_fail":
        o.kind, o.detail = "compute-error", r.get("why", "")
        o.location = kernel_from_logs(rec.logs) or "graph_compute"
        return o
    if st != "ran":
        o.detail = f"status {st!r}"
        return o
    mc = r.get("mtl_vs_cpu_rowsorted" if rowset else "mtl_vs_cpu")
    cc = r.get("cpu_vs_cpuref_rowsorted" if rowset else "cpu_vs_cpuref")
    o.metrics = {"tol": tol, "mtl_vs_cpu": mc, "cpu_vs_cpuref": cc, "guard_mtl": r.get("guard_mtl", 0),
                 "guard_cpu": r.get("guard_cpu", 0), "guard_cpuref": r.get("guard_cpuref", 0),
                 "cpu_stat": r.get("cpu_stat"), "mtl_stat": r.get("mtl_stat")}
    cpu_consistent = not _differs(cc, tol) and not r.get("guard_cpu") and not r.get("guard_cpuref")
    stray = r.get("guard_mtl", 0) > 0 and not r.get("guard_cpu") and not r.get("guard_cpuref")
    wrong = _differs(mc, tol)
    if not cpu_consistent:
        o.kind = "cpu-inconsistent"
        o.detail = "cpu-inconsistent, not reported (CPU on the strided layout != CPU on ggml_cont copies)"
        return o
    if wrong and r.get("cpu_unwritten"):
        o.kind = "cpu-failure"
        o.detail = (f"the CPU left {r['cpu_unwritten']} output elements unwritten that Metal wrote: "
                    f"no complete reference, not reported")
        return o
    if wrong:
        o.kind = "wrong"
        o.location = "wrong-output" + ("+stray-write" if stray else "")
        o.detail = (f"nmse={mc.get('nmse')} > {tol:g}, nan_mismatch={mc.get('nan_mismatch')}, "
                    f"inf_mismatch={mc.get('inf_mismatch')}, maxabs={mc.get('maxabs')}, "
                    f"first={mc.get('first')} cpu={mc.get('ref_at_first')} metal={mc.get('val_at_first')}")
        if stray:
            o.detail += f"; guard after the output: {r.get('guard_mtl')} bytes overwritten on Metal"
        return o
    if stray:
        o.kind = "stray-write"
        o.location = "stray-write"
        o.detail = f"output correct, but {r.get('guard_mtl')} guard bytes after the output overwritten on Metal"
        return o
    o.kind = "ok"
    return o


# ------------------------------------------------------------------ dedupe

def dedupe_key(o: Outcome, case: Case | None = None) -> tuple:
    """(op, abort location / kernel / crash site, layout class[, debug layer])."""
    case = case or parse_spec(o.spec)
    loc = o.location or o.kind
    return (case.op, f"{o.kind}:{loc}", case.layout_class(), "debug-layer" if o.debug_layer else "")


def dedupe(outcomes: list) -> list:
    """Groups of reported outcomes: [(key, [outcomes...])], first-seen order; the first outcome
    of a group is its representative (smallest case index)."""
    groups = {}
    for o in sorted(outcomes, key=lambda x: (x.index, x.debug_layer)):
        if not o.reported:
            continue
        groups.setdefault(dedupe_key(o), []).append(o)
    return list(groups.items())


def _stat_close(a, b, rel: float = 1e-5) -> bool:
    if not a or not b or a[0] != b[0]:
        return False
    return all(abs(x - y) <= rel * max(1.0, abs(x), abs(y)) for x, y in zip(a[1:], b[1:]))


def cpu_reference_wrong(o: Outcome, sibling: Outcome) -> bool:
    """True when the flat (1-D) sibling shows the CPU reference of a 'wrong' outcome is the wrong
    side: the CPU changes its result when the inputs are reshaped, and Metal's result equals the
    CPU result on the reshaped inputs."""
    cpu, mtl = o.metrics.get("cpu_stat"), o.metrics.get("mtl_stat")
    flat = sibling.metrics.get("cpu_stat")
    return sibling.kind == "ok" and _stat_close(flat, mtl) and not _stat_close(flat, cpu)
