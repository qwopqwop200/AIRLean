"""Lean computes the coverage block (docs/lean.md "Coverage claims").

`coveragecheck` (`airlean-bin`, lean/Cmd/CoverageCheck.lean, lean/AIRLean/Coverage/) computes the coverage
block (docs/usage.md) from the recording and what the run gathered without judging
it (`run_claims`: the filters' choices, the interpreter reports, the stage A results): each
launch's signature and whether its code is Apple's (read from the recording), what the filters
did with each launch, which report stands for it, why stage A did not replay an Apple launch,
and the counts; and decides
`--require-coverage` (`below_claim`). The theorems of lean/AIRLean/Coverage/Proofs.lean and
Run.lean are about these: N counts exactly the launches whose every threadgroup ran with exact
inputs, every launch is on one line, no reason is dropped, an Apple launch counts as replayed
only when stage A ran it on exact inputs. There is no Python form of these rules: an executable
that is not built or is stale, a crash, or an answer that is not the counts is a tool failure
(ToolError, exit 4).
"""
from __future__ import annotations

from fractions import Fraction

from airlean.errors import ToolError
from airlean.lean import exe as leanexe

# the not-analysed categories Python names; lean/AIRLean/Coverage/Rules.lean
# produces these and the others
# GPU validation does not see out-of-bounds accesses of Metal tensor operations (matmul2d,
# MPP; docs/apple-gpu.md 7), so a clean stage A says nothing about them either
TENSOR_OPS = "tensor ops (OOB not checked)"
FILTERED = "filtered"      # the launches the filters left out
UNCHANGED = "code unchanged since the baseline"  # those --changed-since left out
INTERRUPTED = "interrupted"     # the launches an interrupt left out (airlean check, SIGINT)
BUDGET = "budget"               # the launches --budget did not reach


def ask(requests: list) -> list:
    """coveragecheck's answers to `requests`; ToolError when it is not built or is stale, fails,
    or answers {"error": ...}."""
    out = leanexe.ask_json("coveragecheck", "the coverage block", requests, timeout=600)
    for a in out:
        if not isinstance(a, dict):
            raise ToolError(f"coveragecheck returned non-object JSON: {str(a)[:300]}")
        if "error" in a:
            raise ToolError(f"coveragecheck: {str(a['error'])[:300]}")
    return out


def _rep(line, r) -> list:
    return [*r.dispatch.key(), line, str(r.how or ""), str(r.unsupported or ""), str(r.error or ""),
            r.ll is not None, int(r.tgs[0]), bool(r.time_limited), bool(getattr(r, "inputs_exact", False))]


def run_claims(sem: bool, keys: list, only: list | None, unchanged: list, reports: list,
               replays: list, rec, rep_of: dict | None = None) -> dict:
    """The coverage block's counts of a run (sem: the interpreter ran). keys: the key of each
    launch of recording `rec`, in file order (Lean reads the launches there: grids, `skipped`,
    launch signatures, Apple code; lean/AIRLean/Rec/Signature.lean); only: the keys the filters
    chose (None: all); unchanged: those --changed-since left out; reports: (dispatch line or None,
    interpreter report) of each report, the line (`Dispatch.to_dict`) when the report's key names
    several launches; replays: the stage A results [pid, epoch, seq, status, inputs exact, why
    not replayable], in the order they came; rep_of: optional mapping from launch key to its
    representative launch key for data-dep split buckets."""
    run_obj: dict = {"launches": [list(k) for k in keys],
                     "only": None if only is None else [list(k) for k in only],
                     "unchanged": [list(k) for k in unchanged],
                     "reports": [_rep(line, r) for line, r in reports], "replays": replays}
    if rep_of:
        run_obj["rep_of"] = [[*k, *rk] for k, rk in rep_of.items()]
    q = {"sem": sem, "recording": str(rec), "run": run_obj}
    return ask([q])[0]


def below_claim(full: int, launches: int, fraction: float) -> bool:
    """--require-coverage FRACTION: whether N/M is below it, exactly (FRACTION as written)."""
    if not (0 <= fraction <= 1):
        raise ValueError(f"coverage fraction must be in [0, 1], got {fraction!r}")
    q = Fraction(str(fraction))
    return ask([{"below": [full, launches, q.numerator, q.denominator]}])[0]["below"]


def data_dep_buffers(pairs: list[tuple[str, str]]) -> dict[tuple[str, str], tuple[int, ...]]:
    """Query `coveragecheck` for which `[[buffer(k)]]` slots each `(ll_path, kernel)`
    statically uses in addresses or branches (`AIRLean.IR.DataDep.dataDepBuffers`)."""
    if not pairs:
        return {}
    uniq = sorted(set(pairs))
    reqs = [{"data_dep": ll, "kernel": k} for ll, k in uniq]
    ans = leanexe.ask_json("coveragecheck", "data-dependency analysis", reqs, timeout=120)
    out: dict[tuple[str, str], tuple[int, ...]] = {}
    for (ll, k), a in zip(uniq, ans):
        if not isinstance(a, dict):
            raise ToolError(f"coveragecheck returned non-object JSON: {str(a)[:300]}")
        if "error" in a:
            raise ToolError(f"coveragecheck: {str(a['error'])[:300]}")
        out[(ll, k)] = () if "parse_error" in a else tuple(a.get("buffers") or ())
    return out
