"""Shadow-precision mode: the floating-point operations of a launch that lose
precision on its recorded inputs. Opt-in (`analyze --precision`); its findings, kind
`precision-loss`, are SUSPECT only: precision loss on some inputs is not a bug without a
contract, so CONFIRMED stays with the fuzzer's reference oracle. docs/findings.md
"precision-loss".

How. A launch whose inputs are all exact runs again in the Lean evaluator with a shadow per float
register (`leaneval --precision`, lean/AIRLean/Nan/ShadowRun.lean; airlean.lean.nan.observe): the
value the register would have if every earlier modelled operation had been exact. Modelled: fadd,
fsub, fmul, fdiv, fneg, fpext, fptrunc, select, phi, and the calls fma, fmuladd, sqrt, fabs, exp,
exp2, log, log2. Every other value (a load, an integer conversion, another call, a function
argument) is its own shadow: memory and the inputs count as exact. The shadow is an exact
rational through fadd, fsub, fmul, fdiv, fma, fmuladd, fabs, fneg and the conversions.
sqrt, exp, exp2, log and log2 have no rational value: their shadow is a binary64 estimate,
and so is every shadow computed from one, or one whose numerator or denominator grows past 4,096
bits; a finding whose worst execution rests on an estimate says so.

The error of a value x of a format with p significand bits against its shadow s is
lost(x, s) = log2(|x - s| / ulp(s)) + 1 bits (0 up to half an ulp; at most p); values below the
format's smallest normal count as exact, and non-finite ones are not judged. Whether x loses at
least k bits (`loses`) is decided exactly: |x - s| >= 2^(k - 1) ulp(s). An execution of an
operation *crosses* when its result loses at least k bits (default k = p // 2: 12 for float, 5
for half, 4 for bfloat) while none of its operands does. An operation is reported when it
crossed at least once and at least a quarter of its executions lose k bits or more
(lean/AIRLean/Nan/Precision.lean decides it): a loss that happens on most executions, not a
rare cancellation of two values that happen to be close (random operands cancel k bits with a
probability of about 2^-k). The cause of its worst crossing is named:
  cancellation   an addition of operands of opposite sign (fadd, fsub, fma's sum) whose result
                 is at least 2x smaller than its largest operand: the rounding errors of the
                 operands become the leading bits of the result;
  underflow      an operand flushed or rounded below the smallest normal number;
  amplification  exp, exp2, log, log2 or sqrt magnify the error of their operand;
  accumulation   the error inherited from a chain of operations (a running sum in half or
                 bfloat that absorbs its small addends) passes k bits here.

The report rule (which sites, their bits and cause) is decided by Lean (`nancheck` (`airlean-bin`),
airlean.lean.nan, lean/AIRLean/Nan/Precision.lean), from each site's counts and its worst
crossing, and it checks that an exact worst crossing's shadow is the operation's exact value on
its operands' shadows (`site_exact`). Python only exports the launch and words the findings.
"""
from __future__ import annotations

import math
from fractions import Fraction

from airlean.dispatch import SUSPECT, Dispatch, Finding

MAX_LAUNCHES = 50      # launches run per analysis, one per launch signature and code
TIME_LIMIT = 60.0      # seconds of the Lean run per launch
SOURCE = "precision"   # Finding.details["source"]


def _shadow(t):
    """A shadow of leaneval's answer: [num, den] (exact) or binary64 bits (an estimate)."""
    from airlean.lean.nan import unbits
    return Fraction(t[0], t[1]) if isinstance(t, list) else unbits(t)


def _float(v) -> float:
    try:
        return float(v)
    except OverflowError:
        return math.copysign(math.inf, v)


def _finding(d: Dispatch, site: dict, bits, cause, exact) -> Finding:
    """`exact`: nancheck checked that every shadow of the worst crossing is an exact rational
    (`site_exact`); otherwise the shadows are binary64 estimates (through sqrt, exp or log)."""
    from airlean.engine.pipeline import code_id
    from airlean.lean.nan import unbits
    from airlean.report.explain import fmt_value
    w = site["worst"]
    vals = [unbits(b) if b is not None else None for b in w["vals"]]
    shs = [_shadow(t) for t in w["shs"]]
    x, s = unbits(w["x"]), _shadow(w["s"])
    th = tuple(tuple(c) for c in w["thread"])
    ops = ", ".join(fmt_value(v) for v in vals)
    sh = ", ".join(f"{_float(v):.9g}" for v in shs)
    ref = (f"exact {_float(s):.9g} from exact operands {sh}" if exact else
           f"estimated exact value {_float(s):.9g} (binary64, through sqrt, exp or log) from {sh}")
    return Finding(
        kind="precision-loss", tier=SUSPECT, kernel=d.kernel, line=site["line"], thread=th,
        dispatch_origin=d.origin,
        message=(f"{cause}: {bits:.0f} significand bits lost at this operation in {site['bad']} of its "
                 f"{site['n']} executions (worst: operands {ops} give {x:.9g}; {ref})"),
        details={"source": SOURCE, "cause": cause, "bits": round(bits, 1), "executions": site["n"],
                 "lossy": site["bad"], "operands": vals, "result": x, "exact": _float(s),
                 "shadow": "exact" if exact else "estimate", "code": code_id(d)})


def shadow_run(ll, d: Dispatch, *, bits: int | None = None, tgs="auto",
               time_limit: float = TIME_LIMIT) -> tuple:
    """(findings, notes) of one launch `d` (with snapshots) of AIR file `ll`; nanlean.NotRun
    when the Lean evaluator cannot take it."""
    from airlean.lean import nan as nanlean
    r = nanlean.observe(ll, d, "precision", tgs, bits=bits, time_limit=time_limit)
    notes = r["notes"] + ([f"the run stopped: {r['stopped']}"] if r["stopped"] else [])
    sites = r["sites"]
    out = []
    reqs = [{"op": "site", **{k: st[k] for k in ("name", "kind", "k", "n", "bad", "cross")},
             "worst": None if st["worst"] is None else
             {k: st["worst"][k] for k in ("vals", "shs", "x", "s")}} for st in sites]
    for st, a in zip(sites, nanlean.ask(reqs)):
        if a["report"]:
            out.append(_finding(d, st, nanlean.unbits(a["bits"]), a["cause"], a["exact"]))
    return out, notes
