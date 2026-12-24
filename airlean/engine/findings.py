"""Runtime tier guards.

Every CONFIRMED or DEFINITE finding must carry the evidence that the allow-rule of its producer
(`details["source"]`, "sem" when absent) asks for, and must have been decided by a Lean checker
(`LEAN`). The rules, the preview gate and the known-bug labels are Lean's (`lake exe
verdictcheck`, airlean/lean/verdict.py); this module sends the findings and applies the answers.
`guard_tiers` runs where findings merge:
`analyze.analyze_dispatches`, `analyze.run_diffexec` and the final list of
`analyze.run_pipeline` (which also holds the `hazard.merge_into` findings). A finding that
breaks its rule is a bug in AIRLean, not in the program: it becomes SUSPECT
`internal-invariant` (the original kind and tier stay in `details`), counted in the stats.
Under pytest it raises instead. The rules are listed in docs/findings.md ("Tier guards").

The preview gate (`gate_preview`): a finding kind or producer in Lean's preview
table gives at most SUSPECT unless the run asked for `--preview`.

Report grouping (`root_cause`, `group_findings`) and one line of what to do per
finding kind (`ADVICE`, `advice`): docs/findings.md "Grouping".
"""
from __future__ import annotations

import dataclasses
import os
import platform
import re

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Finding, finding_order
from airlean.engine import bugdb
from airlean.lean import verdict

INVARIANT = "internal-invariant"
REPO_URL = "https://github.com/qwopqwop200/AIRLean"


def _docs_ref() -> str:
    from airlean import __version__
    return f"v{__version__}" if __version__ and __version__ != "unknown" else "main"


def _docs() -> str:
    """docs/findings.md of this checkout, by its absolute path so that it opens from any folder
    (reports tidy it to ~/...); the repository's copy for an install without docs/."""
    from airlean.paths import REPO
    p = REPO / "docs" / "findings.md"
    return str(p) if p.is_file() else f"{REPO_URL}/blob/{_docs_ref()}/docs/findings.md"


DOCS = _docs()      # the tiers and what to do with a finding; linked from every report


class TierInvariantError(AssertionError):
    """A CONFIRMED/DEFINITE finding without the evidence of its producer's rule (pytest)."""


# The Lean checker that decides the CONFIRMED/DEFINITE findings of each producer (every
# producer verdictcheck's tier guard knows has an entry). None when one did, else why
# not: then the finding is SUSPECT with details.lean = "no checker: <why>" (guard_tiers).
# A CONFIRMED from a GPU observation (docs/lean.md "CONFIRMED from GPU observations") is
# decided by verdictcheck, which checks the reasoning from it (the tier guard, stage A's and
# D's decisions); every request needs verdictcheck (lean_gate).
def _lean_sem(f, det) -> str | None:
    from airlean.engine.verify import replayed
    if replayed(f):         # stage B: airlean-check replays it (verify.lean_replay)
        if str(det.get("lean", "")).startswith("verified"):
            return None
        return f"airlean-check did not replay it ({det.get('lean') or 'not replayed on this path'})"
    if f.tier == CONFIRMED and det.get("observed") == "gpu-validation":
        return None
    return f"the Lean evaluator does not decide {f.tier} {f.kind} (rule {det.get('rule')})"


def _lean_symb(f, det) -> str | None:
    if f.tier == CONFIRMED and det.get("observed") == "gpu-validation":
        return None
    if isinstance(det.get("symbcheck"), str) and det["symbcheck"].startswith("valid"):
        return None
    return "symbcheck did not decide it"


def _lean_observed(f, det) -> str | None:
    return None if f.tier == CONFIRMED else f"{f.tier} without a GPU observation"


def _lean_hazard(f, det) -> str | None:
    return None if det.get("lean") == "hazardcheck" else "hazardcheck did not decide it"


LEAN = {
    "sem": _lean_sem,
    "symb": _lean_symb,
    "tensor-op": _lean_sem,
    "lint": lambda f, det: (None if str(det.get("lean", "")).startswith("verified") else
                            f"verdictcheck did not derive the float-CAS lint finding "
                            f"({det.get('lean') or 'not asked'})"),
    "launch": lambda f, det: None,      # verdictcheck's guard recomputes the loss from the grid
    "hazard": _lean_hazard,
    "hazard-sem": _lean_sem,
    "hazard-launch": _lean_hazard,
    "hazard-gpu-error": _lean_hazard,
    "hazard-host": _lean_hazard,
    "hazard-unwritten": _lean_hazard,
    "gpu-validation": _lean_observed,
    "gpu-nondeterminism": _lean_observed,
    "diffexec": _lean_observed,
    "live-validation": _lean_observed,
    "non-interference": _lean_observed,
    "layout-replay": _lean_observed,
    "build-fail": lambda f, det: (None if str(det.get("lean", "")).startswith("verified") else
                                  f"verdictcheck did not decide build-fail ({det.get('lean') or 'not asked'})"),
    "op-cpu-check": _lean_observed,
    "kernel-identity": lambda f, det: (None if str(det.get("lean", "")).startswith("verified") else
                                       f"verdictcheck did not decide kernel-identity ({det.get('lean') or 'not asked'})"),
    "api-lifetime": lambda f, det: None,        # apicheck decides
    "api-concurrent": lambda f, det: None,
    "api-validation": lambda f, det: None,
    "api-residency": _lean_sem,
    "precision": lambda f, det: "SUSPECT only",
}


def lean_gap(f) -> str | None:
    """Why no Lean checker decided CONFIRMED/DEFINITE finding f (None when one did)."""
    det = f.details or {}
    rule = LEAN.get(det.get("source", "sem"))
    return "no Lean decider for its producer" if rule is None else rule(f, det)


def _record(f) -> dict:
    """The fields of finding f the Lean rules read (f may be any object with them)."""
    return {k: getattr(f, k, None) for k in ("kind", "tier", "kernel", "message", "dispatch_origin",
                                             "address", "thread", "other_thread", "details")}


def gate_preview(findings, preview: bool = False) -> None:
    """Mark the findings of preview checkers (details["preview"]) and, without `preview`, cap
    them at SUSPECT, or, when only the checker that promoted them is preview, at the tier they
    had before (details["promoted_from"]); the tier they had is kept in details["preview_tier"].
    Decided by verdictcheck (Verdict.gate)."""
    got = verdict.answers("the preview gate", [{"op": "preview", "finding": _record(f), "preview": preview}
                                               for f in findings])
    for f, g in zip(findings, got):
        if not g["mark"]:
            continue
        f.details = dict(f.details or {}, preview=True)
        if g["tier"] != f.tier:
            f.details["preview_tier"] = f.tier
            f.message += f" [{g['tier'].upper()}: preview checker; {f.tier.upper()} with --preview]"
            f.tier = g["tier"]


def cap_untested(findings, build: tuple | None = None) -> None:
    """On a build outside Lean's `testedBuilds`, cap CONFIRMED/DEFINITE findings resting on
    MEASURED rules at SUSPECT (details["untested_hardware"] = True, details["untested_tier"]).
    Decided by verdictcheck (Verdict.hwGate)."""
    if not findings:
        return
    from airlean.tools import doctor
    raw = build if build is not None else doctor.current_build()
    fam = raw[0] if len(raw) > 0 else ""
    mac = raw[1] if len(raw) > 1 else ""
    bld = raw[2] if len(raw) > 2 else ""
    chip = raw[3] if len(raw) > 3 else ""
    got = verdict.answers("the hardware build gate", [
        {"op": "hw_gate", "finding": _record(f),
         "family": fam or "", "macos": mac or "", "macos_build": bld or "", "chip": chip or ""}
        for f in findings])
    where = doctor._fmt_build(fam, mac or "", bld or "", chip or "")
    for f, g in zip(findings, got):
        if not g["capped"]:
            continue
        rule = (f.details or {}).get("rule", "")
        f.details = dict(f.details or {}, untested_hardware=True, untested_tier=f.tier)
        f.message += f" [SUSPECT: untested hardware ({where}); rule {rule} is MEASURED; was {f.tier.upper()}]"
        f.tier = g["tier"]


def cap_untested_dict(rec: dict, *, source: str, kind: str = "", measured: bool = False,
                      build: tuple | None = None) -> None:
    """Apply Lean's hardware build gate (`verdictcheck` `hw_gate`) to a dict-based finding record
    (fuzz, large-stride, target triage, ggml audit). On builds outside `testedBuilds`, any strong
    record resting on measured hardware evidence is capped at SUSPECT (preserving tier case)."""
    raw_tier = str(rec.get("tier") or "")
    tl = raw_tier.lower()
    if tl not in (CONFIRMED, DEFINITE):
        return
    from airlean.tools import doctor
    raw = build if build is not None else doctor.current_build()
    fam = raw[0] if len(raw) > 0 else ""
    mac = raw[1] if len(raw) > 1 else ""
    bld = raw[2] if len(raw) > 2 else ""
    chip = raw[3] if len(raw) > 3 else ""
    det = dict(rec.get("details") or {})
    det.setdefault("source", source)
    if measured:
        det["measured"] = True
    claim = {
        "kind": kind or str(rec.get("kind") or source),
        "tier": tl,
        "kernel": str(rec.get("kernel") or ""),
        "message": str(rec.get("message") or rec.get("reason") or ""),
        "dispatch_origin": "",
        "address": None,
        "thread": None,
        "other_thread": None,
        "details": det,
    }
    got = verdict.decide("the hardware build gate", {
        "op": "hw_gate", "finding": claim,
        "family": fam or "", "macos": mac or "", "macos_build": bld or "", "chip": chip or "",
    })
    if not got.get("capped"):
        return
    where = doctor._fmt_build(fam, mac or "", bld or "", chip or "")
    det["untested_hardware"] = True
    det["untested_tier"] = raw_tier
    rec["details"] = det
    rec["tier"] = SUSPECT.upper() if raw_tier.isupper() else SUSPECT
    if "confirmed" in rec:
        rec["confirmed"] = False
    note = f"SUSPECT: untested hardware ({where}); was {raw_tier.upper()}"
    if "reason" in rec:
        rec["reason"] = (f"{rec['reason']}; {note}" if rec["reason"] else note)
    elif "message" in rec:
        rec["message"] = f"{rec['message']} [{note}]"


def violations(findings) -> list:
    """Why each finding may not carry its tier (None when it may; SUSPECT findings always may):
    verdictcheck's tier guard (Verdict.violation) of the CONFIRMED/DEFINITE ones."""
    cands = [f for f in findings if f.tier in (CONFIRMED, DEFINITE)]
    got = verdict.answers("the tier guard", [{"op": "guard", "finding": _record(f)} for f in cands])
    why = {id(f): g["violation"] for f, g in zip(cands, got)}
    return [why.get(id(f)) for f in findings]


def tier_violation(f) -> str | None:
    """violations of one finding."""
    return violations([f])[0]


def trust_records(findings) -> list:
    """Per-finding trust records (`details.trust`: decider, proved theorems, assumptions) from
    verdictcheck (`AIRLean.Verdict.Trust`)."""
    if not findings:
        return []
    reqs = [{"op": "trust", "source": (f.details or {}).get("source", "sem"),
             "kind": f.kind, "rule": (f.details or {}).get("rule", "")} for f in findings]
    return [g["trust"] for g in verdict.answers("trust records", reqs)]


def guard_tiers(findings, stats=None, *, strict: bool | None = None) -> list:
    """findings with every CONFIRMED/DEFINITE finding that breaks its rule made SUSPECT
    `internal-invariant` (counted in stats["internal-invariant"]), and every one no Lean checker
    decided made SUSPECT (lean_gap; details.lean = "no checker: <why>", counted in
    stats["lean:no checker"]); the others get details.verdict = "lean" and details.trust. strict
    (default: under pytest) raises TierInvariantError instead of the internal-invariant finding."""
    if strict is None:
        strict = "PYTEST_CURRENT_TEST" in os.environ
    out, demoted = [], False
    strong = []
    for f, why in zip(findings, violations(findings)):
        gap = lean_gap(f) if why is None and f.tier in (CONFIRMED, DEFINITE) else None
        if gap is not None:
            f.message += f" [SUSPECT: no Lean checker ({gap}); was {f.tier.upper()}]"
            f.details = dict(f.details or {}, lean=f"no checker: {gap}", lean_tier=f.tier)
            f.tier = SUSPECT
            demoted = True
            if stats is not None:
                stats["lean:no checker"] = stats.get("lean:no checker", 0) + 1
                key = f"lean:no checker:{' '.join(str(gap).split())[:120]}"
                stats[key] = stats.get(key, 0) + 1
        if why is not None:
            if strict:
                raise TierInvariantError(f"{f.tier} {f.kind} in {f.kernel}: {why}")
            f = dataclasses.replace(
                f, kind=INVARIANT, tier=SUSPECT,
                message=f"internal invariant violated ({why}); was {f.tier.upper()} {f.kind}: {f.message}",
                details=dict(f.details or {}, internal_invariant=why, original_kind=f.kind,
                             original_tier=f.tier))
            demoted = True
            if stats is not None:
                stats[INVARIANT] = stats.get(INVARIANT, 0) + 1
        elif f.tier in (CONFIRMED, DEFINITE):
            f.details = dict(f.details or {}, verdict="lean")
            if "trust" not in f.details:
                strong.append(f)
        out.append(f)
    if strong:
        for f, tr in zip(strong, trust_records(strong)):
            f.details["trust"] = tr
    return sorted(out, key=finding_order) if demoted else out


# --------------------------------------------------------------------------- merges and caps

def cap_strong(findings: list, capped: list) -> list:
    """The tier of each finding after the cap: SUSPECT for a CONFIRMED or DEFINITE one whose
    `capped` is true (Apple code, lost events lines). Decided by verdictcheck (`cap`,
    lean/AIRLean/Verdict/Select.lean `capStrong`, `capStrong_rank`)."""
    if not any(capped):
        return [f.tier for f in findings]
    return verdict.decide("a cap of the tiers", {"op": "cap", "findings": [
        {"tier": f.tier, "cap": bool(c)} for f, c in zip(findings, capped)]})["tiers"]


def _rest_of_order(f) -> tuple:
    """finding_order past the tier: the witness with the smallest dispatch key, findings without
    a witness last, then the message."""
    return finding_order(f)[1:]


def keep_strongest(findings, key=Finding.key, order=_rest_of_order) -> list:
    """One finding per key, in the order the keys first come: the strongest tier, then the
    smallest `order` (None: none), then the first. Decided by verdictcheck (`merge`,
    lean/AIRLean/Verdict/Select.lean `merge`, `merge_strongest`)."""
    fs = list(findings)
    if not fs:
        return []
    got = verdict.decide("the merge of findings", {"op": "merge", "findings": [
        {"key": key(f), "tier": f.tier, "order": order(f) if order else None} for f in fs]})
    return [fs[i] for i in got["keep"]]


def merge_findings(findings, key=Finding.key) -> list:
    """One finding per key: the stronger tier wins; among equal tiers the witness with the
    smallest dispatch key (keep_strongest). Returned in finding_order."""
    return sorted(keep_strongest(findings, key), key=finding_order)


def merge_new(old: list, new: list) -> tuple:
    """(the findings of `old` kept, the findings of `new` that win) when `new` merge into `old`:
    one new finding per key (keep_strongest), and one wins only when it is stronger than every
    old finding of its key, which it then replaces. The old findings are not merged with each
    other. Decided by verdictcheck (`merge_new`, Select.mergeNew, `mergeNew_won`)."""
    if not new:
        return list(old), []
    items = lambda fs: [{"key": f.key(), "tier": f.tier, "order": _rest_of_order(f)} for f in fs]  # noqa: E731
    got = verdict.decide("the merge of findings", {"op": "merge_new", "old": items(old), "new": items(new)})
    return [old[i] for i in got["old"]], sorted((new[i] for i in got["new"]), key=finding_order)


# --------------------------------------------------------------------------- report grouping

# One line of what to do about a finding of each kind; every kind of
# dispatch.KINDS that is a finding has one (tests/cli/test_report_groups.py).
ADVICE = {
    "oob-read": "bound the index by the buffer's length: check the grid against the data size "
                "and guard the threads of partial threadgroups",
    "oob-write": "bound the index by the buffer's length: check the grid against the data size "
                 "and guard the threads of partial threadgroups",
    "oob-tensor": "the value lies outside the tensor's storage: check the shape, strides and "
                  "offset the kernel was given for this view",
    "oob-annotated": "the value lies outside the bytes the program declared for this binding: check "
                     "the kernel's indexing, or the declared range if it is too small",
    "uninit-read": "write the memory before it is read, on every path, with a barrier between "
                   "the write and the read",
    "race": "order the two accesses with a threadgroup_barrier (simdgroup_barrier inside a "
            "SIMD group), or let them touch different addresses",
    "barrier-divergence": "let every thread of the threadgroup reach the same barriers: no early "
                          "return or per-thread branch around a barrier",
    "int-overflow": "widen the index arithmetic (64 bits) or bound its operands so the result fits",
    "div-by-zero": "guard the divisor: a size or stride of zero reaches it",
    "misaligned": "align the buffer offset or pointer to the access size the code assumes",
    "inactive-lane-read": "read only from active lanes: mask out the lanes past the end before "
                          "the SIMD shuffle or broadcast",
    "undef-use": "an undefined value reaches an address, branch or store: set it on every path",
    "memcpy-overlap": "source and destination ranges of llvm.memcpy overlap: use memmove or ensure disjoint regions",
    "nonterminating": "check the loop's exit condition for these inputs (a hang, or a loop longer "
                      "than the interpreter's step budget)",
    "output-not-written": "write every output element: check that the grid covers the output",
    "unwritten-output": "output bytes remained untouched across dual-poison fills: ensure every output element is written",
    "numeric": "compare with a higher-precision reference; check the accumulation precision",
    "nan-introduced": "find the operation that makes NaN or Inf from finite inputs (overflow, 0/0, "
                      "log of 0)",
    "launch-limit": "split the launch or change its shape to stay within the hardware limit",
    "occupancy-hang": "do not spin-wait on other threadgroups: they need not run at the same time",
    "atomic64-emulation": "avoid the emulated 64-bit atomic, or let its readers tolerate torn values",
    "float-cas-compare": "compare the bit patterns (as_type<uint>) in the compare-exchange loop, "
                         "not the float values",
    "lint-lead": "record a launch that puts threads of one threadgroup on both sides of the branch "
                 "and analyse it: the interpreter decides",
    "stack-overflow": "reduce the recursion depth or raise the pipeline's maxCallStackDepth",
    "gpu-validation": "read the validation message; run the program with "
                      "MTL_SHADER_VALIDATION=1 to see it at the source",
    "unresolved-pointer": "record with snapshots of the buffers the pointer can reach; by itself "
                          "this is not a bug",
    "gpu-interp-mismatch": "the GPU and the interpreter disagree on the same AIR: reduce it to a "
                           "small repro and report it to Apple (compiler or driver)",
    "dispatch-race": "order the two GPU operations: a barrier, fence or event between them, one "
                     "queue, or waiting for the first on the host",
    "gpu-error": "a command buffer failed and its outputs are not valid: fix the launch that "
                 "made it fail (timeout, page fault)",
    "unwritten-read": "write every element of the output in the kernel (check the grid and the "
                      "per-thread loop bounds), or give the call an init_value",
    "host-race": "wait for the command buffer (waitUntilCompleted, a completion handler or a "
                 "shared event) before the CPU touches its buffers, or use another buffer",
    "use-after-free": "keep the buffer alive (and non-purgeable) until every command buffer that "
                      "uses it has completed, or create the command buffer with retained references",
    "api-concurrent-use": "use each encoder from one thread at a time: lock around it or give "
                          "each thread its own command buffer",
    "precision-loss": "accumulate in a wider type (float for half and bfloat), or reorder the "
                      "formula so that close values are not subtracted (fma, a compensated sum)",
    "non-resident": "make the buffer resident for the pass that reaches it through a pointer: "
                    "useResource (or useHeap for its heap) on the encoder, or a residency set",
    "infinite-loop": "the loop cannot exit for these inputs: check its exit condition and the "
                     "step of its counter (a stride or size of zero)",
    "outside-view-read": "check the kernel's view bounds, strides and offset: it reads bytes outside "
                         "the input tensor's logical view",
    "layout-mismatch": "check non-contiguous stride/offset handling in the kernel: contiguous and "
                       "strided views produce different exact outputs",
    "kernel-build-failed": "fix the Metal shader compilation or pipeline build error reported by the runtime",
    "kernel-identity-mismatch": "check kernel caching or compilation dispatch: the executed pipeline "
                                "source does not match the requested custom/JIT kernel",
    INVARIANT: "a bug in AIRLean, not in the program: please report it with the --json document",
}
# a SUSPECT oob-read/oob-write whose access is in bounds of a pointer that left its object
GEP_ROUNDTRIP = ("add the offset to the pointer once, p + (a - b), so that no intermediate pointer "
                 "leaves the object")
# a finding labelled with documented library behaviour (a known-bug entry marked documented)
DOCUMENTED = ("the library documents this result for these inputs, so it is not a bug in the library: "
              "change the call as the line above says")
TRIAGED = ("race", "oob-read", "oob-write")    # the SUSPECT kinds analyze.triage_suspects settles
# kinds whose advice holds whoever wrote the kernel (dispatch-race: the host code that orders
# the launches may be the program's even for library kernels)
OWN_ADVICE = (INVARIANT, "gpu-interp-mismatch", "unresolved-pointer", "dispatch-race")


def upstream(owner: str) -> str | None:
    """What to do about a finding in code the user did not write, by its owner label
    (pipeline.owner): a library, code a library generated, or Apple's; None otherwise."""
    link = f"{DOCS}#what-to-do-with-a-finding"
    if owner.startswith("library "):
        who = "a library" if "owner not recorded" in owner else owner[len("library "):]
        return f"a bug in {who}, not in your code: upgrade it, or report it upstream ({link})"
    if owner.startswith("generated code ("):
        return (f"a bug in code generated by {owner[len('generated code ('):-1]}, not in your code: "
                f"upgrade the library, or report it upstream ({link})")
    if owner.startswith("Apple framework"):
        return f"a bug in Apple's code, not in yours: report it to Apple with Feedback Assistant ({link})"
    return None


def advice(f) -> str | None:
    """One line of what to do about finding f: ADVICE for its kind, or where to report it when
    its owner label names a library, generated code or Apple; for SUSPECT, first how to settle it."""
    rt = (f.details or {}).get("rule") == "gep-roundtrip"
    a = GEP_ROUNDTRIP if rt else ADVICE.get(f.kind)
    if any(h.get("documented") for h in (f.details or {}).get("known_bugs") or ()):
        a = DOCUMENTED
    elif a is not None and f.kind not in OWN_ADVICE:
        a = upstream((f.details or {}).get("owner") or "") or a
    if a is None or f.tier != SUSPECT:
        return a
    triaged = f.kind in TRIAGED and (f.details or {}).get("source", "sem") in ("sem", "symb")
    how = "--triage does" if triaged else f"why it is SUSPECT: {DOCS}"
    return f"check first that it is real ({how}); then {a}"


_DTYPE_TOK = re.compile(
    r"^(?:b?float(?:16|32|64)?|half|double|fp(?:16|32|64)|bf16|f(?:16|32|64)|"
    r"u?int(?:8|16|32|64)?|u?(?:char|short|long)|bool|complex(?:32|64|128))(?:\d+)?$"
)
_NUM_TOK = re.compile(r"^\d+(?:x\d+)*$")


def kernel_family(kernel: str) -> str:
    """Template-independent kernel family name: strips `<...>` template args, dtype tokens and
    numeric tile/size suffixes so repeated SUSPECTs across instantiations share one family."""
    base = re.sub(r"<[^>]*>", "", kernel or "")
    base = re.sub(r"(?:^|_)u?int(?:8|16|32|64)_t(?=_|$)", "", base)
    parts = [p for p in base.split("_") if p and not _DTYPE_TOK.match(p) and not _NUM_TOK.match(p)]
    return "_".join(parts) or base or kernel


def root_cause(f) -> tuple:
    """The report's grouping key (docs/findings.md, Grouping): findings with one key are shown
    as one entry. A finding is anchored, in this order, at the buffer two GPU operations share
    (dispatch-race), the other access of a race on a different line, the pair of witness
    threads, the SUSPECT kernel family (for template-instantiated SUSPECTs such as gep-roundtrip),
    or its location; the anchor's name is the key's third item. Presentation only: no tier
    changes and `--json` keeps each finding."""
    det = f.details or {}
    if f.kind == "dispatch-race" and det.get("buffer"):
        return (f.tier, f.kind, "buffer", det.get("pid"), det.get("epoch"), det["buffer"])
    code = (f.kernel, det.get("code"))
    if f.kind == "race" and det.get("other_line") not in (None, f.line):
        return (f.tier, f.kind, "partner", *code, det["other_line"])
    if f.thread is not None and f.other_thread is not None:
        return (f.tier, f.kind, "threads", *code, f.witness, str(f.thread), str(f.other_thread))
    if f.tier == SUSPECT:
        return (f.tier, f.kind, "family", det.get("owner") or "", det.get("rule") or "", kernel_family(f.kernel))
    return (f.tier, f.kind, "at", *code, f.src or f.line)


def group_findings(findings) -> list:
    """The findings in groups of one root cause, in the order of each group's first finding."""
    groups: dict = {}
    for f in findings:
        groups.setdefault(root_cause(f), []).append(f)
    return list(groups.values())


# --------------------------------------------------------------------------- known bugs

def vtuple(v) -> tuple:
    """(major, minor, patch) of a version string, as far as it has numbers: "2.15.0a0+git1"
    -> (2, 15, 0), "2.15.0rc10" -> (2, 15, 0), "0.33.0.dev20261210+b38ebf4" -> (0, 33, 0)."""
    out = []
    for part in str(v).split("+")[0].split(".")[:3]:
        num = re.match(r"\d*", part)[0]       # the leading digits
        if not num:
            break
        out.append(int(num))
        if num != part:
            break
    return tuple(out)


def _v3(v) -> tuple:
    return (vtuple(v) + (0, 0, 0))[:3]


# Projects whose patch releases are cut from a release branch that carries only cherry-picks:
# a fix merged on main after 2.15.0 is in 2.16.0, not in 2.15.1.
# MLX releases from main, so its next patch release has the fix.
BRANCHED = ("torch",)


def first_fixed(lib: str, last_affected: str) -> str:
    """The first release with the fix of a bug whose newest affected release is last_affected."""
    a, b, c = _v3(last_affected)
    return ".".join(map(str, (a, b + 1, 0) if lib in BRANCHED else (a, b, c + 1)))


def affected(version, fixed=()) -> bool | None:
    """Whether release `version` has a bug fixed in the releases `fixed` (OSV-style: the first
    fixed release of each release line, major.minor; later release lines have the fix too).
    No fix: True. An unknown version: None."""
    if not fixed:
        return True
    if not version or not vtuple(version):
        return None
    v = _v3(version)
    fvs = [_v3(f) for f in fixed]
    same_branch = [fv for fv in fvs if fv[:2] == v[:2]]
    if same_branch:
        return not any(fv <= v for fv in same_branch)
    return not all(fv[:2] < v[:2] for fv in fvs)


def label_known(findings, macos: str | None = None) -> None:
    """details.known_bugs for each finding that matches a known-bug entry (after
    pipeline.label_owners): id, title, upstream link and the version checked (None: not
    recorded). A label only. Decided by verdictcheck (Verdict.known): kind, kernel name, the
    entry's extra condition, and a library version (details.owner) or macOS version (default:
    this machine's) in the affected range. The table is Lean's (Verdict/Guards.lean knownBugs)
    and the bug folders' entries (bugdb, known_bugs.json), sent with each request."""
    macos = macos if macos is not None else platform.mac_ver()[0]
    extra = bugdb.json_items("known_bugs.json") if findings else []
    got = verdict.answers("the known-bug labels", [{"op": "known", "finding": _record(f), "macos": macos,
                                                    "known_bugs": extra} for f in findings])
    for f, g in zip(findings, got):
        if g["known_bugs"]:
            f.details = dict(f.details or {}, known_bugs=g["known_bugs"])


def known_line(f) -> str | None:
    """The report line of a finding's known-bug labels, or None."""
    hits = (f.details or {}).get("known_bugs")
    if not hits:
        return None
    parts = []
    for what, doc in (("known bug", False), ("documented behaviour", True)):
        hs = [h for h in hits if bool(h.get("documented")) == doc]
        if hs:
            parts.append(f"{what}: " + "; or ".join(
                f"{h['id']} ({h['title']}; {h['upstream']})"
                + ("" if h.get("version") else ", version not recorded: check it") for h in hs))
    return "; ".join(parts)
