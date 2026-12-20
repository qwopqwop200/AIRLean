"""Kernel build-failure findings.

Reads `phase == "build-failed"` and `phase == "program-exit"` lines from `<rec>.meta.jsonl`
and asks Lean (`verdictcheck` `op="build-fail"`, `AIRLean.Verdict.BuildFail`) to decide the
tier of each recorded library, function, or pipeline creation failure:

* `DEFINITE` iff the library/caller is non-Apple, the program exited non-zero, and the exit
  stderr matches the recorded build failure.
* `SUSPECT` otherwise (including any recovered feature probe where the program exited 0).
"""
from __future__ import annotations

from pathlib import Path

from airlean.dispatch import DEFINITE, SUSPECT, Finding
from airlean.lean import verdict
from airlean.record.reader import iter_meta


def findings(rec: str | Path, *, exit_code: int | None = None,
             stderr_tail: str | None = None) -> list[Finding]:
    """Return `kernel-build-failed` findings for every unique `build-failed` event in `rec`."""
    if not rec:
        return []
    meta_path = Path(str(rec) + ".meta.jsonl")
    if not meta_path.is_file():
        return []

    events: list[dict] = []
    rec_rc: int = 0
    rec_tail: str = ""
    for m in iter_meta(rec):
        ph = m.get("phase")
        if ph == "build-failed":
            events.append(m)
        elif ph == "program-exit":
            if isinstance(m.get("returncode"), int):
                rec_rc = m["returncode"]
            if isinstance(m.get("stderr_tail"), str):
                rec_tail = m["stderr_tail"]

    if not events:
        return []

    eff_rc = int(exit_code) if exit_code is not None else rec_rc
    eff_tail = stderr_tail if stderr_tail is not None else rec_tail

    out: list[Finding] = []
    seen: set[tuple] = set()
    for ev in events:
        kind = str(ev.get("kind") or "kernel")
        api = str(ev.get("api") or "")
        name = str(ev.get("name") or "")
        lib_path = str(ev.get("library_path") or "")
        caller_img = str(ev.get("caller_image") or "")
        err = str(ev.get("error") or "")
        dedup = (kind, api, name, lib_path, caller_img, err[:200])
        if dedup in seen:
            continue
        seen.add(dedup)

        kernel = name or Path(lib_path).name or api or f"<{kind}>"
        ans = verdict.decide("the kernel build failure", {
            "op": "build-fail",
            "kernel": kernel,
            "library_path": lib_path,
            "caller_image": caller_img,
            "error": err,
            "name": name,
            "stderr_tail": eff_tail,
            "exit_code": eff_rc,
        })
        tier = DEFINITE if str(ans.get("tier") or "").lower() == DEFINITE else SUSPECT
        why = str(ans.get("why") or "")
        first_err = next((ln.strip() for ln in err.splitlines() if ln.strip()), "")
        msg_parts = [f"Metal {kind} creation failed ({api})"]
        if name:
            msg_parts.append(f"function '{name}'")
        if first_err:
            msg_parts.append(first_err[:240])
        elif kind == "function":
            msg_parts.append("returned nil")
        if why:
            msg_parts.append(f"[{why}]")

        out.append(Finding(
            kind="kernel-build-failed",
            tier=tier,
            kernel=kernel,
            dispatch_origin=f"rec:pid={ev.get('pid', 0)} seq={ev.get('seq', 0)} {api}",
            message=": ".join(msg_parts[:2]) + (" — " + "; ".join(msg_parts[2:]) if len(msg_parts) > 2 else ""),
            details={
                "source": "build-fail",
                "build_kind": kind,
                "api": api,
                "name": name,
                "library_path": lib_path,
                "caller_image": caller_img,
                "error": err,
                "domain": ev.get("domain"),
                "code": ev.get("code"),
                "exit_code": eff_rc,
                "apple": bool(ans.get("apple")),
                "matched_exit": bool(ans.get("matched_exit")),
                "lean": f"verified: verdictcheck build-fail ({why})",
            },
        ))
    return out
