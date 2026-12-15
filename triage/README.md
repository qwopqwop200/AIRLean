# triage/

Per-bug notes and standalone repros. [BUGS.md](../BUGS.md) is the index: each of its rows links
its folder here. A few folders record a fuzzer finding that turned out not to be a Metal bug
(a false positive, a convention, or a CPU-only defect); BUGS.md section C or the test that keeps
the false positive removed links them.

A folder holds:
- `NOTES.md`: the classification, the versions checked, the root cause, the upstream links and
  how AIRLean found it (the procedure is in [docs/findings.md](../docs/findings.md)).
- `repro.py`, when the bug has a public-API repro: run in a fresh process, it exits 1 when it
  reproduced, 0 when it did not and 2 when it cannot run (`airlean/repro/contract.py`,
  `tests/test_repro_contract.py`). `airlean versions ID` runs it under several venvs.
- The captured outputs (`output_<lib><version>.txt` or similar).

The tool and its tests never read files here (`tests/test_release_hygiene.py`); inputs they need
live under `tests/fixtures/`.
