# Contributing to AIRLean

Thanks for helping. AIRLean's first rule is **no false positives by design**: a CONFIRMED or
DEFINITE finding is intended to be a real bug (resting on the trust base and hardware profiles).
Every change is judged against that.

Before making changes, read [docs/architecture.md](../docs/architecture.md) for the pipeline stages,
repository layout, and the Lean-native architecture (where search, replay, analysis, reporting, and
the CLI pipeline live in compiled Lean 4 `airlean-bin` plus `lean/ffi/metal_host.m`, while Python
in `airlean/` is a thin ~3.3k-line SDK, recorder, and pytest boundary).

## Setup

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[test]"
.venv/bin/airlean setup --lean     # the Lean proofs and airlean-bin (22 runtime subcommands)
```

The source-development requirements are an Apple silicon Mac with Xcode and the Metal toolchain,
a non-system Python (Homebrew, uv, conda; `/usr/bin/python3` is SIP-protected and cannot be
recorded), and elan (wheel users do not need elan; see the [README's quick start](../README.md#quick-start)). Lean decides every
verdict: a run without a current Lean binary exits 4. The test session builds `airlean-bin`
(`tests/conftest.py`), which dispatches 22 runtime subcommands (`cli`, `verdictcheck`, ...,
`nativecli` in `lean/AirleanBin.lean`, listed in `airlean/lean/exe.py` `PROD_SUBCMDS` / `EXES`).
A test that needs one of the 13 test-only subcommands of `airlean-test` (dispatched in
`lean/AirleanTest.lean`, including `native-suite` with 37 suites in `lean/CmdTest/NativeSuite*.lean`;
`airlean/lean/exe.py` routes `TEST_SUBCMDS` to `airlean-test`) builds `airlean-test`. Optional:
`airlean setup --mlx-air <installed version> --mlx-air head` for the workflows that need MLX
kernel AIR.

## Tests

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"   # the fast suite
.venv/bin/python -m pytest -m gpu                                      # needs a Metal device
.venv/bin/python -m pytest                                             # everything available
```

Tests whose requirement is missing (a Metal device, local data, `xcrun metal`) skip
automatically; without `lake` they fail, since every check needs the Lean executables. The
markers are listed in [docs/developer.md](../docs/developer.md#tests).

Before a change merges, `scripts/preflight.sh` must pass locally. Unless `AIRLEAN_PREBUILT_LEAN=1`
is set, it stops at once without `lake`, then runs `ruff`, `uv lock --check`,
`scripts/arch_lint.py`, `scripts/sync_hw_profiles.py --check`, `scripts/lean_forbidden.py lean`,
`cd lean && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean`,
`scripts/prepublish_audit.py`, and the fast suite on Python 3.11 and 3.13 (venvs under
`out/preflight/`, deselecting `test_axiom_audit` — while keeping
`test_axiom_audit_theorems_and_modules_are_in_docs` — and
`test_statements_audit_passes_and_matches_toml` since `AxiomAudit.lean` and `StatementsAudit.lean`
are checked directly), fails if the Metal toolchain is missing or any unexpected
test is skipped outside `tests/skip_baseline.json`, and checks the recorder with ASan, UBSan,
TSan (`scripts/tsan_stress.m`), and `clang --analyze` (`scripts/sanitize_recorder.sh`). In GitHub
Actions, `.github/workflows/ci.yml` starts with a `route` job that routes non-Metal PRs to
`ubuntu-latest` and Metal-touching PRs to a `macos-26` VM (with `.github/workflows/retry-macos-queue.yml`
retrying stalled macOS runner queues). The main job (`Checks, recorder & fuzzer (no GPU)`) builds
`airlean-bin` and `airlean-test`, runs three separate `scripts/preflight.sh --only` steps
(`checks`, conditional `recorder` when `recorder_changed` is set, and `tests --py "3.13"`) with
`AIRLEAN_SKIP_AXIOM_AUDIT=1` (delegating `AxiomAudit.lean` to `.github/workflows/lean.yml` on
`ubuntu-latest`), and executes the fuzzer FP-guard test; `Tests (py3.13)` is a lightweight
`ubuntu-latest` status gate depending on that job (`workflow_dispatch` defaults `python` to
`"3.13"` and accepts `"3.11,3.13"`, while `.github/workflows/release.yml` runs the full Python
3.11 + 3.13 matrix).

## Pull requests

Do not commit or push directly to `main`; always work on a dedicated branch and keep it up to date
with `main`. Required PR CI checks are `Checks, recorder & fuzzer (no GPU)` and `Tests (py3.13)`
(plus `Lean proofs` from `.github/workflows/lean.yml` when `lean/**`, `airlean/lean/exe.py`,
`scripts/lean_forbidden.py`, `scripts/lean_interp_crosscheck.py`, `scripts/lean_mutants.py`, or
`.github/workflows/lean.yml` change).

Before opening a pull request, verify:

- [ ] The fast test suite passes: `.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"`
- [ ] `scripts/preflight.sh` passes (and GPU tests `.venv/bin/python -m pytest -m gpu` / `airlean selftest` pass if your change
  touches recording, replay, the Metal host, or verdicts)
- [ ] `.venv/bin/python -m pytest tests/test_docs_and_hygiene.py` passes after any `.md` or hardware-profile change
- [ ] For any change under `lean/`, `cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean`,
  `cd lean && lake build airlean-test && lake exe airlean-test native-suite`,
  `python3 scripts/lean_forbidden.py lean`, and `python3 scripts/arch_lint.py` all pass
- [ ] For any change to `airlean/record/interpose.m`, `scripts/sanitize_recorder.sh` passes
- [ ] For any change to hardware profiles (`airlean/hw/profiles/`), `scripts/sync_hw_profiles.py --check`
  and `.venv/bin/python -m pytest tests/test_docs_and_hygiene.py` pass
- [ ] Any intentional golden/contract/regression expectation move is updated and noted in the PR description (maintainers
  copy it into "Changes to findings" in [GitHub Releases](https://github.com/qwopqwop200/AIRLean/releases) once releases are published)
- [ ] No unreleased upstream library bug is named or described in commits, tests, or `BUGS.md`

## Changing the analyser

- **A new bug class or evaluator feature** needs a buggy/fixed pair: a kernel that must
  produce the finding and a twin that must not (`tests/test_regression_bugs.py` and
  `lean/CmdTest/NativeSuite*.lean`, executed via `lake exe airlean-test native-suite` and
  `tests/test_native_suite.py`).
- **A new false-positive pattern** must be fixed in the evaluator or the Lean verdict rules
  (`lean/AIRLean/Verdict/`, the witness replay in `lean/AIRLean/Check/`), never
  by filtering one kernel name. Add a regression test in `lean/CmdTest/NativeSuite*.lean` and/or
  `tests/test_regression_bugs.py`, a row to `BUGS.md` section C, and a row to
  [docs/findings.md](../docs/findings.md#rules-that-prevent-false-positives).
- **A newly found library bug** goes to `BUGS.md` only after the checks in
  `docs/findings.md` ("Confirming a new finding"): user-visible repro in a fresh process,
  latest release, fixed-kernel comparison, upstream search, root cause. If the sanitizer stages
  find it, add a fixture to `tests/test_regression_bugs.py` (keep fixtures small and add license
  notices to `NOTICE` for third-party code).
- **A change that moves a verdict or contract** (tier, finding, not-analysed reason, exact-input
  flag, or CLI/API signature) fails `tests/test_regression_bugs.py`, `tests/test_contracts.py`,
  `tests/test_native_cli_e2e.py`, or `tests/test_native_suite.py`. If the change is intended,
  update the affected expectation and note the move in your PR description — the case, what moved,
  and why (maintainers record it under "Changes to findings" in
  [GitHub Releases](https://github.com/qwopqwop200/AIRLean/releases)).
- Keep `tests/test_regression_bugs.py` and `lake exe airlean-test native-suite` green: bug
  workloads must be found, controls must stay clean.
- **A change under `lean/`** must keep the proofs free of shortcuts. From the repository root,
  `python3 scripts/lean_forbidden.py lean` prints one line per use of `sorry`, `sorryAx`,
  `mkSorry`, `byAsSorry`, `admit`, `admitGoal`, `native_decide`, `ofReduce*` (`ofReduceBool`,
  `ofReduceNat`), `trustCompiler`, `skipKernelTC`, an `axiom` / `axiomDecl` declaration, `addDecl`,
  `addAndCompile`, `addDeclWithoutChecking`, `bv_decide`, `csimp`, `implemented_by`, `extern`,
  `unsafe`, or a `debug.*` option (see `FORBIDDEN` in `scripts/lean_forbidden.py`; exits 1),
  `python3 scripts/arch_lint.py` enforces `MAX_PARTIAL_DEFS = 0` under `lean/AIRLean/`,
  and `cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean`
  fails unless every theorem `AxiomAudit.lean` lists (`2,082` theorems, `105,405` constants) exists,
  every safe library constant uses no axiom beyond `propext`, `Classical.choice` and `Quot.sound`,
  and `StatementsAudit.lean` (`77` headline theorems, `57` `Trust.citedTheorems`, `43,371` core
  theorems, `1,786` `Cmd` constants) passes. CI (`.github/workflows/lean.yml`) runs both along with
  `lake env leanchecker AIRLean`, `lake env leanchecker Cmd`,
  `scripts/lean_interp_crosscheck.py`, and `scripts/lean_mutants.py --proof-only` (8-mutant subset on
  PRs; a scheduled/manual `mutants-weekly` job runs the full 60-mutant campaign); the fast suite
  runs `tests/test_native_suite.py` (37 compiled native Lean test suites) and `tests/test_docs_and_hygiene.py`.
  Add each new theorem of [docs/lean.md](../docs/lean.md)'s table to the list in
  `lean/AxiomAudit.lean`.

## Bugs found in other projects

A library bug that AIRLean finds may be a security issue for that project (for example an
out-of-bounds write). Until it is reported, do not mention it in a public commit, issue, pull
request, test or `BUGS.md` row. First write a facts sheet (environment, library versions,
the repro, observed and expected values), then report it through the project's channel listed
in [SECURITY.md](SECURITY.md#bugs-that-airlean-finds-in-other-projects), privately where the
project asks for that. Only then add it to `BUGS.md` and the tests. Follow the project's rules
for AI-assisted reports: the report text is your own.

## Issues and labels

Issues use the templates in `.github/ISSUE_TEMPLATE/`: false positive, bug report and hardware
validation report (`airlean doctor --probes` and `airlean selftest --share` from an untested chip
or macOS build, see [docs/compat.md](../docs/compat.md#chips-and-macos)). Security
problems go through [SECURITY.md](SECURITY.md), not issues. False positives are handled as in
[docs/findings.md](../docs/findings.md#false-positive-reports); everything else is best effort.

Repository labels:

| Label | Meaning |
|---|---|
| `bug` | Issues opened with the bug report template (crashes, missed bugs, wrong/unclear output, setup) |
| `false-positive` | A CONFIRMED or DEFINITE finding that is not a real bug |
| `missed-bug` | A real bug that AIRLean did not report |
| `crash` | AIRLean itself crashed or reported a tool failure |
| `platform` | A chip, macOS or Xcode version behaves differently |
| `hardware-report` | Results from a chip or macOS build outside the committed profiles in `airlean/hw/profiles/*.json` |
| `library-compat` | A library version that AIRLean does not handle |
| `upstream` | A bug in a library, not in AIRLean |
| `needs-repro` | Cannot act on it without a reproduction |
| `good first issue` | Small and well defined, with a known test |
| `help wanted` | Contributions welcome |

## Output directory

Do not commit anything under `out/` (recordings, caches, results) or `corpus/`. See
`docs/usage.md` ("Output directory").

## Style

Python 3.11+ standard library only in the core package (`pyproject.toml` `dependencies = []`, zero
PyObjC or numpy runtime dependencies); ruff line length 120 (`uv lock --check` must pass after
dependency edits). Scripts must keep their work under `if __name__ == "__main__":`. Documentation
is in English.

## Maintainer workflow

### Publishing a bug

Until a bug is public upstream, its material stays in a private checkout: its code-level folder
`<ID>/` under the private bug root (`AIRLEAN_PRIVATE_BUGS`, default `upstream/bugdb/`; bench
cases, fuzz signatures, Lean guard entries, snapshot cases and tests) and its triage folder. AIRLean loads that root after
`bugdb/`, so the tool finds and labels the bug the same way before and after it is published.
Once an upstream issue, pull request or fixing commit describes the bug:

1. Move `<private root>/<ID>/` to `bugdb/<ID>/` (creating `bugdb/` if absent); no registry needs an edit.
2. Move its triage folder (`NOTES.md`, the repro) into the companion
   [AIRLean-bugs](https://github.com/qwopqwop200/AIRLean-bugs) repository.
3. Add its row to `BUGS.md` section A with the upstream status and link, and update the
   summary table.
4. Run the fast suite with `AIRLEAN_PRIVATE_BUGS=` (empty), so only the public tree is loaded,
   and check that the bug's tests and snapshot cases pass there. If a public snapshot moves (a
   known-bug label that now resolves), record the change under "Changes to findings" in the next
   [GitHub Releases](https://github.com/qwopqwop200/AIRLean/releases) entry.

## Out of scope

Areas intentionally out of scope for AIRLean (revisited only with strong new evidence):

- **Apple internals & unrecorded render/compute paths:** tile shaders, Metal 4 render encoders, Apple-private GPU intrinsics, and value bugs inside Apple MPS/MPSGraph/Core Image/ANE kernels (MPS launches stay capped at `SUSPECT`).
- **Unrecorded indirect commands:** indirect command buffers whose encoding was not observed by the recorder stay reported as `cannot check` (GPU-written ICBs encoded within a recorded session are replayed in Stage A as `icb_exec`).
- **Non-Apple-silicon targets:** non-Apple GPUs, older macOS versions, iOS Simulator, Mac Catalyst, and Rosetta.
- **Noisy or speculative checks:** LLM-as-judge oracles, data-independent result caching (risks false cleans), invalid-argument crash fuzzing, ported CUDA race detectors, and performance verdicts in the exit code.
- **Extra packaging & hosted GPU infra:** Homebrew taps/formulas, conda, Docker, standalone docs sites, hosted/self-hosted GPU CI servers, and automated upstream issue filing.

## License

By contributing you agree that your contributions are licensed under the Apache License 2.0
(see `LICENSE`). Do not copy code from projects with incompatible licenses (e.g. GPL).
