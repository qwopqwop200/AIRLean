# Exit codes

`airlean check` and `airlean analyze` exit with one of these codes. The first row that applies
wins. `airlean record` exits 3 or 0 by the same rules for the program's status, an empty
recording, or recording gaps (and 2 or 4 on usage/tool errors per the table). `airlean diff A.json B.json` exits 1 when an added finding or upward tier move lands
in `--fail-on` (default `confirmed,definite`), 3 when `--fail-on-coverage-drop` is given and
coverage regressed, 2 on usage or invalid JSON errors, and 0 otherwise.

| Code | Meaning |
|---|---|
| 2 | Usage error: unknown command or flag, unknown name, bad argument, a bad configuration or suppression file or `AIRLEAN_CACHE_MAX_GB`, a recording that does not exist, or a program that cannot run under the recorder (a script named without its interpreter, as in `airlean check prog.py`; a command not found; a SIP-protected or hardened-runtime executable such as `/usr/bin/python3`). Nothing was analysed |
| 1 | At least one finding in the `--fail-on` tiers (comma-separated set; default `confirmed,definite`; `--fail-on confirmed,definite,suspect` adds SUSPECT, `--fail-on confirmed` keeps only CONFIRMED). A finding the suppression file matches does not count ([usage.md](usage.md#suppression-file)) |
| 4 | AIRLean could not do its job: a needed tool is missing (the Metal toolchain when a recorded kernel source must be compiled); a Lean executable that decides a verdict is not built or is stale (`airlean setup --lean` builds them in a checkout, `airlean doctor` lists them; an installed package has them only from the macOS arm64 wheel, and only when they match the Lean sources it carries), or it crashed, timed out, answered with an error or gave an answer AIRLean cannot read; a CONFIRMED or DEFINITE finding has no matching Lean seal record (`seal.verify_seals`); Lean refutes a DEFINITE stage B found (an AIRLean bug: the witness replay or the taint monitor disagrees with the evaluator); stage B's worker pool died twice (it is retried once), the symbolic stage or the inter-dispatch checker could not run, a per-run canary was missed (the GPU validation layer or the ordering checker did not report a planted bug; [usage.md](usage.md#per-run-canaries)), the recording is damaged or of a newer major format, a metallib changed since it was recorded |
| 3 | The recorded run is not trustworthy as a whole: the program exited nonzero, was killed by a signal, or hit `--timeout`; AIRLean was interrupted (Ctrl-C or SIGTERM; in stage B the findings so far are still reported, [usage.md](usage.md#program-status)); nothing was recorded (unless `--allow-empty`); none of the recorded launches was analysed (with `--no-sem`: no GPU replay of stage A completed); GPU work is known to be missing (a process that did GPU work crashed or was killed before the recorder's exit line, a child process ran without the recorder, the recorder was loaded after the program started, or the program used GPU features the recorder sees but does not record: Metal 4 render and machine-learning encoders, indirect commands it did not see encoded); a child left out on purpose by `MTLREC_CHILDREN` is named in the coverage block instead ([usage.md](usage.md#program-status)); the recorder could not write some lines, or the recording has gaps (lines lost, [recording-format.md](recording-format.md#reader-policy)); or fewer launches were fully analysed than `--require-coverage` asks for; or `--budget` was exhausted before analysis finished |
| 0 | None of the above |

Code 1 wins over recorded in-run `tool_failures` (worker pool retries, symbolic stage,
inter-dispatch checker, per-run canary, witness-replay disagreement) and code 3 because a GPU bug
can be what crashed the program. Errors that raise `ToolError` and abort the run directly (a
missing, stale, or crashed Lean decider, a failed seal check, a damaged or changed recording, or
an unexpected AIRLean crash) stop the run at once with exit 4, whatever was found. Ctrl-C or
SIGTERM outside stage B (or a second interrupt while reporting stage B) exits 3 immediately. The
tool-failure and untrustworthy-run notes are still printed on stderr, one line each
(`airlean: tool failure: ...`, `airlean: run not trustworthy: ...`), after every other line. A
run that exits 3 ends with `airlean: exit 3, this result cannot be trusted: ...`.

Every error is one line on stderr (`airlean: error: ...` for code 2, `airlean: tool failure: ...`
for code 4). An unexpected crash of AIRLean itself exits 4, never 1. `--debug`, before or after
the command name, also prints the traceback.

Code 0 does not mean the program is free of bugs, and AIRLean never calls a run "clean". The
summary says "no findings in N of M launches": M launches were recorded, and N counts only the
launches whose every threadgroup stage B ran with exact inputs. With SUSPECT findings
it says "no CONFIRMED/DEFINITE findings in N of M launches". The coverage block printed above it
(and in the report and the `--json` file) says what happened to the other launches; see
[usage.md](usage.md#coverage-block).

`--require-coverage FRACTION` turns a run with N/M below FRACTION into code 3, for CI. Without
it a sound partial run exits 0: PyTorch programs almost always have launches the evaluator
does not support, and code 3 on every such run would teach users to ignore it.

The codes and their precedence are frozen: a new code or a new order would need a new major
version ([compat.md](compat.md#stability)). New causes of an existing code may be added. The
code is computed in one place, `airlean/errors.py`.

## Other commands

| Command | Codes | Meaning |
|---|---|---|
| `airlean kernel` | `0`, `1`, `2`, `3`, `4` | Same precedence as `check`/`analyze` for single-kernel or `--batch` runs |
| `airlean doctor` | `0`, `4` | `0` when all required checks pass (`warn` stays `0`); `4` when any required check fails |
| `airlean verify` | `0`, `1`, `2`, `3`, `4` | `0` when every certificate replays and passes; `1` if refuted; `3` if unchecked; `2`/`4` on usage/tool error |
| `airlean osv check` | `0`, `1`, `2`, `4` | `1` when `--fail-on-match` is set and an installed library matches a known bug; `0` otherwise; `2`/`4` on usage/tool error |
| `airlean stream` | `0`, `1`, `2`, `3`, `4` | Same precedence as `analyze` across the analysed rotated segments |
| `airlean merge` | `0`, `1`, `2`, `3`, `4` | Same precedence as `analyze` across the merged shard documents (`3` when no launches were analysed) |
| `airlean selftest` | `0`, `1`, `2`, `4` | `0` when all self-test cases match; `1` when a verdict differs; `2`/`4` on usage/tool error |
| `airlean prove` | `0`, `1`, `2`, `3`, `4` | `0` on `PROVED`; `1` on `REFUTED`; `3` on `UNKNOWN` / resource limit; `2`/`4` on usage/tool error |
| `airlean rec validate` | `0`, `2`, `3`, `4` | `0` valid; `3` incomplete (gaps/missing exit lines); `4` corrupt; `2` usage error |
| `airlean nan-origin` | `0`, `1`, `2`, `3`, `4` | `1` when a NaN/Inf origin launch is found; `0` when none; `2`/`3`/`4` on usage/untrusted/tool error |
| `airlean report`, `explain`, `export`, `report-fp`, `perf`, `diagnose`, `clean`, `completion` | `0`, `2`, `4` | `0` on success (`perf`/`diagnose` are non-tiered and never exit 1); `2` usage error; `4` tool error |

Note on code `3` for coverage and Action GPU gates: `airlean diff --fail-on-coverage-drop` exits `3`
(mirroring `--require-coverage`) because dropped exact coverage means the new run cannot be trusted
at the baseline's level; `action.yml` with `require-gpu: "true"` outputs `exit-code=3` when only
the GPU check fails (a runner without an Apple GPU cannot provide Stage A GPU coverage), while any
non-GPU `airlean doctor` failure exits with `doctor`'s own code `4`.
