# Frequently Asked Questions

## Does exit code 0 mean my kernels have no bugs?

No. Exit 0 means no unsuppressed finding matched `--fail-on` (default `confirmed,definite`)
in the analysed launches. Always read the **coverage block**: it tells you how many recorded
launches had every threadgroup analysed with exact inputs versus sampled, time-limited,
generated-input, or unsupported launches. See [exit-codes.md](exit-codes.md) and
[usage.md](usage.md#coverage-block).

## What is the difference between CONFIRMED, DEFINITE, and SUSPECT?

- **CONFIRMED**: directly observed on the Apple GPU (e.g., Metal shader validation, sentinel
  guard overrun, or triaged GPU-vs-CPU mismatch) and accepted by Lean's verdict rules.
- **DEFINITE**: proved by a Lean decider — stage B's AIR evaluator independently replayed and
  checked by Lean's `airlean-check` witness verifier on exact (or taint-proved input-independent)
  inputs, or exact ordering/limit/symbolic/API checks in `hazardcheck`, `leaneval --symb`, or
  `apicheck`.
- **SUSPECT**: a lead whose preconditions for zero false positives were not met (e.g.
  inexact inputs reaching a branch/address, approximate math taint, untested GPU/macOS build
  for MEASURED hardware rules, or a preview checker without `--preview`).

See [findings.md](findings.md).

## Why does AIRLean refuse `/usr/bin/python3` or `/usr/bin/swift`?

macOS System Integrity Protection (SIP) strips `DYLD_INSERT_LIBRARIES` from platform binaries
under `/usr/bin`, `/bin`, `/sbin`, `/usr/sbin`, `/usr/libexec`, and `/System`, so the recorder
cannot attach. Use a non-SIP Python (uv, Homebrew, or conda), or for native builds compile first
and record the compiled test binary ([native-projects.md](native-projects.md)).

## How do I record a signed `.app` bundle or hardened-runtime binary?

Pass `--resign-copy` to `airlean record` or `airlean check`: AIRLean copies the binary or
`.app` bundle to a private temporary directory, ad-hoc re-signs the copy without hardened
runtime, records it, and deletes the temporary copy afterwards. The original file is untouched.

## Why did GitHub Actions run in degraded mode (`--no-gpu`)?

GitHub's free hosted `macos-latest` runners expose a paravirtual Metal device rather than an Apple
GPU, so `airlean doctor` fails the Apple GPU check and `action.yml` automatically falls back
to stage B (`--no-gpu`). AIRLean's own CI runs GPU-free on free hosted runners (`ci.yml`,
`lean.yml`, `release.yml`), while stage A GPU validation, `pytest -m gpu`, and
`scripts/gpu_gate.sh` run locally on an Apple Silicon Mac.

## Can I share a recording without leaking paths or model weights?

Yes. Run `airlean rec pack run.jsonl --out run.pack.tar.gz --redact-weights`. It bundles
referenced `.metallib` files under `libs/`, redacts host paths and command lines, optionally
strips large buffer snapshots, and can be unpacked and analysed safely on another Mac with
`airlean analyze --untrusted`.

## Does AIRLean send telemetry or require internet access?

No. Analysis, recording, replay, verification, and proof commands run 100% offline with zero
telemetry ([compat.md](compat.md#offline-operation-and-telemetry)).

## What if I see a false positive at CONFIRMED or DEFINITE?

AIRLean treats any CONFIRMED or DEFINITE false positive as a bug in AIRLean itself. Run
`airlean report-fp REC.jsonl --fingerprint ID` to produce a redacted repro folder and
pre-filled issue template (`ISSUE.md`).
