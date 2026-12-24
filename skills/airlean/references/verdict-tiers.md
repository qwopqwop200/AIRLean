# Verdict Tiers, Exit Codes, and Trust Records

Self-contained reference for AIRLean's verdict tiers, zero-false-positive policy, exit status codes, and per-finding Lean trust records. For the full specification, see [docs/findings.md](../../../docs/findings.md) and [docs/lean.md](../../../docs/lean.md).

## Zero-False-Positive Policy ("Python Searches, Lean Decides")

- **Core invariant**: `CONFIRMED` and `DEFINITE` findings are designed to never false-positive (resting on the documented trust base and validated hardware profiles). Any false positive is a bug.
- **Lean decides every tier**: Python (`airlean/`) records programs, searches candidates, runs GPU replays, and formats reports. Every tier, preview gate, hardware gate, and "not analysed" rule is decided by Lean 4 (`lean/AIRLean/Verdict/` via `airlean-bin verdictcheck`, `airlean-check`, `hazardcheck`, `apicheck`, `symbcheck`, `fuzzcheck`, `overflowcheck`).
- **Fail closed**: Never re-implement or fall back on a Lean tier decision in Python. A finding with no Lean checker confirmation is capped at `SUSPECT` (`details.lean = "no checker: ..."`). A finding that breaks its producer guard becomes `SUSPECT` `internal-invariant`. Missing or stale Lean binaries or missing end-of-run Lean seal records (`AIRLEAN_SEAL_LOG`) exit `4`.

## Finding Tiers

| Tier | Meaning | Default CLI / Exit Behavior |
|---|---|---|
| `CONFIRMED` | Directly observed on the real Apple Silicon GPU under the producer's Lean-checked rule (e.g. Metal Shader Validation on exact inputs, atomic-free nondeterminism on identical exact inputs, Stage D `gpu-interp-mismatch` / format-signature / merged-load confirmation, verified fuzzer/non-interference/layout-replay observations, or Stage B OOB confirmed by GPU validation or neighbour fill). | Printed by default; exits `1` (under default `--fail-on confirmed,definite`). |
| `DEFINITE` | Undefined behavior on the recorded launch's real inputs, decided by Lean 4 without relying on generated (guessed) data on any address, branch condition, or divisor path (witness-replayed by `airlean-check` for Stage B / `tensor-op` / `hazard-sem` / `api-residency`, or decided by `symbcheck`, `hazardcheck`, `apicheck`, `verdictcheck`, or `overflowcheck`). Includes **silent UB** (e.g. uninitialized threadgroup reads that happen to return `0` on current hardware). | Printed by default; exits `1` (under default `--fail-on confirmed,definite`). |
| `SUSPECT` | Advisory lead only: depends on generated inputs, thread schedule, unmodelled constructs, unverified hardware measurements, preview-gated rules (without `--preview`), or a checker/replay limit. | Hidden by default (pass `--all` to display); exits `0` by itself. |

### Hardware Profiles (`hwGate`) and Preview Gate

- **Hardware gate**: Declarative profiles in `airlean/hw/profiles/*.json` (synced to `Verdict/HwProfiles.lean`) validate hardware-measured rules (`measuredRules`, `measuredSources` = `diffexec`, `fuzz`, `op-cpu-check`, and `measured` / `math_tables` tags). On an untested chip/OS build or a partial profile lacking a measurement, only findings relying on unverified measured evidence are capped at `SUSPECT` (`details.untested_hardware = true`, `details.untested_tier`); specification-only rules keep `DEFINITE` / `CONFIRMED`.
- **Preview gate**: Preview checkers (`api-lifetime`, `api-concurrent`, `api-validation`, `api-residency`, `hazard-sem`, `hazard-host`, `hazard-unwritten`, `live-validation`, `nonterminating`) are capped at `SUSPECT` (`details.preview = true`) unless `--preview` is passed.

## SUSPECT by Design

These classes always stay `SUSPECT` regardless of run evidence because neither the Metal specification nor Apple Silicon hardware guarantees the stronger claim (or AIRLean cannot verify it):

| Class | Why it stays `SUSPECT` |
|---|---|
| Apple code (MPS, MPSGraph, `/System/` libraries) | No source or root cause; AIR model is not checked against Apple's internal contracts (`pipeline.cap_apple`). |
| Approximate operation in address, branch, or divisor | Bit-exact GPU results are not guaranteed for fast-math ops, `air.dot`, half division, or unmodelled precise fp32 transcendentals (`exp`, `log`, `sin`, `cos`, `tan`, `tanh`, `pow`) unless exact tables / `SpecUlp.lean` bounds apply. |
| Load after an out-of-bounds store | Hardware may redirect the OOB store into a neighbouring buffer or later-read bytes; witness replay drops the store and marks subsequent loads unknown. |
| Spin-wait released only by a later threadgroup | Metal gives no cross-threadgroup forward-progress guarantee (`occupancy-hang`); findings past such a spin are "cannot check". |
| Schedule-dependent values | Contended atomic return values, write/write of identical bytes, intra-SIMD conflicts, and threads returning early before a barrier (`barrier-divergence` completes on Apple GPUs). |
| Data-only integer overflow, garbage × exact zero, inactive-lane constant fill | Hardware wraps or the garbage operand does not affect the result. |
| Texture faults and unmodelled texels | Out-of-range texture accesses are defined in MSL 2.2; non-buffer-backed texels, `sample`, and `gather` produce unknown values. |
| `precision-loss` | Shadow-precision mode (`--precision`) reports advisory leads only. |
| `DEFINITE` from GPU-observation producers | Observation-only stages (Stage A, Stage D, live validation) can only produce `CONFIRMED`, never `DEFINITE`. |

## Exit Codes

| Exit Code | `check` / `analyze` / `kernel` | `verify` | `prove` |
|---:|---|---|---|
| `0` | No findings matching `--fail-on` (default `confirmed,definite`). **Not a proof of bug absence** — inspect `coverage.full`, `coverage.launches`, and `coverage.recording`. | All certificates verified. | Specification proved (with checked LRAT certificate). |
| `1` | At least one unsuppressed finding matching `--fail-on`. | Certificate refuted. | Specification refuted (counterexample emitted). |
| `2` | Usage or argument error (bad flag, missing/unreadable input, SIP-protected binary). Nothing ran. | Usage or argument error. | Usage or argument error (e.g. compile failure, conflicting flags). |
| `3` | Run not trustworthy as a whole (recorded program exited nonzero/crashed/timed out, interrupted, empty recording without `--allow-empty`, zero launches analysed, `--budget` exhausted, recording gaps/torn lines, or coverage below `--require-coverage`). | Cannot check certificate (limit or unsupported construct). | `unknown` or `partial` (e.g. solver timeout or `--only` subset). |
| `4` | Fatal tool failure (corrupt recording, missing/stale Lean binary, missing seal, or unexpected internal crash). | Fatal tool failure. | Fatal tool failure (missing `proveCheck` / CaDiCaL, timeout). |

**Precedence**: A fatal `ToolError` exits `4` immediately; otherwise exit `1` takes precedence over in-run `tool_failures` and exit `3` (a GPU bug may itself have crashed the recorded program).

## Per-Finding Trust Records (`details.trust` and `assumption_states`)

Every `CONFIRMED` or `DEFINITE` finding that passes `verdictcheck` carries `details.verdict = "lean"` and a `details.trust` object produced by `lean/AIRLean/Verdict/Trust.lean`:

```json
{
  "decider": "airlean-check",
  "theorems": [
    "AIRLean.Check.Replay.judgeRace_confirmed",
    "AIRLean.Check.Race.judge_confirmed",
    "AIRLean.Check.Relaxed.judge_relaxed"
  ],
  "assumptions": ["A-LLVM14", "A-APPLE-FLOAT", "A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"],
  "assumption_states": [
    {"id": "A-LLVM14", "triggered": true},
    {"id": "A-APPLE-FLOAT", "triggered": null},
    {"id": "A-MEM", "triggered": true},
    {"id": "A-REPLAY", "triggered": true},
    {"id": "A-RLX", "triggered": null},
    {"id": "A-SIMD", "triggered": null}
  ]
}
```

- `decider`: The Lean binary/checker that decided the verdict (`airlean-check`, `verdictcheck`, `hazardcheck`, `apicheck`, `symbcheck`, `fuzzcheck`, `overflowcheck`).
- `theorems`: Headline Lean theorems backing soundness of that rule/producer.
- `assumptions`: Deduplicated canonical assumption IDs from `Verdict/Assumptions.lean` (all 21 IDs are listed in [prove-and-assumptions.md](prove-and-assumptions.md#canonical-assumption-ids)).
- `assumption_states`: Tri-state runtime trigger status (`TriggerState` in `Verdict/Assumptions.lean`) for each cited assumption:
  - `true` (`triggered`): the rule or producer unconditionally relies on this assumption.
  - `false` (`notTriggered`): confirmed not exercised on this finding.
  - `null` (`unknown`): whether the assumption was exercised depends on kernel/trace behavior not determined from `(source, rule)` alone (for example `A-RLX`, `A-APPLE-FLOAT`, `A-SIMD`, or `A-OBE` on non-specific rules).
