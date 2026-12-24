---
name: airlean
description: Run AIRLean to record, analyze, explain, verify, and report bugs in Apple Metal GPU compute kernels, graphics render pipelines, ray-tracing dispatches, and standalone .metal shaders (MLX, PyTorch MPS, llama.cpp/ggml, or custom Metal), designed to avoid false positives using Lean 4 deciders and witness replay.
---

# AIRLean Agent Skill

Use AIRLean whenever checking Apple Metal compute kernels, graphics render draws, ray-tracing dispatches, or GPU-accelerated programs (MLX, PyTorch MPS, llama.cpp/ggml, standalone `.metal` files) for memory safety bugs, data races (including fences and ordered atomics), barrier divergence, out-of-bounds accesses, uninitialized reads, 32-bit address overflows (via standalone `python -m airlean.checks.overflow`), or Metal API misuse (preview-gated; pass `--preview` to report above `SUSPECT`).

## Prerequisites Check

Always verify the environment first:

```bash
airlean doctor
```

If Lean binaries are missing or stale (exit `4`), build them:

```bash
airlean setup --lean
```

Requires an Apple Silicon Mac running macOS 15+ with Xcode, Metal toolchain, a non-system Python (`/usr/bin/python3` is SIP-protected and cannot be recorded with `DYLD_INSERT_LIBRARIES`), and `elan` for source checkouts (wheel installs bundle `airlean-bin` built from ~213k lines across 296 `.lean` files, `0` `partial def` declarations under `lean/AIRLean/`, and `1,043` listed theorems / `63,193` library constants audited by `lean/AxiomAudit.lean` with standard 3 axioms only). Hardware-measured rules are validated via declarative profiles in `airlean/hw/profiles/` ([docs/compat.md](../../docs/compat.md#tested-hardware-profiles)); only findings resting on unverified `MEASURED` hardware evidence (rules, sources, or measurement tags) on untested chips/OS builds — or unsupported by a partial profile — are capped at `SUSPECT` by `hwGate` (specification-only rules keep `DEFINITE`/`CONFIRMED`).

## Standard Workflow

1. **One-shot check** (record + analyze; `.py` scripts automatically use the active non-SIP Python interpreter, or pass `-- .venv/bin/python ...` to choose another; recordings with findings are kept automatically, while `--keep` is only needed to retain clean recordings):
   ```bash
   airlean check --json findings.json your_script.py
   ```
   Or split recording and analysis to re-run analysis without re-executing the workload:
   ```bash
   airlean record out/run.jsonl your_script.py
   airlean analyze out/run.jsonl --json out/findings.json --witness out/certs/
   ```

2. **Check a standalone Metal kernel** (or pass `--spec LAUNCH.json`, `--watch` to re-check on edits, or `--list-kernels` to list kernels):
   ```bash
   airlean kernel path/to/kernel.metal --kernel my_kernel --grid 1024 --threadgroup 256 --buf out=1024:float32
   ```

3. **Explain a finding with minimal causal slice**:
   ```bash
   airlean explain out/run.jsonl --seq <SEQ> --causal-slice --json -
   ```
   Add `--patch` to check whether an advisory AIR patch eliminates the finding in Stage B.

4. **Independently verify witness certificates in Lean** (`--witness DIR` writes certificates for `DEFINITE` findings and `CONFIRMED` findings promoted from `DEFINITE`, for certifiable sources such as `launch` or stage-B findings with a witness thread; `verify` exits `0` verified, `1` refuted, `3` cannot check, `2`/`4` usage/tool error):
   ```bash
   airlean verify out/certs/*.json
   ```

5. **Generate and fact-check reports in HTML, Markdown, SARIF, JUnit, GitHub, Xcode diagnostics, or suppression TOML** (plus optional `--diagnostics` / `--perf` sections):
   ```bash
   airlean report out/findings.json --format html:out/report.html --format markdown:out/report.md --format xcode
   ```
   When composing prose summaries or Markdown reports for users, validate them against the authoritative `findings.json` using `airlean.report.lint_report.compose_checked_markdown(doc)` / `check_report(report_text, doc)` so tier counts, exit codes, coverage ratios, kernel names, assumption IDs, and `untested_hardware` caveats match Lean ground truth.

6. **Additional commands**:
   - `airlean init [--ci] [--force] [--dir DIR]` — detect project type and generate `.airlean.toml` (plus optional `.github/workflows/airlean.yml` with `--ci`).
   - `airlean verify-opt BASELINE.metal CANDIDATE.metal --kernel NAME --grid G --threadgroup TG --buf ... [--mode strict|fast] [--equiv-tier bit-exact|ideal-real] [--extra-shape G2/TG2] [--json -]` — Lean-decided acceptance gate for AI kernel auto-optimization loops (Tier 0 compile + Lean static lint, Tier 1 Stage B safety/UB check, Tier 2 concrete differential check, Tier 3 auto-spec Lean formal equivalence proof, decided by `verdictcheck` `opt_gate`; exit `0` accept, `1` reject, `3` unverified).
   - `airlean mcp` — read-only stdio JSON-RPC 2.0 MCP server exposing `doctor`, `kernel`, `analyze`, `explain`, `verify`, `prove`, `prove_equiv`, `capture_spec`, `check_report`, and `verify_opt` for MCP-compatible agents ([API & MCP docs](../../docs/api.md#mcp-stdio-server-airlean-mcp)).
   - `airlean perf out/run.jsonl [--no-gpu]` and `airlean perf diff OLD.perf.jsonl NEW.perf.jsonl [--json [FILE]]` — non-tiered GPU timing, dead/no-op writes, SIMD access patterns, pipeline occupancy (`perf-occupancy`), and SIMD lane utilization (`perf-simd-util`).
   - `airlean prove FILE.metal SPEC`, `airlean nan-origin`, `airlean diff`, `airlean diagnose`, `airlean export`, `airlean rec`, `airlean osv`, `airlean stream`, `airlean merge`, `airlean env`, plus the composite GitHub Action (`action.yml`).

## Self-Contained Skill References

Consult these concise local references first (no external repo traversal required):

- [Verdict tiers, exit codes, and trust records](references/verdict-tiers.md) — `CONFIRMED`/`DEFINITE`/`SUSPECT` semantics, Zero-FP rule, SUSPECT-by-design table, exit codes (`0`–`4`), `hwGate`, and `details.trust` / `assumption_states`.
- [CLI commands, schemas, StopReasons, and telemetry](references/cli-and-schemas.md) — core commands, `airlean-error-v1`, `kernel-spec-v1.json` (`LAUNCH.json` + MSL struct `fields`), `prove-v1.json`, 20 canonical `StopReasons`, 5-stage `checks` matrix, and `telemetry`.
- [Prove mode, SpecBuilder, and canonical assumptions](references/prove-and-assumptions.md) — `.spec` language (`property`, `prod`, `min_over`, `max_over`, `fmax_nan`, `signbit`, `bitcast`), `--equiv` / `--uncompared`, `SpecBuilder.from_dispatch` / `from_reference`, `ideal_real` vs `bit-exact` separation, and all 21 canonical assumption IDs.

## Interpreting Tiers & Exit Codes

- `CONFIRMED` (GPU-observed under the producer's Lean-checked rule) / `DEFINITE` (undefined behavior on the recorded launch's real inputs, decided by Lean 4): exit `1` by default (controlled by `--fail-on`, default `confirmed,definite`). Investigate the root cause; if a finding looks like a false positive, generate a redacted bundle with `airlean report-fp` rather than guessing, or use `--suppress` / `.airlean-suppress.toml` for accepted findings.
- `SUSPECT` (hidden by default; pass `--all` to display; exit `0` by itself): advisory leads only; investigate before modifying code. Exit `0` is not a proof of absence of bugs — check coverage (`--require-coverage`).
- Exit `2`: Usage or argument error (bad flag, missing interpreter for non-`.py` scripts, missing/unreadable `.py` script, SIP-protected binary, missing recording).
- Exit `3`: Run not trustworthy as a whole (recorded program exited nonzero/crashed/timed out, interrupted, empty recording without `--allow-empty`, zero launches analysed, `--budget` exhausted, recording gaps/missing exits/torn lines, or coverage below `--require-coverage`). Inspect `coverage.full`, `coverage.launches`, and `coverage.recording` in `--json` output before trusting an exit `0` run.
- Exit `4`: Fatal tool failure (corrupt recording, missing/stale Lean binary, or unrecoverable tool error). Precedence: fatal `ToolError` exits `4` immediately; otherwise exit `1` takes precedence over in-run `tool_failures` and exit `3`. (For `airlean verify`, refutation exits `1` and `cannot check` exits `3`; for `airlean prove`, refutation exits `1` and `unknown`/`partial` exit `3`.)

## Key Rules for Agents

- Never bypass or re-implement a Lean tier decision in Python.
- Never overstate `SUSPECT` leads as `CONFIRMED`/`DEFINITE` or omit `untested_hardware` caveats; verify prose summaries with `airlean.report.lint_report.check_report`.
- Never commit files under `out/`, `corpus/`, or machine-local paths.
- For deep details, consult:
  - [Usage guide](../../docs/usage.md) & [2-minute walkthrough](../../docs/usage.md#2-minute-walkthrough)
  - [Custom kernels](../../docs/custom-kernels.md)
  - [Findings and tiers](../../docs/findings.md)
  - [Architecture](../../docs/architecture.md)
  - [Lean proofs and deciders](../../docs/lean.md)
  - [Specialized analyses](../../docs/analyses.md)
  - [Compatibility & hardware profiles](../../docs/compat.md)
  - [CI GitHub Action](../../docs/ci.md) & [Xcode integration](../../docs/xcode.md)
  - [Changelog](../../CHANGELOG.md) & [Upstream bugs](../../BUGS.md)
