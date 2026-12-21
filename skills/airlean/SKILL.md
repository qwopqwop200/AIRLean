---
name: airlean
description: Run AIRLean to record, analyze, explain, verify, and report bugs in Apple Metal GPU compute kernels (MLX, PyTorch MPS, llama.cpp/ggml, or standalone .metal shaders), designed to avoid false positives using Lean 4 deciders and witness replay.
---

# AIRLean Agent Skill

Use AIRLean whenever checking Apple Metal compute kernels or GPU-accelerated programs (MLX, PyTorch MPS, llama.cpp/ggml, standalone `.metal` files) for memory safety bugs, data races, barrier divergence, out-of-bounds accesses, uninitialized reads, 32-bit address overflows (via standalone `python -m airlean.checks.overflow`), or Metal API misuse (preview-gated; pass `--preview` to report above `SUSPECT`).

## Prerequisites Check

Always verify the environment first:

```bash
airlean doctor
```

If Lean binaries are missing or stale (exit `4`), build them:

```bash
airlean setup --lean
```

Requires an Apple Silicon Mac running macOS 15+ with Xcode, Metal toolchain, a non-system Python (`/usr/bin/python3` is SIP-protected and cannot be recorded with `DYLD_INSERT_LIBRARIES`), and `elan` for source checkouts. Hardware-measured rules are currently validated on Apple M4 Pro / macOS 27.2 (26B123); other builds cap measured rules at `SUSPECT`.

## Standard Workflow

1. **One-shot check** (record + analyze; pass `--keep` if following up with `airlean explain`):
   ```bash
   airlean check --json findings.json -- .venv/bin/python your_script.py
   ```
   Or split recording and analysis to re-run analysis without re-executing the workload:
   ```bash
   airlean record out/run.jsonl -- .venv/bin/python your_script.py
   airlean analyze out/run.jsonl --json out/findings.json --witness out/certs/
   ```

2. **Check a standalone Metal kernel** (or pass `--spec LAUNCH.json`, or `--list-kernels` to list kernels):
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

5. **Generate an offline HTML report (with an inline SVG dispatch timeline when timeline/dispatch or finding data is present) or Markdown report**:
   ```bash
   airlean report out/findings.json --format html:out/report.html --format markdown:out/report.md
   ```

## Interpreting Tiers & Exit Codes

- `CONFIRMED` (GPU-observed under the producer's Lean-checked rule) / `DEFINITE` (undefined behavior on the recorded launch's real inputs, decided by Lean 4): exit `1` by default (controlled by `--fail-on`, default `confirmed,definite`). Investigate the root cause; if a finding looks like a false positive, generate a redacted bundle with `airlean report-fp` rather than guessing, or use `--suppress` / `.airlean-suppress.toml` for accepted findings.
- `SUSPECT` (hidden by default; pass `--all` to display; exit `0` by itself): advisory leads only; investigate before modifying code. Exit `0` is not a proof of absence of bugs — check coverage (`--require-coverage`).
- Exit `2`: Usage or argument error (bad flag, missing interpreter, SIP-protected binary, missing recording).
- Exit `3`: Run not trustworthy as a whole (recorded program exited nonzero/crashed/timed out, interrupted, empty recording without `--allow-empty`, zero launches analysed, `--budget` exhausted, recording gaps/missing exits/torn lines, or coverage below `--require-coverage`). Inspect `coverage.full`, `coverage.launches`, and `coverage.recording` in `--json` output before trusting an exit `0` run.
- Exit `4`: Fatal tool failure (corrupt recording, missing/stale Lean binary, or unrecoverable tool error). Precedence: fatal `ToolError` exits `4` immediately; otherwise exit `1` takes precedence over in-run `tool_failures` and exit `3`. (For `airlean verify`, refutation exits `1` and `cannot check` exits `3`.)

## Key Rules for Agents

- Never bypass or re-implement a Lean tier decision in Python.
- Never commit files under `out/`, `corpus/`, or machine-local paths.
- For deep details, consult:
  - [Usage guide](../../docs/usage.md)
  - [Findings and tiers](../../docs/findings.md)
  - [Architecture](../../docs/architecture.md)
  - [Lean proofs and deciders](../../docs/lean.md)
  - [Specialized analyses](../../docs/analyses.md)
  - [Upstream bugs](../../BUGS.md)
