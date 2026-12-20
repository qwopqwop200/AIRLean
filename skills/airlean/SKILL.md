---
name: airlean
description: Run AIRLean to record, analyze, explain, verify, and report bugs in Apple Metal GPU compute kernels (MLX, PyTorch MPS, llama.cpp/ggml, or standalone .metal shaders) with Lean 4 formal confirmation and zero false positives.
---

# AIRLean Agent Skill

Use AIRLean whenever checking Apple Metal compute kernels or GPU-accelerated programs (MLX, PyTorch MPS, llama.cpp/ggml, standalone `.metal` files) for memory safety bugs, data races, barrier divergence, out-of-bounds accesses, uninitialized reads, 32-bit index overflows, or Metal API misuse.

## Prerequisites Check

Always verify the environment first:

```bash
airlean doctor
```

If Lean binaries are missing or stale (exit `4`), build them:

```bash
airlean setup --lean
```

Requires Apple Silicon macOS with Xcode, Metal toolchain, and a non-system Python (`/usr/bin/python3` is SIP-protected and cannot be recorded with `DYLD_INSERT_LIBRARIES`).

## Standard Workflow

1. **One-shot check** (record + analyze):
   ```bash
   airlean check --json findings.json -- python your_script.py
   ```
   Or split recording and analysis to re-run analysis without re-executing the workload:
   ```bash
   airlean record -o out/run.jsonl -- python your_script.py
   airlean analyze out/run.jsonl --json out/findings.json --witness out/certs/
   ```

2. **Check a standalone Metal kernel**:
   ```bash
   airlean kernel path/to/kernel.metal --kernel my_kernel
   ```

3. **Explain a finding with minimal causal slice**:
   ```bash
   airlean explain out/run.jsonl --seq <SEQ> --causal-slice --json -
   ```
   Add `--patch` to check whether an advisory AIR patch eliminates the finding in Stage B.

4. **Independently verify witness certificates in Lean**:
   ```bash
   airlean verify out/certs/*.json
   ```

5. **Generate an offline HTML + SVG timeline or Markdown report**:
   ```bash
   airlean report out/findings.json --format html:out/report.html --format markdown:out/report.md
   ```

## Interpreting Tiers & Exit Codes

- `CONFIRMED` / `DEFINITE` (exit `1`): Real bugs confirmed by GPU replay or Lean 4 deciders. Fix the root cause — never silence or ignore them.
- `SUSPECT` (exit `0`): Advisory leads only; investigate before modifying code.
- Exit `3`: Recording incomplete (missing dispatches, events gaps, torn lines, or coverage threshold not met). Inspect `coverage.recording` in `--json` output before trusting a clean run.
- Exit `4`: Tool failure (corrupt recording, missing/stale Lean binary, or Lean refutation).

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
