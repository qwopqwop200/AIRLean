# Tutorial: From finding to upstream bug report

This walkthrough takes a real finding from initial detection (`airlean check`) through
explanation, formal certificate verification, standalone repro export, and an upstream-ready
bug report.

## 1. Run `airlean check` and keep the recording + JSON

Run the bundled buggy MLX example (`examples/mlx_oob.py`), keeping the recording, witness
certificates, and findings JSON:

```bash
airlean check \
  --out out/recordings/tutorial.jsonl --keep \
  --witness out/results/tutorial-certs \
  --json out/results/tutorial.json \
  -- .venv/bin/python examples/mlx_oob.py
```

`check` exits `1` and prints two `oob-read` findings, each with its own 16-hex fingerprint
(`id <FP>`) and a suggested `next:` command: a `[CONFIRMED]` stage A GPU validation finding and a
`[DEFINITE]` stage B Lean evaluator finding. Copy `<FP>` from the **`[DEFINITE]`** finding (whose
`next:` line suggests `airlean explain`) — `airlean explain` steps through stage B witness threads.

## 2. Inspect the witness thread and advisory patch

Step through the failing thread's AIR instructions and test an advisory bounds-check patch:

```bash
airlean explain out/recordings/tutorial.jsonl --fingerprint <FP> --patch
```

Check that:
- the out-of-bounds offset and buffer length match the source indexing expression, and
- the finding is not caused by an invalid caller contract (see [findings.md](findings.md)).

## 3. Independently verify the Lean witness certificate

Re-check the saved certificate with `airlean verify` (uses Lean's `airlean-check` without
re-running the stage B finder `leaneval`):

```bash
airlean verify out/results/tutorial-certs/*.json
```

Exit `0` (`verified`) confirms the witness thread triggers the violation under the formal AIR
semantics.

## 4. Export a minimal standalone repro bundle

Generate a self-contained, redacted repro folder that runs with Python + PyObjC alone (no
AIRLean required):

```bash
airlean export out/recordings/tutorial.jsonl --fingerprint <FP> --out out/results/tutorial-bundle
.venv/bin/python out/results/tutorial-bundle/run.py
```

`export` automatically zeroes buffers not needed for the symptom, shrinks the grid, and
re-verifies the symptom on the minimised bundle (`run.py` exits `1`).

If you also want to share the full recording safely with maintainers, pack and redact it:

```bash
airlean rec pack out/recordings/tutorial.jsonl --out out/results/tutorial.pack.tar.gz --redact-weights
```

## 5. Generate a shareable report and verify the fix with `airlean diff`

Create an offline single-file HTML report from the saved JSON:

```bash
airlean report out/results/tutorial.json --format html:out/results/tutorial.html
```

After fixing the kernel (compare with `examples/mlx_oob_fixed.py`), record a second JSON and
diff the two versions:

```bash
airlean check --json out/results/tutorial-fixed.json -- .venv/bin/python examples/mlx_oob_fixed.py
airlean diff out/results/tutorial.json out/results/tutorial-fixed.json
```

`airlean diff` exits `0` and lists both `oob-read` findings under `resolved findings`.

## 6. Upstream report checklist

Before opening an upstream issue or PR (see [findings.md](findings.md#confirming-a-new-finding)):

1. Reproduce on the latest upstream release or `main` commit in a fresh process.
2. Provide the smallest standalone repro (user-level script or exported `run.py` bundle).
3. Include exact versions (`environment` block from `tutorial.json`: chip, macOS build,
   Metal toolchain, library version) and observed vs expected output.
4. Keep the issue factual and concise: what fails, minimal repro, exact environment, and
   root-cause line.
