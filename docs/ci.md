# Running AIRLean in GitHub Actions

This page covers AIRLean's reusable composite GitHub Action for downstream repositories. For
AIRLean's own repository CI workflows (`.github/workflows/ci.yml` routing non-Metal PRs to
`ubuntu-latest` and code PRs to a single `macos-26` VM with a lightweight `Tests (py3.13)` status
gate, plus `.github/workflows/lean.yml` running `Lean proofs` on `ubuntu-latest` with
`lake build --quiet`, `::group::`, `$GITHUB_STEP_SUMMARY`, and in-runner parallelism), see
[developer.md](developer.md#pre-flight-and-ci).

AIRLean ships a composite GitHub Action in the repository root ([`action.yml`](../action.yml)) that
records any Apple Metal workload with `airlean record`, runs `airlean analyze` with SARIF 2.1.0 and
GitHub workflow annotations (`--format github`, plus `$GITHUB_STEP_SUMMARY`), uploads the SARIF
report to GitHub Code Scanning, and enforces your chosen `--fail-on` tier threshold.

## Minimal drop-in workflow

Run `airlean init --ci` to scaffold `.github/workflows/airlean.yml`, or add a step to any macOS job in `.github/workflows/metal-ci.yml`:

```yaml
- uses: qwopqwop200/AIRLean@v1
  with:
    command: pytest tests/metal
    fail-on: definite
    upload-sarif: "true"
```

### Complete workflow with Code Scanning permissions

When `upload-sarif` is `"true"` (the default), the job needs `security-events: write` so
`github/codeql-action/upload-sarif` can publish SARIF 2.1.0 alerts to the repository's **Security ->
Code scanning** tab (available on public repositories and private repositories with GitHub Advanced
Security):

```yaml
name: Metal GPU Checks

on:
  push:
    branches: [main]
  pull_request:

permissions:
  contents: read
  security-events: write

jobs:
  airlean:
    runs-on: macos-26
    steps:
      - uses: actions/checkout@v7
      - uses: actions/setup-python@v5
        with:
          python-version: "3.12"
      - run: pip install -e ".[test]" mlx
      - id: airlean
        uses: qwopqwop200/AIRLean@v1
        with:
          command: pytest tests/metal
          fail-on: definite
          upload-sarif: "true"
```

### Examples for MLX, llama.cpp, and Swift/ObjC Metal projects

- **MLX / PyTorch MPS tests**:
  ```yaml
  - uses: qwopqwop200/AIRLean@v1
    with:
      command: .venv/bin/pytest tests/metal
      fail-on: confirmed,definite
      extra-args: --quick
  ```
- **llama.cpp / C++ Metal binaries**:
  ```yaml
  - uses: qwopqwop200/AIRLean@v1
    with:
      command: ./build/bin/test-backend-ops test -b MTL0
      fail-on: definite
      extra-args: --sem-time-limit 30
  ```
- **Swift / Objective-C Metal apps or test binaries** (build first and pass the compiled binary, not
  SIP-protected `/usr/bin/swift`; see [custom-kernels.md](custom-kernels.md#native-project-recipes)):
  ```yaml
  - run: swift build -c release
  - uses: qwopqwop200/AIRLean@v1
    with:
      command: .build/release/my-metal-tests
      fail-on: definite
  ```

## Inputs

| Input | Default | Description |
|---|---|---|
| `command` | *(required)* | Command to record under `airlean record` (parsed with Python `shlex.split`, never shell `eval`). Must use a non-system Python or compiled binary — macOS SIP strips `DYLD_INSERT_LIBRARIES` from `/usr/bin/python3`. |
| `fail-on` | `definite` | Comma-separated finding tiers passed to `airlean analyze --fail-on` (`confirmed`, `definite`, `suspect`, e.g. `confirmed,definite`), or `none` to upload SARIF and annotations without failing the workflow on findings. |
| `upload-sarif` | `"true"` | Upload the generated SARIF 2.1.0 file via `github/codeql-action/upload-sarif`. Set `"false"` if the repository does not use Code Scanning or lacks `security-events: write`. |
| `python-version` | `"3.12"` | Non-system Python version provisioned via `uv` for AIRLean's isolated virtual environment. |
| `extra-args` | `""` | Extra flags forwarded to `airlean analyze` (parsed with `shlex.split`, e.g. `--quick --symbolic --allow-empty --suppress .airlean-suppress.toml`). If `--allow-empty` is present, it is also forwarded to `airlean record`. |
| `airlean-version` | `""` | Package specifier to install (`""` installs `airlean`; pass a PyPI version such as `1.1.0`, a requirement such as `airlean==1.1.0`, or a local path such as `.`; for a local source checkout you must also provide prebuilt Lean binaries or run `airlean setup --lean`). |
| `sarif-category` | `airlean` | Category passed to `github/codeql-action/upload-sarif` (set distinct categories when running multiple AIRLean jobs in a matrix). |
| `working-directory` | `"."` | Directory in which `airlean record` and `airlean analyze` execute. |
| `no-gpu` | `auto` | Controls Stage A GPU validation replay: `auto` probes `airlean doctor --json` and disables Stage A (`AIRLEAN_NO_GPU=1 --no-gpu`) when no Apple GPU is present; `true` always disables Stage A; `false` keeps Stage A enabled. |

## Outputs

| Output | Description |
|---|---|
| `sarif-file` | Path to the generated SARIF 2.1.0 report (empty if analysis did not produce one). |
| `findings-file` | Path to the generated schema-v1 JSON findings document ([usage.md#output-formats](usage.md#output-formats)). |
| `exit-code` | Effective exit code (`0` clean or `fail-on: none` on findings, `1` findings at `fail-on` tiers, `2` usage error, `3` untrustworthy run, `4` tool error; see [usage.md#exit-codes](usage.md#exit-codes)). |
| `definite-count` | Number of unsuppressed `DEFINITE` findings. |
| `confirmed-count` | Number of unsuppressed `CONFIRMED` findings. |
| `suspect-count` | Number of unsuppressed `SUSPECT` findings. |

## `fail-on` tiers and exit codes

AIRLean separates findings into three tiers ([findings.md#tiers](findings.md#tiers)):

- **`confirmed`**: directly observed on an Apple Silicon GPU (Stage A validation/replay) and accepted
  by Lean.
- **`definite`**: proved by a Lean 4 decider (Stage B evaluator / Stage C symbolic / inter-dispatch
  checker) on exact or input-independent inputs.
- **`suspect`**: lead whose preconditions for `CONFIRMED` or `DEFINITE` were not met (for example,
  inexact snapshots or preview checkers).

| `fail-on` value | CLI flag passed to `airlean analyze` | Workflow fails on |
|---|---|---|
| `definite` *(default)* | `--fail-on definite` | `DEFINITE` findings (and tool/usage/untrusted errors) |
| `confirmed` | `--fail-on confirmed` | `CONFIRMED` findings (requires an Apple Silicon GPU runner) |
| `confirmed,definite` | `--fail-on confirmed,definite` | `CONFIRMED` or `DEFINITE` findings |
| `confirmed,definite,suspect` | `--fail-on confirmed,definite,suspect` | Any unsuppressed finding tier |
| `none` | *(omitted; workflow exit `1` mapped to `0`; JSON/SARIF still records raw `exit_code: 1`)* | Usage (`2`), untrustworthy run (`3`), or tool (`4`) errors only — SARIF and annotations are still uploaded |

SARIF upload always runs before exit-code enforcement (`if: always()`), so findings still appear in
GitHub Code Scanning and PR annotations even when the workflow fails on `fail-on`.

## Hosted macOS runners vs. self-hosted Apple Silicon runners

- **GitHub-hosted macOS runners (`macos-26`)**: Building the Metal 4 recorder requires Xcode 26+
  (`macos-26`). GitHub-hosted macOS VMs expose a paravirtual Metal device rather than a physical
  Apple GPU. With `no-gpu: auto` (the default), the action checks `airlean doctor --json`, sets
  `AIRLEAN_NO_GPU=1`, and passes `--no-gpu` to `airlean analyze`. This runs **Stage B** (Lean 4 AIR
  evaluator), inter-dispatch ordering checks, and optional **Stage C** (`extra-args: --symbolic`)
  without Stage A GPU validation replay. The coverage block reports `GPU validation: not run`, and
  `DEFINITE` findings are reported as usual.
- **Self-hosted Apple Silicon runners (M1–M6 Macs)**: When a physical Apple GPU is available,
  `no-gpu: auto` (or `no-gpu: false`) runs full **Stage A + Stage B** plus the default budgeted
  **Stage D** sample (and optional **Stage C** / full **Stage D** via `extra-args`), enabling Metal
  shader validation, per-run canaries, and `CONFIRMED` findings. See
  [compat.md](compat.md#chips-and-macos) for tested macOS builds and hardware profiles.
  - **Security note**: Never attach a self-hosted Mac runner to untrusted `pull_request` or
    `pull_request_target` workflows from public forks; restrict self-hosted GPU runners to trusted
    branches or manual dispatch.

## Suppressions and configuration

`airlean analyze` automatically discovers `.airlean.toml` / `airlean.toml` / `[tool.airlean]` in
`pyproject.toml` starting from `working-directory` and walking upward to the filesystem root
([usage.md#in-ci](usage.md#in-ci)). `.airlean-suppress.toml` is auto-discovered only in
`working-directory` (otherwise pass `--suppress PATH` via `extra-args`). Suppressed findings remain visible in
SARIF and JSON outputs
with their suppression reason, but are excluded from `definite-count`, `confirmed-count`,
`suspect-count`, and the `fail-on` exit status.
