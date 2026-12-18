# Self-hosted Apple Silicon runners

GitHub's hosted macOS runners expose a paravirtual Metal device, not an Apple GPU.
To run stage A GPU replay, Metal shader validation, and `scripts/gpu_gate.sh` in CI, use a
self-hosted Apple Silicon Mac with `.github/workflows/gpu-gate-selfhosted.yml`.

## Security policy: a recording is a program

Treat both the checked workload and any `.jsonl` recording as **untrusted executable code**:

- `airlean check` / `airlean record` runs the target command natively on the host with
  `DYLD_INSERT_LIBRARIES`.
- `airlean analyze` without `--untrusted` replays compiled Metal compute shaders on the host
  GPU and resolves metallib paths on disk (even `--untrusted` disables GPU replay and
  out-of-directory paths, but never assume a runner account can safely touch sensitive host data).
- A buggy or malicious Metal compute shader can trigger GPU timeouts, watchdog resets, or
  driver-level bugs on the host machine.

### Fork pull request rule

**Never attach a self-hosted runner to `pull_request` or `pull_request_target` on a public
repository.** Any external user could open a fork PR that runs arbitrary host code, steals
credentials, or leaves persistent software on the Mac.

In AIRLean, `.github/workflows/gpu-gate-selfhosted.yml` enforces three layers of protection:

1. **Triggers**: only `push` to `main` and manual `workflow_dispatch` (never `pull_request`
   or `pull_request_target`).
2. **Opt-in gate variable**: `push` runs only when the repository variable
   `ENABLE_SELFHOSTED_GPU_GATE` is set to `true` so repositories without an online runner do
   not queue stalled jobs.
3. **Minimal token scope**: `permissions: contents: read` and `actions/checkout` with
   `persist-credentials: false`.

If you need GPU checks on an external PR, a maintainer must review the diff first, push it to
a trusted branch (or merge to a staging branch), and trigger `workflow_dispatch`.

## Runner hardening checklist

Before registering an Apple Silicon Mac as a GitHub Actions runner:

1. **Dedicated non-admin macOS user**: create a standard (non-admin) account solely for the
   runner, with no personal Apple ID, SSH keys, Keychain secrets, or browser sessions.
2. **Ephemeral or wiped workspace**: prefer `--ephemeral` runners (re-imaged or reset after
   each job) or run `airlean clean --recordings --results --yes` after every job.
3. **Network egress**: restrict outbound access to GitHub, PyPI/uv, and elan mirrors if the
   runner sits inside a private network.
4. **No secret environment variables**: do not inject publishing tokens, cloud credentials,
   or signing identities into GPU-gate jobs.
5. **Thermal and watchdog stability**: disable sleep (`pmset`) on AC power and keep macOS +
   Xcode Metal toolchain updated (`xcodebuild -downloadComponent MetalToolchain`).

## Setup

1. Install Xcode, the Metal toolchain (`xcrun -sdk macosx metal --version`), `uv`, and
   [elan](https://github.com/leanprover/elan) (`brew install elan-init`) on the runner account.
2. Register the GitHub Actions runner with labels:
   ```
   self-hosted, macOS, ARM64, apple-gpu
   ```
3. Bootstrap a local test checkout and verify the machine before enabling CI:
   ```bash
   uv venv --python 3.12 .venv
   uv pip install --python .venv/bin/python -e ".[test]" mlx torch
   .venv/bin/airlean setup --lean
   .venv/bin/airlean doctor --probes
   .venv/bin/python -m pytest -m gpu
   ```
   To run the full `scripts/gpu_gate.sh` (all non-optional cases in `airlean/bench.py`), also
   provision the benchmark venvs listed in `scripts/venvs/*.txt` under `out/venvs/` (or
   `$AIRLEAN_VENVS`); without them, pass a case subset (e.g. `scripts/gpu_gate.sh B-mlx4772`, or
   set `inputs.cases` when dispatching the workflow), since `gpu_gate.py` treats missing
   interpreters as exit `4`:
   ```bash
   scripts/gpu_gate.sh
   ```
4. In GitHub repository settings (**Settings → Secrets and variables → Actions → Variables**),
   set `ENABLE_SELFHOSTED_GPU_GATE=true` to run the GPU gate automatically on pushes to `main`
   (or leave it unset and trigger **GPU Gate (self-hosted Apple Silicon)** manually via
   `workflow_dispatch`).

For unattended local runs without registering a GitHub runner, see [scheduled.md](scheduled.md).
