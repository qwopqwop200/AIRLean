# GitHub Action PR-mode example

[airlean-pr.yml](airlean-pr.yml) is a drop-in workflow for a repository using
`qwopqwop200/AIRLean@v1`:

1. **On `push` to `main`**: installs the published `airlean` macOS arm64 wheel on a free
   GitHub-hosted `macos-latest` runner, runs offline Lean stage B verification via
   `mode: kernel` (`kernel-spec:`), writes SARIF 2.1.0 and a standalone HTML report, and saves
   the findings JSON as the branch baseline in `actions/cache`.
2. **On `pull_request` targeting `main`**: restores the latest `main` baseline, runs
   `airlean kernel` against it, runs `airlean diff baseline.json airlean.json` into the step
   summary, and exits nonzero only on new or upgraded findings.

Free GitHub-hosted `macos-latest` runners expose a paravirtual Metal device rather than an Apple
GPU, so `action.yml` automatically degrades to `--no-gpu` (full Metal GPU recording and Stage A
replay run locally on an Apple Silicon Mac). To upload SARIF to GitHub Code Scanning, set
`upload-sarif: "true"` and grant `security-events: write` (free on public repositories; private
repositories require GitHub Code Security / GHAS). The action also supports `mode: check`,
`mode: pytest`, `mode: osv` (runs on free `ubuntu-latest`), and `fail-on-coverage-drop` (see
[docs/usage.md](../../docs/usage.md#github-action)).

To pin by commit SHA instead of `@v1`, replace `qwopqwop200/AIRLean@v1` with
`qwopqwop200/AIRLean@<40-char-commit-sha>  # v1`.
