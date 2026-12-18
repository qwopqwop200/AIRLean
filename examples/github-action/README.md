# GitHub Action PR-mode example

[airlean-pr.yml](airlean-pr.yml) is a drop-in workflow for a repository using
`qwopqwop200/AIRLean@v1`:

1. **On `push` to `main`**: installs the published `airlean` macOS arm64 wheel, runs
   `airlean check`, uploads SARIF 2.1.0 to GitHub Code Scanning, and saves the findings JSON
   as the branch baseline in `actions/cache`.
2. **On `pull_request` targeting `main`**: restores the latest `main` baseline, runs
   `airlean check --new-since baseline.json` (suppressing pre-existing findings), runs
   `airlean diff baseline.json airlean.json` into the step summary, uploads SARIF, and exits
   nonzero only on new or upgraded findings.

For standalone `.metal` shaders without a Python driver, replace `command:` with
`kernel-spec: examples/shader_project/launch_fixed.json`. The action also generates a standalone
HTML report (`airlean.html`) by default and supports `mode: pytest` / `mode: osv`,
`require-gpu`, and `fail-on-coverage-drop` (see [docs/usage.md](../../docs/usage.md#github-action)).

To pin by commit SHA instead of `@v1`, replace `qwopqwop200/AIRLean@v1` with
`qwopqwop200/AIRLean@<40-char-commit-sha>  # v1`.
