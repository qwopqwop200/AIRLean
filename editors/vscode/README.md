# AIRLean for VS Code & Cursor

Inline diagnostics, entry-point CodeLens, Lean 4 witness hover cards, and advisory Quick Fixes for Apple Metal (`.metal`) shaders using [AIRLean](../../README.md).

## Features

- **Inline Diagnostics**: Loads AIRLean JSON (`findings.json` conforming to [findings-v1.json](../../docs/schema/findings-v1.json)) and SARIF 2.1.0 (`*.sarif`, `*.sarif.json`) reports and maps `DEFINITE` / `CONFIRMED` findings to editor errors and `SUSPECT` findings to warnings.
- **Auto-Watch**: Once activated (by opening a `.metal` file, opening a workspace containing `**/*.metal`, or running an `AIRLean:` command), watches `findings.json`, `*.sarif`, and `*.sarif.json` files in your workspace so diagnostics refresh automatically whenever you re-run `airlean check`, `airlean analyze`, or `airlean kernel` with `--json <file>` or `--format sarif:<file>`.
- **Metal Entry-Point CodeLens**: Places a `Check with AIRLean` action above every `kernel`, `vertex`, `fragment`, `mesh`, and `object` function in `.metal` files.
- **Witness Hover Cards**: Hovering over a diagnostic shows the finding tier, bug kind, CWE, witness threadgroup and lane/thread coordinates, partner thread (for races), memory address/offset, AIR line, and Lean verification status.
- **Advisory Quick Fixes**: Offers Quick Fix code actions to apply structured/unified-diff fixes cleanly, or (when a finding carries a recording path and fingerprint or sequence number) invoke `airlean explain --patch` to inspect Lean Stage B-verified advisory AIR patches.

## Requirements

- macOS on Apple silicon with Xcode / Metal toolchain and `airlean` installed (see the [AIRLean setup guide](../../docs/usage.md)).
- VS Code `^1.85.0` or Cursor.

## Installation

### Run from Source (Extension Development Host)

```bash
cd editors/vscode
npm install
npm run compile
```

Launch an Extension Development Host with AIRLean active directly from `editors/vscode`:

```bash
code --extensionDevelopmentPath="$(pwd)"
```

(Or create a `.vscode/launch.json` `extensionHost` configuration pointing at `${workspaceFolder}` to launch with `F5`.)

### Package & Install a Local `.vsix`

Build a self-contained `.vsix` under `dist/` (ignored by git) and install it into VS Code or Cursor:

```bash
cd editors/vscode
npm install
npm run package:check                                  # preview files included in the .vsix
npm run package                                        # builds dist/airlean-0.1.0.vsix
code --install-extension dist/airlean-0.1.0.vsix       # VS Code
# or:
cursor --install-extension dist/airlean-0.1.0.vsix     # Cursor
```

## Commands

| Command | Title | Description |
|---|---|---|
| `airlean.checkKernel` | **AIRLean: Check Kernel** | Run `airlean kernel` on a specific Metal entry point (invoked by CodeLens or Command Palette). |
| `airlean.checkFile` | **AIRLean: Check Current File** | Run `airlean kernel` across all Metal entry points in the active `.metal` file. |
| `airlean.loadFindings` | **AIRLean: Load Findings / SARIF** | Open and load an AIRLean `findings.json`, `*.sarif`, or `*.sarif.json` report into the Problems panel. |
| `airlean.applyPatch` | **AIRLean: Apply Suggested Fix** | Apply a structured/unified-diff fix, or display a Stage B-verified advisory AIR patch via `airlean explain --patch` when recording metadata is present. |

## Settings

| Setting | Default | Description |
|---|---|---|
| `airlean.executablePath` | `"airlean"` | Path to the `airlean` CLI executable (for example `.venv/bin/airlean`). |
| `airlean.findingsPaths` | `["**/findings.json", "**/*.sarif", "**/*.sarif.json"]` | Workspace glob patterns watched for AIRLean findings and SARIF reports. |
| `airlean.autoWatch` | `true` | Automatically watch `airlean.findingsPaths` and reload diagnostics on change. |
| `airlean.extraArgs` | `[]` | Extra CLI arguments forwarded to `airlean kernel` (such as `--spec`, `--buf`, `-I`, or `-D`). |
| `airlean.defaultGrid` | `"64"` | Default `--grid` dimensions when checking a kernel without a launch spec. |
| `airlean.defaultThreadgroup` | `"32"` | Default `--threadgroup` dimensions when checking a kernel without a launch spec. |

> **Tip:** Place a `<name>.airlean.json` launch spec beside `<name>.metal` (matching `airlean kernel --spec`) so one-click CodeLens checks use your exact grid, threadgroup, and buffer definitions automatically.

## Development & Tests

```bash
cd editors/vscode
npm install
npm test
```

See [docs/findings.md](../../docs/findings.md) for tier semantics (`CONFIRMED`, `DEFINITE`, `SUSPECT`) and [docs/custom-kernels.md](../../docs/custom-kernels.md) for `airlean kernel` options.
