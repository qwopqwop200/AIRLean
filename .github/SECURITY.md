# Security

## Supported versions

| Version | Supported |
|---|---|
| `1.x` | Yes |
| `< 1.0` | No |

## Threat model

AIRLean runs locally and trusts recorded programs and recordings unless `--untrusted` is passed.

| Area | Behavior & boundary |
|---|---|
| Recorder injection | `check`/`record` inject `libmtlrec.dylib` via `DYLD_INSERT_LIBRARIES` with user rights. Recordings write to `out/recordings/` (checkout), `~/Library/Caches/airlean/recordings/` (wheel), or `$AIRLEAN_OUT/recordings/`. |
| Offline & telemetry | Core commands make zero network calls and send no telemetry ([docs/compat.md](../docs/compat.md#offline-operation-and-telemetry)). |
| Recording payloads | Store kernels, launch args, and buffer data (weights, inputs, intermediates). Never share `out/`. |
| Executable inputs | Analysis compiles Metal source, loads metallibs, and replays kernels. Run `export`/`report-fp` on trusted recordings only; use `analyze --untrusted` otherwise. |
| Hardened runtime | `--resign-copy` copies the binary to a private temp file and ad-hoc signs it (`codesign --force --sign -`, `--deep` for `.app`) so `DYLD_INSERT_LIBRARIES` attaches; original is untouched. Use on trusted binaries only. |
| Verdict sealing | Lean deciders seal every `CONFIRMED`/`DEFINITE` verdict into `AIRLEAN_SEAL_LOG`, verified by `verdictcheck` (`Verdict/Seal.lean`, `Rec/DeciderCert.lean`), failing closed (exit `4`) on unsealed findings. |
| Redacted sharing | Never attach raw recordings. Share a public-API repro or `airlean report-fp REC.jsonl --fingerprint ID` (unused buffers become `file: null`; strips paths, usernames, `#line`; remaining source stays verbatim; review `bundle/` first). |

## Sandbox guarantees (`--untrusted`)

`airlean analyze --untrusted REC.jsonl` (macOS only) enforces isolation natively in Lean via `AIRLEAN_UNTRUSTED` (`Rec/`, `Native/`, `airlean-bin`):

| Control | Enforcement |
|---|---|
| Validation | Runs `airlean rec validate` first; corrupt recordings exit `4`. |
| Toolchain sandbox | Runs `metal`, `metal-opt`, `metallib`, `metal-as` under deny-default `sandbox-exec`: read-only toolchain, SDK, `/System`, `/usr` (no `/usr/local`), `/dev/{null,urandom,random}`, input dir; write-only output dir and temp/module cache; no network/IPC; `env -i PATH=/usr/bin:/bin`; `120 s` cap. Local `#include` fails (`Operation not permitted`). |
| Confinement & size cap | Metallibs load from `libs/` only (symlink `libs/` and dylibs refused); external `library_path`/`blobs_path` rejected; metallibs `> 256 MiB` fail closed in `lean/AIRLean/Rec/`. Lean deciders strip `DYLD_*`/`MTLREC_*`, set `LEAN_ABORT_ON_PANIC=1`, `120 s` timeout. |
| GPU replay gating | Skips Stage A (`metal_host.m`), canaries, `--triage` GPU checks, and Stage D unless `--allow-gpu` is passed, blocking GPU hangs/faults. `--allow-gpu` uses Apple's compiler service outside AIRLean's sandbox (local `#include` returns file not found on macOS 27). |

### Operational notes

- Refused launches appear in coverage with refusal reasons.
- `sandbox-exec` adds `~3 ms` per toolchain call plus `~0.8 s` once for the module cache.
- Snapshots load at declared sizes (deduplicated blobs can expand in memory); open only sizes you accept.

## Reporting a vulnerability

Report AIRLean vulnerabilities privately via GitHub Security Advisories (<https://github.com/qwopqwop200/AIRLean/security/advisories/new>), not public issues.

- Include `airlean --version`, macOS version, chip, and repro steps.
- Single-maintainer project, handled best-effort.
- Report false positives via the false-positive issue template.

## Upstream vulnerability channels

Findings in MLX, PyTorch, `llama.cpp`/ggml, or Apple frameworks may be security issues upstream. Report upstream first ([CONTRIBUTING.md](CONTRIBUTING.md)). Policies as of 2026-12-13; verify before reporting.

| Project | Channel | Policy notes |
|---|---|---|
| MLX | Private repo advisory (<https://github.com/ml-explore/mlx/security>); [policy](https://github.com/ml-explore/.github/blob/main/SECURITY.md) | Versions, observed/expected behavior, repro, PoC (including fuzzer hits). Do not send to Apple Security Research. |
| PyTorch | Advisory (<https://github.com/pytorch/pytorch/security/advisories/new>); [policy](https://github.com/pytorch/pytorch/blob/main/SECURITY.md) | Shape/dtype OOB crashes, numerical diffs, and DoS are regular issues. Advisories resolve within 90 days. |
| `llama.cpp` / ggml | Public PR with fix; [policy](https://github.com/ggml-org/llama.cpp/blob/master/SECURITY.md) | Private disclosure disabled; `ggml/` in scope; DoS out of scope; PoC required; AI-only reports rejected. |
| Apple (MPS, Metal, driver, compiler) | Security: <https://security.apple.com>; other bugs: <https://feedbackassistant.apple.com> | Standalone public-API Metal or MPSGraph repro, macOS build, and chip. |

### Default disclosure terms

When an upstream project states no policy:

- Disclose on upstream fix, or 90 days after reporting (plus 14 days if a fix is shipping).
- Upstream maintainers request CVEs; AIRLean does not request CVEs.
- Reports are human-written with a public-API PoC, never a raw recording.
