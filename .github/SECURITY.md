# Security

## Supported versions

| Version | Supported |
|---|---|
| `1.x` | Yes |
| `< 1.0` | No |

## Threat model

AIRLean is a local developer tool. It assumes that the person running it trusts the program
being checked and every file it reads.

- **The recorder runs inside your program.** `airlean check` and `airlean record` start your
  program with the recorder library injected (`DYLD_INSERT_LIBRARIES`). It runs in your
  process, with your user's rights, and writes recordings under `out/recordings/` (or
  `~/.cache/airlean/recordings/` for an installed wheel, or `$AIRLEAN_OUT/recordings/`).
- **Offline, no telemetry.** Core recording and analysis commands make zero network
  connections and collect no telemetry ([docs/compat.md](../docs/compat.md#offline-operation-and-telemetry)).
- **Recordings contain your data.** A recording holds the kernels your program launched, their
  launch parameters and the contents of their buffers: model weights, inputs, intermediate
  results. Treat a recording like the data your program processed.
- **A recording is a program.** Analysing a recording compiles the Metal source it contains,
  loads the Metal libraries it names, and replays its kernels on the GPU. A crafted recording
  can therefore read local files or run code. Only `airlean analyze --untrusted` (below) is
  sandboxed for untrusted recordings; other recording-reading commands such as `airlean export`
  and `airlean report-fp` compile and replay kernels on the GPU and must be run only on trusted
  recordings. Do not share your `out/` directory or use someone else's: it holds raw recordings,
  compiled AIR/dylibs, and cached JSON results.
- **Hardened-runtime binaries (`--resign-copy`).** macOS strips `DYLD_INSERT_LIBRARIES` from
  binaries signed with the hardened runtime unless `com.apple.security.cs.allow-dyld-environment-variables`
  is present. Opt-in `--resign-copy` copies the target binary to a private temporary file and
  ad-hoc re-signs the copy with `codesign --force --sign -` (plus `--deep` for `.app` bundles) so the recorder can attach; the original binary
  on disk is never modified. Use `--resign-copy` only on binaries you own and trust.
- **Verdict sealing.** Every `CONFIRMED` and `DEFINITE` verdict in `run_pipeline` is sealed into a
  per-run `AIRLEAN_SEAL_LOG` by its authorized Lean decider and verified by `verdictcheck`
  (`airlean/lean/seal.py`, `lean/AIRLean/Verdict/Seal.lean`), failing closed (exit 4) on any unsealed
  strong finding.
- **Do not attach raw recordings to issues.** They contain buffer contents. Instead, attach
  either a small public-API repro script or a redacted bundle made with
  `airlean report-fp REC.jsonl --fingerprint ID` (which omits buffers not needed to reproduce the
  finding as `file: null` so they are zero-filled at replay time, strips local paths and usernames,
  and strips `#line` directives from `kernel.metal` via `without_line_markers` while leaving the
  remaining kernel source verbatim; always review `bundle/` — including buffers and kernel source
  — before sharing).

## Analysing a recording from someone else

`airlean analyze --untrusted REC.jsonl` (macOS only, [airlean/engine/sandbox.py](../airlean/engine/sandbox.py)):

- The recording must pass `airlean rec validate` first; a corrupt one is refused (exit 4).
- `metal`, `metal-opt`, `metallib` and `metal-as` run under `sandbox-exec` with a deny-default
  profile. Each call may read only the toolchain, the SDK, the system's own files (`/System`,
  `/usr` without `/usr/local`, `/dev/null`, `/dev/urandom`, `/dev/random`) and its own input
  folder, and write only its own output folder (plus the per-run clang module cache for `metal`,
  and a fresh temp folder for `metal-opt`). It has no network, no IPC, a minimal allowlisted
  environment (`SDKROOT`, `TMPDIR`, `PATH=/usr/bin:/bin`), POSIX rlimits (`RLIMIT_CPU=120 s`,
  `RLIMIT_FSIZE=512 MiB`), and a 120 s wall-clock limit. A Metal `#include` of a local file fails
  with "Operation not permitted". The llvmlite fallback, which would parse bitcode inside
  AIRLean's own process, is off.
- A metallib is read only from the recording's own `libs/` folder (symbolic links followed;
  a `libs/` that is itself a link is refused), and dynamic libraries are refused. Under `--untrusted`,
  a `library_path` outside `libs/` or a `blobs_path` outside the recording's directory is
  not read (note that path resolution may still `stat` the path while checking confinement).
- Hard DoS caps are enforced in the Python reader: source above 4 MiB, metallib above 256 MiB,
  single JSONL line above 128 MiB (`AIRLEAN_MAX_LINE_BYTES`), single decompressed `.blobs` record
  above 64 MiB (`AIRLEAN_MAX_BLOB_RECORD_BYTES`), and manifest nesting/node caps (depth 16,
  65,536 nodes).
- The Lean deciders (`airlean-bin` subcommands: `airlean-check`, `monitorcheck`, `leaneval`, ...) run with scrubbed
  environments (`sandbox.scrub_env`, stripping host secrets/tokens) and, under `--untrusted`,
  POSIX rlimits (`CPU 600 s`, `FSIZE 512 MiB`, `AS 16 GiB`). Subcommands launched via
  `airlean/lean/exe.py` and `airlean/engine/verify.py` enforce a 120 s per-request timeout, whereas
  `leaneval` (launched via `airlean/lean/stageb.py`) caps its per-request timeout at 600 s
  (`UNTRUSTED_CPU_LIMIT`). `airlean-check` reads recordings itself with its fail-closed Lean reader
  (`lean/AIRLean/Rec/`), which enforces `libs/` confinement, the 256 MiB metallib cap, and
  `sandbox-exec` isolation for `metal-opt -S` (`env -i PATH=/usr/bin:/bin`, 120 s limit); the
  Python-side 128 MiB line cap applies when reading recordings through Python (`airlean/record/reader.py`).
- Stage A (GPU replay, its canaries, the GPU checks of `--triage` and stage D) does not run
  unless `--allow-gpu`. It would run the recorded kernels with the recorded launch sizes on
  your GPU, where a crafted kernel can hang or fault the GPU of the whole machine, not just
  the analysis. With `--allow-gpu`, Metal compiles the recorded source in its own compiler
  service, outside AIRLean's sandbox; that service cannot read local files either (an
  `#include` of `/etc/passwd` is "file not found", macOS 27).

Refused code is not analysed, like any launch AIRLean cannot analyse: the coverage block counts
it and the report gives the reason. The sandbox adds about 3 ms to each toolchain
call, plus about 0.8 s once per run to build the module cache. A launch's snapshots are loaded into
memory whole, at the sizes the recording states (the blob store keeps a repeated chunk once,
so they can exceed the files' size), so open only a recording whose size you accept. Without `--untrusted`, a
recording is trusted.

## Reporting a vulnerability in AIRLean

Use GitHub private vulnerability reporting: the "Report a vulnerability" button on the
repository's Security tab (<https://github.com/qwopqwop200/AIRLean/security/advisories/new>).
Do not open a public issue. Include the AIRLean version (`airlean --version`), macOS version,
chip, and steps to reproduce. AIRLean is maintained by one person on a best-effort basis.

A false positive (AIRLean reports a bug that is not there) is not a vulnerability; report it
with the false-positive issue template.

## Bugs that AIRLean finds in other projects

AIRLean finds bugs in MLX, PyTorch, llama.cpp/ggml and Apple's frameworks. Some of them, such as
out-of-bounds writes, may be security issues for that project. Report them upstream, through
the project's own channel, before mentioning them anywhere public ([CONTRIBUTING.md](CONTRIBUTING.md),
"Bugs found in other projects"). The channels below are as each project published them on
2026-12-13; check the linked page on the day you report, since they change.

| Project | Channel | Notes from the project's policy |
|---|---|---|
| MLX | GitHub private vulnerability reporting on the repository where the bug is (<https://github.com/ml-explore/mlx/security>); policy: <https://github.com/ml-explore/.github/blob/main/SECURITY.md> | Requires affected versions, observed and expected behaviour, steps to reproduce and a proof of concept; fuzzer output must come with a proof of concept. Apple Security Research is for *other* Apple software, not MLX. Earlier out-of-bounds bugs in `load()` and `load_gguf()` were published as advisories |
| PyTorch | GitHub security advisory: <https://github.com/pytorch/pytorch/security/advisories/new>; policy: <https://github.com/pytorch/pytorch/blob/main/SECURITY.md> | Out-of-bounds access and crashes from invalid shapes or dtypes, numerical differences, and resource denial of service are not vulnerabilities: file them as regular issues. Advisories are made public or dismissed within 90 days |
| llama.cpp / ggml | Public pull request with the fix; policy: <https://github.com/ggml-org/llama.cpp/blob/master/SECURITY.md> | The private disclosure program is disabled until further notice. `ggml/` is in scope; denial of service is generally not a vulnerability; a working proof of concept is required; reports written exclusively by AI are not accepted |
| Apple (MPS, Metal, GPU driver, Metal compiler) | Security issues: Apple Security Research, <https://security.apple.com> (needs an Apple Account). Other bugs: Feedback Assistant, <https://feedbackassistant.apple.com> | Give a standalone Metal or MPSGraph repro using public APIs, the macOS build and the chip |

Defaults when a project states no rule:

- A bug becomes public when the project fixes it, or 90 days after the report, plus 14 days
  if a fix is about to ship (the OSS-Fuzz rule).
- AIRLean does not request CVEs; the project's maintainers do, if they want one.
- Reports are written by a person and include a proof of concept that uses the library's
  public API, not a recording.
