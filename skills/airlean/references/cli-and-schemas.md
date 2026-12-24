# CLI Commands, JSON Schemas, StopReasons, and Telemetry

Self-contained reference for AIRLean's core commands, structured error envelopes, strict launch/prove JSON schemas, canonical stop reasons, and run telemetry. See also [verdict-tiers.md](verdict-tiers.md) and [docs/usage.md](../../../docs/usage.md).

## Core CLI Commands

All subcommand parsers set `allow_abbrev=False` (unambiguous flags only; unknown or truncated flags fail with exit `2`).

| Command | Purpose | Common Invocation |
|---|---|---|
| `check` | Record a program and analyze in one shot (keeps recordings with findings automatically; `--keep` retains clean recordings). | `airlean check --json out/findings.json your_script.py` |
| `record` | Record Metal launches to a `.jsonl` recording without running analysis. | `airlean record out/run.jsonl -- .venv/bin/python your_script.py` |
| `analyze` | Analyze a saved `.jsonl` recording (supports `--json`, `--witness DIR`, `--format`, `--shard I/N`, `--require-coverage`, `--preview`, `--all`). | `airlean analyze out/run.jsonl --json out/findings.json --witness out/certs/` |
| `kernel` | Compile and check a standalone `.metal` kernel with CLI buffer args or a strict `--spec LAUNCH.json` (`--watch`, `--list-kernels`, `--batch --findings-v1`). | `airlean kernel shader.metal --spec LAUNCH.json --json out/findings.json` |
| `prove` | Formally prove or refute a `.metal`/`.ll` kernel against a `.spec` file using Lean symbolic execution + CaDiCaL LRAT certificates (supports `--equiv`, `--cert`, `--check-cert`, `--gpu`, `--json`). | `airlean prove shader.metal spec.spec --cert out/cert --json out/prove.json` |
| `verify` | Independently re-verify saved Lean witness certificates (`analyze --witness DIR`). | `airlean verify out/certs/*.json` |
| `explain` | Step through a finding's witness thread instruction by instruction (`--causal-slice`, `--patch`, `--json -`). | `airlean explain out/run.jsonl --seq 0 --causal-slice --json -` |
| `report` | Render a `findings-v1` JSON document to `html`, `markdown`, `sarif`, `junit`, `github`, `xcode`, or `suppress` TOML (`--diagnostics`, `--perf`). | `airlean report out/findings.json --format html:out/report.html --format markdown:out/report.md` |
| `mcp` | Read-only stdio JSON-RPC 2.0 MCP server exposing `doctor`, `kernel`, `analyze`, `explain`, and `verify` tools. | `airlean mcp` |

## Structured `--json` Error Envelope (`airlean-error-v1`)

When `--json` is passed and the CLI fails with `UsageError` (exit `2`), `ToolError` (exit `4`), or an unexpected exception (exit `4`), AIRLean emits a structured JSON envelope instead of plain text to the JSON output stream (`stdout` for `--json -`, or `stderr` otherwise):

```json
{
  "schema": "airlean-error-v1",
  "status": "error",
  "error": {
    "type": "UsageError",
    "message": "unknown flag or invalid argument ...",
    "exit_code": 2
  }
}
```

## `LAUNCH.json` (`docs/schema/kernel-spec-v1.json`) and Struct `fields`

`airlean kernel --spec LAUNCH.json` validates against strict Draft 2020-12 schema `kernel-spec-v1.json` (`additionalProperties: false`):

- **Required keys**: `kernel` (non-empty string), `grid` (`"64x64x1"` or `[64, 64, 1]`), `threadgroup` (`"16x16x1"` or `[16, 16, 1]`).
- **Optional top-level keys**: `$schema`, `file` / `source`, `dispatch_kind` (`"threads"` | `"threadgroups"`), `buffers`, `threadgroup_memory`, `function_constants`, `textures`, `include`, `define` / `defines`, `fast_math`, `std`, `math_mode` (`"safe"` | `"relaxed"` | `"fast"`), `fp32_math` (`"fast"` | `"precise"`), `compile_flags`.
- **Buffer entries**: either shorthand strings (`"a=64x64:float32:arange"`) or strict objects requiring `name` and/or `index`, with optional `constant`, `fields`, `hex`, `values`, `dtype`/`type`, `shape`, `fill`, `file`, `access` (`"read_only"` | `"write_only"` | `"read_write"`), `type_name`.
- **MSL struct `fields` packing** (`airlean.checks.kernel.pack_struct_fields`): encodes constant/struct buffer payloads using exact Metal Shading Language alignment and tail-padding rules (including 16-byte alignment and 16-byte `sizeof` for `float3`, `uint3`, `int3`). Supported `structFieldType` values (22 types):
  - Scalars: `bool`, `i8`, `u8`, `i16`, `u16`, `f16`, `bf16`, `i32`, `u32`, `f32`, `i64`, `u64`, `f64`
  - Vectors: `float2`, `float3`, `float4`, `uint2`, `uint3`, `uint4`, `int2`, `int3`, `int4`

Example constant struct buffer in `LAUNCH.json`:

```json
{
  "name": "params",
  "index": 2,
  "constant": true,
  "type_name": "Params",
  "fields": [
    {"name": "flags", "type": "u8", "value": 1},
    {"name": "count", "type": "u32", "value": 64},
    {"name": "scale", "type": "f16", "value": 1.5},
    {"name": "offset", "type": "float3", "value": [1.0, 2.0, 3.0]}
  ]
}
```

## Prove Result Schema (`docs/schema/prove-v1.json`)

`airlean prove SOURCE SPEC --json [FILE]` conforms to strict `prove-v1.json` (`additionalProperties: false`, required `["status"]`):

- `status`: `"proved"` | `"refuted"` | `"unknown"` | `"partial"` | `"error"`
- `mode`: `"single"` | `"sliced"` | `"trivial"` | `"only"`
- Core fields: `kernel`, `kernel2`, `equiv` (bool), `uncompared` (array of buffer names), `reason`, `symbolic`, `certificate`, `manifest`, `vacuous`, `warning`, `out_bytes`, `intervals`, `dag_nodes`, `formula_nodes`, `obligations`, `samples_passed_req`, `slices`, `selected_slices`, `total_slices`, `partial`, `slice_labels`, `slice_details`, `gpu`, `times`.
- `counterexample`: `kind` (`"fault"` | `"wrong result"` | `"equiv-mismatch"`), `origin`, optional `fault`, `obligations`, `failed`, `diff_buffers`, `inputs`, `outputs` (single-kernel) or `outputs1` / `outputs2` (equivalence), where each buffer snapshot has `{slot, type, hex}`.
- `times`: `symbolic_ms`, `samples_ms`, `blast_ms`, `sat_ms`, `check_ms`, `clauses`, `proof_bytes`, `cache_hits`.

## Canonical `StopReasons`, Orthogonal `checks`, and `telemetry`

Defined in `lean/AIRLean/Verdict/StopReasons.lean` and mirrored in `airlean/engine/telemetry.py` (observational telemetry only — never decides finding tiers):

### 20 Canonical `StopReason` Codes

- **Non-resource reasons (11)**: `ok`, `unsupported_construct`, `no_air`, `apple_code`, `tensor_ops`, `buffer_too_large`, `interpreter_error`, `interrupted`, `filtered`, `unchanged`, `unverified_hardware`.
- **Resource-limit reasons (9, `isResourceLimit = true`)**: `time_limit`, `step_limit`, `move_limit`, `trace_limit`, `byte_limit`, `oom`, `budget_exceeded`, `solver_timeout`, `solver_conflict_limit`.

Legacy human-readable strings map deterministically to these 20 codes via `StopReason.fromLegacy` (unrecognised errors fail closed to `interpreter_error`).

### Orthogonal `checks` Matrix (`ChecksMatrix`)

Tracks per-stage execution status independently across 5 stages:

- **Stages**: `stage_a`, `stage_b`, `stage_c`, `stage_d`, `inter_dispatch`
- **Statuses** (`CheckStatus`, precedence `failed > incomplete > passed > not_run > not_requested`): `passed`, `failed`, `incomplete`, `not_run`, `not_requested`

### Always-On Run `telemetry` (`RunTelemetry.to_dict()`)

- `stages`: per-stage map of `{name, duration_ms, start_rss_bytes, end_rss_bytes, peak_rss_bytes, calls, solver?, resource?}`
- `total_ms`: total run wall-clock milliseconds
- `peak_rss_bytes`: cross-platform peak RSS in bytes (`ru_maxrss` normalized across macOS bytes and Linux KiB)
- `checks`: the 5-stage orthogonal `ChecksMatrix` dictionary
- `resources`: list of `{kind: "timeout" | "oom" | "limit", stage, stop_reason, detail}`
- `gc_collections`: count of inter-stage `gc.collect()` hygiene cycles
