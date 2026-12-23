# Check your own Metal kernel

AIRLean checks the kernels you write with MLX's `mx.fast.metal_kernel` and PyTorch's
`torch.mps.compile_shader` the same way as a library's kernels: run the program that launches
them under `airlean check`. Nothing in the program changes. `airlean kernel` checks a kernel
without a program, and `airlean.checks.kernel` checks one call from Python (below).

The programs below are in [examples/](../examples/), each with a fixed twin that gives no
findings. `tests/targets/test_examples.py` runs them all on the GPU and checks their findings against
the `.expected` file next to each.

## MLX: `mx.fast.metal_kernel`

[examples/mlx_oob.py](../examples/mlx_oob.py) computes a forward difference and launches one
thread per input element, so the last thread reads one element past the end of `inp`:

```python
source = """
    uint i = thread_position_in_grid.x;
    out[i] = inp[i + 1] - inp[i];
"""
kernel = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"], source=source)
x = mx.arange(4096, dtype=mx.float32)
(y,) = kernel(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
              output_shapes=[(4096,)], output_dtypes=[mx.float32])
mx.eval(y)
```

```bash
.venv/bin/airlean check -- .venv/bin/python examples/mlx_oob.py
```

```
[CONFIRMED] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/mlx_oob.py:9): GPU shader validation: invalid load at device/constant offset 16384
  python: evaluated at examples/mlx_oob.py:16 (mx.eval)
  what to do: bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups
[DEFINITE] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/mlx_oob.py:9, AIR line 12) thread (255, 0, 0) of threadgroup (15, 0, 0): read of 4 bytes at offset 16384 of buffer(0) 'inp', size 16384 (neighbour fill: the GPU read those bytes past the buffer) [DEFINITE: preview checker; CONFIRMED with --preview]
  python: evaluated at examples/mlx_oob.py:16 (mx.eval)
  what to do: bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups
```

The exit status is 1. The fixed twin ([mlx_oob_fixed.py](../examples/mlx_oob_fixed.py)) makes
the output one element shorter and returns early in the threads past its end
(`if (i + 1 >= inp_shape[0]) return;`); `check` then prints `no findings in 2 of 2 launches`
and exits 0. The second launch is MLX's own `arange`.

[examples/mlx_race.py](../examples/mlx_race.py) reverses blocks of 64 values through
threadgroup memory without a barrier between the writes and the reads:

```
[DEFINITE] race in custom_kernel_reverse64_float_float [your kernel (mx.fast.metal_kernel)] (examples/mlx_race.py:13, AIR line 21) thread (32, 0, 0) of threadgroup (0, 0, 0) and thread (31, 0, 0): data race on threadgroup global 'tile': read at line 21 vs write at line 17, same threadgroup, no barrier in between; the value read is used as value stored to buffer(1) 'out' (line 23)
```

The GPU replays may also see it as nondeterministic output (`[CONFIRMED] race ...`), but only
on some runs; the evaluator's DEFINITE does not depend on that. The fixed twin adds `threadgroup_barrier(mem_flags::mem_threadgroup)`.

## PyTorch: `torch.mps.compile_shader`

[examples/torch_oob.py](../examples/torch_oob.py) has the same bug in a shader compiled by
PyTorch. `compile_shader` launches one thread per element of the first argument by default:

```python
lib = torch.mps.compile_shader("""
kernel void diff(device float* out [[buffer(0)]], device const float* inp [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    out[i] = inp[i + 1] - inp[i];
}
""")
x = torch.arange(4096, dtype=torch.float32).to("mps")
y = torch.empty(4096, dtype=torch.float32, device="mps")
lib.diff(y, x)
```

```bash
.venv/bin/airlean check -- .venv/bin/python examples/torch_oob.py
```

```
[CONFIRMED] oob-read in diff [runtime-compiled source]: GPU shader validation: invalid load at device/constant offset 16384
[DEFINITE] oob-read in diff [runtime-compiled source] (examples/torch_oob.py:9, AIR line 11) thread (1023, 0, 0) of threadgroup (3, 0, 0): read of 4 bytes at offset 16384 of buffer(1) 'inp', size 16384 (neighbour fill: the GPU read those bytes past the buffer) [DEFINITE: preview checker; CONFIRMED with --preview]
```

The kernel keeps its own name (`diff`). Its owner label is `runtime-compiled source`: the
recording does not tell a `compile_shader` kernel from other source compiled at run time.

## Without a program: `airlean kernel`

`airlean kernel` checks one kernel of a Metal source file. It builds one launch from the grid
and the buffers on the command line and runs it through the same stages as a recorded launch:
on the GPU under validation and three identical replays, and in the evaluator over every
threadgroup. [tests/kernels/kernel_cmd.metal](../tests/kernels/kernel_cmd.metal) holds the
`diff` kernel of the examples above and its fixed twin:

```bash
.venv/bin/airlean kernel tests/kernels/kernel_cmd.metal --kernel diff --grid 4096 --threadgroup 256 \
    --buf inp=4096:float32:arange --buf out=4096:float32
```

```
[CONFIRMED] oob-read in diff [your kernel]: GPU shader validation: invalid load at device/constant offset 16384
[DEFINITE] oob-read in diff [your kernel] (tests/kernels/kernel_cmd.metal:8, AIR line 11) thread (255, 0, 0) of threadgroup (15, 0, 0): read of 4 bytes at offset 16384 of buffer(0) 'inp', size 16384 (neighbour fill: the GPU read those bytes past the buffer) [DEFINITE: preview checker; CONFIRMED with --preview]
```

- `--grid` counts threads by default (`dispatchThreads`, as MLX and PyTorch launch; pass
  `--dispatch-kind threadgroups` to count threadgroups instead), up to three numbers: `4096`,
  `64,64` or `64x64`. `--threadgroup` is the threads per threadgroup.
- `--buf NAME=SHAPE:DTYPE[:FILL]` binds one buffer argument, by its name in the source or its
  `[[buffer(i)]]` number. DTYPE is `float32`, `float16`, `bfloat16`, `int8` to `int64`,
  `uint8` to `uint64` or `bool` (`bool` takes integer fills `0`/`1`, and `rand` draws `[0, 100)`
  cast to `bool`); FILL is a number for every element (default 0), `arange` or
  `rand` (seeded: `[0, 1)` for floats, `[0, 100)` for integers). `NAME=FILE.npy` binds the bytes
  of a NumPy file. A scalar argument such as `constant uint& n [[buffer(2)]]` is a buffer of one
  element: `--buf n=1:uint32:4096`.
- Every buffer, threadgroup-memory, and texture argument the kernel uses needs a `--buf`,
  `--tgmem INDEX=BYTES`, or `--tex INDEX=WxH[xD][:FORMAT[:TYPE]]` binding (and the kernel must use
  at least one buffer or texture argument); `sampler` arguments need no CLI flag (they are
  auto-bound with a default `MTLSamplerDescriptor`, which marks replay inexact). Bind function
  constants with `--fc INDEX=TYPE:VALUE` (e.g. `--fc 0=bool:false`). The buffer is exactly as long
  as its data, so the first byte past
  the end counts as out of bounds. Note that `buffer_1d` textures are not GPU-replayable (use
  `--no-gpu`).
- Multi-file shader projects and prebuilt libraries are supported: pass repeatable `-I DIR` for
  local `#include` search paths, `-D NAME[=VALUE]` for preprocessor macros, `--compile-commands
  FILE|DIR` (auto-discovered upward for `compile_commands.json` and `build/compile_commands.json`
  by default) or repeatable `--xcconfig FILE` to import build flags, `--std`, `--math-mode`
  (`safe`/`relaxed`/`fast`, default `fast`), `--fp32-math` (`fast`/`precise`), repeatable
  `--compile-flag`, `--msl-matrix` (compile across MSL
  versions in strict math mode by default; add `--matrix-fast-math` to also compile fast-math
  cells, and optionally narrow or check with `--matrix-stds`, `--matrix-verify`, and
  `--matrix-lean-parse`), `--list-kernels` (lists compute kernels for `.metallib`/metallib-backed
  compiles, or all shader entry points for direct `.metal`), a compiled `.metallib` file directly
  instead of `.metal`, `--spec LAUNCH.json` for a reusable JSON launch specification (see
  [examples/shader_project/launch_bug.json](../examples/shader_project/launch_bug.json)), or
  `--batch SPECS.jsonl` to run multiple launch specs from a JSONL file (one spec object per line,
  emitting an `airlean-kernel-batch` JSON document, or a schema-v1 findings document with
  `--findings-v1`).
- Pass `--watch` (with optional `--watch-interval`, default `0.5` s, and repeatable
  `--watch-include PATH` for extra files or directories, capped at 2,000 non-hidden files per
  directory) to re-check automatically whenever the `.metal` file, a quoted `#include "..."`
  header discovered via the source directory / `-I` / spec `"include"` / `compile_commands.json`
  / `--xcconfig` include dirs, or the `--spec` file is saved; after the initial run, only findings
  that were added or resolved (`+` / `-`) are printed.

In single-kernel mode, the exit status and the output options (`--json`, `--report`, `--fail-on`,
`--no-gpu`, the time limits) are those of `check` (`--batch` writes JSON to stdout by default,
uses a 30 s default `--sem-time-limit`, gives exit `2` precedence over `1`, reads per-spec compile
flags only, and supports `--json` and `--format` but not `--report`; `--msl-matrix` is
compile-only, exits `0` or `1`, and ignores `--std`, `--math-mode`, `--fp32-math`, `--report`,
`--format`, and `--fail-on`).
The fixed twin (`--kernel diff_fixed ... --buf n=1:uint32:4096`)
prints `no findings in 1 of 1 launches` and exits 0.

## One call from Python

`airlean.checks.kernel.metal_kernel` and `airlean.checks.kernel.compile_shader` stand in for
`mx.fast.metal_kernel` and `torch.mps.compile_shader`. The kernels run as usual; `check()`
runs one call again in a new process under `airlean check` and returns its findings
document ([usage.md](usage.md#findings-document)):

```python
import airlean.checks.kernel
import mlx.core as mx

kernel = airlean.checks.kernel.metal_kernel(name="diff", input_names=["inp"], output_names=["out"],
                                            source=source)
x = mx.arange(4096, dtype=mx.float32)
doc = kernel.check(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
                   output_shapes=[(4096,)], output_dtypes=[mx.float32])
assert doc["exit_code"] == 0, [f["message"] for f in doc["findings"]]
```

```python
lib = airlean.checks.kernel.compile_shader(source)
lib.diff(y, x)                      # runs as torch.mps.compile_shader's would
doc = lib.check("diff", y, x)       # the same call, checked
```

The call is made with copies of the arrays and tensors: the same values, laid out
contiguously, so a kernel that depends on the strides of a view is checked on a contiguous
copy. Only launches of the checked kernel are reported (`--kernel custom_kernel_<name>*` for
MLX, `--kernel <name>` for PyTorch). Other arguments must be numbers, booleans, `None`, strings,
lists, tuples, or MLX dtypes.

## What is checked

The launches of your kernel are replayed with the data they had (identical launches only once
or twice: [usage.md](usage.md#recording-lifecycle)):

- on the GPU with Metal's shader validation layer, which reports reads and writes outside a
  buffer or outside threadgroup memory (CONFIRMED), and three times with identical inputs,
  which shows races whose results vary (CONFIRMED);
- in the evaluator of the kernel's AIR, every threadgroup unless the coverage block says otherwise:
  out-of-bounds accesses to device buffers, threadgroup memory and thread-local arrays, races
  in threadgroup and device memory, reads of threadgroup memory nobody wrote, threads that
  reach different barriers, integer overflow in addresses and branches, and the other kinds in
  [findings.md](findings.md) (DEFINITE when no guessed data takes part).

Limits to know:

- **Reads are bounded by the arrays, everything else by the Metal buffer.** The recorder
  knows the bytes of every array passed to the kernel (each tensor of a
  `torch.mps.compile_shader` call; each array of an `mx.fast.metal_kernel` call, its inputs
  only with `ensure_row_contiguous=True`, the default). A read past such an array that stays
  inside a bigger Metal buffer, such as a slice of a larger array, is an `oob-tensor` finding
  when the value reaches an address, a branch, a divisor or a stored result
  ([findings.md](findings.md)). Other accesses count as out of bounds
  when they leave the Metal buffer. In the examples above the array fills its buffer, so the
  first byte past its end is caught either way.
- **Only the launches that ran.** A bug at another size or grid is found only if the program
  makes that launch. Run the sizes you care about, including one that leaves a threadgroup
  partly filled (4095 elements with threadgroups of 256).
- **Source lines when they can be mapped.** `(examples/mlx_oob.py:9, AIR line 12)` names the
  line of your kernel source in the Python file that made it, then the line of the compiled
  kernel (AIR). The source line is given when the kernel's text appears once, verbatim, in
  that file ([usage.md](usage.md#finding-entries)); otherwise only the AIR line is. Lines
  inside the message (`read at line 21 vs write at line 17`) are AIR lines. The names in the
  message (`'inp'`, `'tile'`) and the witness threads also point at the access.

## Reading the findings

| Finding | Typical cause in a custom kernel | Fix |
|---|---|---|
| `oob-read`, `oob-write` in a device buffer | The grid covers more threads than elements, often the last threadgroup or an `i + 1` neighbour | Size the grid by the output, and return early in threads past the end |
| `oob-read`, `oob-write` in threadgroup memory or a thread-local array | An array sized for one threadgroup size, launched with another | Size the array by the threadgroup the launch uses, or check the index |
| `race` on a threadgroup variable | A missing `threadgroup_barrier` between writes and reads of other threads' entries | Add the barrier, with `mem_flags::mem_threadgroup` |
| `uninit-read` | Threads read entries of threadgroup memory no thread wrote, for example in a partial threadgroup | Write every entry that is read, then a barrier |
| `barrier-divergence` | An early `return` or a branch before a barrier that only some threads take | Let every thread of the threadgroup reach the same barriers |

Each entry ends with a "what to do" line for its kind. The tiers and what to do with each are
in [findings.md](findings.md). In a large program, `--kernel 'custom_kernel_*'` (MLX) or
`--kernel diff` (your kernel's name) checks and reports only your kernel's launches, which is
faster ([usage.md](usage.md#launch-filters)).

When the coverage block says `generated inputs` for your kernel, the recorder could not
capture all of its input data. A GPU validation report is then SUSPECT, since the replay did not
see the real inputs; the evaluator's DEFINITE findings stay DEFINITE, because no guessed data
decides their addresses.

## Framework recipes

(The `airlean.targets.driver` and `scripts/upstream_suite.py` commands below require a source
checkout; `airlean/targets/` is dev-only and excluded from wheels.)

### MLX (`mx.fast.metal_kernel`, `mx.compile`, upstream tests)

```bash
airlean check -- .venv/bin/python train.py
airlean check --quick --json out/mlx.json --format html:out/mlx.html -- .venv/bin/python infer.py
airlean check --kernel 'custom_kernel_*' -- .venv/bin/python model.py
.venv/bin/python -m airlean.targets.driver mlx_jit --python .venv/bin/python --chunks 4
.venv/bin/python scripts/upstream_suite.py --suite mlx --test-path /path/to/mlx/python/tests -k test_fft \
  --baseline examples/upstream-suites/baselines/mlx.json
```

### PyTorch MPS (`torch.mps.compile_shader`, Inductor, `test_mps.py`)

AIRLean's Python hook (`airlean/record/pyhook/`) records tensor extents (`oob-tensor`) and Python
call sites (pass `--no-torch-mode` to disable it if needed):

```bash
airlean check -- .venv/bin/python train_mps.py
airlean check --kernel 'my_kernel*' -- .venv/bin/python model.py
.venv/bin/python -m airlean.targets.driver inductor --python .venv/bin/python --chunks 8
.venv/bin/python scripts/upstream_suite.py --suite torch-mps --test-path /path/to/pytorch/test/test_mps.py \
  -k test_add --baseline examples/upstream-suites/baselines/torch-mps.json
```

### llama.cpp and ggml

Build with `-DGGML_METAL=ON` (add `--resign-copy` for hardened-runtime release binaries; substitute
your local `llama.cpp` build directory below). For a long-running `llama-server`, bracket a single
request with `airlean rec rotate PID`:

```bash
airlean check --quick -- out/build/llama.cpp-b13115/build/bin/test-backend-ops test -b MTL0 -o GROUP_NORM
airlean check --quick -- out/build/llama.cpp-b13115/build/bin/llama-completion -m model.gguf -p "Hello" -n 8
.venv/bin/python scripts/upstream_suite.py --suite llama-tbo --bin out/build/llama.cpp-b13115/build/bin \
  --ops GROUP_NORM,UPSCALE --baseline examples/upstream-suites/baselines/llama-tbo.json

# Bracket one llama-server HTTP request without stopping the server:
eval "$(airlean env --out out/recordings/server.jsonl)"
out/build/llama.cpp-b13115/build/bin/llama-server -m model.gguf -ngl 99 --port 8080 &
PID=$!
until curl -sf http://127.0.0.1:8080/health >/dev/null; do sleep 0.2; done
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/req1.jsonl
curl -s http://127.0.0.1:8080/completion -d '{"prompt":"Hello","n_predict":8}' >/dev/null
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/idle.jsonl
airlean analyze out/recordings/req1.jsonl
```

### Multi-file `.metal` shaders (`--spec`, `--watch`)

```bash
airlean kernel examples/shader_project/stencil.metal -I examples/shader_project/include -D STENCIL_RADIUS=2 \
  --kernel stencil_1d --grid 64 --threadgroup 32 \
  --buf inp=64:float32:arange --buf out=64:float32:0 --buf n=1:uint32:64 --fc 0=bool:false --tgmem 0=128
airlean kernel --spec examples/shader_project/launch_bug.json --watch
```

## Native project recipes

AIRLean records any non-SIP macOS process that dispatches Metal compute, graphics render
(vertex/fragment/mesh/object), or ray-tracing work. Because `/usr/bin/swift`
and `/usr/bin/xcodebuild` are SIP-protected, build first and record the compiled executable or test
bundle. Runnable templates live in [examples/native/](../examples/native/).

### CMake and `ctest`

```bash
cmake -S examples/native/cmake_metal -B out/build/cmake_metal
cmake --build out/build/cmake_metal
airlean check -- out/build/cmake_metal/metal_test
( eval "$(airlean env --out out/recordings/ctest.jsonl)" && ctest --test-dir out/build/cmake_metal --output-on-failure )
airlean analyze out/recordings/ctest.jsonl
```

### Swift Package Manager (`swift test` / `swift build`)

```bash
swift build --package-path examples/native/swift_metal
airlean check -- examples/native/swift_metal/.build/debug/MetalCheck
# Test targets (`swift test` builds the .xctest bundle under .build/debug/):
# (`xctest` is ad-hoc signed without hardened runtime; do not pass `--resign-copy`,
# which is only for hardened-runtime user binaries/apps.)
swift build --build-tests --package-path /path/to/pkg
XCTEST="$(xcrun --find xctest)"
airlean check -- "$XCTEST" /path/to/pkg/.build/debug/MyPkgPackageTests.xctest
```

### Xcode (`xcodebuild build-for-testing`)

See [docs/xcode.md](xcode.md) for complete Xcode Issue Navigator (`--format xcode`), `xctest`,
Run Script Build Phase, and Scheme Test Post-action recipes:

```bash
xcodebuild build-for-testing -scheme MyMetalApp -destination 'platform=macOS' \
  -derivedDataPath out/build/xcode CODE_SIGN_IDENTITY='-' ENABLE_HARDENED_RUNTIME=NO
# Record an ad-hoc built app directly (add --resign-copy only for hardened-runtime apps):
airlean check --format xcode -- out/build/xcode/Build/Products/Debug/MyMetalApp.app/Contents/MacOS/MyMetalApp
# Or record the compiled .xctest bundle:
airlean check --format xcode -- "$(xcrun --find xctest)" out/build/xcode/Build/Products/Debug/MyMetalAppTests.xctest
```

To run inside Xcode's Test action, copy the `export`ed variables from `airlean env --out /tmp/xcode-metal.jsonl`
into your Scheme's **Test → Arguments → Environment Variables** (with Library Validation disabled or ad-hoc signing;
remember that Xcode Run Script phases strip Homebrew/uv/venv from `PATH`).

### Rust (`cargo test`)

```bash
BINS=$(cargo test --no-run --message-format=json \
  | python3 -c 'import json,sys; print("\n".join(m["executable"] for l in sys.stdin if l.startswith("{") for m in [json.loads(l)] if m.get("reason")=="compiler-artifact" and m.get("executable")))')
for bin in $BINS; do airlean check -- "$bin" --nocapture; done
```

### `.metallib` build-phase integration

Pair a compiled `.metallib` with a JSON launch spec (`airlean kernel --spec`) or call
[examples/native/xcode_build_phase.sh](../examples/native/xcode_build_phase.sh) (which emits
`--format xcode` diagnostics when given `AIRLEAN`, `AIRLEAN_SPEC`, and `METALLIB`; see
[docs/xcode.md](xcode.md#run-script-build-phase-metallib--metal-check)):

```bash
xcrun -sdk macosx metal -c kernel.metal -o kernel.air
xcrun -sdk macosx metallib kernel.air -o default.metallib
airlean kernel default.metallib --kernel vec_add --grid 64 --threadgroup 32 \
  --buf a=64:float32:arange --buf b=64:float32:0 --no-gpu
```

## Proof harnesses from Python (`SpecBuilder`)

To formally prove a custom kernel meets a functional specification for all inputs and schedules
([analyses.md](analyses.md#prove-mode-airlean-prove)), build a `.spec` harness inline with
`airlean.checks.prove.SpecBuilder`:

```python
from airlean.checks.prove import SpecBuilder

res = (
    SpecBuilder("vec_add")
    .grid(8)
    .threadgroup(8)
    .buf("a", 0, "u32", 8)
    .buf("b", 1, "u32", 8)
    .buf("out", 2, "u32", 8)
    .ensure("for i in 0..8: out[i] == a[i] + b[i]")
    .prove("vec_add.metal", conflicts=50000)
)
assert res["status"] == "proved", res
```

Use `--only PATTERN` (or `.prove(..., only=[...])`) to inspect individual obligation/ensure slices while
iterating; filtered runs return `"partial"` (exit 3) and never claim `PROVED`. Use
`--conflicts N` (`conflicts=`) to cap CaDiCaL conflicts per slice and `--max-unroll K`
(`max_unroll=`) to tune the per-branch symbolic loop unroll bound.
