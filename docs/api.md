# Python API and pytest plugin

AIRLean can check one piece of a running Python program, a function call or a block, instead of
a whole program (`airlean check`), and a pytest plugin checks the GPU work of tests. Both record
the piece's GPU work into a recording of its own and analyse it with the same pipeline as the
command line (`airlean.run_pipeline`), so the tiers, the coverage block and the exit-status
rules of [findings.md](findings.md) and [usage.md#exit-codes](usage.md#exit-codes) hold unchanged.

## The public API

The names in this table are the public API; everything else is internal and may change in any
release. The API is frozen: it changes only compatibly within a major version, and a name that
is to go is deprecated first ([compat.md](compat.md#stability)). Pass arguments that have a
default, and dataclass fields that have a default, by keyword. `tests/contracts/api-v1.json`
holds the frozen signatures, which `tests/cli/test_contracts.py` checks.

| Name | What |
|---|---|
| `check(fn, *args, options=None, keep=False, **kwargs)` | Call `fn(*args, **kwargs)` with its GPU work recorded; return the `Analysis` of that work |
| `capture(options=None, keep=False)` | Context manager: record the block's GPU work; `cap.analysis`, `cap.findings`, and `cap.recording` after it |
| `Capture`, `NotRecordedError` | What `capture` yields; what both raise in a process that is not recorded |
| `run_pipeline(ds, rec=None, opts=None)`, `Options`, `Analysis` | The analysis of recorded dispatches, its options and result (`airlean/analyze.py`) |
| `load_jsonl(path, notes=None)`, `Dispatch`, `BufferBinding`, `Finding` | A recording's dispatches, and the finding type ([recording-format.md](recording-format.md)) |
| `KINDS`, `CONFIRMED`, `DEFINITE`, `SUSPECT` | Finding kinds and tiers ([findings.md](findings.md)) |
| `airlean.analyze.Coverage`, `airlean.errors.RunStatus` | `Analysis.coverage` and `Analysis.status` |
| `airlean.errors.exit_code(findings, status=None, fail_on=FAIL_ON)`, `FAIL_ON`, `OK`, `FINDINGS`, `USAGE`, `UNTRUSTED`, `TOOL`, `ToolError` | The command line's exit status of a result and tool-failure exception ([usage.md#exit-codes](usage.md#exit-codes)) |
| `airlean.client`: `running`, `seq`, `mark`, `region`, `paused`, `extent`, `rotate`, `END` | Marks, regions, pauses, range extents, and the `END` (`":end"`) region-suffix constant from inside a recorded program |
| `airlean.record.recorder.record(cmd, out_path, ...)` | Run a command under the recorder (with keyword-only options) |

`Analysis.findings` is sorted most severe first; `Analysis.bugs()` are the CONFIRMED and DEFINITE
ones; `Analysis.coverage` is the coverage block; `Analysis.status.untrusted` lists why the result
is incomplete (the reasons for exit 3). `airlean.errors.exit_code(a.findings, a.status)` gives
the command line's exit status for it. Lean decides every verdict: `check`, `capture` and
`run_pipeline` raise `airlean.errors.ToolError` (exit 4 on the command line) when `airlean-bin`
(or a required Lean tool) is not built or is stale (`airlean setup --lean`, or the macOS arm64
wheel, which carries it; [usage.md](usage.md#install)).

## The process must be recorded from its start

The recorder is a dylib that hooks Metal. It must be loaded when the process starts: a recorder
loaded later has not seen the Metal objects made before it, so its recording would be wrong in
ways it cannot detect, and Python cannot load it into itself anyway. In a process without it,
`check` and `capture` raise `NotRecordedError`; they do not re-run the piece in a child process,
because a function, its arguments and the program's state do not in general cross a process
boundary. Start the program under the recorder in one of these ways:

* `eval "$(airlean env)"` prints and sets the variables that make the programs this shell
  starts next record into one recording (`--out REC.jsonl` names it); then run the program from
  that shell. Every program the shell starts loads the recorder, so use a subshell:
  `( eval "$(airlean env)"; python my_script.py )`. `airlean analyze REC.jsonl` analyses
  whatever is left in that recording. Programs started through a SIP-protected shell such as
  `/bin/sh` lose the variables (macOS removes `DYLD_*` there).
* `pytest --airlean` starts pytest again under the recorder (below).
* `airlean check -- python my_script.py` records the whole program; `check` and `capture`
  inside it work too.

Linking the recorder into a C, C++ or Swift test binary (`-lmtlrec` with an `@rpath`) is not
available yet: the recorder's late-load check would read a linked recorder as
loaded late. Use `airlean env` for programs started from a shell you control.

## `airlean.check` and `airlean.capture`

```python
import mlx.core as mx
import airlean

kernel = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"],
                              source="uint i = thread_position_in_grid.x; out[i] = inp[i + 1] - inp[i];")

def diff(x):
    return kernel(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
                  output_shapes=[(4096,)], output_dtypes=[mx.float32])

a = airlean.check(diff, mx.arange(4096, dtype=mx.float32))
for f in a.bugs():
    print(f.tier, f.kind, f.kernel, f.message)     # CONFIRMED and DEFINITE oob-read

with airlean.capture() as cap:
    mx.eval(mx.softmax(mx.ones((8, 8)), axis=-1))
assert not cap.findings and cap.analysis.coverage.launches
```

What `check` does, in order:

1. It evaluates the MLX arrays among the arguments and synchronizes MLX and PyTorch (MPS), when
   they are imported, so no GPU work is in flight and the inputs are exact.
2. It moves the recorder to a recording of its own as a new process image (`mtlrec_rotate`,
   below), which writes a `rotated` note and `exit` line in the main recording's meta file.
3. It calls `fn`, evaluates the MLX arrays in its result, and synchronizes again.
4. It moves the recorder to a scratch recording and analyses the piece's recording in this
   process, with this thread's GPU work paused and AIRLean's own child processes started
   without the recorder, so AIRLean does not record its own replays.
5. It moves the recorder back to the main recording, as a new process image, and deletes the
   piece's folder (under [`<out>`](usage.md#output-directory)`/recordings/api/`) unless `keep=True`.

`capture` does the same for a block: evaluate the results you care about inside it, because GPU
work that MLX has not run when the block ends is not part of it. An exception from `fn` or the
block propagates unanalysed. The main recording stays whole: `airlean analyze` on it reports no
gap, and its coverage block names the parts that went to recordings of their own.

`options` is an `airlean.Options`. The default runs stage B in this process
(`Options(workers=1)`): a worker pool starts its processes with `spawn`, which imports the
program's main module again, so a script without an `if __name__ == "__main__":` guard would
run again in every worker. Scripts with the guard, and pytest, can pass `Options(workers=8)`.

Limits: call them from one thread, while no other thread encodes GPU work. The program's other
threads go on being recorded into whichever recording is current. A command buffer the program
keeps open across the start or the end of a piece (other than MLX's and PyTorch's, which the
synchronization commits) would leave its first events in the other file, and the ordering
checker would not know its queue.

## `airlean.client`

`airlean.client` talks to the recorder from inside a recorded program. Every function except
`rotate` does nothing (or returns `False` / `None`) when the process is not recorded, so a
program can call them unconditionally.

| Function | What |
|---|---|
| `running()` | Whether this process is recorded |
| `seq()` | Sequence number of the next dispatch of this process image |
| `mark(label)` | A mark at the current dispatch position; `airlean analyze REC --after-mark LABEL` / `--before-mark LABEL` select launches by marks |
| `region(label)` | Context manager: marks `LABEL` and `LABEL:end` around the block |
| `END` | Exported helper constant (`":end"`) appended to `label` by `region(label)` |
| `paused()` | Context manager: this thread's Metal calls in the block are not recorded, and the recording has no note of them. Use it only around work that is not to be checked |
| `extent(buffer, offset, nbytes)` | Context manager: for launches encoded in the block, a binding of MTLBuffer `buffer` whose offset lies in `[offset, offset + nbytes)` (range validation runs only while recorded: `addr`, `offset`, `nbytes`, and `offset + nbytes` must be in `[0, 2^64)`, else `ValueError`; `buffer` address `0` and ranges where `offset + nbytes` exceeds the buffer's allocation length are silently ignored by the recorder) may address only those bytes (below) |
| `rotate(path)` | Move the recorder to another recording, as `check` does; raises `RuntimeError` when not recorded or when rotation fails |

`buffer` is the MTLBuffer's address as an `int` (PyTorch MPS: `t.untyped_storage().data_ptr()`)
or a PyObjC `MTLBuffer`. Range extents are for programs whose tensors share one MTLBuffer, such
as ggml, where reading past one tensor stays inside the buffer and so is invisible to shader
validation and to the whole-buffer bound. A value read outside the range that reaches an
address, a branch, a divisor or a store into a tensor is reported as `oob-annotated`. The range
is the program's word: a wrong range gives a wrong finding. So the kind is separate, its message
says "per the program's annotation", no rule makes it CONFIRMED, and it is in the preview gate:
SUSPECT unless the analysis runs with `--preview` (`Options(preview=True)`). A tensor extent the
recorder knows (PyTorch) wins over an annotation on the same binding.

## The recorder's exported functions

`airlean.client` calls these C functions of the recorder dylib (`airlean/record/interpose.m`).
A C or C++ program can call them through `dlsym(RTLD_DEFAULT, "mtlrec_mark")`, which needs no
link dependency and finds nothing when the program is not recorded. There is no header: the signatures below are the C interface, frozen like the Python API.
The recorder's other exported functions (`mtlrec_extent_push`, `mtlrec_extent_pop`, and
`mtlrec_extent_out`, used by `airlean/record/pyhook/_airlean_torch_extents.py`) are internal and
not part of the frozen C API.

| Function | What |
|---|---|
| `void mtlrec_mark(const char *label)` | A meta `mark` line with the next dispatch's `seq` |
| `long mtlrec_seq(void)` | The next dispatch's `seq`; -1 when not recording |
| `void mtlrec_pause(void)`, `void mtlrec_resume(void)` | Pause and resume recording on the calling thread (they nest) |
| `void mtlrec_extent_range(unsigned long long buf, unsigned long long offset, unsigned long long nbytes)` | Declare a range extent of MTLBuffer `buf` |
| `void mtlrec_extent_range_end(unsigned long long buf, unsigned long long offset)` | End the newest range of `buf` that starts at `offset` |
| `int mtlrec_rotate(const char *path)` | Go on recording into `path` as a new process image; 0, or -1 not recording (not started, ended, or fork child) or `path` is `NULL`/empty, -2 GPU work recorded earlier still running after 5 s (or opaque encoder active / pending-table OOM), -3 cannot open `path` or an active side file (or allocate its path) |

`mtlrec_rotate` ends the current files with a `rotated` note and the image's `exit` line and starts `path` with a
start line (a new epoch, counters from 0, a fresh snapshot budget), the library manifest lines
and, if there was one, the late-load note (when a shared blob store is active, `.blobs` is kept
rather than rotated). Buffers, used again in the new file, write their
`buffer` event again. It waits for every command buffer with recorded work to complete, because
the lines written at completion (GPU snapshots, after snapshots, invalid lines) carry the
dispatch's `seq`, which in the new image would name another dispatch.

## pytest plugin

The package registers a pytest plugin (`pytest11` entry point `airlean`; `-p no:airlean` turns
it off). It does nothing unless asked:

* `pytest --airlean` checks every test;
* without the option, tests marked `@pytest.mark.airlean` are checked.

```python
import pytest

@pytest.mark.airlean
def test_layer_norm():
    ...
```

When pytest was not started under the recorder, the plugin starts it again in the same process
under the recorder, with the same arguments: with `--airlean` before collecting the tests, for
marked tests after collecting them (they are then collected twice). A pytest started under
`airlean env` is used as it is. With pytest-xdist (`-n`), passing `--airlean` restarts the
controller once under the recorder with a shared blob store so every worker inherits
`DYLD_INSERT_LIBRARIES`, whereas under `airlean env` the existing recorder session is reused
without restarting; in both cases each worker records in its own isolated subfolder and the
controller aggregates worker summaries and wall-clock overhead in the terminal report.

For each checked test, the GPU work of its call phase (not its fixtures' setup and teardown) is
recorded into a recording of its own, analysed when the test ends, and the recording is deleted
(`--airlean-keep` keeps them). Available plugin options:

| Option | What |
|---|---|
| `--airlean` | Check every test (otherwise only tests marked `@pytest.mark.airlean` are checked) |
| `--airlean-keep` | Keep per-test recordings after analysis |
| `--airlean-fail-on TIERS` | Comma-separated tiers that fail a test (default `confirmed,definite`) |
| `--airlean-json FILE` | Write aggregated schema-v1 findings JSON with per-test `nodeid` attribution |
| `--airlean-sarif FILE` | Write aggregated SARIF 2.1.0 report across checked tests |
| `--airlean-html FILE` | Write aggregated standalone offline HTML report across checked tests |
| `--airlean-no-gpu` | Disable stage A GPU replay during per-test analysis |
| `--airlean-no-hazard` | Disable inter-dispatch hazard analysis during per-test analysis |
| `--airlean-quick` | Use quick mode (`threadgroups="auto"`, `sem_time_limit=10`, `max_per_kernel=2`, `diffexec_sample=0`) for per-test analysis |
| `--airlean-suppress FILE` | Apply a suppression TOML file (suppressed findings do not fail tests) |

Then:

* a finding at one of the `--airlean-fail-on` tiers (default `confirmed,definite`) fails the
  test (unless suppressed by `--airlean-suppress`), with the findings as the failure message; a test that failed by itself keeps its own
  failure, and the findings are added to its report;
* an analysis AIRLean could not finish (a tool failure, exit 4 on the command line, such as a
  missing or stale Lean binary, a Lean witness-replay refutation, or an internal analysis exception) fails
  the test the same way: its lack of findings says nothing
  ([usage.md#exit-codes](usage.md#exit-codes));
* the "AIRLean" section of the summary lists each checked test with findings or with launches
  not fully analysed, and says why a test's check is incomplete (for example "nothing was
  recorded" for a test without GPU work). These do not fail the test.

When the plugin restarted pytest itself under the recorder, GPU work outside checked tests goes to
an idle recording that is deleted and replaced after each checked test, so it does not grow; the session folder
(under `<out>/recordings/pytest/`) is deleted at the end unless `--airlean-keep` is passed.

### Overhead

| Run | Wall time (median of 3) | pytest's own time |
|---|---|---|
| `pytest test_small_mlx.py` (10 tests) | 1.25 s | 0.59 s |
| `pytest --airlean test_small_mlx.py` | 16.4 s | 15.0 s, about 1.4 s per test |

Ten small MLX 0.32.4 tests, each evaluating its result: five unary ops, a 64x64 matmul, softmax,
a sum, `mx.fast.layer_norm` and an `mx.fast.metal_kernel` kernel on 64x64 floats; Apple M4 Pro,
macOS 27.2, the machine shared with other work (1-minute load about 6). The wall time includes
starting pytest again under the recorder; the first run, with an empty kernel cache, took 17.9
s. Almost all of the time is the analysis of each test's launches (stages A and B),
so it grows with the number of distinct launches a test makes, not with its data size. In this
file `test_layer_norm` fails under the plugin: its 64-float rows hit a real MLX 0.32.4 bug
(ml-explore/mlx#4772, a DEFINITE oob-write), which `airlean check` reports too.

## MCP stdio server (`airlean mcp`)

`airlean mcp` runs a read-only Model Context Protocol (MCP) server over stdio using JSON-RPC 2.0
(newline-delimited JSON by default, or `Content-Length` framing when a client sends framed
requests). It exposes five strictly read/check-only tools and never executes arbitrary shell
commands or user programs:

| Tool | What |
|---|---|
| `doctor` | Environment diagnostics (`probes`: optional boolean) — Metal toolchain, GPU, hardware profile, recorder, and Lean deciders |
| `kernel` | Check one standalone `.metal`/`.metallib` file (`path`) or inline Metal source (`source`, mutually exclusive with `path`) with `kernel`, optional `grid` (default `[64, 1, 1]`), `threadgroup` (default `[min(grid[0], 64), 1, 1]`), `buffers`, `no_gpu`, and `stage` (`all\|a\|b`); runs with `diffexec=False, canaries=False, workers=1` |
| `analyze` | Analyse an existing `.jsonl` `recording` (optional `no_gpu`, `stage` in `all\|a\|b\|hazard`, `seq`, `max_launches`; runs with `diffexec=False, canaries=False, workers=1`) and return structured findings, coverage, and summary |
| `explain` | Explain finding index `finding` (0-based, default `0`) of `seq` in `recording` with its witness trace (optional `last`, default `30`; `causal_slice`, default `false`) and optional verified advisory `patch` |
| `verify` | Independently re-verify one or more witness certificate JSON `paths` in Lean (optional `rcp` table and `recording` override) |

Every `tools/call` response returns a `content` text block containing serialized JSON alongside `structuredContent`, and sets `isError: true` with `{"error", "error_type"}` on failure.

Example MCP client configuration (Claude Desktop, Cursor, or any stdio MCP host):

```json
{
  "mcpServers": {
    "airlean": {
      "command": "airlean",
      "args": ["mcp"]
    }
  }
}
```
