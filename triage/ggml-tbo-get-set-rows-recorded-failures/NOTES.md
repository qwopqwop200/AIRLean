# llama.cpp `tbo_get_set_rows`: 448 failures in one recorded run

Classification: NOT REPRODUCED. Neither the recorder nor ggml is shown to cause it; no bug, no
fix. Most likely a transient GPU command-buffer error on 2026-12-10 (unproven: its stderr was
not kept).

## The original run

`out/targets/llamacpp/b13115/driver.log` (2026-12-10, before 07:14): `test-backend-ops test -b
MTL0 -o GET_ROWS,GET_ROWS_BACK,SET_ROWS` under the recorder (`snapshot_max` 8 MiB,
`dedupe_n` 2) recorded 8 dispatches of 2 kernels (`kernel_get_rows_f32`, `_q4_0`) and reported
448 failures. The first failure is the 8th test in the run order,
`GET_ROWS(type=f32,n=2,m=64,r=8500000)`; the 7 tests before it are f32 and q4_0 GET_ROWS. The 10
failures quoted in the log have ERR (normalised squared error) 1.7-2.4, about what an output
unrelated to the reference gives (stale buffer contents), not a slightly wrong kernel result.
Only this summary line was kept; the driver did not save stderr then (it does now,
and reports `command_buffer_failures`).

## Mechanism of the pattern

ggml-metal latches errors: when a command buffer does not complete,
`ggml-metal-context.m:277` sets `ctx->has_error`, and from then on `graph_compute` returns
`GGML_STATUS_FAILED` without encoding anything (`:475`) until the backend is recreated.
test-backend-ops keeps one backend for the whole run. So one failed command buffer in the 8th
test explains all of it: that test and every later one fail with stale outputs, and nothing
after it is dispatched (7 + 1 recorded launches, deduplicated to 8).

## Reruns (2026-12-12, M4 Pro, macOS 27.2, same tag b13115 rebuilt 2026-12-11)

`rerun.py`, three modes, `output_rerun.txt`:

| Mode | Tests | Failures | Recorded dispatches |
|---|---|---|---|
| no recorder | 491/491 passed | 0 | - |
| current recorder (`airlean.record.record`, the driver's settings) | 491/491 passed | 0 | 491 |
| recorder as of the original run | 491/491 passed | 0 | 491 |

GET_ROWS alone also passes without the recorder (258/258) and with the current one (258/258,
258 dispatches). The machine was loaded during the reruns as well (another GPU job, load
average 30-60).

## Conclusion

The recorder does not break these tests, today's or that day's, and ggml passes them; the
original failure was a single failed command buffer whose cause was not logged. The system log
of that morning shows dozens of concurrent `test-backend-ops` processes (other audits ran in
parallel) and no kernel GPU or jetsam messages. Nothing to fix in the recorder. If it recurs, the driver's `command_buffer_failures` field now carries the Metal
error.

Not checked: the exact binary of 2026-12-10 (`out/targets/llamacpp/b13115/build`, since
deleted) and possible uncommitted recorder changes in the main checkout at that hour.
