# tinygrad Metal: bfloat16 `floor` / `ceil` / `round` / `%` / `//` fail to compile

Status: **real bug in the latest release (tinygrad 0.14.0), already fixed on master** by
tinygrad/tinygrad#18701 ("fix metal bf16 trunc", merged 2026-10-08, after 0.14.0 was released on
2026-08-24). Not a new bug; recorded so the ledger knows the release is affected.

## Symptom

On the METAL device, every bfloat16 op whose decomposition reuses a `trunc` result raises
`CompileError: ... cannot initialize a variable of type 'bfloat' with an rvalue of type 'float'`:
`Tensor.floor`, `ceil`, `round`, `%` (mod) and `//` (floor division) on bfloat16 tensors, for every
input value. The CPU device computes them correctly. `trunc` alone works (its result is stored
straight to memory).

```
$ python repro.py
floor            METAL: CompileError: program_source:19:10: error: cannot initialize a variable of type 'bfloat' with an rvalue of type 'float'
                 CPU:   [1.0, -3.0, 3.0, 100.0, -1.0]
...
RESULT: BUG REPRODUCED (5 ops fail on METAL)
```

`output_0.14.0.txt`: tinygrad 0.14.0 (PyPI), fresh process, Apple M4 Pro, macOS 27.2.
`output_master.txt`: tinygrad master 46a3ae90 (2026-12-09), same script: all five ops correct
(the version string printed there comes from the installed package metadata; the module path shows
the master checkout was imported).

## Root cause

tinygrad 0.14.0 `tinygrad/renderer/cstyle.py`:

- `CStyleLanguage.code_for_op[Ops.TRUNC]` (line 139) renders `trunc(x)`;
- `MetalRenderer.extra_matcher` (lines 367-371) upcasts bfloat16 `SQRT`, `EXP2`, `LOG2`, `SIN` to
  float because MSL has no bfloat overloads for them, but not `TRUNC`.

MSL has no `trunc(bfloat)` overload either, so `trunc(bfloat)` returns `float`, and float -> bfloat
is not an implicit conversion in an initialisation. Generated Metal for
`Tensor([1.5, -2.5], dtype=dtypes.bfloat16).floor()`:

```metal
bfloat val0 = (*(data1_2+0));
bfloat alu0 = trunc(val0);                                   // error: float -> bfloat
bfloat alu2 = ((val0<alu0)?(alu0+((bfloat)(-1.0f))):alu0);
```

Checked with `xcrun metal -std=metal4.0`: `bfloat a = trunc(v);` fails with the same message,
`bfloat a = v + v;` compiles.

Fix (upstream #18701): add `Ops.TRUNC` to the bfloat16 upcast pattern in `MetalRenderer.extra_matcher`.

## How it was found

AIRLean's tinygrad target driver, not part of this release (differential cases, `kind=flt`,
dtype bfloat16): 15 `error` cases, all with this message, in every knob configuration.

## Upstream

Fixed on master by #18701 (adds a `test_bf16_floor` regression test). No newer PyPI release yet, so
0.14.0 users are affected. Issues are disabled on tinygrad/tinygrad; searched PRs (`bf16 floor`,
`metal bf16`).
