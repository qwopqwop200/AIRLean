# torch float32 scatter_reduce / index_reduce lose updates at signed zeros (BUGS.md N11)

**Classification: bug in the latest release (2.15.0), fixed on main as a side effect (pytorch/pytorch#202890), not on `release/2.15`. No issue describes this symptom.**

## Symptom

On MPS, float32 `index_reduce` and `scatter_reduce` with `amin`, `amax`, `prod` or `mean` drop an
update when the target element holds a zero and another update writes the zero of the other
sign, or a subnormal (equal to 0 after flush-to-zero):

```
x = torch.zeros(n, 1, device="mps")
src = [[-0.0], [-1.0]] per row; idx = [r, r] per row
x.index_reduce(0, idx, src, "amin")   # -0.0 for every row; CPU: -1.0
```

`output_torch215.txt`: `index_reduce` amin/amax are wrong for all 65536 rows on 30/30 runs.
`scatter_reduce` goes wrong only intermittently, because its two updates to an element sit in
different SIMD groups. Over 600 runs of the fuzz case under GPU load, 129 were wrong
(`output_fuzz_repro_torch215_under_load.txt`). In a replay of the recorded launch it was
943/1500. Controls with no zero or subnormal are always right.

- 2.9.1 (MPSGraph): `scatter_reduce` is right, and `index_reduce` has no MPS kernel, so this is a regression.
- Nightly 2.17.0.dev20261209 (main): right in every case, including 1000 runs of the fuzz case under load.

## Root cause

`c10/metal/atomic.h` (v2.15.0), `atomic_binary_op_helper`, runs a CAS loop directly on
`atomic<float>`:

```
auto old = atomic_load_explicit(ptr, relaxed);
do { val = op(old, value); } while (!atomic_compare_exchange_weak_explicit(ptr, &old, val, relaxed, relaxed));
```

In the shipped metallib, the success test of that loop is a float comparison of the returned value:

```
%81 = call float @air.atomic.global.cmpxchg.weak.f32(..., float* %10, float %80, ...)
%82 = fcmp ueq float %72, %81
br i1 %82, label %exit, label %loop
```

The hardware exchange compares bit patterns: `cas_probe.py` shows that on M4 a CAS expecting
`0x00000000` does not store over `0x80000000` or `0x00000001`. The loop's own test, however, is
`ueq`, under which -0.0 == +0.0 and a flushed subnormal == 0. That test says "succeeded", so the
thread leaves the loop with nothing stored.

Example trace for min(+0, -0, -1):
1. Thread A stores -0.
2. Thread B expected +0, so its exchange fails.
3. B's `fcmp ueq` reports success, and the -1 is lost.

`ueq` also treats a stored NaN as equal to anything. That matters less, because NaN is the right
min/max result anyway.

The lowering depends on the compiler. The current offline compiler (metalfe-32023.922) emits
`bitcast` + `icmp eq i32` for the same source, so compiling `ScatterGather.metal` at v2.15.0
today does not reproduce the bug. Only the shipped binary does.

All 20 functions in the 2.15 metallib that do a float `cmpxchg` use the `fcmp` test:
- scatter amin/amax/prod, dense and strided;
- index_reduce amin/amax/prod/mean.

## Fix on main

#202890 (2026-11-01, "Propagate NaN in index_reduce amin/amax ...") changed the loop to run on
`atomic<uint>` with `as_type` conversions. The success test is now bitwise whatever the compiler
does. The PR says it was written because the float CAS spins forever on M1 once a NaN is stored,
so the lost-update symptom here is not described anywhere. The change is not on `release/2.15`,
so a 2.15.x release would need it cherry-picked.

## How the tool finds it

1. **API fuzzer.** The new `scatter_reduce` op family produces CONFIRMED and SUSPECT
   (nondeterministic) mismatches on 2.15.0, now labelled `known: N11`.
2. **Static AIR lint `float-cas-compare`.** It flags the recorded 2.15 launch as DEFINITE. The
   same script on the nightly gives no findings.
3. **GPU replay** of the recorded `scatter_amin_dense_float_long` launch on its own: 943/1500
   runs wrong.
