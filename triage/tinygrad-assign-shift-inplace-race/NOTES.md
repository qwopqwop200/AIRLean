# tinygrad 0.14.0: assign from a shifted view of the same tensor races (fixed on master)

Status: **real bug in the latest release (tinygrad 0.14.0, PyPI), correct on master 840de9f
(2026-12-13)**, which copies the source first. Not reported upstream from here; the fix commit
was not identified (master rewrote scheduling, e.g. #19548 "rangeify").

## Symptom

```python
a = Tensor(np.arange(N, dtype=np.int32)).realize()
a.assign(a.pad(((1, 0),))[:N]).realize()      # expected: [0, 0, 1, 2, ..., N-2]
```

tinygrad 0.14.0 schedules this as one in-place kernel on `a`'s buffer. With `NOOPT=1`:

```metal
kernel void E_1048576(device int* data0_1048576, ...) {
  int gidx0 = gid.x;
  int val0 = ((0<gidx0)?*(data0_1048576+(gidx0+-1)):0);
  *(data0_1048576+gidx0) = val0;
}
```

Thread i reads element i-1, which thread i-1 writes, with nothing ordering the two. When the
write lands first, element i receives a[i-2]. `repro.py` (N = 2^22, NOOPT=1, 40 runs) saw wrong
elements in 11 and 10 of 40 runs (`output_0.14.0.txt`); on master 0 of 40 (`output_master.txt`).

With the default opts the kernel (`E_8192_32_4`: four elements per thread, element 4t-1 read by
thread t and written by thread t-1) has the same race; no wrong value was seen in 50 runs at N =
2^20, but the result depends on scheduling. `airlean check` also reports DEFINITE races for
`a.assign(a.roll(1))`, `c.assign(c[1:].pad(((0, 1),)))` and `d.assign(d + d.pad(((1, 0),))[:N])`
(each looked right in the one run checked; on master `airlean check` finds no race in any of the
three). `flip` and slice assignment (`b[:, 1:] = b[:, :-1]`) get a copy and have no race. The
64-bit RNG counter update in `Tensor._next_counter` is another instance under NOOPT=1 (`E_2`: both
threadgroups read word 0 and threadgroup 0 writes it; wrong only if the low word wraps while the
read is late, not observed in 3,000 tries; master stores the counter as one uint64).

## Why it is a bug

The tensor semantics of `assign` are "compute the value, then store it"; numpy gives
`[0, 0, 1, ...]`. In Metal, a read and a write of one address by different threads without
synchronisation is a data race and the result is unspecified.

Root cause: `fix_store_hazard` (`tinygrad/schedule/rangeify.py:62-69` at v0.14.0) inserts a copy
only when the source reaches the target's buffer through PERMUTE or FLIP, or through SHRINK when
the target itself is shrunk. A shift built from PAD and SHRINK of the whole target (or SHRINK and
PAD) is none of these, so the store stays in place.

## How it was found

`airlean check` over tinygrad 0.14.0's `test/backend/test_arange.py` reported DEFINITE `race` in
`E_2` (the RNG counter update, under NOOPT=1 in `TestIndexing`). Probing other self-referential
assigns found the shift, which shows wrong values. `airlean check` on `repro.py`-style programs
reports DEFINITE races in `E_65536` (NOOPT=1) and `E_512_32_4` (default opts).

Versions: tinygrad 0.14.0 (PyPI wheel), master 840de9f (source checkout); macOS 27.2, Apple M4 Pro.
