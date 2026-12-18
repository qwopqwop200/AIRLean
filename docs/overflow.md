# Static 32-bit address-overflow analysis (`airlean.overflow`)

`python -m airlean.overflow` looks for address computations (GEP indices and pointer offsets)
done in 32-bit (or narrower) integers that can wrap while the exact address is still inside a
buffer. For each such access it reports the smallest buffer it found that makes the wrap
happen, and the argument, thread-id and loop values that get there. It needs no GPU run and no
large allocation.

Tiers:
- A wrap that Lean finds in a thread of a recorded launch is **DEFINITE** ("Lean decides" below).
- A report of the search is **SUSPECT**: a lead for a reproduction, never a bug by itself.
  Whether the host ever passes such sizes is outside the kernel.

```
python -m airlean.overflow FILE.ll | DIR | LIB.metallib | RECORDING.jsonl  [-k REGEX]
       [--sample N] [--cap 64G] [--conflicts 50000] [--kernel-work 150]
       [--budget 600] [--index AIR_DIR] [--json OUT.jsonl]
       [--no-sibling-filter] [--all] [--jobs N]
```

Inputs:
- **`.ll` files** (or a directory of them). Compile with `-gline-tables-only` to get
  `file:line` for both the access and the wrapping operation.
- **metallibs**, one function at a time; `--jobs N` analyses N kernels at once in worker
  processes, with the same results in the same order.
- **recordings**: AIR is resolved via `linked_ll_for_dispatch` (linking visible/linked functions
  and dynamic libraries when present). Each distinct `(kernel, code, function constants)` runs the
  free-size SAT search once (with its function constants specialised and recorded `setBytes` values
  shown next to trigger values), and runs recorded-launch DEFINITE checks across all distinct
  `(grid, tptg, recorded constant values)` launches (up to 32 per kernel, keeping the first
  dispatch and prioritizing largest grids). `--index` names AIR directories for recordings of
  ahead-of-time compiled kernels (MLX).

One line is printed per report, sorted by the smallest triggering buffer. Its form (one line in
the output, wrapped here; brackets mark the parts that appear only when they apply):

```
SUSPECT overflow  KERNEL  ACCESS ARG: BITS-bit OP [FLAGS] at SITE wraps (exact VALUE);
  access at SITE; needs a buffer of >= SIZE [(proved > SIZE)] (>= N elements of E B);
  trigger: NAME=VALUE [(recorded VALUE)], ... [; also wraps: OP at SITE (>= SIZE), ...]  [TAGS]
```

- `ACCESS ARG`: the load, store, atomic or call and the buffer argument it addresses.
- `BITS-bit OP [FLAGS] at SITE`: the culprit, the narrow operation that wraps while its operands
  are still exact, with its `nsw`/`nuw` flags; `SITE` is `file:line` when the AIR has line
  tables, else the AIR line. `exact VALUE` is the value it would have without wrapping.
- `access at SITE`: where the access itself is.
- `needs a buffer of >= SIZE`: the smallest accessed buffer found that makes the wrap happen, in
  bytes and in elements of the access's size; "proved > SIZE" when a lower bound is proved.
- `trigger`: the model's values of the kernel arguments, constant-buffer scalars, function
  constants, thread-position builtins and loop counters, with the recorded value beside a
  scalar a recording gives.
- `also wraps`: other products on the same address that can wrap.
- `TAGS`: `data-dependent` (the offset uses a value loaded from device memory), `mixed-width`,
  `16-bit only` and `64-bit sibling` (the last two are hidden without `--all`).

A DEFINITE report names the kernel, the access, its argument and AIR line, the wrapped and the
exact 64-bit offset, and the thread of the recorded launch where it happens.

A summary line on stderr counts kernels, accesses, reports, hidden reports, undecided accesses,
kernels with errors and accesses Lean proved clean. `--json` writes one JSON object per analysed
kernel (summary fields plus its `reports` array of SUSPECT reports).
A missing or stale `overflowcheck`, a crash or a timeout stops the run with exit 4
([exit-codes.md](exit-codes.md)).

## Lean decides

Everything runs in Lean: `lake exe overflowcheck` (built by `airlean setup --lean`, using CaDiCaL
from the wheel bundle, `elan which cadical` in `lean/`, or `PATH`;
[lean.md](lean.md#32-bit-index-overflow-overflowlean-overflowchecklean) has the model and the
theorems). Before lowering, `Overflow/Inline.lean` performs bounded inlining of defined
same-module helper functions (`maxDepth = 4`, `maxCalls = 32`, `maxBlocks = 256`) so address
arithmetic inside helper routines is analyzed inline.
`airlean/overflow.py` sends each kernel's `.ll`, recorded launch and function
constants, and prints the answers. For each access:

1. **Clean.** An interval analysis with a checked certificate. An access it proves clean (no
   narrow value on the offset's computation wraps, under the realism assumptions below) is not
   searched (`clean_sound`, `acc_exact`).
2. **DEFINITE.** With a recording, the corner threads of the recorded launch run in the Lean
   model. A wrap there that reads no loaded data (nor a function constant or argument the
   recording has no value for), stays inside a buffer of at most `--cap` bytes and passes no
   `nsw`/`nuw` operation is printed as **DEFINITE overflow** (`run_sound`, `definite_sound`).
   A wrap on an `nsw`/`nuw` operation is undefined behaviour, which the compiler may evaluate in
   64 bits, so it is never DEFINITE.
3. **MAYWRAP.** Every other access is searched for a SUSPECT report (next section). So is every
   access of a kernel the interval analysis cannot analyse (the summary counts those kernels).
   A kernel Lean's AIR parser rejects is not searched: it is reported with an error, as not
   analysed.

The search also runs in `overflowcheck` (`lean/AIRLean/Overflow/Search.lean`; terms in
`Term.lean`, the checked solver calls in `Solve.lean`). `tests/test_overflow.py` pins its queries
and reports against frozen Lean answers in `tests/fixtures/lean_answers/overflow.json`.

## The search (SUSPECT reports)

1. **Values.** Each integer SSA value is tracked as a pair:
   - `W`: the IR value, a bit-vector of the IR width that wraps like the hardware;
   - `E`: the exact value, a 128-bit bit-vector that does not wrap.

   Both are built from the same sources: kernel scalar arguments; scalars loaded from `constant`
   buffers at constant or dynamic offsets (dynamic `constant` loads use realism ranges in free-size
   mode and count as data in recorded launches); function constants; thread-position builtins;
   loop counters; non-escaping private stack `alloca`s with constant-offset store-to-load
   forwarding (unforwarded written allocas stay unproven in interval analysis); and device-memory
   loads, which are unconstrained and tag the report `data-dependent`.

   Operations:
   - `sext`/`zext` extend `W` and keep `E`; `trunc` keeps `E`, so a narrowing cast is itself a
     wrap site; `(x << k) >> k` (C `short`/`char` arithmetic) also counts as one.
   - `add`/`sub`/`mul`/`shl` of 32 bits or fewer are candidate wrap sites. 64-bit arithmetic
     is assumed not to wrap.
   - `and`/`or`/`xor` and divisions are exact. A disjoint `or` with a constant counts as an
     `add`.
   - `W` is the low bits of `E` (one multiplier circuit for both), so "W != E" asks whether
     the high bits are non-zero.
2. **Control flow.** The checks a kernel makes on its own indices become constraints on both
   the IR and the exact values:
   - each access gets the branch conditions of its dominator chain, and the loop condition of
     every loop involved;
   - a header phi with an invariant step becomes `init + k * step`, with `k` a per-loop counter;
   - an accumulator stepped by a choice of two invariants (`acc += c ? a : b`, for example
     offsets stepped by a mask) becomes `init + j * a + (k - j) * b` with `0 <= j <= k`. This
     over-approximates (`j` is free, whatever pattern `c` follows); the trigger asks for few
     steps (`j <= 16`) in many iterations (`k >= 1024 j`, else `k >= 2 j`), so it is a thread for
     any pattern that takes `a` often enough. Any other accumulator becomes a choice between its
     entry value and one unrolled iteration; if it is a narrow add, sub, mul or shl and no wrap
     is found, the access is undecided, not clean;
   - a loop that runs while `x != y` (with `x` moving and `y` invariant) is strengthened to
     "x has not passed y";
   - both versions (`W` and `E`) of each condition must hold: a bounds check that passes only
     because its operands wrapped is not this bug class.
3. **Query.** For the byte offset of every load, store, atomic or pointer argument of a call
   into a buffer, CaDiCaL is asked for a model where all of these hold:
   - `0 <= E_off` and `E_off + size <= cap` (64 GiB by default);
   - `sext(W_off) != E_off`;
   - `E_off + size > 2^(w - 1)` where `w = min(widest narrow op, 32)` (e.g. `2^31` for 32-bit,
     `2^15` when only 16-bit arithmetic is involved, `2^7` for 8-bit); this removes models where
     huge intermediates cancel out, such as a wrapped product minus a large offset;
   - the path and loop conditions above.

   Queries are decided as `lake exe symbcheck` decides them: an unsatisfiable answer counts
   only when Lean's verified LRAT checker accepts CaDiCaL's proof (checked in parallel with the
   search), and a model only when the formula, evaluated in Lean, holds on it. Summands of the
   offset that contain no narrow arithmetic are folded into one free non-negative value `R`;
   before the report, `R` is set equal to those summands with the model's wrapping values
   fixed, so the reported offsets and trigger are a thread's. If no thread has those values,
   the access is undecided.
4. **Realism constraints** (assumptions, not proofs):
   - lane < 32 and SIMD-group index < 32;
   - 1 <= threads per threadgroup <= 1024 along each axis, and their product is at most 1024;
   - `lid < tptg`, `tgid < tgpg`, `tid < tpg`, `tid = tgid * tptg + lid`;
   - each grid dimension is below 2^31, and the whole grid has at most `cap` threads;
   - signed scalar arguments, constant-buffer scalars and function constants are >= 0;
   - 64-bit scalars, and every other 64-bit leaf (loaded data and call results included), are
     below 2^40 in magnitude;
   - a narrow `mul`/`shl` result is >= 0 (except when the kernel multiplies or shifts a
     negative constant, as in the mask `-1 << n`), and loop counters do not wrap.
5. **Minimisation.** A coordinate descent: free one source value at a time, substitute the
   others' values from the current model, and bisect the end address; repeat up to three
   rounds, then try other phi choices. A final `end < best` query gives a proved lower bound
   ("proved > X") when it is unsatisfiable. The reported size is the smallest trigger found, not
   always the true minimum.

   Limits count solver work, not seconds, so a kernel gives the same reports in every run on
   one toolchain: `--conflicts` for the first query of an access (20,000 for the others), a
   work budget for the minimisation of one access, and `--kernel-work` per kernel (no access is
   started past it). Each kernel has its own table of terms, so results do not depend on the
   kernels analysed before it. `--budget` (600 s) is the only wall-clock limit, a safety cap: a
   kernel that runs past it stops with an error, and the reports made before stand.
6. **Report.**
   - The culprit is an operation that wraps while its operands are still exact. A wrapping
     `mul`/`shl`/`trunc` is preferred over an `add`/`sub`: when the model's culprit is an
     `add`/`sub`, one more query asks for a model of the same size or smaller where a product
     on the address wraps the same way. A model with no such operation is dropped.
   - The `nsw`/`nuw` flags of the culprit are printed. A signed wrap is undefined behaviour, so
     the GPU compiler may compute it in 64 bits, and then nothing goes wrong at run time.
   - Other products on the same address that can wrap get their own short query and are listed
     as "also wraps".
   - Undecided queries (conflict limit reached) are retried with shuffled assertion orders and a
     smaller limit; those still undecided are counted, never reported.
   - Hidden unless `--all`: reports whose wrapping operations are all narrower than 32 bits
     (they need far more threads along one dimension than hosts launch), and kernels with a
     64-bit sibling in the same library (an `int`/`int32`/`uint`/`uint32`/`i32` token replaced by
     `long`/`int64`/`ulong`/`uint64`/`i64`, or a `large` variant such as MLX `..._large`,
     `large_...`, and `g1large_...`); `--no-sibling-filter` shows the latter only. (Recordings
     `.jsonl` carry no full library kernel listing, so the 64-bit sibling filter does not apply to
     `.jsonl` inputs.)

`tests/kernels/overflow_cases.metal` and `tests/test_overflow.py` pin the behaviour: flagged
32-bit products, unflagged 64-bit and bounded products, accumulators, the negative-constant
mask, the per-kernel work budget, and independence from earlier kernels.

## Confirming reports on the GPU: the large-stride family

`airlean/fuzz/large_stride.py` (`airlean fuzz --lib mlx --oracle large-stride`, see
[developer.md](developer.md#large-stride-oracle-32-bit-index-overflow)) turns reports of this kind into
CONFIRMED findings by running them on the GPU. Per op:

1. **Stride from the tile shape.** The wrapping term is `mult * L` for a row, sequence, head or
   batch stride L, where `mult` is the largest in-tile or per-step multiplier of the kernel (for
   example 31 for the last row of a 32-row tile). The trigger L is the smallest multiple of the
   alignment with `mult * L > INT32_MAX` (or `UINT32_MAX`); the control L is the largest with
   `mult * L + width - 1 <= limit` (`stride_pair`).
2. **View, not copy.** A view (`mx.as_strided`) of a zero buffer of about 1.5–4.4 GiB, filled by lazy
   slice updates so the peak is one buffer. Only the rows the view touches hold data.
3. **Exact reference.** Small integers or 0/1 data and analytic results, so the check is exact.
4. **Tiering.** CONFIRMED needs a wrong trigger, an exact control, an exact CPU stream or small
   contiguous copy, the same wrong positions in a second fresh process and, when the wrapped
   address lands inside the buffer (in front of the view), an exact run with the right values
   written there (landing proof). Anything else is SUSPECT.

For llama.cpp, `python -m airlean.targets.ggml audit --src LLAMA_CPP --families large-offset`
runs ggml ops on
the Metal backend against the CPU backend with operands whose byte offsets cross 2^31 and 2^32
(strided views and offset views into a sparse base buffer, and dense tensors past 4 GiB). Each
trigger has a control, the same case below 2^31 (`cases.control_of`); a wrong trigger is
CONFIRMED only when its control is exact (`runner.audit`).

## Limitations

- **Host-side truncations are invisible.** The analysis sees only the kernel: a size the host
  already narrowed, or a value narrowed before the kernel uses it, is not found.
- **Host guards are invisible.** Kernels the host launches only below 2^31 elements are
  flagged, for example PyTorch's elementwise and reduction kernels behind TensorIterator's
  32-bit indexing split, or kernels chosen by size with no 64-bit sibling in the name. On a
  PyTorch library most reports are of this kind; check the host before trying a repro.
- **One-buffer sizes.** The minimal size covers only the accessed buffer. A trigger can imply
  much larger other buffers, such as a huge grid or stride; the total-thread bound removes the
  worst of these.
- **Undecided accesses.** Products of two unknowns are hard to bit-blast; some accesses run out
  of conflicts or work. They are counted, never reported. A hard access can be undecided under
  one limit and found under a larger one, and results can change with the CaDiCaL version.
- **The minimum is not proved** unless "proved > X" is printed. The trigger is one model, not
  necessarily a launch a real host would make.
- **Realism constraints can hide bugs**: bugs that need negative strides, more than 2^31
  threads along one grid dimension, or wraps of a loop counter itself; accumulators other than
  `acc += c ? a : b` are followed for one iteration (undecided when nothing wraps there, never
  clean).
- **Bounded inter-procedural precision.** Defined same-module helper functions (including linked
  visible helpers) are inlined up to bounded caps (`maxDepth = 4`, `maxCalls = 32`,
  `maxBlocks = 256`; `Overflow/Inline.lean`). External calls or recursive/deep helpers past the
  inlining caps fall back conservatively to unproven in interval analysis (preventing false cleans)
  and offset 0 / unconstrained return values in the SAT search.
- **Data-dependent addresses** (an index loaded from device memory) are reported but tagged; the
  loaded value is unconstrained.
