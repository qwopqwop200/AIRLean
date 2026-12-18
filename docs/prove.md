# Prove mode: `airlean prove`

`airlean prove KERNEL.metal SPEC` decides whether one kernel meets a specification you write:
what every element of its output buffers must hold after a launch, for **every** content of its
input buffers and **every** schedule of its threads, in the semantics of AIR that AIRLean's Lean
model defines (`lean/AIRLean/Sem`, [lean.md](lean.md)). The kernel is the AIR Apple's compiler
makes from your source, compiled as `airlean kernel` compiles it (fast math, `mathMode` 2).

```
$ airlean prove examples/prove/reduce.metal examples/prove/reduce.spec
PROVED: reduce_sum (examples/prove/reduce.metal, examples/prove/reduce.spec)
  certificate: checked, not saved (--cert DIR)
  times (ms): check 740, samples 20, sat 2309, symbolic 5
```

The answer is one of:

| Answer | Exit | Meaning |
|---|---|---|
| `PROVED` | 0 | The goal *requires imply obligations and ensures* holds for every input: either it simplified directly to the constant true (`mode: "trivial"`, no solver needed; without `--cert`, prints `certificate: none: the goal is the constant true`), or CaDiCaL showed its negation unsatisfiable and Lean's verified LRAT checker accepted the proof. `--cert DIR` saves `DIR/manifest.json` plus, for non-trivial proofs, the CNF and LRAT proof (`DIR/formula.cnf`, `DIR/proof.lrat`, or `DIR/slices/<i>.{cnf,lrat}` with `--slice`); `--check-cert DIR` checks a saved proof instead of solving |
| `REFUTED` | 1 | Inputs that satisfy every `require` on which the Lean semantics faults (an out-of-bounds read, a division by zero, ...) or ends with memory that breaks an `ensure`. The inputs are printed (`--json FILE` has the outputs too). A kernel prove mode cannot evaluate symbolically (see Limits) is still run on the random inputs, so it can be refuted too (`symbolic` in the JSON says why it cannot be proved). With `--gpu` a wrong-result counterexample is replayed on the GPU: `gpu: confirmed` when the GPU returns the same buffers as the Lean semantics |
| `UNKNOWN` | 3 | Not decided: an unsupported construct, a possible race, threads that wait at different barriers, the solver's time limit, or a solver model the concrete semantics does not confirm. Never a guess |

Exit 2 is a usage error (a spec that does not parse or type-check, a `.metal` file that does not
compile). Exit 4 is a tool failure: `proveCheck` (`lean/ProveCheck.lean`) is not built or is
stale (`airlean setup --lean` builds it; `airlean doctor` lists it), no CaDiCaL binary is found
(wheel-bundled binary, `elan which cadical` in `lean/`, or `cadical` on `PATH`), or `proveCheck`
gave an answer AIRLean cannot read. Compiling a `.metal` file needs the Metal toolchain; an AIR
`.ll` file is read as it is.

| Option | Meaning |
|---|---|
| `--timeout S` | CaDiCaL's time limit in seconds (default 60); reaching it gives `UNKNOWN` |
| `--samples N` | Random inputs run through the concrete evaluator before solving (default 16; step 4 of "How it works") |
| `--seed SEED` | Seed of those random inputs (default 1) |
| `-D`, `--define NAME[=VAL]` | Preprocessor macro passed when compiling a `.metal` file (repeatable) |
| `--fc INDEX=TYPE:VALUE` | Function constant value for `[[function_constant(INDEX)]]` (repeatable, same syntax as `airlean kernel --fc`, e.g. `--fc 0=bool:true --fc 1=uint32:4`) |
| `--jobs N` | Parallel CaDiCaL workers when slicing multi-goal proofs (default 4) |
| `--slice` / `--no-slice` | Force or disable per-goal parallel CaDiCaL slicing (default: enabled for multi-goal proofs unless `--cert`/`--check-cert` is used without `--slice`) |
| `--cert DIR` | Save `manifest.json` (SHA-256-bound) plus, for non-trivial proofs, the CNF(s) and checked LRAT proof(s) (`formula.cnf` + `proof.lrat`, or `slices/<i>.{cnf,lrat}` with `--slice`; trivial goals write `manifest.json` with `mode: "trivial"` and no CNF/LRAT files) |
| `--check-cert DIR` | Verify `manifest.json` against the current source, compiled AIR, spec, `-D` defines, `--fc` constants, and compile options, then re-derive the formula(s) and check the saved LRAT proof(s) with Lean's verified LRAT checker: `PROVED` when all accept, else `UNKNOWN` |
| `--gpu` | Replay a `REFUTED` answer's inputs on the GPU (see the table above) |
| `--json FILE` | Also write the result as JSON |
| `--debug` | Print the traceback of an AIRLean error |

## Writing a spec

One statement per line, `#` starts a comment.

```
kernel add_u32                 # the kernel function
grid 256                       # threads in the grid (x [y z]), as dispatchThreads
threadgroup 64                 # threads per threadgroup (x [y z])
buffer 0 a u32[256]            # [[buffer(0)]]: 256 u32, any contents
buffer 1 b u32[256]
buffer 2 out u32[256]
buffer 3 n u32                 # one u32, any value; `n` reads n[0]
buffer 4 k u32 = 7             # fixed contents (one value per element)
threadgroup_memory 0 256       # [[threadgroup(0)]]: 256 bytes
const N = 256                  # a named constant
require n <= N                 # inputs considered (any number of lines)
ensure for i in 0..N: out[i] == (i < n ? a[i] + b[i] : old(out[i]))
```

* Element types: `u8 u16 u32 u64 i8 i16 i32 i64 f16 bf16 f32`. Every buffer argument the kernel
  uses must be given; a buffer that is not fixed has arbitrary contents, outputs included.
* In a `require`, `b[e]` is the element before the launch; in an `ensure`, after it, and
  `old(...)` reads before it. An index past the end of a buffer reads 0.
* `for v in lo..hi:` repeats a condition for `v = lo .. hi-1` (constants; nest them freely).
* Operators as in C, with C's precedence (so `x == a ^ b` is `(x == a) ^ b`):
  `?: || && | ^ & == != < <= > >= << >> + - * / %`, unary `- ! ~`. Integers wrap at their width;
  comparisons, `/`, `%` and `>>` are signed for `iN`. `/` and `%` by zero follow SMT-LIB (all
  ones, the dividend). Both operands have one type: a literal takes the other operand's type
  (it must fit), and loop variables and constants take any integer type; otherwise convert with
  `u32(x)`, `i64(x)`, `f32(x)`, ... (integers are truncated or extended by their own sign; int
  to float and float to float convert as AIR does).
* Floats are bit-exact IEEE values of the Lean float model (`Sem/Float`): non-approximate `+ - * /`
  round once (to nearest even, subnormals flushed when the module is compiled with denormals off),
  `fma(a, b, c)` rounds once, `< <= > >=` are IEEE ordered comparisons, and `==` / `!=` compare
  **bit patterns** (so a NaN equals the same NaN, and `-0 != 0`). `bits(x)` is the pattern as an
  unsigned integer. Instructions flagged as approximate by `Sem/ApproxRules.lean` (including
  fast/relaxed `fcmp`, fast-math float contractions, and `udiv`/`urem` under the constant-dividend
  hardware anomaly) are not treated as exact: prove mode returns `UNKNOWN` rather than proving or
  refuting through them.
* `sum(k, lo, hi, e)` adds `e` for `k = lo .. hi-1`; `min`, `max`, `select(c, a, b)`; float
  built-ins `fabs`, `fmin`, `fmax`, `floor`, `ceil`, `trunc`, `rint`, `round`, `saturate`, and
  `sqrt`.

The [examples](../examples/prove/) are complete specs: a bounds-checked add (`add`), a gather
from an index buffer (`gather`) and the same without the check (`gather_unchecked`, REFUTED: an
index past the end reads outside `src`), a threadgroup tree reduction with barriers (`reduce`), the same over four threadgroups
(`reduce_groups`) and the loop stopping one step early (`reduce_short`, REFUTED), a prefix scan (`scan`), a hash of shifts,
rotates and multiplies (`bits`), a float `fma` (`axpy`), and a scatter to computed indexes
(`scatter`, REFUTED: `idx` is unconstrained, so an index past the end of `out` writes out of
bounds, caught immediately by concrete samples and modelled symbolically by `scatterStore`). `index.metal` gathers
through 32- and 16-bit indexes: a signed index shifted by a constant into a pointer offset into
the buffer (`index_shift`; `index_shift_wide`, REFUTED, declares the buffer too short for it) and
a zero-extended `ushort` (`index_u16`).

`int` arithmetic in Metal must not overflow: the AIR carries `nsw`, and an overflow is poison.
Prove mode treats every such overflow as a failed obligation, so a signed reduction needs a
`require` that bounds its inputs (`reduce.spec`).

## How it works

1. **Symbolic evaluation** (`lean/AIRLean/Prove/{Exec,Codec,Simd,Run}.lean`). The kernel's code, as
   `Sem.Eval.prepare` lays it out for the concrete evaluator, runs one instruction at a time on
   symbolic values (scalars, pointers, vectors, and aggregates): bit-vector terms over the input
   bytes (`Symb.Formula` nodes, shared by construction). Float operations are unknowns of the
   formula named by their operation and operands, so equal float expressions are equal terms. A
   branch on a symbolic condition forks the thread; the paths are merged at the next barrier or
   SIMD-group collective. Inside each barrier interval, threads run until they exit, reach a
   barrier, or arrive at a SIMD-group collective (`runEpochLoop`), and waiting SIMD groups fire
   deterministically via `Prove/Simd.lean` (`symCombine`) without ending the race-check epoch. What
   the concrete step would turn into poison or a fault (a signed overflow under `nsw`, a shift by
   the width, a division by zero, an access out of bounds, or reading an inactive lane in a SIMD
   shuffle) becomes an **obligation** that must hold. A load or store at a computed offset
   `(k + ext(y)) * size` (element `size` a power of two), with `y` an index of any width extended
   by `zext` or `sext`, accesses element `j` when `y = j - k` at `y`'s own width (with `j - k < 2 ^ width`
   so narrow indices never wrap into a second element), and a term compared with a constant is
   compared at its own width (`x + c = j` is `x = j - c`, `zext x = j` is `x = j`), so a 32-bit
   index and the spec's index for it give the same small comparisons. A symbolic-offset store
   (scatter) emits an in-bounds obligation, updates each candidate byte conditionally with `ite`,
   and records its per-byte write guard (`wcond`).
2. **Race check.** In each barrier interval (accumulated across all SIMD-group collective rounds in
   that interval) no byte one thread writes may be read or written by another (`Phases.RaceFree` on
   the byte footprints, a load at a computed index counting as a read of the whole buffer).
   Unconditional conflicting writes fail immediately; symbolic scatter writes emit linear-size
   (`O(T)`) non-overlap obligations (`¬(prev ∧ guard)` for write-write and `¬guard` against reads
   or gathered regions of other threads), proved sound in `Prove.raceCheck_ok`. Then
   `Phases.phased_det` says every schedule of the launch ends with the memory of this phased run. A
   launch of several threadgroups runs them one after another (the threads of all of them as one
   group when the kernel has no barrier, collective, or threadgroup memory), and no device byte one
   threadgroup writes may be read or written by another, so their order does not matter.
3. **The goal** `requires → obligations ∧ ensures` (the spec elaborated on its own DAG first,
   its after-bytes then replaced by the symbolic final bytes) is augmented with sound
   division-bound facts (`Symb.Prog.withDivFacts`), simplified and bit-blasted (`Symb.Prog.cnfS`),
   and decided by CaDiCaL — either as a single formula (`proveOKSym`) or split into per-obligation
   and per-`ensure` slices solved in parallel across `--jobs` workers (`proveOKSliced`) — and each
   proof is checked by Lean's verified LRAT checker (`Symb.Prog.holds_of_check_divFacts`).
   Symbolic path exploration also prunes infeasible branch and `switch` arms whose guard
   contradicts the active path condition (`RunSem.ex_branch_pruned`), avoiding exponential path
   blowup on repeated guards.
4. **Concrete runs.** Before solving, `--samples` random inputs (default 16) run through the
   concrete Lean evaluator (`Sem.GroupEval` threads under `Sem.Group`'s scheduler, as
   `lake exe leaneval`); each run checks that the symbolic evaluation predicts every byte of
   every buffer, and is a counterexample if it breaks the spec. A solver model is run the same
   way before it is reported. A disagreement is `UNKNOWN`, never an answer. A run that used a
   value the semantics leaves open (undef, an approximate float result, threadgroup memory read
   before it is written, an inactive lane of a SIMD-group function) shows nothing. When step 1
   fails (an unsupported construct, a possible race), the random inputs still run, and one on
   which the kernel faults or breaks an `ensure` is a `REFUTED` answer.

## What is trusted

A PROVED answer rests on `Prove.prove_sound`, `Prove.prove_sound_sliced`,
`Prove.prove_sound_order_indep`, and `Prove.prove_sound_grid` (`lean/AIRLean/Prove/Sound.lean` and
`lean/AIRLean/Prove/CrossRace.lean`, no axioms beyond Lean's standard three): `proveCheck` answers
PROVED only when `Prove.proveOKSym` or `Prove.proveOKSliced` accepts the run (the DAG's
well-formedness checks, the pruned formula(s) with `withDivFacts`, Lean's LRAT check of the
solver's proof(s), and pairwise disjoint inter-threadgroup device footprints `Ctx.crossRace`), and
then, on every input that has the launch's fixed bytes and meets the `require`s, every complete
execution of every threadgroup under any threadgroup schedule (`Phases.phased_det`), any
permutation of threadgroups (`order_exec_det`), and any concurrent grid-level interleaving of all
threadgroups (`grid_det_of_runFp`, via `Grid.grid_seq_det` and `Grid.tg_det`) has every thread
return, ends with the same final device memory (all accesses in bounds), and meets the `ensure`s.
The symbolic evaluator, path pruning, path merging, race checks, cross-threadgroup footprint
disjointness, and term builder are proved against `Sem.Eval.step` ([lean.md](lean.md), "Prove mode").

Still trusted:

* The Lean model of AIR (`Sem`), its approximation gate (`Sem/ApproxRules.lean`, `withRules`/`analyze`),
  its parser, and Apple's compiler producing the AIR that runs.
* The spec's meaning: the elaborator (`Prove/Spec.lean`) turns the spec into conditions over the
  bytes before and after the launch (`specPart`); the theorem is about those conditions.
* Executions in which some thread faults or waits forever are outside the theorem (it covers
  executions in which every thread halts; the scheduler's clean runs are such executions,
  `Group.loop_star`).
* Not trusted: CaDiCaL (its proof is checked), the trimming of the proof before the check. The
  random concrete runs remain as a second check of the evaluator.
* Certificate integrity (`--cert` / `--check-cert`): `manifest.json` binds the saved proof
  artifacts to the SHA-256 digests of the spec, compiled AIR, `.metal` source (when compiled),
  `-D` defines, `--fc` function constants, compile options, and the saved proof artifact checksums;
  any mismatch is rejected before checking.

## Limits

Not evaluated symbolically (the answer is `UNKNOWN`, or `REFUTED` when a random input breaks the
spec): atomics, `simdgroup_matrix` multiply-accumulate,
loads or stores at computed offsets of elements whose size is not a power of two,
pointer-integer casts (`ptrtoint`/`inttoptr`), `memcpy`/`memset` with non-constant lengths or offsets,
approximate float functions and instructions flagged by `Sem/ApproxRules.lean` (such as
fast/relaxed `fcmp`, fast-math float contractions, and `udiv`/`urem` subject to the
constant-dividend hardware anomaly), `double`, loops whose
trip count depends on the inputs, more than 512 paths per thread and interval. Proved constructs
include vector and aggregate values in registers and memory (`float4`, `half4`, `uint4`, packed
`<N x i1>`, structs, arrays, `extractelement`/`insertelement` with constant or dynamic indices,
`shufflevector`, `extractvalue`/`insertvalue`, and `bitcast`, proved in `Prove/CodecSem.lean`),
deterministic SIMD-group and quad-group collectives (`simd_sum`/`product`/`min`/`max`/`and`/`or`/
`xor`, `simd_prefix_{in,ex}clusive_*`, `simd_any`/`all`/`ballot`/`active_threads_mask`/`is_first`,
`simd_broadcast_first`, `simd_shuffle*`, `simd_rotate*`, `quad_*`, and `simdgroup_barrier`, proved
in `Prove/SimdSem.lean` and `Prove/GroupSem.lean`),
thread-private `alloca` (constant and symbolic offsets, `llvm.lifetime.{start,end}`, and
merging across threadgroup barriers), non-inlined calls of defined helper functions (with call stack
and `alloca` cleanup on return), pointer comparisons (`icmp` on pointers), constant-length
`llvm.memcpy`/`llvm.memmove`/`llvm.memset` across private and shared memory, symbolic `switch`
statements, exact-width (`k.bits`) float values that round-trip across store/load and
`bitcast`, `fptosi`/`fptoui`,
`air.convert[.sat].*` (`f→f`, `i→f`, `f→i`, and `i→i` saturating and non-saturating), exact
scalar float intrinsics (`fabs`, `fmin`/`fmax`/`minnum`/`maxnum`, `floor`/`ceil`/`trunc`/`rint`/
`round`/`nearbyint`/`roundeven`, `saturate`, `sqrt`, `fdim`, `fmod`, `step`, `divide`,
`fmax3`/`fmin3`/`fmedian3`, `clamp`, `fma`), and integer intrinsics (`fshl`/`fshr`, min/max,
`minmax3`, `clamp`, `median3`, `rotate`, `air.abs`, `llvm.abs`, `abs_diff`, `add_sat`/`sub_sat`/
`llvm.{s,u}{add,sub}.sat`, `hadd`/`rhadd`, `mul_hi`/`mad_hi`, `expect`, and
`normalize_function_constant_predicate`, all proved in `Prove/PrivSem.lean`, `Prove/IntObl.lean`,
and `Prove/FloatBounds.lean`).
