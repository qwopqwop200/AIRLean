/-!
# Rule ids (docs/findings.md "Rule ids")

Every DEFINITE and CONFIRMED finding names the rule it rests on in `details.rule`; `ruleIds` is
the table of those ids and their basis (LLVM LangRef, the Metal Shading Language, an M4
measurement, a Lean theorem). `verdictcheck tables` gives it (`rule_ids`); docs/findings.md
lists the same rows, and `CmdTest.NativeSuite` / `tests/test_contracts.py` check that every id a
verdict can emit is here: the literals of the Lean finder and native producers, and, proved in
`AIRLean.Sem.RuleIdsCited`, the ids the finder and stage D compute.
-/

namespace AIRLean.Verdict

/-- (id, basis) of every rule a finding can name. -/
def ruleIds : List (String × String) := [
  ("out-of-bounds", "LangRef load/store/memcpy: an access outside the object it is based on is UB"),
  ("null-access", "LangRef: an access through a null or invalid pointer is UB"),
  ("gep-roundtrip", "LangRef getelementptr inbounds: a pointer outside its object is poison, also when later arithmetic brings it back (SUSPECT only: the access is in bounds)"),
  ("dead-object", "LangRef llvm.lifetime.end: an access outside the object's lifetime is UB"),
  ("constant-write", "MSL 4.1 constant address space: writing to read-only constant memory is UB"),
  ("misaligned", "LangRef load/store: an address below the stated `align` is UB"),
  ("race-threadgroup", "MSL memory model: conflicting non-atomic accesses of one threadgroup with no barrier in between (race-free epochs are schedule independent: lean/AIRLean/Model/Epoch.lean)"),
  ("race-device", "MSL memory model: conflicting non-atomic accesses of different threadgroups with no happens-before order (release/acquire atomics or fences)"),
  ("race-relaxed-flag", "MSL memory model: relaxed atomics do not order plain accesses; weak message passing MEASURED on M4 Pro (docs/apple-gpu.md 2)"),
  ("race-texture", "MSL memory model: conflicting texture accesses of one threadgroup at the same texel with no mem_texture barrier in between (MSL 6.10.1)"),
  ("barrier-divergence", "MSL threadgroup_barrier: every thread of the threadgroup must execute the same barrier (lean/AIRLean/Model/Barriers.lean)"),
  ("simdgroup-barrier-divergence", "MSL simdgroup_barrier: every lane of a SIMD-group must execute the same simdgroup_barrier (MSL 6.10.1)"),
  ("poison-use", "LangRef poison (nsw/nuw/exact, shift >= width, fptoi out of range, undef): UB as an address, a branch condition or a divisor"),
  ("uninit-use", "LangRef: uninitialised memory reads as undef; UB as an address, a branch condition or a divisor"),
  ("inactive-lane-use", "MSL SIMD-group functions: a value read from an inactive lane is undefined; used as an address, a branch condition or a divisor"),
  ("stale-tensor-use", "a read past the bound tensor's storage (garbage, not the program's data) used as an address, a branch condition, a divisor or a store into a tensor (docs/findings.md, oob-tensor)"),
  ("div-by-zero", "LangRef udiv/sdiv/urem/srem: a zero divisor is immediate UB"),
  ("sdiv-overflow", "LangRef sdiv/srem: INT_MIN / -1 is immediate UB"),
  ("unreachable", "LangRef unreachable: executing it is UB"),
  ("non-resident", "Metal: a resource a kernel reaches only through a GPU address must be made resident (useResource, useHeap or a residency set) for the pass that uses it"),
  ("infinite-loop", "the thread's registers repeat at a block entry while the loop reads only memory no thread writes, so it never exits; without side effects such a loop is also UB (LangRef mustprogress)"),
  ("tensor-op-scope", "MetalPerformancePrimitives (MPPTensorOpsMatMul2d.h): UB when the SIMD-groups dispatched do not match the tensor operation's execution_simdgroups<N>"),
  ("tensor-op-uniform", "MetalPerformancePrimitives (MPPTensorOpsMatMul2d.h): every thread of a tensor operation's execution scope must enter the run"),
  ("grid-axis-wrap", "MEASURED on M4 Pro: the thread count along a grid axis wraps modulo 2^32 and the other threadgroups never run, with no error (docs/apple-gpu.md 6)"),
  ("launch-threads", "MEASURED on M4 Pro: a launch with more threads per threadgroup than the pipeline or device allows is skipped silently (docs/apple-gpu.md 6)"),
  ("launch-tg-memory", "MEASURED on M4 Pro: threadgroup memory past 64 KiB is not kept, with no error (docs/apple-gpu.md 6)"),
  ("dispatch-race", "Metal command ordering: two GPU operations with no barrier, fence, event, tracked-resource or host order between them; a conflicting byte whose value differs, in a (relation, direction) MEASURED to overlap on M4 Pro (docs/apple-gpu.md 6)"),
  ("dispatch-race-war-waw", "dispatch-race whose differing bytes are write-after-read or write-after-write only (MEASURED on M4 Pro by eval/research/probes/hazards.py ordering_war / ordering_waw; preview; review target 1.1.0)"),
  ("host-race", "Metal: the CPU may read a buffer's contents only after the command buffers that write it complete; a DEFINITE read gets a known value that the in-flight dispatch then changes (preview; review target 1.1.0)"),
  ("unwritten-read", "MLX: mx.fast.metal_kernel outputs are uninitialised without init_value (CustomKernel::eval_gpu allocates them, never from an input); a read of bytes the kernel did not write gets an earlier array's data (LangRef: uninitialised memory reads as undef; preview; review target 1.1.0)"),
  ("gpu-error", "Metal: the command buffer ended with MTLCommandBufferStatusError and a program-caused error code, and the program then used its buffers"),
  ("gpu-interp-mismatch", "MEASURED on M4 Pro: the GPU's result, the same in every run, differs from the Lean evaluator (which models M4 Pro float rounding, flush and math tables) on the same AIR with exact inputs"),
  ("format-signature", "MEASURED on M4 Pro: the stored bits are the other 16-bit float format's encoding of the expected value, as when a float to bfloat conversion stores half bits (docs/apple-gpu.md 4.8)"),
  ("misaligned-merged-load", "MEASURED on M4 Pro: the GPU output is what merged misaligned loads give (docs/apple-gpu.md 3.4)")]

/-- The ids of `ruleIds`. -/
def ruleIdList : List String := ruleIds.map (·.1)

/-- Rules in `ruleIds` that rest on MEASURED hardware facts (`docs/apple-gpu.md`). On a build
outside `testedBuilds`, `hwGate` caps CONFIRMED/DEFINITE findings with these rules at SUSPECT. -/
def measuredRules : List String := [
  "race-relaxed-flag",
  "grid-axis-wrap",
  "launch-threads",
  "launch-tg-memory",
  "dispatch-race",
  "dispatch-race-war-waw",
  "gpu-interp-mismatch",
  "format-signature",
  "misaligned-merged-load"
]

theorem measuredRules_subset : ∀ r ∈ measuredRules, r ∈ ruleIdList := by decide

end AIRLean.Verdict
