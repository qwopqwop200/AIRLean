/-!
# Sandboxed `--cpu-ref` Differential Verdict Gate (`AIRLean.Verdict.CpuRefGate`)

Lean verdict gate for arbitrary sandboxed C/C++/Swift/Rust `--cpu-ref` differential runs:

* Enforces **3/3 GPU repeatability** (`gpuRuns.length ≥ 3` with identical canonicalized outputs
  across all GPU runs) so nondeterministic hardware/race flakiness is never misclassified as
  a `CONFIRMED` reference mismatch.
* Enforces **clean sandboxed CPU execution** (`cpuExitOk = true`, `sandboxClean = true`) and
  **no kernel UB** (`hasKernelUB = false`).
* Performs **exact byte comparison** with optional **IEEE 754 quiet-NaN canonicalization** for
  `f16`, `bf16`, `f32`, and `f64` outputs (collapsing quiet-NaN sign/payload differences to
  the canonical positive qNaN bit pattern while keeping finite values, `±0.0`, `±Inf`, and
  signaling NaNs bit-exact).
-/

namespace AIRLean.Verdict.CpuRefGate

/-- Output buffer element type for IEEE quiet-NaN canonicalization. -/
inductive ElemKind where
  | bytes
  | u32
  | i32
  | f16
  | bf16
  | f32
  | f64
  deriving Repr, DecidableEq

/-- Byte width of one element of `ElemKind`. -/
def ElemKind.elemBytes : ElemKind → Nat
  | .bytes => 1
  | .u32 => 4
  | .i32 => 4
  | .f16 => 2
  | .bf16 => 2
  | .f32 => 4
  | .f64 => 8

/-- Decode little-endian bytes to `UInt64`. -/
def leDecode : List UInt8 → UInt64
  | [] => 0
  | b :: bs => b.toUInt64 ||| (leDecode bs <<< 8)

/-- Encode the low `n` little-endian bytes of `v : UInt64`. -/
def leEncode : Nat → UInt64 → List UInt8
  | 0, _ => []
  | n + 1, v => (v &&& 0xFF).toUInt8 :: leEncode n (v >>> 8)

/-- Whether a raw bit pattern `bits` represents an IEEE 754 quiet NaN in format `k`. -/
def isQuietNaN : ElemKind → UInt64 → Bool
  | .f16, b => (b &&& 0x7E00) == 0x7E00
  | .bf16, b => (b &&& 0x7FC0) == 0x7FC0
  | .f32, b => (b &&& 0x7FC00000) == 0x7FC00000
  | .f64, b => (b &&& 0x7FF8000000000000) == 0x7FF8000000000000
  | _, _ => false

/-- Canonical positive quiet-NaN bit pattern for format `k`. -/
def canonicalQNaNBits : ElemKind → UInt64
  | .f16 => 0x7E00
  | .bf16 => 0x7FC0
  | .f32 => 0x7FC00000
  | .f64 => 0x7FF8000000000000
  | _ => 0

/-- Canonicalize one element chunk of bytes under `(k, canonQNaN)`. -/
def canonicalizeChunk (k : ElemKind) (canonQNaN : Bool) (chunk : List UInt8) : List UInt8 :=
  if !canonQNaN || chunk.length != k.elemBytes then
    chunk
  else
    let bits := leDecode chunk
    if isQuietNaN k bits then
      leEncode k.elemBytes (canonicalQNaNBits k)
    else
      chunk

/-- Split a byte list into chunks of size `w` (bounded by `fuel` for structural termination). -/
def splitChunksGo (w : Nat) : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, bs => bs.take w :: splitChunksGo w fuel (bs.drop w)

/-- Canonicalize a flat output byte buffer according to `(k, canonQNaN)`. -/
def canonicalizeBytes (k : ElemKind) (canonQNaN : Bool) (bs : List UInt8) : List UInt8 :=
  if !canonQNaN then
    bs
  else
    match k with
    | .bytes | .u32 | .i32 => bs
    | _ =>
      let w := k.elemBytes
      (splitChunksGo w bs.length bs).flatMap (canonicalizeChunk k true)

/-- Observations collected by the Python sandboxed `--cpu-ref` runner (`airlean/checks/cpu_ref.py`). -/
structure CpuRefObs where
  dtype : ElemKind
  canonicalizeQNaN : Bool := true
  cpuExitOk : Bool
  sandboxClean : Bool
  hasKernelUB : Bool := false
  /-- Raw output bytes from repeated GPU executions (must have ≥ 3 runs for 3/3 repeatability). -/
  gpuRuns : List (List UInt8)
  /-- Raw output bytes from the sandboxed CPU reference binary/dylib. -/
  cpuOut : List UInt8
  deriving Repr, DecidableEq

/-- Concrete mismatch witness produced when `gateCpuRef` returns `.confirmed`. -/
inductive CpuRefWitness where
  | sizeMismatch (gpuLen cpuLen : Nat)
  | byteMismatch (offset : Nat) (gpuByte cpuByte : UInt8)
  deriving Repr, DecidableEq

/-- Verdict of the `--cpu-ref` differential gate. -/
inductive CpuRefVerdict where
  | pass
  | confirmed (witness : CpuRefWitness)
  | suspect (reason : String)
  deriving Repr, DecidableEq

/-- Find the first differing byte offset between two equal-length byte lists. -/
def firstByteDiff : Nat → List UInt8 → List UInt8 → Option CpuRefWitness
  | _, [], [] => none
  | off, g :: gs, c :: cs =>
    if g == c then firstByteDiff (off + 1) gs cs
    else some (.byteMismatch off g c)
  | _, gs, cs => some (.sizeMismatch gs.length cs.length)

/-- Decide the differential verdict for a `--cpu-ref` run.
Returns `.confirmed witness` ONLY when:
1. `cpuExitOk = true`, `sandboxClean = true`, `hasKernelUB = false`;
2. `gpuRuns.length ≥ 3` and all GPU runs have identical canonicalized bytes (3/3 repeatability);
3. Canonicalized GPU output differs from canonicalized CPU reference output at a concrete witness. -/
def gateCpuRef (obs : CpuRefObs) : CpuRefVerdict :=
  if !obs.cpuExitOk then
    .suspect "cpu-ref exited with non-zero status"
  else if !obs.sandboxClean then
    .suspect "cpu-ref sandbox check failed"
  else if obs.hasKernelUB then
    .suspect "kernel UB present; divergence may be UB-induced"
  else if obs.gpuRuns.length < 3 then
    .suspect "fewer than 3 GPU runs (3/3 repeatability required)"
  else
    let canonGpu := obs.gpuRuns.map (canonicalizeBytes obs.dtype obs.canonicalizeQNaN)
    match canonGpu with
    | [] => .suspect "empty gpuRuns"
    | g0 :: rest =>
      if !(rest.all fun g => g == g0) then
        .suspect "non-deterministic GPU output across repeated runs"
      else
        let c0 := canonicalizeBytes obs.dtype obs.canonicalizeQNaN obs.cpuOut
        if g0.length != c0.length then
          .confirmed (.sizeMismatch g0.length c0.length)
        else
          match firstByteDiff 0 g0 c0 with
          | none => .pass
          | some w => .confirmed w

/-! ## Soundness Theorems -/

private theorem firstByteDiff_some_sound :
    ∀ (base : Nat) (gs cs : List UInt8) (off : Nat) (gb cb : UInt8),
      firstByteDiff base gs cs = some (.byteMismatch off gb cb) →
      base ≤ off ∧
      gs[off - base]? = some gb ∧
      cs[off - base]? = some cb ∧
      gb ≠ cb
  | _, [], [], _, _, _, h => by simp [firstByteDiff] at h
  | _, _ :: _, [], _, _, _, h => by simp [firstByteDiff] at h
  | _, [], _ :: _, _, _, _, h => by simp [firstByteDiff] at h
  | base, g :: gs, c :: cs, off, gb, cb, h => by
    unfold firstByteDiff at h
    split at h
    · obtain ⟨hle, hg, hc, hne⟩ := firstByteDiff_some_sound (base + 1) gs cs off gb cb h
      have hsub : off - base = (off - (base + 1)) + 1 := by omega
      refine ⟨by omega, ?_, ?_, hne⟩
      · rw [hsub]; exact hg
      · rw [hsub]; exact hc
    · rename_i hneq
      cases h
      have hne : g ≠ c := fun heq => hneq (by simp [heq])
      exact ⟨Nat.le_refl _, by simp, by simp, hne⟩

private theorem firstByteDiff_ne_of_some :
    ∀ (base : Nat) (gs cs : List UInt8) (w : CpuRefWitness),
      firstByteDiff base gs cs = some w → gs ≠ cs
  | _, [], [], _, h => by simp [firstByteDiff] at h
  | _, _ :: _, [], _, _ => by intro heq; cases heq
  | _, [], _ :: _, _, _ => by intro heq; cases heq
  | base, g :: gs, c :: cs, w, h => by
    unfold firstByteDiff at h
    split at h
    · intro heq
      cases heq
      exact firstByteDiff_ne_of_some (base + 1) gs gs w h rfl
    · rename_i hneq
      intro heq
      cases heq
      exact hneq (by simp)

/-- **CpuRef gate mismatch soundness**: whenever `gateCpuRef obs = .confirmed w`:
1. `cpuExitOk = true`, `sandboxClean = true`, `hasKernelUB = false`;
2. At least 3 GPU runs were observed (`obs.gpuRuns.length ≥ 3`);
3. Every GPU run in `obs.gpuRuns` produces the exact same canonicalized bytes `g0`;
4. `g0 ≠ canonicalizeBytes obs.dtype obs.canonicalizeQNaN obs.cpuOut`;
5. If `w = .byteMismatch off gb cb`, then `g0[off]? = some gb`, `c0[off]? = some cb`, and `gb ≠ cb`. -/
theorem cpuRefGate_mismatch_sound (obs : CpuRefObs) (w : CpuRefWitness)
    (hconf : gateCpuRef obs = .confirmed w) :
    obs.cpuExitOk = true ∧
    obs.sandboxClean = true ∧
    obs.hasKernelUB = false ∧
    obs.gpuRuns.length ≥ 3 ∧
    ∃ g0,
      (∀ r ∈ obs.gpuRuns, canonicalizeBytes obs.dtype obs.canonicalizeQNaN r = g0) ∧
      g0 ≠ canonicalizeBytes obs.dtype obs.canonicalizeQNaN obs.cpuOut ∧
      (∀ off gb cb, w = .byteMismatch off gb cb →
        g0[off]? = some gb ∧
        (canonicalizeBytes obs.dtype obs.canonicalizeQNaN obs.cpuOut)[off]? = some cb ∧
        gb ≠ cb) := by
  unfold gateCpuRef at hconf
  cases hcpu : obs.cpuExitOk with
  | false => simp [hcpu] at hconf
  | true =>
    cases hsb : obs.sandboxClean with
    | false => simp [hcpu, hsb] at hconf
    | true =>
      cases hub : obs.hasKernelUB with
      | true => simp [hcpu, hsb, hub] at hconf
      | false =>
        simp only [hcpu, hsb, hub, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hconf
        by_cases hlen : obs.gpuRuns.length < 3
        · simp [hlen] at hconf
        · simp only [hlen, ↓reduceIte] at hconf
          have hge3 : obs.gpuRuns.length ≥ 3 := Nat.le_of_not_lt hlen
          cases hruns : obs.gpuRuns with
          | nil =>
            rw [hruns] at hge3
            simp at hge3
          | cons r0 rs =>
            rw [hruns] at hconf
            simp only [List.map_cons] at hconf
            let g0 := canonicalizeBytes obs.dtype obs.canonicalizeQNaN r0
            let c0 := canonicalizeBytes obs.dtype obs.canonicalizeQNaN obs.cpuOut
            change (if !(rs.map (canonicalizeBytes obs.dtype obs.canonicalizeQNaN)).all (fun g => g == g0) then
              CpuRefVerdict.suspect "non-deterministic GPU output across repeated runs"
              else if g0.length != c0.length then
                CpuRefVerdict.confirmed (.sizeMismatch g0.length c0.length)
              else match firstByteDiff 0 g0 c0 with
                | none => .pass
                | some w => .confirmed w) = .confirmed w at hconf
            by_cases hall : (rs.map (canonicalizeBytes obs.dtype obs.canonicalizeQNaN)).all (fun g => g == g0) = true
            · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hconf
              have hallEq : ∀ r ∈ r0 :: rs, canonicalizeBytes obs.dtype obs.canonicalizeQNaN r = g0 := by
                intro r hr
                rcases List.mem_cons.mp hr with rfl | hmem
                · rfl
                · rw [List.all_eq_true] at hall
                  have hmap : canonicalizeBytes obs.dtype obs.canonicalizeQNaN r ∈
                      rs.map (canonicalizeBytes obs.dtype obs.canonicalizeQNaN) :=
                    List.mem_map.mpr ⟨r, hmem, rfl⟩
                  exact beq_iff_eq.mp (hall _ hmap)
              have hge3' : (r0 :: rs).length ≥ 3 := by rwa [← hruns]
              refine ⟨rfl, rfl, rfl, hge3', g0, hallEq, ?_, ?_⟩
              · by_cases hsz : (g0.length != c0.length) = true
                · intro heq
                  have hlenEq : g0.length = c0.length := congrArg List.length heq
                  simp [hlenEq] at hsz
                · have hszF : (g0.length != c0.length) = false := Bool.eq_false_iff.mpr hsz
                  simp only [hszF, Bool.false_eq_true, ↓reduceIte] at hconf
                  cases hdiff : firstByteDiff 0 g0 c0 with
                  | none => rw [hdiff] at hconf; cases hconf
                  | some w' => exact firstByteDiff_ne_of_some 0 g0 c0 w' hdiff
              · intro off gb cb hw
                subst hw
                by_cases hsz : (g0.length != c0.length) = true
                · simp [hsz] at hconf
                · have hszF : (g0.length != c0.length) = false := Bool.eq_false_iff.mpr hsz
                  simp only [hszF, Bool.false_eq_true, ↓reduceIte] at hconf
                  cases hdiff : firstByteDiff 0 g0 c0 with
                  | none => rw [hdiff] at hconf; cases hconf
                  | some w' =>
                    rw [hdiff] at hconf
                    cases hconf
                    obtain ⟨_, hg, hc, hne⟩ := firstByteDiff_some_sound 0 g0 c0 off gb cb hdiff
                    simpa using ⟨hg, hc, hne⟩
            · have hallF : (rs.map (canonicalizeBytes obs.dtype obs.canonicalizeQNaN)).all (fun g => g == g0) = false :=
                Bool.eq_false_iff.mpr hall
              simp [hallF] at hconf

end AIRLean.Verdict.CpuRefGate
