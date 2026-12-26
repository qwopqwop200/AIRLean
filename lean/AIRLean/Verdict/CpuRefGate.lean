/-! # Sandboxed `--cpu-ref` Differential Verdict Gate (`AIRLean.Verdict.CpuRefGate`) -/

namespace AIRLean.Verdict.CpuRefGate

inductive ElemKind where
  | bytes | u32 | i32 | f16 | bf16 | f32 | f64
  deriving Repr, DecidableEq

def ElemKind.elemBytes : ElemKind → Nat
  | .bytes => 1 | .f16 | .bf16 => 2 | .u32 | .i32 | .f32 => 4 | .f64 => 8

def leDecode : List UInt8 → UInt64
  | [] => 0
  | b :: bs => b.toUInt64 ||| (leDecode bs <<< 8)

def leEncode : Nat → UInt64 → List UInt8
  | 0, _ => []
  | n + 1, v => (v &&& 0xFF).toUInt8 :: leEncode n (v >>> 8)

def canonicalQNaNBits : ElemKind → UInt64
  | .f16 => 0x7E00 | .bf16 => 0x7FC0 | .f32 => 0x7FC00000 | .f64 => 0x7FF8000000000000 | _ => 0

def isQuietNaN (k : ElemKind) (b : UInt64) : Bool :=
  let mask := canonicalQNaNBits k
  mask != 0 && (b &&& mask) == mask

def canonicalizeChunk (k : ElemKind) (canonQNaN : Bool) (chunk : List UInt8) : List UInt8 :=
  if !canonQNaN || chunk.length != k.elemBytes then chunk
  else if isQuietNaN k (leDecode chunk) then leEncode k.elemBytes (canonicalQNaNBits k)
  else chunk

def splitChunksGo (w : Nat) : Nat → List UInt8 → List (List UInt8)
  | 0, _ | _, [] => []
  | fuel + 1, bs => bs.take w :: splitChunksGo w fuel (bs.drop w)

def canonicalizeBytes (k : ElemKind) (canonQNaN : Bool) (bs : List UInt8) : List UInt8 :=
  if !canonQNaN || canonicalQNaNBits k == 0 then bs
  else (splitChunksGo k.elemBytes bs.length bs).flatMap (canonicalizeChunk k true)

structure CpuRefObs where
  dtype : ElemKind
  canonicalizeQNaN : Bool := true
  cpuExitOk : Bool
  sandboxClean : Bool
  hasKernelUB : Bool := false
  gpuRuns : List (List UInt8)
  cpuOut : List UInt8
  deriving Repr, DecidableEq

inductive CpuRefWitness where
  | sizeMismatch (gpuLen cpuLen : Nat)
  | byteMismatch (offset : Nat) (gpuByte cpuByte : UInt8)
  deriving Repr, DecidableEq

inductive CpuRefVerdict where
  | pass
  | confirmed (witness : CpuRefWitness)
  | suspect (reason : String)
  deriving Repr, DecidableEq

def firstByteDiff : Nat → List UInt8 → List UInt8 → Option CpuRefWitness
  | _, [], [] => none
  | off, g :: gs, c :: cs => if g == c then firstByteDiff (off + 1) gs cs else some (.byteMismatch off g c)
  | _, gs, cs => some (.sizeMismatch gs.length cs.length)

/-- Decide `--cpu-ref` verdict: `.confirmed` only with clean CPU, no UB, 3/3 GPU repeatability, and mismatch witness. -/
def gateCpuRef (obs : CpuRefObs) : CpuRefVerdict :=
  if !obs.cpuExitOk then .suspect "cpu-ref exited with non-zero status"
  else if !obs.sandboxClean then .suspect "cpu-ref sandbox check failed"
  else if obs.hasKernelUB then .suspect "kernel UB present; divergence may be UB-induced"
  else if obs.gpuRuns.length < 3 then .suspect "fewer than 3 GPU runs (3/3 repeatability required)"
  else match obs.gpuRuns.map (canonicalizeBytes obs.dtype obs.canonicalizeQNaN) with
    | [] => .suspect "empty gpuRuns"
    | g0 :: rest =>
      if !(rest.all (· == g0)) then .suspect "non-deterministic GPU output across repeated runs"
      else
        let c0 := canonicalizeBytes obs.dtype obs.canonicalizeQNaN obs.cpuOut
        if g0.length != c0.length then .confirmed (.sizeMismatch g0.length c0.length)
        else match firstByteDiff 0 g0 c0 with
          | none => .pass
          | some w => .confirmed w

/-! ## Soundness Theorems -/

private theorem firstByteDiff_some_sound :
    ∀ (base : Nat) (gs cs : List UInt8) (off : Nat) (gb cb : UInt8),
      firstByteDiff base gs cs = some (.byteMismatch off gb cb) →
      base ≤ off ∧ gs[off - base]? = some gb ∧ cs[off - base]? = some cb ∧ gb ≠ cb
  | _, [], [], _, _, _, h | _, _ :: _, [], _, _, _, h | _, [], _ :: _, _, _, _, h => by
    simp [firstByteDiff] at h
  | base, g :: gs, c :: cs, off, gb, cb, h => by
    unfold firstByteDiff at h; split at h
    · obtain ⟨hle, hg, hc, hne⟩ := firstByteDiff_some_sound (base + 1) gs cs off gb cb h
      have hsub : off - base = (off - (base + 1)) + 1 := by omega
      exact ⟨by omega, by simpa [hsub] using hg, by simpa [hsub] using hc, hne⟩
    · cases h; simp_all

private theorem firstByteDiff_ne_of_some :
    ∀ (base : Nat) (gs cs : List UInt8) (w : CpuRefWitness),
      firstByteDiff base gs cs = some w → gs ≠ cs
  | _, [], [], _, h => by simp [firstByteDiff] at h
  | _, _ :: _, [], _, _ | _, [], _ :: _, _, _ => by simp
  | base, g :: gs, c :: cs, w, h => by
    unfold firstByteDiff at h; split at h
    · intro heq; cases heq; exact firstByteDiff_ne_of_some (base + 1) gs gs w h rfl
    · intro heq; cases heq; simp_all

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
  cases hcpu : obs.cpuExitOk <;> cases hsb : obs.sandboxClean <;> cases hub : obs.hasKernelUB <;>
    simp only [hcpu, hsb, hub, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hconf
  all_goals try cases hconf
  by_cases hlen : obs.gpuRuns.length < 3
  · simp [hlen] at hconf
  · simp only [hlen, ↓reduceIte] at hconf
    cases hruns : obs.gpuRuns with
    | nil => simp [hruns] at hlen
    | cons r0 rs =>
      rw [hruns] at hconf; simp only [List.map_cons] at hconf
      let canon := canonicalizeBytes obs.dtype obs.canonicalizeQNaN
      let g0 := canon r0; let c0 := canon obs.cpuOut
      change (if !(rs.map canon).all (· == g0) then _
        else if g0.length != c0.length then CpuRefVerdict.confirmed (.sizeMismatch g0.length c0.length)
        else match firstByteDiff 0 g0 c0 with | none => CpuRefVerdict.pass | some w => CpuRefVerdict.confirmed w) =
        CpuRefVerdict.confirmed w at hconf
      cases hall : (rs.map canon).all (· == g0)
      · simp [hall] at hconf
      · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hconf
        have hallEq : ∀ r ∈ r0 :: rs, canon r = g0 := by
          intro r hr; rcases List.mem_cons.mp hr with rfl | hmem
          · rfl
          · exact beq_iff_eq.mp (List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨r, hmem, rfl⟩))
        have hge3 : (r0 :: rs).length ≥ 3 := by rw [← hruns]; omega
        cases hsz : (g0.length != c0.length)
        · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hconf
          cases hdiff : firstByteDiff 0 g0 c0 with
          | none => simp [hdiff] at hconf
          | some w' =>
            simp only [hdiff, CpuRefVerdict.confirmed.injEq] at hconf; subst hconf
            refine ⟨rfl, rfl, rfl, hge3, g0, hallEq, firstByteDiff_ne_of_some 0 g0 c0 w' hdiff, ?_⟩
            rintro off gb cb rfl
            obtain ⟨_, hg, hc, hne⟩ := firstByteDiff_some_sound 0 g0 c0 off gb cb hdiff
            simpa using ⟨hg, hc, hne⟩
        · simp only [hsz, ↓reduceIte, CpuRefVerdict.confirmed.injEq] at hconf; subst hconf
          refine ⟨rfl, rfl, rfl, hge3, g0, hallEq, ?_, fun _ _ _ h => by cases h⟩
          intro heq; simp [canon, c0, congrArg List.length heq] at hsz

end AIRLean.Verdict.CpuRefGate
