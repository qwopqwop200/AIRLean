/-! # Pure Lean Key-Value Sort, Stability & Top-K Partition Verifier (`AIRLean.Verdict.SortCheck`) -/

namespace AIRLean.Verdict.SortCheck

inductive KeyOrder where | u32 | s32 | u64 | s64 | f32Total | f64Total
  deriving Repr, DecidableEq

private def ieeeTotalKey (mask signBit bits : UInt64) : UInt64 :=
  let b := bits &&& mask
  if (b &&& signBit) != 0 then (~~~b) &&& mask else b ^^^ signBit

def ieeeTotalKey32 (bits : UInt64) : UInt64 := ieeeTotalKey 0xFFFFFFFF 0x80000000 bits
def ieeeTotalKey64 (bits : UInt64) : UInt64 := ieeeTotalKey 0xFFFFFFFFFFFFFFFF 0x8000000000000000 bits

def orderKey (ord : KeyOrder) (k : UInt64) : UInt64 :=
  match ord with
  | .u32 => k &&& 0xFFFFFFFF
  | .s32 => (k &&& 0xFFFFFFFF) ^^^ 0x80000000
  | .u64 => k
  | .s64 => k ^^^ 0x8000000000000000
  | .f32Total => ieeeTotalKey32 k
  | .f64Total => ieeeTotalKey64 k

def keyLe (ord : KeyOrder) (a b : UInt64) : Bool := decide ((orderKey ord a).toNat ≤ (orderKey ord b).toNat)
def keyEq (ord : KeyOrder) (a b : UInt64) : Bool := orderKey ord a == orderKey ord b

structure KVEntry where
  keyBits : UInt64
  origIdx : Nat
  payload : UInt64 := 0
  deriving Repr, DecidableEq

inductive SortWitness where
  | lengthMismatch (expected actual : Nat)
  | multisetMismatch (entry : KVEntry) (expectedCount actualCount : Nat)
  | inversion (idx : Nat) (a b : KVEntry)
  | stabilityViolation (idx : Nat) (a b : KVEntry)
  | topKPartitionViolation (kIdx tailIdx : Nat) (topElem tailElem : KVEntry)
  deriving Repr, DecidableEq

inductive SortVerdict where | ok | failed (witness : SortWitness)
  deriving Repr, DecidableEq

private def toVerdict : Option SortWitness → SortVerdict | none => .ok | some w => .failed w

private def checkAdjFrom (p : Nat → KVEntry → KVEntry → Option SortWitness) : Nat → List KVEntry → Option SortWitness
  | _, [] | _, [_] => none
  | idx, a :: b :: rest => (p idx a b).orElse fun _ => checkAdjFrom p (idx + 1) (b :: rest)

def checkSortedFrom (ord : KeyOrder) : Nat → List KVEntry → Option SortWitness :=
  checkAdjFrom fun idx a b => if keyLe ord a.keyBits b.keyBits then none else some (.inversion idx a b)

def checkSorted (ord : KeyOrder) (out : List KVEntry) : Option SortWitness := checkSortedFrom ord 0 out

def checkStableFrom (ord : KeyOrder) : Nat → List KVEntry → Option SortWitness :=
  checkAdjFrom fun idx a b =>
    if keyEq ord a.keyBits b.keyBits && !decide (a.origIdx < b.origIdx) then some (.stabilityViolation idx a b) else none

def checkCounts (inp out : List KVEntry) : List KVEntry → Option SortWitness
  | [] => none
  | e :: rest =>
    let ci := inp.count e; let co := out.count e
    if ci == co then checkCounts inp out rest else some (.multisetMismatch e ci co)

def checkPermutation (inp out : List KVEntry) : Option SortWitness :=
  if inp.length != out.length then some (.lengthMismatch inp.length out.length)
  else checkCounts inp out (inp ++ out)

def checkSort (ord : KeyOrder) (requireStable : Bool) (inp out : List KVEntry) : SortVerdict :=
  toVerdict (checkPermutation inp out <|> checkSorted ord out <|>
    if requireStable then checkStableFrom ord 0 out else none)

def checkTopK (ord : KeyOrder) (descending : Bool) (k : Nat) (inp topK tail : List KVEntry) : SortVerdict :=
  let pairOk (a b : KVEntry) := if descending then keyLe ord b.keyBits a.keyBits else keyLe ord a.keyBits b.keyBits
  toVerdict ((if topK.length != k then some (.lengthMismatch k topK.length) else none) <|>
    checkPermutation inp (topK ++ tail) <|>
    topK.zipIdx.findSome? fun (a, ki) => tail.zipIdx.findSome? fun (b, ti) =>
      if pairOk a b then none else some (.topKPartitionViolation ki ti a b))

/-! ## Soundness Theorems -/

private theorem checkCounts_none_mem {inp out : List KVEntry} :
    ∀ (xs : List KVEntry), checkCounts inp out xs = none → ∀ e ∈ xs, inp.count e = out.count e
  | [], _, _, h => nomatch h
  | x :: xs, hc, e, he => by
    unfold checkCounts at hc; dsimp only at hc; split at hc
    · rcases List.mem_cons.mp he with rfl | hmem
      · exact beq_iff_eq.mp ‹_›
      · exact checkCounts_none_mem xs hc e hmem
    · cases hc

private theorem checkPermutation_none_sound {inp out : List KVEntry} (h : checkPermutation inp out = none) :
    inp.length = out.length ∧ ∀ e : KVEntry, inp.count e = out.count e := by
  unfold checkPermutation at h; split at h; · cases h
  rename_i hlen; refine ⟨by simpa using hlen, fun e => ?_⟩
  by_cases hmem : e ∈ inp ++ out
  · exact checkCounts_none_mem (inp ++ out) h e hmem
  · rw [List.count_eq_zero.mpr (fun hm => hmem (List.mem_append_left out hm)),
        List.count_eq_zero.mpr (fun hm => hmem (List.mem_append_right inp hm))]

private theorem checkAdjFrom_none {p : Nat → KVEntry → KVEntry → Option SortWitness} :
    ∀ (base : Nat) (xs : List KVEntry), checkAdjFrom p base xs = none →
      ∀ (i : Nat) (hi : i + 1 < xs.length), p (base + i) xs[i] xs[i + 1] = none
  | _, [], _, _, hi | _, [_], _, _, hi => by simp at hi
  | base, a :: b :: rest, h, i, hi => by
    unfold checkAdjFrom at h; cases hp : p base a b with
    | some _ => simp [hp] at h
    | none =>
      simp only [hp, Option.orElse_none] at h
      cases i with
      | zero => exact hp
      | succ j =>
        have ih := checkAdjFrom_none (base + 1) (b :: rest) h j (by simpa using hi)
        have hadd : base + (j + 1) = base + 1 + j := by omega
        simpa [hadd] using ih

private theorem checkSortedFrom_some_sound (ord : KeyOrder) :
    ∀ (base : Nat) (xs : List KVEntry) (idx : Nat) (a b : KVEntry),
      checkSortedFrom ord base xs = some (.inversion idx a b) →
      base ≤ idx ∧ xs[idx - base]? = some a ∧ xs[idx - base + 1]? = some b ∧ keyLe ord a.keyBits b.keyBits = false
  | _, [], _, _, _, h | _, [_], _, _, _, h => by simp [checkSortedFrom, checkAdjFrom] at h
  | base, x :: y :: rest, idx, a, b, h => by
    unfold checkSortedFrom checkAdjFrom at h
    cases hk : keyLe ord x.keyBits y.keyBits with
    | true =>
      simp only [hk, ↓reduceIte, Option.orElse_none] at h
      obtain ⟨hle, ha, hb, hinv⟩ := checkSortedFrom_some_sound ord (base + 1) (y :: rest) idx a b h
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      exact ⟨by omega, by rw [hsub]; exact ha, by rw [hsub]; exact hb, hinv⟩
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.orElse_some, Option.some.injEq,
        SortWitness.inversion.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨Nat.le_refl _, by simp, by simp, hk⟩

theorem sortCheck_valid_perm_sorted
    (ord : KeyOrder) (requireStable : Bool) (inp out : List KVEntry)
    (hok : checkSort ord requireStable inp out = .ok) :
    inp.length = out.length ∧ (∀ e : KVEntry, inp.count e = out.count e) ∧
    (∀ (i : Nat) (hi : i + 1 < out.length), keyLe ord out[i].keyBits out[i + 1].keyBits = true) := by
  unfold checkSort toVerdict at hok
  cases hp : checkPermutation inp out with
  | some w => simp [hp] at hok
  | none =>
    cases hs : checkSorted ord out with
    | some w => simp [hp, hs] at hok
    | none =>
      obtain ⟨hlen, hcnt⟩ := checkPermutation_none_sound hp
      refine ⟨hlen, hcnt, fun i hi => ?_⟩
      have h := checkAdjFrom_none 0 out hs i hi
      cases hk : keyLe ord out[i].keyBits out[i + 1].keyBits <;> simp_all

theorem sortCheck_inversion_witness_sound
    (ord : KeyOrder) (out : List KVEntry) (idx : Nat) (a b : KVEntry)
    (hw : checkSorted ord out = some (.inversion idx a b)) :
    out[idx]? = some a ∧ out[idx + 1]? = some b ∧ keyLe ord a.keyBits b.keyBits = false := by
  obtain ⟨_, ha, hb, hinv⟩ := checkSortedFrom_some_sound ord 0 out idx a b hw
  simpa using ⟨ha, hb, hinv⟩

end AIRLean.Verdict.SortCheck
