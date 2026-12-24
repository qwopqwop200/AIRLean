/-!
# Pure Lean Key-Value Sort, Stability & Top-K Partition Verifier (`AIRLean.Verdict.SortCheck`)

Verifies GPU radix/bitonic/merge sort and top-k partition outputs directly in Lean without
requiring an external CPU sorting arbiter:

* Supports unsigned (`u32`, `u64`), two's-complement signed (`s32`, `s64`), and exact
  IEEE 754 `totalOrder` floating-point (`f32Total`, `f64Total`) orderings via order-preserving
  unsigned key bijections (handling `-0.0 < +0.0`, `±Inf`, and negative/positive NaNs).
* Produces concrete, minimal counterexample witnesses for every failure mode:
  - `inversion`: adjacent out-of-order pair `(i, out[i], out[i+1])`;
  - `lengthMismatch` / `multisetMismatch`: dropped, duplicated, or corrupted entries;
  - `stabilityViolation`: equal-key pair whose original indices reversed;
  - `topKPartitionViolation`: element in top-k out of order relative to tail.
-/

namespace AIRLean.Verdict.SortCheck

/-- Supported key comparison orders for GPU key-value sorts. -/
inductive KeyOrder where
  | u32
  | s32
  | u64
  | s64
  | f32Total
  | f64Total
  deriving Repr, DecidableEq

/-- IEEE 754 `totalOrder` order-preserving unsigned bijection for binary32 bit patterns:
`-NaN < -Inf < -finite < -0.0 < +0.0 < +finite < +Inf < +NaN`. -/
def ieeeTotalKey32 (bits : UInt64) : UInt64 :=
  let b := bits &&& 0xFFFFFFFF
  if (b &&& 0x80000000) != 0 then
    (~~~b) &&& 0xFFFFFFFF
  else
    b ^^^ 0x80000000

/-- IEEE 754 `totalOrder` order-preserving unsigned bijection for binary64 bit patterns. -/
def ieeeTotalKey64 (bits : UInt64) : UInt64 :=
  if (bits &&& 0x8000000000000000) != 0 then
    ~~~bits
  else
    bits ^^^ 0x8000000000000000

/-- Map a raw key bit pattern under `ord` into an order-preserving unsigned 64-bit integer. -/
def orderKey (ord : KeyOrder) (k : UInt64) : UInt64 :=
  match ord with
  | .u32 => k &&& 0xFFFFFFFF
  | .s32 => (k &&& 0xFFFFFFFF) ^^^ 0x80000000
  | .u64 => k
  | .s64 => k ^^^ 0x8000000000000000
  | .f32Total => ieeeTotalKey32 k
  | .f64Total => ieeeTotalKey64 k

/-- Non-decreasing key comparison `a ≤_ord b`. -/
def keyLe (ord : KeyOrder) (a b : UInt64) : Bool :=
  decide ((orderKey ord a).toNat ≤ (orderKey ord b).toNat)

/-- Key equivalence `a =_ord b`. -/
def keyEq (ord : KeyOrder) (a b : UInt64) : Bool :=
  orderKey ord a == orderKey ord b

/-- A key-value entry tagged with its original input position `origIdx` (for stability checks). -/
structure KVEntry where
  keyBits : UInt64
  origIdx : Nat
  payload : UInt64 := 0
  deriving Repr, DecidableEq

/-- Concrete failure witness returned by the sort/top-k verifier. -/
inductive SortWitness where
  | lengthMismatch (expected actual : Nat)
  | multisetMismatch (entry : KVEntry) (expectedCount actualCount : Nat)
  | inversion (idx : Nat) (a b : KVEntry)
  | stabilityViolation (idx : Nat) (a b : KVEntry)
  | topKPartitionViolation (kIdx tailIdx : Nat) (topElem tailElem : KVEntry)
  deriving Repr, DecidableEq

/-- Verdict of a sort or top-k check. -/
inductive SortVerdict where
  | ok
  | failed (witness : SortWitness)
  deriving Repr, DecidableEq

/-- Check adjacent non-decreasing order starting at index `idx`. -/
def checkSortedFrom (ord : KeyOrder) : Nat → List KVEntry → Option SortWitness
  | _, [] => none
  | _, [_] => none
  | idx, a :: b :: rest =>
    if keyLe ord a.keyBits b.keyBits then
      checkSortedFrom ord (idx + 1) (b :: rest)
    else
      some (.inversion idx a b)

/-- Check that `out` is sorted according to `ord`, returning the first inversion witness if not. -/
def checkSorted (ord : KeyOrder) (out : List KVEntry) : Option SortWitness :=
  checkSortedFrom ord 0 out

/-- Check stability on equal adjacent keys starting at index `idx`. -/
def checkStableFrom (ord : KeyOrder) : Nat → List KVEntry → Option SortWitness
  | _, [] => none
  | _, [_] => none
  | idx, a :: b :: rest =>
    if keyEq ord a.keyBits b.keyBits && !(decide (a.origIdx < b.origIdx)) then
      some (.stabilityViolation idx a b)
    else
      checkStableFrom ord (idx + 1) (b :: rest)

/-- Check exact multiset / permutation equality between `inp` and `out`. -/
def checkCounts (inp out : List KVEntry) : List KVEntry → Option SortWitness
  | [] => none
  | e :: rest =>
    let ci := inp.count e
    let co := out.count e
    if ci == co then checkCounts inp out rest
    else some (.multisetMismatch e ci co)

def checkPermutation (inp out : List KVEntry) : Option SortWitness :=
  if inp.length != out.length then
    some (.lengthMismatch inp.length out.length)
  else
    checkCounts inp out (inp ++ out)

/-- Full key-value sort check (permutation + monotonicity + optional stability). -/
def checkSort (ord : KeyOrder) (requireStable : Bool) (inp out : List KVEntry) : SortVerdict :=
  match checkPermutation inp out with
  | some w => .failed w
  | none =>
    match checkSorted ord out with
    | some w => .failed w
    | none =>
      if requireStable then
        match checkStableFrom ord 0 out with
        | some w => .failed w
        | none => .ok
      else .ok

/-- Check top-k partition validity:
1. `topK.length == k` and `topK ++ tail` is a permutation of `inp`;
2. Every element in `topK` is `≤` (or `≥` when `descending = true`) every element in `tail`. -/
def checkTopK (ord : KeyOrder) (descending : Bool) (k : Nat)
    (inp topK tail : List KVEntry) : SortVerdict :=
  if topK.length != k then
    .failed (.lengthMismatch k topK.length)
  else
    match checkPermutation inp (topK ++ tail) with
    | some w => .failed w
    | none =>
      let pairOk (a b : KVEntry) : Bool :=
        if descending then keyLe ord b.keyBits a.keyBits
        else keyLe ord a.keyBits b.keyBits
      let rec scanTop : Nat → List KVEntry → Option SortWitness
        | _, [] => none
        | ki, a :: as =>
          let rec scanTail : Nat → List KVEntry → Option SortWitness
            | _, [] => none
            | ti, b :: bs =>
              if pairOk a b then scanTail (ti + 1) bs
              else some (.topKPartitionViolation ki ti a b)
          match scanTail 0 tail with
          | some w => some w
          | none => scanTop (ki + 1) as
      match scanTop 0 topK with
      | some w => .failed w
      | none => .ok

/-! ## Soundness Theorems -/

private theorem checkCounts_none_mem {inp out : List KVEntry} :
    ∀ (xs : List KVEntry), checkCounts inp out xs = none →
      ∀ e ∈ xs, inp.count e = out.count e
  | [], _, _, h => nomatch h
  | x :: xs, hc, e, he => by
    unfold checkCounts at hc
    dsimp only at hc
    split at hc
    · rename_i hbeq
      have heq : inp.count x = out.count x := beq_iff_eq.mp hbeq
      rcases List.mem_cons.mp he with rfl | hmem
      · exact heq
      · exact checkCounts_none_mem xs hc e hmem
    · cases hc

private theorem checkPermutation_none_sound {inp out : List KVEntry}
    (h : checkPermutation inp out = none) :
    inp.length = out.length ∧ ∀ e : KVEntry, inp.count e = out.count e := by
  unfold checkPermutation at h
  split at h
  · cases h
  · rename_i hlen
    have hlenEq : inp.length = out.length := by
      simpa using hlen
    refine ⟨hlenEq, ?_⟩
    intro e
    by_cases hmem : e ∈ inp ++ out
    · exact checkCounts_none_mem (inp ++ out) h e hmem
    · have h1 : e ∉ inp := fun hm => hmem (List.mem_append_left out hm)
      have h2 : e ∉ out := fun hm => hmem (List.mem_append_right inp hm)
      rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]

private theorem checkSortedFrom_none_adj (ord : KeyOrder) :
    ∀ (base : Nat) (xs : List KVEntry), checkSortedFrom ord base xs = none →
      ∀ (i : Nat) (hi : i + 1 < xs.length),
        keyLe ord xs[i].keyBits xs[i + 1].keyBits = true
  | _, [], _, i, hi => by simp at hi
  | _, [_], _, i, hi => by simp at hi
  | base, a :: b :: rest, h, i, hi => by
    unfold checkSortedFrom at h
    split at h
    · rename_i hab
      cases i with
      | zero => exact hab
      | succ j =>
        exact checkSortedFrom_none_adj ord (base + 1) (b :: rest) h j (by simpa using hi)
    · cases h

private theorem checkSortedFrom_some_sound (ord : KeyOrder) :
    ∀ (base : Nat) (xs : List KVEntry) (idx : Nat) (a b : KVEntry),
      checkSortedFrom ord base xs = some (.inversion idx a b) →
      base ≤ idx ∧
      xs[idx - base]? = some a ∧
      xs[idx - base + 1]? = some b ∧
      keyLe ord a.keyBits b.keyBits = false
  | _, [], _, _, _, h => by simp [checkSortedFrom] at h
  | _, [_], _, _, _, h => by simp [checkSortedFrom] at h
  | base, x :: y :: rest, idx, a, b, h => by
    unfold checkSortedFrom at h
    split at h
    · obtain ⟨hle, ha, hb, hinv⟩ := checkSortedFrom_some_sound ord (base + 1) (y :: rest) idx a b h
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      refine ⟨by omega, ?_, ?_, hinv⟩
      · rw [hsub]; exact ha
      · rw [hsub]; exact hb
    · rename_i hnot
      cases h
      have hfalse : keyLe ord x.keyBits y.keyBits = false := by
        cases hk : keyLe ord x.keyBits y.keyBits
        · rfl
        · exact absurd hk hnot
      exact ⟨Nat.le_refl _, by simp, by simp, hfalse⟩

/-- **Valid sort soundness**: when `checkSort ord requireStable inp out = .ok`, `out` is an
exact multiset permutation of `inp` (`inp.count e = out.count e` for every `e`) AND every
adjacent pair `(out[i], out[i+1])` satisfies `keyLe ord`. -/
theorem sortCheck_valid_perm_sorted
    (ord : KeyOrder) (requireStable : Bool) (inp out : List KVEntry)
    (hok : checkSort ord requireStable inp out = .ok) :
    inp.length = out.length ∧
    (∀ e : KVEntry, inp.count e = out.count e) ∧
    (∀ (i : Nat) (hi : i + 1 < out.length),
      keyLe ord out[i].keyBits out[i + 1].keyBits = true) := by
  unfold checkSort at hok
  cases hp : checkPermutation inp out with
  | some w => rw [hp] at hok; cases hok
  | none =>
    rw [hp] at hok
    cases hs : checkSorted ord out with
    | some w => rw [hs] at hok; cases hok
    | none =>
      obtain ⟨hlen, hcnt⟩ := checkPermutation_none_sound hp
      exact ⟨hlen, hcnt, checkSortedFrom_none_adj ord 0 out hs⟩

/-- **Inversion witness soundness**: whenever `checkSorted ord out` reports
`some (.inversion idx a b)`, `a` and `b` are the actual adjacent elements at `out[idx]` and
`out[idx + 1]` and they strictly violate `keyLe ord a.keyBits b.keyBits = false`. -/
theorem sortCheck_inversion_witness_sound
    (ord : KeyOrder) (out : List KVEntry) (idx : Nat) (a b : KVEntry)
    (hw : checkSorted ord out = some (.inversion idx a b)) :
    out[idx]? = some a ∧
    out[idx + 1]? = some b ∧
    keyLe ord a.keyBits b.keyBits = false := by
  obtain ⟨_, ha, hb, hinv⟩ := checkSortedFrom_some_sound ord 0 out idx a b hw
  simpa using ⟨ha, hb, hinv⟩

end AIRLean.Verdict.SortCheck
