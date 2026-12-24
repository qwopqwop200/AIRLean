/-!
# Pure Lean Parallel Algorithm Oracles (`AIRLean.Verdict.AlgoOracle`)

Self-contained Lean algorithmic contract oracles for parallel GPU primitives — verifying
outputs directly against mathematical specifications without needing an external CPU backend:

* **Prefix scan (`checkScan`)**: exact inclusive & exclusive prefix-sum verification with
  first-index mismatch witness (`scanOracle_sound`).
* **Histogram (`checkHistogram`)**: exact bin-count & conservation (`bins.sum = inp.length`)
  verification with conservation/bin mismatch witness (`histogramOracle_conservation_sound`).
* **Stream compaction (`checkCompact`)**: exact predicate-filtered order-preserving output
  verification (`compactOracle_sound`).
-/

namespace AIRLean.Verdict.AlgoOracle

/-! ## Prefix Scan Oracle -/

/-- Inclusive vs exclusive prefix scan mode. -/
inductive ScanKind where
  | inclusive
  | exclusive
  deriving Repr, DecidableEq

/-- Running-sum helper for prefix scans. -/
def scanGo (kind : ScanKind) (acc : Int) : List Int → List Int
  | [] => []
  | x :: xs =>
    match kind with
    | .inclusive =>
      let acc' := acc + x
      acc' :: scanGo kind acc' xs
    | .exclusive =>
      acc :: scanGo kind (acc + x) xs

/-- Exact mathematical specification of an inclusive or exclusive prefix scan over `Int`. -/
def expectedScan (kind : ScanKind) (inp : List Int) : List Int :=
  scanGo kind 0 inp

/-- Failure witness for prefix scan verification. -/
inductive ScanWitness where
  | lengthMismatch (expected actual : Nat)
  | valueMismatch (idx : Nat) (expected actual : Int)
  deriving Repr, DecidableEq

/-- Elementwise comparison returning the first mismatch witness. -/
def firstIntMismatch : Nat → List Int → List Int → Option ScanWitness
  | _, [], [] => none
  | idx, e :: es, a :: as =>
    if e == a then firstIntMismatch (idx + 1) es as
    else some (.valueMismatch idx e a)
  | _, es, as => some (.lengthMismatch es.length as.length)

/-- Verify a GPU prefix scan output `out` against `expectedScan kind inp`. -/
def checkScan (kind : ScanKind) (inp out : List Int) : Option ScanWitness :=
  let exp := expectedScan kind inp
  if exp.length != out.length then
    some (.lengthMismatch exp.length out.length)
  else
    firstIntMismatch 0 exp out

/-! ## Histogram Oracle -/

/-- Failure witness for histogram verification. -/
inductive HistWitness where
  | outOfRangeInput (idx val numBins : Nat)
  | binLengthMismatch (expected actual : Nat)
  | conservationViolation (expectedN actualSum : Nat)
  | binCountMismatch (binIdx expected actual : Nat)
  deriving Repr, DecidableEq

/-- Sum of all bin counts in a histogram. -/
def binSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + binSum xs

/-- Check that every input element lies strictly below `numBins`. -/
def checkInputsInRange (numBins : Nat) : Nat → List Nat → Option HistWitness
  | _, [] => none
  | idx, v :: vs =>
    if v < numBins then checkInputsInRange numBins (idx + 1) vs
    else some (.outOfRangeInput idx v numBins)

/-- Check that each bin `b` matches `inp.count b`. -/
def checkBinsFrom (inp : List Nat) : Nat → List Nat → Option HistWitness
  | _, [] => none
  | b, actual :: rest =>
    let exp := inp.count b
    if actual == exp then checkBinsFrom inp (b + 1) rest
    else some (.binCountMismatch b exp actual)

/-- Expected exact histogram of `inp` across `numBins` bins. -/
def expectedHistogram (numBins : Nat) (inp : List Nat) : List Nat :=
  (List.range numBins).map fun b => inp.count b

/-- Verify a GPU histogram `bins` against input keys `inp` across `numBins` bins:
checks input bounds, bin array length, exact total conservation (`binSum bins == inp.length`),
and exact per-bin counts. -/
def checkHistogram (numBins : Nat) (inp bins : List Nat) : Option HistWitness :=
  match checkInputsInRange numBins 0 inp with
  | some w => some w
  | none =>
    if bins.length != numBins then
      some (.binLengthMismatch numBins bins.length)
    else if binSum bins != inp.length then
      some (.conservationViolation inp.length (binSum bins))
    else
      checkBinsFrom inp 0 bins

/-! ## Stream Compaction Oracle -/

/-- Failure witness for stream compaction verification. -/
inductive CompactWitness where
  | lengthMismatch (expected actual : Nat)
  | elemMismatch (idx : Nat) (expected actual : Int)
  deriving Repr, DecidableEq

/-- Exact order-preserving stream compaction specification. -/
def expectedCompact : List Int → List Bool → List Int
  | x :: xs, true :: ms => x :: expectedCompact xs ms
  | _ :: xs, false :: ms => expectedCompact xs ms
  | _, _ => []

def firstCompactMismatch : Nat → List Int → List Int → Option CompactWitness
  | _, [], [] => none
  | idx, e :: es, a :: as =>
    if e == a then firstCompactMismatch (idx + 1) es as
    else some (.elemMismatch idx e a)
  | _, es, as => some (.lengthMismatch es.length as.length)

/-- Verify a GPU stream compaction output `out` against `expectedCompact inp mask`. -/
def checkCompact (inp : List Int) (mask : List Bool) (out : List Int) : Option CompactWitness :=
  let exp := expectedCompact inp mask
  if exp.length != out.length then
    some (.lengthMismatch exp.length out.length)
  else
    firstCompactMismatch 0 exp out

/-! ## Soundness Theorems -/

private theorem firstIntMismatch_none_iff :
    ∀ (idx : Nat) (xs ys : List Int),
      firstIntMismatch idx xs ys = none ↔ xs = ys
  | _, [], [] => by simp [firstIntMismatch]
  | _, _ :: _, [] => by simp [firstIntMismatch]
  | _, [], _ :: _ => by simp [firstIntMismatch]
  | idx, x :: xs, y :: ys => by
    unfold firstIntMismatch
    by_cases hxy : x = y
    · subst hxy
      simp [firstIntMismatch_none_iff (idx + 1) xs ys]
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp [hbeq, hxy]

/-- **Prefix scan oracle soundness**: `checkScan kind inp out = none` if and only if
`out = expectedScan kind inp`. -/
theorem scanOracle_sound (kind : ScanKind) (inp out : List Int) :
    checkScan kind inp out = none ↔ out = expectedScan kind inp := by
  unfold checkScan
  constructor
  · intro h
    dsimp only at h
    split at h
    · cases h
    · exact ((firstIntMismatch_none_iff 0 (expectedScan kind inp) out).mp h).symm
  · intro heq
    subst heq
    simp [(firstIntMismatch_none_iff 0 (expectedScan kind inp) (expectedScan kind inp)).mpr rfl]

private theorem checkBinsFrom_none_get :
    ∀ (inp : List Nat) (base : Nat) (bs : List Nat),
      checkBinsFrom inp base bs = none →
      ∀ (i : Nat), i < bs.length → bs[i]? = some (inp.count (base + i))
  | _, _, [], _, i, hi => by simp at hi
  | inp, base, a :: rest, h, i, hi => by
    unfold checkBinsFrom at h
    dsimp only at h
    split at h
    · rename_i hbeq
      have ha : a = inp.count base := beq_iff_eq.mp hbeq
      cases i with
      | zero =>
        simp [ha]
      | succ j =>
        have ih := checkBinsFrom_none_get inp (base + 1) rest h j (by simpa using hi)
        have hadd : base + (j + 1) = base + 1 + j := by omega
        rw [hadd]
        exact ih
    · cases h

/-- **Histogram conservation & exactness soundness**: whenever `checkHistogram numBins inp bins = none`,
the total mass across all bins equals `inp.length` (`binSum bins = inp.length`), `bins.length = numBins`,
and every bin `b < numBins` equals `inp.count b`. -/
theorem histogramOracle_conservation_sound (numBins : Nat) (inp bins : List Nat)
    (hok : checkHistogram numBins inp bins = none) :
    binSum bins = inp.length ∧
    bins.length = numBins ∧
    ∀ (b : Nat), b < numBins → bins[b]? = some (inp.count b) := by
  unfold checkHistogram at hok
  cases hr : checkInputsInRange numBins 0 inp with
  | some w => rw [hr] at hok; cases hok
  | none =>
    rw [hr] at hok
    dsimp only at hok
    split at hok
    · cases hok
    · next hlen =>
      have hlenEq : bins.length = numBins := by simpa using hlen
      split at hok
      · cases hok
      · next hsum =>
        have hsumEq : binSum bins = inp.length := by simpa using hsum
        refine ⟨hsumEq, hlenEq, ?_⟩
        intro b hb
        have hget := checkBinsFrom_none_get inp 0 bins hok b (by omega)
        simpa using hget

private theorem firstCompactMismatch_none_iff :
    ∀ (idx : Nat) (xs ys : List Int),
      firstCompactMismatch idx xs ys = none ↔ xs = ys
  | _, [], [] => by simp [firstCompactMismatch]
  | _, _ :: _, [] => by simp [firstCompactMismatch]
  | _, [], _ :: _ => by simp [firstCompactMismatch]
  | idx, x :: xs, y :: ys => by
    unfold firstCompactMismatch
    by_cases hxy : x = y
    · subst hxy
      simp [firstCompactMismatch_none_iff (idx + 1) xs ys]
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp [hbeq, hxy]

/-- **Stream compaction oracle soundness**: `checkCompact inp mask out = none` if and only if
`out = expectedCompact inp mask`. -/
theorem compactOracle_sound (inp : List Int) (mask : List Bool) (out : List Int) :
    checkCompact inp mask out = none ↔ out = expectedCompact inp mask := by
  unfold checkCompact
  constructor
  · intro h
    dsimp only at h
    split at h
    · cases h
    · exact ((firstCompactMismatch_none_iff 0 (expectedCompact inp mask) out).mp h).symm
  · intro heq
    subst heq
    simp [(firstCompactMismatch_none_iff 0 (expectedCompact inp mask) (expectedCompact inp mask)).mpr rfl]

end AIRLean.Verdict.AlgoOracle
