/-! # Pure Lean Parallel Algorithm Oracles (`AIRLean.Verdict.AlgoOracle`) -/

namespace AIRLean.Verdict.AlgoOracle

inductive ScanKind where
  | inclusive | exclusive
  deriving Repr, DecidableEq

def scanGo (kind : ScanKind) (acc : Int) : List Int → List Int
  | [] => []
  | x :: xs =>
    let acc' := acc + x
    match kind with
    | .inclusive => acc' :: scanGo kind acc' xs
    | .exclusive => acc :: scanGo kind acc' xs

def expectedScan (kind : ScanKind) (inp : List Int) : List Int := scanGo kind 0 inp

inductive ScanWitness where
  | lengthMismatch (expected actual : Nat)
  | valueMismatch (idx : Nat) (expected actual : Int)
  deriving Repr, DecidableEq

private def firstMismatch {α : Type} (mkLen : Nat → Nat → α) (mkVal : Nat → Int → Int → α) :
    Nat → List Int → List Int → Option α
  | _, [], [] => none
  | idx, e :: es, a :: as =>
    if e == a then firstMismatch mkLen mkVal (idx + 1) es as else some (mkVal idx e a)
  | _, es, as => some (mkLen es.length as.length)

private def checkListMatch {α : Type} (mkLen : Nat → Nat → α) (mkVal : Nat → Int → Int → α)
    (exp out : List Int) : Option α :=
  if exp.length != out.length then some (mkLen exp.length out.length)
  else firstMismatch mkLen mkVal 0 exp out

def checkScan (kind : ScanKind) (inp out : List Int) : Option ScanWitness :=
  checkListMatch ScanWitness.lengthMismatch ScanWitness.valueMismatch (expectedScan kind inp) out

inductive HistWitness where
  | outOfRangeInput (idx val numBins : Nat)
  | binLengthMismatch (expected actual : Nat)
  | conservationViolation (expectedN actualSum : Nat)
  | binCountMismatch (binIdx expected actual : Nat)
  deriving Repr, DecidableEq

def binSum (xs : List Nat) : Nat := xs.sum

def checkInputsInRange (numBins : Nat) : Nat → List Nat → Option HistWitness
  | _, [] => none
  | idx, v :: vs =>
    if v < numBins then checkInputsInRange numBins (idx + 1) vs
    else some (.outOfRangeInput idx v numBins)

def checkBinsFrom (inp : List Nat) : Nat → List Nat → Option HistWitness
  | _, [] => none
  | b, actual :: rest =>
    let exp := inp.count b
    if actual == exp then checkBinsFrom inp (b + 1) rest
    else some (.binCountMismatch b exp actual)

def checkHistogram (numBins : Nat) (inp bins : List Nat) : Option HistWitness :=
  match checkInputsInRange numBins 0 inp with
  | some w => some w
  | none =>
    if bins.length != numBins then some (.binLengthMismatch numBins bins.length)
    else if binSum bins != inp.length then some (.conservationViolation inp.length (binSum bins))
    else checkBinsFrom inp 0 bins

inductive CompactWitness where
  | lengthMismatch (expected actual : Nat)
  | elemMismatch (idx : Nat) (expected actual : Int)
  deriving Repr, DecidableEq

def expectedCompact : List Int → List Bool → List Int
  | x :: xs, true :: ms => x :: expectedCompact xs ms
  | _ :: xs, false :: ms => expectedCompact xs ms
  | _, _ => []

def checkCompact (inp : List Int) (mask : List Bool) (out : List Int) : Option CompactWitness :=
  checkListMatch CompactWitness.lengthMismatch CompactWitness.elemMismatch (expectedCompact inp mask) out

/-! ## Soundness Theorems -/

private theorem firstMismatch_none_iff {α : Type}
    (mkLen : Nat → Nat → α) (mkVal : Nat → Int → Int → α) :
    ∀ (idx : Nat) (xs ys : List Int), firstMismatch mkLen mkVal idx xs ys = none ↔ xs = ys
  | _, [], [] | _, _ :: _, [] | _, [], _ :: _ => by simp [firstMismatch]
  | idx, x :: xs, y :: ys => by
    unfold firstMismatch
    by_cases hxy : x = y
    · subst hxy; simp [firstMismatch_none_iff mkLen mkVal (idx + 1) xs ys]
    · simp [beq_false_of_ne hxy, hxy]

private theorem checkListMatch_none_iff {α : Type}
    (mkLen : Nat → Nat → α) (mkVal : Nat → Int → Int → α) (exp out : List Int) :
    checkListMatch mkLen mkVal exp out = none ↔ out = exp := by
  unfold checkListMatch
  constructor
  · intro h; split at h
    · cases h
    · exact ((firstMismatch_none_iff ..).mp h).symm
  · rintro rfl; simp [(firstMismatch_none_iff ..).mpr rfl]

theorem scanOracle_sound (kind : ScanKind) (inp out : List Int) :
    checkScan kind inp out = none ↔ out = expectedScan kind inp :=
  checkListMatch_none_iff ..

private theorem checkBinsFrom_none_get :
    ∀ (inp : List Nat) (base : Nat) (bs : List Nat),
      checkBinsFrom inp base bs = none →
      ∀ (i : Nat), i < bs.length → bs[i]? = some (inp.count (base + i))
  | _, _, [], _, i, hi => by simp at hi
  | inp, base, a :: rest, h, i, hi => by
    unfold checkBinsFrom at h; dsimp only at h; split at h
    · cases i with
      | zero => simp_all
      | succ j =>
        simpa [show base + (j + 1) = base + 1 + j by omega] using
          checkBinsFrom_none_get inp (base + 1) rest h j (by simpa using hi)
    · cases h

theorem histogramOracle_conservation_sound (numBins : Nat) (inp bins : List Nat)
    (hok : checkHistogram numBins inp bins = none) :
    binSum bins = inp.length ∧
    bins.length = numBins ∧
    ∀ (b : Nat), b < numBins → bins[b]? = some (inp.count b) := by
  unfold checkHistogram at hok
  cases hr : checkInputsInRange numBins 0 inp <;> simp only [hr] at hok
  · split at hok; · cases hok
    rename_i hlen
    split at hok; · cases hok
    rename_i hsum
    have hlenEq : bins.length = numBins := by simpa using hlen
    exact ⟨by simpa using hsum, hlenEq, fun b hb => by
      simpa using checkBinsFrom_none_get inp 0 bins hok b (by omega)⟩
  · cases hok

theorem compactOracle_sound (inp : List Int) (mask : List Bool) (out : List Int) :
    checkCompact inp mask out = none ↔ out = expectedCompact inp mask :=
  checkListMatch_none_iff ..

end AIRLean.Verdict.AlgoOracle
