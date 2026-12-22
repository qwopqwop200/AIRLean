import AIRLean.Verdict.Guards

/-!
# Stage D's decision (`airlean/gpu/diffexec.py`)

Stage D compares the GPU's output bytes with the interpreter's on the same AIR. Python
collects the observations (which bytes are exact, the GPU bytes of every run, the caps, the
merged-load model runs); the conclusion is decided here:

* exact path: CONFIRMED when no cap holds, every threadgroup ran and every element is a real
  mismatch (`Elem.real`: the bytes differ and, for a whole element, the two sides are not both
  NaN, whose payloads the GPU may change);
* the format-confusion signature (`formatSignature`, docs/apple-gpu.md 4.8) on every element (two on
  the approximate path) under no blocking cap (`sigCaps`);
* approximate path: or a confirmed merged-load model (`misConfirmed`).

Values are exact: every binary16 and bfloat16 value is an integer multiple of 2^-133
(`scaled`), so the signature's tests are integer comparisons. Meaning
(`signature_far`, `signature_near`): the GPU's bits read in the output's own format are more
than 1/8 of the expected value away from it (outside every tolerance stage D allows on the
approximate path, at most 2^-6 relative above its absolute floor), and read in the other
16-bit format they are a nonzero value within 2^-7 relative of it (or, read as half, 2^-25
absolute: half's rounding error below 2^-14). Zero reads alike in both formats, and below
2^-24 any value is "near" in absolute terms: neither is evidence of a format confusion.
-/

namespace AIRLean.Verdict

inductive Fmt where
  | half
  | bfloat
  | float
  deriving BEq, Repr, DecidableEq

def Fmt.other : Fmt → Fmt
  | .half => .bfloat
  | .bfloat => .half
  | .float => .float

def Fmt.ofString? : String → Option Fmt
  | "half" => some .half
  | "bfloat" => some .bfloat
  | "float" => some .float
  | _ => none

/-- The value of 16-bit pattern `b` in format `k` as an integer multiple of 2^-133 (`none`
for an infinity, NaN, or 32-bit `float`). -/
def scaled (k : Fmt) (b : Nat) : Option Int :=
  let sign : Int := if b / 32768 % 2 == 1 then -1 else 1
  match k with
  | .half =>
    let e := b / 1024 % 32
    let m := b % 1024
    if e == 31 then none
    else if e == 0 then some (sign * m * 2 ^ 109)
    else some (sign * (1024 + m) * 2 ^ (e + 108))
  | .bfloat =>
    let e := b / 128 % 256
    let m := b % 128
    if e == 255 then none
    else if e == 0 then some (sign * m)
    else some (sign * (128 + m) * 2 ^ (e - 1))
  | .float => none

/-- `(|y - w| ≤ |w| / 8)`: `y` (possibly infinite or NaN: never close) is close to `w`. -/
def close8 (y : Option Int) (w : Int) : Bool :=
  match y with
  | some y => decide (8 * (y - w).natAbs ≤ w.natAbs)
  | none => false

/-- `x`, the bits read in format `o`, is a nonzero value within `max(2^-7 |w|, floor)`, where
`floor` is 2^-25 for half and 0 for bfloat. -/
def near (o : Fmt) (x w : Int) : Bool :=
  x != 0 && (decide (128 * (x - w).natAbs ≤ w.natAbs) ||
    decide (o = .half ∧ (x - w).natAbs ≤ 2 ^ 108))

def sigName : Fmt → String
  | .half => "bfloat-bits-in-half"
  | .bfloat => "half-bits-in-bfloat"
  | .float => ""

/-- The format-confusion signature (formerly Python's diffexec.format_signature): the
output (format `k`) holds the other 16-bit format's encoding of about the expected value, while
it is more than 1/8 off read in its own. -/
def formatSignature (k : Fmt) (e g : Nat) : Option String :=
  if e == g then none
  else match scaled k e, scaled k.other g with
    | some w, some x =>
      if w == 0 || close8 (scaled k g) w then none
      else if near k.other x w then some (sigName k) else none
    | _, _ => none

/-- `stage_d_ref._is_nan_pair`: both sides are NaN in the binding's float encoding (or any float
encoding of this width when the format is unknown). -/
def isNanPair (k : Option Fmt) (size a b : Nat) : Bool :=
  let nan32 (x : Nat) := x / 8388608 % 256 == 255 && x % 8388608 != 0
  let half (x : Nat) := x / 1024 % 32 == 31 && x % 1024 != 0
  let bf (x : Nat) := x / 128 % 256 == 255 && x % 128 != 0
  match k with
  | some .float => size == 4 && nan32 a && nan32 b
  | some .half => size == 2 && half a && half b
  | some .bfloat => size == 2 && bf a && bf b
  | none =>
    if size == 4 then nan32 a && nan32 b
    else if size == 2 then (half a && half b) || (bf a && bf b)
    else false

/-- One differing element: its size, the interpreter's and the GPU's bytes (little-endian),
and whether every byte of it was written (`whole`). -/
structure Elem where
  size : Nat
  expect : Nat
  got : Nat
  whole : Bool

/-- A real mismatch: the bytes differ and, for a whole element, not two NaNs. -/
def Elem.real (x : Elem) (k : Option Fmt := none) : Bool :=
  x.expect != x.got && !(x.whole && isNanPair k x.size x.expect x.got)

/-- The signature of an element of the binding's float type `k` (none for 4-byte floats and
non-float bindings). -/
def sigOf (k : Option Fmt) (x : Elem) : Option String :=
  match k with
  | some .half => if x.size == 2 then formatSignature .half x.expect x.got else none
  | some .bfloat => if x.size == 2 then formatSignature .bfloat x.expect x.got else none
  | _ => none

/-- One merged-load model run (`StageD.modelStats`): differing elements, whether it
compared every element that differed per element, and how many it compared. A run that could
not be made has no counts. -/
structure Model where
  roundTo : Nat
  mismatches : Option Nat
  covered : Bool
  compared : Nat

/-- The merged-load model confirms the GPU result: nothing blocks it (sampling,
nondeterminism, other caps) and one model run matches the GPU on every element it compares,
compares some and covers every element that differed. -/
def Model.matches (m : Model) : Bool := m.mismatches == some 0 && m.covered && m.compared > 0

def misConfirmed (blocked : Bool) (models : List Model) : Bool :=
  !blocked && models.any Model.matches

/-- Stage D's tier for one finding, and the rule id (`ruleIds`) of a CONFIRMED one.
`caps`: the reasons a mismatch cannot be CONFIRMED (`stage_d_ref._caps`), `full`: every
threadgroup ran, `mis`: a confirmed merged-load model. -/
def decide (approx : Bool) (k : Option Fmt) (caps : List String) (full : Bool) (elems : List Elem)
    (mis : Bool) : String × Option String :=
  if !approx && caps.isEmpty && full && !elems.isEmpty && elems.all (fun x => x.real k) then
    (CONFIRMED, some "gpu-interp-mismatch")
  else if sigConfirms approx (elems.map fun x => (sigOf k x).isSome) caps then
    (CONFIRMED, some "format-signature")
  else if approx && mis then (CONFIRMED, some "misaligned-merged-load")
  else (SUSPECT, none)

/-! ## Theorems -/

theorem formatSignature_ne {k : Fmt} {e g : Nat} {s : String} (h : formatSignature k e g = some s) :
    e ≠ g := by
  intro heq; simp [formatSignature, heq] at h

/-- The signature's bits, read in the output's own format, are more than 1/8 of the expected
value away from it (or not finite). -/
theorem signature_far {k : Fmt} {e g : Nat} {s : String} (h : formatSignature k e g = some s) :
    ∃ w, scaled k e = some w ∧ w ≠ 0 ∧ ∀ y, scaled k g = some y → w.natAbs < 8 * (y - w).natAbs := by
  unfold formatSignature at h
  split at h
  · cases h
  · split at h
    · rename_i w x he hx
      refine ⟨w, he, ?_, ?_⟩
      · intro hw; simp [hw] at h
      · intro y hy
        have : close8 (scaled k g) w = false := by
          cases hc : close8 (scaled k g) w
          · rfl
          · simp [hc] at h
        simp [close8, hy] at this
        omega
    · cases h

/-- Read in the other 16-bit format, the signature's bits are a nonzero value within 2^-7
relative of the expected value, or, read as half, within 2^-25 absolute. -/
theorem signature_near {k : Fmt} {e g : Nat} {s : String} (h : formatSignature k e g = some s) :
    ∃ w x, scaled k e = some w ∧ scaled k.other g = some x ∧ x ≠ 0 ∧
      (128 * (x - w).natAbs ≤ w.natAbs ∨ (k.other = .half ∧ (x - w).natAbs ≤ 2 ^ 108)) := by
  unfold formatSignature at h
  split at h
  · cases h
  · split at h
    · rename_i w x he hx
      refine ⟨w, x, he, hx, ?_⟩
      split at h
      · cases h
      · split at h
        · rename_i hn
          simp only [near, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hn
          exact ⟨hn.1, hn.2⟩
        · cases h
    · cases h

/-- An element with the signature is a real mismatch: the expected value is finite in the
output's format and the GPU's bits are finite in the other one, so the two are not both NaN. -/
theorem sig_real {k : Option Fmt} {x : Elem} (h : (sigOf k x).isSome) : x.real k := by
  unfold sigOf at h
  cases k with
  | none => simp at h
  | some f =>
    cases f with
    | float => simp at h
    | half =>
      simp only at h
      split at h
      · rename_i hs
        obtain ⟨s, hsig⟩ := Option.isSome_iff_exists.mp h
        have hne := formatSignature_ne hsig
        obtain ⟨w, y, hw, _, -⟩ := signature_near hsig
        simp only [beq_iff_eq] at hs
        simp only [Elem.real, isNanPair, hs]
        simp only [scaled] at hw
        split at hw
        · cases hw
        · simp_all <;> omega
      · simp at h
    | bfloat =>
      simp only at h
      split at h
      · rename_i hs
        obtain ⟨s, hsig⟩ := Option.isSome_iff_exists.mp h
        have hne := formatSignature_ne hsig
        obtain ⟨w, y, hw, _, -⟩ := signature_near hsig
        simp only [beq_iff_eq] at hs
        simp only [Elem.real, isNanPair, hs]
        simp only [scaled] at hw
        split at hw
        · cases hw
        · simp_all <;> omega
      · simp at h

/-- What a CONFIRMED stage-D finding rests on: the exact path with no cap, full coverage and
only real mismatches; or the signature on every element (at least two on the approximate path)
with no blocking cap; or, on the approximate path, a confirmed merged-load model. -/
theorem decide_confirmed {approx : Bool} {k : Option Fmt} {caps : List String} {full : Bool}
    {elems : List Elem} {mis : Bool} (h : (decide approx k caps full elems mis).1 = CONFIRMED) :
    (approx = false ∧ caps = [] ∧ full = true ∧ elems ≠ [] ∧ ∀ x ∈ elems, x.real k = true) ∨
    (elems.length ≥ (if approx then 2 else 1) ∧ (∀ x ∈ elems, (sigOf k x).isSome) ∧
      sigCaps caps = []) ∨
    (approx = true ∧ mis = true) := by
  unfold decide at h
  by_cases h1 : (!approx && caps.isEmpty && full && !elems.isEmpty && elems.all (fun x => x.real k)) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true] at h1
    exact .inl ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, by simpa using h1.1.2, h1.2⟩
  · by_cases h2 : sigConfirms approx (elems.map fun x => (sigOf k x).isSome) caps = true
    · simp only [sigConfirms, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.isEmpty_iff, List.length_map, List.mem_map] at h2
      refine .inr (.inl ⟨h2.1.1, fun x hx => h2.1.2 _ ⟨x, hx, rfl⟩, h2.2⟩)
    · by_cases h3 : (approx && mis) = true
      · simp at h3; exact .inr (.inr h3)
      · simp [h1, h2, h3, SUSPECT, CONFIRMED] at h

/-- A confirmed merged-load model: nothing blocked the models, and one run compared elements
and matched the GPU on all of them, covering every element that differed. -/
theorem misConfirmed_matches {blocked : Bool} {models : List Model}
    (h : misConfirmed blocked models = true) :
    blocked = false ∧ ∃ m ∈ models, m.mismatches = some 0 ∧ m.covered = true ∧ m.compared > 0 := by
  simp only [misConfirmed, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨hb, m, hm, hmm⟩ := h
  simp only [Model.matches, Bool.and_eq_true, decide_eq_true_eq] at hmm
  exact ⟨hb, m, hm, by simpa using hmm.1.1, hmm.1.2, hmm.2⟩

end AIRLean.Verdict
