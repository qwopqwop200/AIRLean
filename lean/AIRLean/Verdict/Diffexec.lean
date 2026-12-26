import AIRLean.Verdict.Guards

/-! # Stage D's decision (`AIRLean.Native.Pipeline` / `AIRLean.Verdict.StageD`) -/

namespace AIRLean.Verdict

inductive Fmt where
  | half | bfloat | float
  deriving BEq, Repr, DecidableEq

def Fmt.other : Fmt → Fmt
  | .half => .bfloat | .bfloat => .half | .float => .float

def Fmt.ofString? : String → Option Fmt
  | "half" => some .half | "bfloat" => some .bfloat | "float" => some .float | _ => none

/-- 16-bit `(exp, mant, expMax)` unpacking for half/bfloat. -/
private def expMant16 (k : Fmt) (b : Nat) : Nat × Nat × Nat :=
  match k with
  | .half => (b / 1024 % 32, b % 1024, 31)
  | _ => (b / 128 % 256, b % 128, 255)

/-- Value of 16-bit pattern `b` in format `k` as an integer multiple of `2^-133`. -/
def scaled (k : Fmt) (b : Nat) : Option Int :=
  let sign : Int := if b / 32768 % 2 == 1 then -1 else 1
  let (e, m, emax) := expMant16 k b
  match k with
  | .half =>
    if e == emax then none else if e == 0 then some (sign * m * 2 ^ 109) else some (sign * (1024 + m) * 2 ^ (e + 108))
  | .bfloat =>
    if e == emax then none else if e == 0 then some (sign * m) else some (sign * (128 + m) * 2 ^ (e - 1))
  | .float => none

def close8 (y : Option Int) (w : Int) : Bool :=
  match y with | some y => decide (8 * (y - w).natAbs ≤ w.natAbs) | none => false

def near (o : Fmt) (x w : Int) : Bool :=
  x != 0 && (decide (128 * (x - w).natAbs ≤ w.natAbs) || decide (o = .half ∧ (x - w).natAbs ≤ 2 ^ 108))

def sigName : Fmt → String
  | .half => "bfloat-bits-in-half" | .bfloat => "half-bits-in-bfloat" | .float => ""

def formatSignature (k : Fmt) (e g : Nat) : Option String :=
  if e == g then none
  else match scaled k e, scaled k.other g with
    | some w, some x =>
      if w == 0 || close8 (scaled k g) w then none
      else if near k.other x w then some (sigName k) else none
    | _, _ => none

private def isNan16 (k : Fmt) (x : Nat) : Bool :=
  let (e, m, emax) := expMant16 k x; e == emax && m != 0

def isNanPair (k : Option Fmt) (size a b : Nat) : Bool :=
  let nan32 (x : Nat) := x / 8388608 % 256 == 255 && x % 8388608 != 0
  match k with
  | some .float => size == 4 && nan32 a && nan32 b
  | some f => size == 2 && isNan16 f a && isNan16 f b
  | none =>
    if size == 4 then nan32 a && nan32 b
    else if size == 2 then (isNan16 .half a && isNan16 .half b) || (isNan16 .bfloat a && isNan16 .bfloat b)
    else false

structure Elem where
  size : Nat
  expect : Nat
  got : Nat
  whole : Bool

def Elem.real (x : Elem) (k : Option Fmt := none) : Bool :=
  x.expect != x.got && !(x.whole && isNanPair k x.size x.expect x.got)

def sigOf (k : Option Fmt) (x : Elem) : Option String :=
  match k with
  | some .half => if x.size == 2 then formatSignature .half x.expect x.got else none
  | some .bfloat => if x.size == 2 then formatSignature .bfloat x.expect x.got else none
  | _ => none

structure Model where
  roundTo : Nat
  mismatches : Option Nat
  covered : Bool
  compared : Nat

def Model.matches (m : Model) : Bool := m.mismatches == some 0 && m.covered && m.compared > 0
def misConfirmed (blocked : Bool) (models : List Model) : Bool := !blocked && models.any Model.matches

def decide (approx : Bool) (k : Option Fmt) (caps : List String) (full : Bool) (elems : List Elem)
    (mis : Bool) : String × Option String :=
  if !approx && caps.isEmpty && full && !elems.isEmpty && elems.all (·.real k) then
    (CONFIRMED, some "gpu-interp-mismatch")
  else if sigConfirms approx (elems.map fun x => (sigOf k x).isSome) caps then
    (CONFIRMED, some "format-signature")
  else if approx && mis then (CONFIRMED, some "misaligned-merged-load")
  else (SUSPECT, none)

/-! ## Theorems -/

theorem formatSignature_ne {k : Fmt} {e g : Nat} {s : String} (h : formatSignature k e g = some s) :
    e ≠ g := fun heq => by simp [formatSignature, heq] at h

theorem signature_far {k : Fmt} {e g : Nat} {s : String} (h : formatSignature k e g = some s) :
    ∃ w, scaled k e = some w ∧ w ≠ 0 ∧ ∀ y, scaled k g = some y → w.natAbs < 8 * (y - w).natAbs := by
  unfold formatSignature at h
  split at h; · cases h
  split at h
  · rename_i w x he hx
    refine ⟨w, he, fun hw => by simp [hw] at h, fun y hy => ?_⟩
    cases hc : close8 (scaled k g) w
    · simp [close8, hy] at hc; omega
    · simp [hc] at h
  · cases h

theorem signature_near {k : Fmt} {e g : Nat} {s : String} (h : formatSignature k e g = some s) :
    ∃ w x, scaled k e = some w ∧ scaled k.other g = some x ∧ x ≠ 0 ∧
      (128 * (x - w).natAbs ≤ w.natAbs ∨ (k.other = .half ∧ (x - w).natAbs ≤ 2 ^ 108)) := by
  unfold formatSignature at h
  repeat (split at h <;> try cases h)
  rename_i w x he hx _ hn
  simp only [near, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hn
  exact ⟨w, x, he, hx, hn.1, hn.2⟩

private theorem scaled_ne_nan {k : Fmt} {b : Nat} {w : Int} (h : scaled k b = some w) :
    isNan16 k b = false := by
  cases k <;> simp only [scaled, isNan16, expMant16] at h ⊢
  · cases h1 : (b / 1024 % 32 == 31) <;> simp_all
  · cases h1 : (b / 128 % 256 == 255) <;> simp_all
  · cases h

theorem sig_real {k : Option Fmt} {x : Elem} (h : (sigOf k x).isSome) : x.real k := by
  unfold sigOf at h
  cases k with
  | none => simp at h
  | some f =>
    cases f with
    | float => simp at h
    | half | bfloat =>
      simp only at h
      split at h
      · rename_i hs
        obtain ⟨s, hsig⟩ := Option.isSome_iff_exists.mp h
        have hne := formatSignature_ne hsig
        obtain ⟨w, _, hw, _, -⟩ := signature_near hsig
        simp [Elem.real, isNanPair, beq_iff_eq.mp hs, hne, scaled_ne_nan hw]
      · simp at h

theorem decide_confirmed {approx : Bool} {k : Option Fmt} {caps : List String} {full : Bool}
    {elems : List Elem} {mis : Bool} (h : (decide approx k caps full elems mis).1 = CONFIRMED) :
    (approx = false ∧ caps = [] ∧ full = true ∧ elems ≠ [] ∧ ∀ x ∈ elems, x.real k = true) ∨
    (elems.length ≥ (if approx then 2 else 1) ∧ (∀ x ∈ elems, (sigOf k x).isSome) ∧
      sigCaps caps = []) ∨
    (approx = true ∧ mis = true) := by
  unfold decide at h
  split at h
  · rename_i h1; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true] at h1
    exact .inl ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, by simpa using h1.1.2, h1.2⟩
  · split at h
    · rename_i _ h2
      simp only [sigConfirms, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.isEmpty_iff, List.length_map, List.mem_map] at h2
      exact .inr (.inl ⟨h2.1.1, fun x hx => h2.1.2 _ ⟨x, hx, rfl⟩, h2.2⟩)
    · split at h
      · rename_i _ _ h3; simp only [Bool.and_eq_true] at h3; exact .inr (.inr h3)
      · simp [SUSPECT, CONFIRMED] at h

theorem misConfirmed_matches {blocked : Bool} {models : List Model}
    (h : misConfirmed blocked models = true) :
    blocked = false ∧ ∃ m ∈ models, m.mismatches = some 0 ∧ m.covered = true ∧ m.compared > 0 := by
  simp only [misConfirmed, Model.matches, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hb, m, hm, ⟨hm0, hc⟩, hcmp⟩ := h
  exact ⟨hb, m, hm, hm0, hc, hcmp⟩

end AIRLean.Verdict
