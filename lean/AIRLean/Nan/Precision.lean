import AIRLean.Fuzz.Check

/-!
# The shadow-precision report rule

Exact rational precision-loss decision (`loses`, `causeOf`, `site`) and soundness theorems
(`loses_iff`, `site_reported`, `site_exact`) backing `Nan/ShadowRun.lean`.
-/

namespace AIRLean.Nan
open AIRLean.Fuzz (pow2 flog2 ratToFloat)
open AIRLean.ErrorBounds (ab)

inductive PKind where
  | float | half | bfloat
  deriving DecidableEq, Repr

def PKind.p : PKind → Nat
  | .float => 24 | .half => 11 | .bfloat => 8

def PKind.emin : PKind → Int
  | .float => -126 | .half => -14 | .bfloat => -126

def ulpExp (k : PKind) (s : Rat) : Int :=
  if pow2 k.emin ≤ ab s then flog2 (ab s) else k.emin

def noLoss (k : PKind) (x s : Rat) : Bool :=
  x == s || (decide (ab s < pow2 k.emin) && decide (ab x < pow2 k.emin))

def loses (k : PKind) (b : Nat) : Option Rat → Option Rat → Bool
  | some x, some s =>
    b == 0 || (!noLoss k x s && decide (b ≤ k.p) && decide (pow2 (ulpExp k s - k.p + b) ≤ ab (x - s)))
  | _, _ => b == 0

theorem loses_iff {k : PKind} {b : Nat} {x s : Rat} (hb : 0 < b) :
    loses k b (some x) (some s) = true ↔
      noLoss k x s = false ∧ b ≤ k.p ∧ pow2 (ulpExp k s - k.p + b) ≤ ab (x - s) := by
  simp only [loses, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨by rintro (h | ⟨⟨h1, h2⟩, h3⟩); omega; exact ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => .inr ⟨⟨h1, h2⟩, h3⟩⟩

def lost (k : PKind) : Option Rat → Option Rat → Float
  | some x, some s =>
    if noLoss k x s then 0 else
    let ulps := ab (x - s) / pow2 (ulpExp k s - k.p + 1)
    if ulps < 1 / 2 then 0 else
    let v := Float.log2 (ratToFloat ulps) + 1
    if v < k.p.toFloat then v else k.p.toFloat
  | _, _ => 0

def unary : List String :=
  ["sqrt", "rsqrt", "fabs", "exp", "exp2", "exp10", "log", "log2", "log10",
   "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh"]

def opQ : String → List Rat → Option Rat
  | "fadd", [a, b] => some (a + b)
  | "fsub", [a, b] => some (a - b)
  | "fmul", [a, b] => some (a * b)
  | "fdiv", [a, b] | "divide", [a, b] => if b = 0 then none else some (a / b)
  | "fma", [a, b, c] | "fmuladd", [a, b, c] => some (a * b + c)
  | "fabs", [a] => some (ab a)
  | _, _ => none

def causeOf (name : String) (k : PKind) (vals shs : List (Option Rat)) (s : Option Rat) : String :=
  let tiny := pow2 k.emin
  let under : Option Rat × Option Rat → Bool
    | (some v, some t) => v != t && decide (0 < ab t) && decide (ab t < tiny)
    | _ => false
  let rcpFtz : Bool :=
    (k == .float || k == .bfloat) && (name == "fdiv" || name == "divide") &&
    match vals, shs with
    | [_, some _], [_, some sb] => decide (1 < ab sb * tiny)
    | _, _ => false
  if (vals.zip shs).any under || rcpFtz then "underflow"
  else if unary.contains name then "amplification"
  else
    let terms : Option (Rat × Rat) := match name, shs with
      | "fadd", some a :: some b :: _ => some (a, b)
      | "fsub", some a :: some b :: _ => some (a, -b)
      | "fma", some a :: some b :: some c :: _ | "fmuladd", some a :: some b :: some c :: _ => some (a * b, c)
      | _, _ => none
    match terms, s with
    | some (a, b), some s =>
      if decide (a * b < 0) && decide (2 * ab s ≤ max (ab a) (ab b)) then "cancellation" else "accumulation"
    | _, _ => "accumulation"

structure Witness where
  vals : List (Option Rat)
  shs : List (Option Rat)
  x : Option Rat
  s : Option Rat
  exact : Bool

structure Site where
  name : String
  kind : PKind
  k : Nat
  n : Nat
  bad : Nat
  cross : Nat
  worst : Option Witness

def Witness.crosses (w : Witness) (kd : PKind) (k : Nat) : Bool :=
  w.vals.length == w.shs.length && loses kd k w.x w.s &&
    (w.vals.zip w.shs).all fun (v, t) => !loses kd k v t

def Witness.exactOk (w : Witness) (name : String) : Bool :=
  match w.shs.mapM id, w.s with
  | some ts, some s => opQ name ts == some s
  | _, _ => false

def site (st : Site) : Except String (Bool × Option (Float × String × Bool)) :=
  if st.cross = 0 then pure (false, none)
  else match st.worst with
    | none => throw "a site that crossed has no witness"
    | some w =>
      if !w.crosses st.kind st.k then throw "the worst crossing does not cross"
      else if w.exact && !w.exactOk st.name then
        throw "the exact shadow is not the operation's value on the operands' shadows"
      else if st.n ≤ 4 * st.bad then
        pure (true, some (lost st.kind w.x w.s, causeOf st.name st.kind w.vals w.shs w.s, w.exact))
      else pure (false, none)

private theorem site_ok_inv {st : Site} {b : Float} {c : String} {e : Bool}
    (h : site st = .ok (true, some (b, c, e))) :
    st.cross ≥ 1 ∧ st.n ≤ 4 * st.bad ∧ ∃ w, st.worst = some w ∧ w.crosses st.kind st.k = true ∧
      (w.exact = true → w.exactOk st.name = true) ∧
      b = lost st.kind w.x w.s ∧ c = causeOf st.name st.kind w.vals w.shs w.s ∧ e = w.exact := by
  unfold site at h
  split at h; · simp [pure, Except.pure] at h
  split at h; · cases h
  next w hw =>
  split at h; · cases h
  next hc =>
  split at h; · cases h
  next hx =>
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hc hx
    exact ⟨by omega, ‹_›, w, hw, hc, fun he => by simpa [he] using hx, rfl, rfl, rfl⟩
  · simp [pure, Except.pure] at h

theorem site_reported {st : Site} {b : Float} {c : String} {e : Bool}
    (h : site st = .ok (true, some (b, c, e))) :
    st.cross ≥ 1 ∧ st.n ≤ 4 * st.bad ∧ ∃ w, st.worst = some w ∧ w.crosses st.kind st.k = true ∧
      b = lost st.kind w.x w.s ∧ c = causeOf st.name st.kind w.vals w.shs w.s ∧ e = w.exact := by
  obtain ⟨h1, h2, w, hw, hc, -, hb, hca, he⟩ := site_ok_inv h
  exact ⟨h1, h2, w, hw, hc, hb, hca, he⟩

theorem mapM_some {α : Type} : ∀ {l : List (Option α)} {ts : List α}, l.mapM id = some ts →
    l = ts.map some
  | [], _, h => by simp_all
  | none :: _, _, h => by simp at h
  | some _ :: l, _, h => by
    cases hl : l.mapM id with
    | none => simp [hl] at h
    | some _ => simp [hl] at h; subst h; simp [mapM_some hl]

theorem site_exact {st : Site} {b : Float} {c : String}
    (h : site st = .ok (true, some (b, c, true))) :
    ∃ w ts s, st.worst = some w ∧ w.shs = ts.map some ∧ w.s = some s ∧ opQ st.name ts = some s ∧
      loses st.kind st.k w.x (some s) = true := by
  obtain ⟨-, -, w, hw, hc, hok, -, -, he⟩ := site_ok_inv h
  have hok := hok he.symm
  unfold Witness.exactOk at hok; split at hok
  · rename_i ts s hts hs
    simp only [Witness.crosses, Bool.and_eq_true] at hc
    exact ⟨w, ts, s, hw, mapM_some hts, hs, by simpa using hok, hs ▸ hc.1.2⟩
  · cases hok

end AIRLean.Nan
