import AIRLean.Fuzz.Check

/-!
# The shadow-precision report rule

`Nan/ShadowRun.lean` (`leaneval --precision`) runs a launch with a shadow per float register:
the value the register would hold if every earlier modelled operation had been exact. The shadow
is an exact rational through `+ - * /`, `fma` and `fabs`; through `sqrt`, `exp`, `exp2`, `log`
and `log2` (and from such a value on, or past `ShadowRun.maxBits`) it is a binary64 estimate.
Per AIR line it counts the executions, those that lost at least `k` significand bits, and the
crossings (lost `k` bits while no operand did), keeping the worst crossing. `site` decides the
report from those counts and the worst crossing's values:

* `site_reported`: a reported site crossed at least once, at least a quarter of its executions
  lost `k` bits, and its worst crossing loses at least `k` bits while no operand does
  (`loses`, decided exactly on rationals: `loses_iff`); the cause is `causeOf` of that crossing.
* `site_exact`: a site reported with `exact` has a worst crossing whose shadows are all exact
  rationals and whose result shadow is the operation's exact value on the operands' shadows
  (`opQ`): the stated error is the distance from the exact value, not a binary64 estimate.

The reported bits, `lost`, are `log₂` of the exact ulp distance rounded once to binary64 (for
the message); every decision uses `loses`. A precision-loss finding is SUSPECT.
-/

namespace AIRLean.Nan
open AIRLean.Fuzz (pow2 flog2 ratToFloat)
open AIRLean.ErrorBounds (ab)

/-! ## site: a precision-loss finding -/

/-- The float formats the shadow-precision mode judges (`p` significand bits, `emin`). -/
inductive PKind where
  | float | half | bfloat
  deriving DecidableEq, Repr

def PKind.p : PKind → Nat
  | .float => 24 | .half => 11 | .bfloat => 8

def PKind.emin : PKind → Int
  | .float => -126 | .half => -14 | .bfloat => -126

/-- The exponent of the spacing of format `k` at `s`: `⌊log₂|s|⌋` at or above the smallest normal,
`emin` below it; the spacing is `2^(ulpExp - p + 1)`. -/
def ulpExp (k : PKind) (s : Rat) : Int :=
  if pow2 k.emin ≤ ab s then flog2 (ab s) else k.emin

/-- No bit is lost: equal values, or both below the smallest normal. -/
def noLoss (k : PKind) (x s : Rat) : Bool :=
  x == s || (decide (ab s < pow2 k.emin) && decide (ab x < pow2 k.emin))

/-- Whether `x` (format `k`) loses at least `b` significand bits against `s`, i.e.
`log₂(|x - s| / ulp(s)) + 1 ≥ b` with the bits capped at `p`; a non-finite value (`none`) loses
none. -/
def loses (k : PKind) (b : Nat) : Option Rat → Option Rat → Bool
  | some x, some s =>
    b == 0 || (!noLoss k x s && decide (b ≤ k.p) && decide (pow2 (ulpExp k s - k.p + b) ≤ ab (x - s)))
  | _, _ => b == 0

theorem loses_iff {k : PKind} {b : Nat} {x s : Rat} (hb : 0 < b) :
    loses k b (some x) (some s) = true ↔
      noLoss k x s = false ∧ b ≤ k.p ∧ pow2 (ulpExp k s - k.p + b) ≤ ab (x - s) := by
  simp only [loses, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  exact ⟨by rintro (h | ⟨⟨h1, h2⟩, h3⟩); omega; exact ⟨h1, h2, h3⟩,
         fun ⟨h1, h2, h3⟩ => .inr ⟨⟨h1, h2⟩, h3⟩⟩

/-- Lost significand bits for diagnostic messages: `log₂` of the exact ulp distance plus one,
in `[0, p]`, rounded to binary64. -/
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

/-- The exact value of a modelled operation whose result is rational. -/
def opQ : String → List Rat → Option Rat
  | "fadd", [a, b] => some (a + b)
  | "fsub", [a, b] => some (a - b)
  | "fmul", [a, b] => some (a * b)
  | "fdiv", [a, b] | "divide", [a, b] => if b = 0 then none else some (a / b)
  | "fma", [a, b, c] => some (a * b + c)
  | "fmuladd", [a, b, c] => some (a * b + c)
  | "fabs", [a] => some (ab a)
  | _, _ => none

/-- The cause of a crossing: underflow (an operand's shadow is a nonzero below the smallest
normal and the operand differs from it, or a binary32/bfloat16 division whose divisor exceeds
`2^(-emin)` so fast-math `rcp(b)` flushes to zero under FTZ), amplification (a unary intrinsic),
cancellation (an addition of terms of opposite sign at least twice the result's size), else
accumulation. -/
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
      | "fma", some a :: some b :: some c :: _ => some (a * b, c)
      | "fmuladd", some a :: some b :: some c :: _ => some (a * b, c)
      | _, _ => none
    match terms, s with
    | some (a, b), some s =>
      if decide (a * b < 0) && decide (2 * ab s ≤ max (ab a) (ab b)) then "cancellation"
      else "accumulation"
    | _, _ => "accumulation"

/-- The worst crossing of a site: its operands (binary64), their shadows, its result and its
shadow (`none`: not finite), and whether every shadow came as an exact rational. -/
structure Witness where
  vals : List (Option Rat)
  shs : List (Option Rat)
  x : Option Rat
  s : Option Rat
  exact : Bool

/-- One AIR line of a shadow-precision run: the operation, format, threshold `k`, and
its executions, lossy executions (at least `k` bits) and crossings. -/
structure Site where
  name : String
  kind : PKind
  k : Nat
  n : Nat
  bad : Nat
  cross : Nat
  worst : Option Witness

/-- The witness crosses: its result loses at least `k` bits, no operand does. -/
def Witness.crosses (w : Witness) (kd : PKind) (k : Nat) : Bool :=
  w.vals.length == w.shs.length && loses kd k w.x w.s &&
    (w.vals.zip w.shs).all fun (v, t) => !loses kd k v t

/-- An exact witness's result shadow is the operation's exact value on the operands' shadows. -/
def Witness.exactOk (w : Witness) (name : String) : Bool :=
  match w.shs.mapM id, w.s with
  | some ts, some s => opQ name ts == some s
  | _, _ => false

/-- `precision.shadow_run` for one site: reported or not, and the reported bits, cause and
whether the stated error is exact. A site that crossed must come with a witness that crosses, and
an exact witness must be the operation's exact value. -/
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
  split at h; · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h; exact h.1.elim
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
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h; exact h.1.elim

/-- **site.** A reported site crossed at least once, at least a quarter of its executions lost
`k` bits, and its worst crossing loses at least `k` bits (exactly, `loses_iff`) while none of its
operands does; the bits and the cause are computed from that crossing. -/
theorem site_reported {st : Site} {b : Float} {c : String} {e : Bool}
    (h : site st = .ok (true, some (b, c, e))) :
    st.cross ≥ 1 ∧ st.n ≤ 4 * st.bad ∧ ∃ w, st.worst = some w ∧ w.crosses st.kind st.k = true ∧
      b = lost st.kind w.x w.s ∧ c = causeOf st.name st.kind w.vals w.shs w.s ∧ e = w.exact := by
  obtain ⟨h1, h2, w, hw, hc, -, hb, hca, he⟩ := site_ok_inv h
  exact ⟨h1, h2, w, hw, hc, hb, hca, he⟩

theorem mapM_some {α : Type} : ∀ {l : List (Option α)} {ts : List α}, l.mapM id = some ts →
    l = ts.map some
  | [], _, h => by simp at h; subst h; rfl
  | none :: _, _, h => by simp at h
  | some a :: l, _, h => by
    cases hl : l.mapM id with
    | none => simp [hl] at h
    | some us => simp [hl] at h; subst h; simp [mapM_some hl]

/-- **site, exact.** When the reported error is marked exact, the worst crossing's shadows are
exact rationals and its result shadow is the operation's exact value on them: the result `x`
loses at least `k` bits against that exact value. -/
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
