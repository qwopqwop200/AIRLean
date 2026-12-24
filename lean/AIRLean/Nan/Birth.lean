import AIRLean.Nan.BirthDefs
import AIRLean.Nan.Ieee
import AIRLean.Sem.FloatProof

/-!
# What made a NaN or Inf at an instruction

`nan.nan_births` runs the origin launch in the interpreter and stops at the instructions whose
result has a NaN or Inf lane while no operand lane is NaN or Inf. `birth` names the cause from
the operation and the classes of the operand lanes, by the IEEE facts of `Nan/Ieee.lean`:

* `birth_impossible`: when `birth` refuses an observation (`none`: a NaN from `fadd`, `fsub`,
  `fmul`, `fma`, `fptrunc` or an integer conversion; from `fdiv` unless both operands are zero
  after the flush; from `frem` unless the divisor is; from `sqrt` unless the operand is
  negative), no IEEE execution of the operation on the values the lanes stand for has NaN bits:
  the interpreter's result contradicts IEEE arithmetic, a tool failure.
* `birth_cause`: the causes it names hold of every IEEE execution that shows the observed class.

The values are the interpreter's: a binary64 holding a value of the instruction's format exactly
(`tests/sem_ref/fp.py`), so its class (NaN, infinity, zero, finite) is the class of that value; a
nonzero value below binary32's smallest normal may be flushed to zero in binary32 and bfloat16
(`fp.ftz32`, `Admits`). Other intrinsics get no cause (`some ""`).
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)
open AIRLean.Sem.FloatSpec (UF fmt fmaU remU roundTo)
open Float.Model.UnpackedFloat

/-- `lane` classifies as the IEEE specification does (`Sem.FloatProof.classify` on binary64). -/
theorem lane_cls (k : Option FKind) (b : UInt64) :
    ((lane k b).cls = .nan ↔ Sem.FloatSpec.unpack .double b = .notANumber) ∧
    ((lane k b).cls = .inf ↔ ∃ s, Sem.FloatSpec.unpack .double b = .infinity s) ∧
    ((lane k b).cls = .zero ↔ ∃ s, Sem.FloatSpec.unpack .double b = .zero s) := by
  have hb : b.toNat < 2 ^ FKind.double.bits := b.toNat_lt
  rcases Sem.FloatProof.classify (Sem.FloatProof.fits .double) b hb with
    ⟨h, n, i, z⟩ | ⟨h, n, i, z⟩ | ⟨h, n, i, z, -⟩ | ⟨m, e, hm, h, n, i, z, -⟩ <;>
    simp [lane, h, n, i, z]

/-- The values of the operation's format a lane stands for: the value itself, or zero when the
format flushes it. -/
def Admits (l : Lane) (u : UF) : Prop :=
  match l.cls, u with
  | .zero, .zero _ => True
  | .fin, .finite s .. => (s = .negative) = (l.neg = true)
  | .fin, .zero _ => l.tiny = true
  | _, _ => False

/-- `Admits` lane by lane. -/
def AdmitsAll : List Lane → List UF → Prop
  | [], [] => True
  | l :: ls, u :: us => Admits l u ∧ AdmitsAll ls us
  | _, _ => False

theorem admitsAll_cons {os : List Lane} {u : UF} {us : List UF} (h : AdmitsAll os (u :: us)) :
    ∃ l ls, os = l :: ls ∧ Admits l u ∧ AdmitsAll ls us := by
  cases os with
  | nil => exact h.elim
  | cons l ls => exact ⟨l, ls, rfl, h.1, h.2⟩

theorem admitsAll_nil {os : List Lane} (h : AdmitsAll os []) : os = [] := by
  cases os
  · rfl
  · exact h.elim

theorem admits_fin0 {l : Lane} {u : UF} (h : Admits l u) : Fin0 u := by
  rcases l with ⟨c, n, t⟩
  cases c <;> cases u <;> simp_all [Admits, Fin0]

/-- The IEEE value, before `pack`, of operation `o` in format `f` on operand values `us`
(`itofp`'s operand is an integer: `ofInt_fin0`). -/
def ieee (f : Float.Model.Format) : BOp → List UF → Option UF
  | .fadd, [a, b] => some (add f a b)
  | .fsub, [a, b] => some (sub f a b)
  | .fmul, [a, b] => some (mul f a b)
  | .fdiv, [a, b] => some (div f a b)
  | .frem, [a, b] => some (remU f a b)
  | .fptrunc, [a] => some (roundTo f a)
  | .sqrt, [a] => some (sqrt f a)
  | .fma, [a, b, c] => some (fmaU f a b c)
  | _, _ => none

/-- The class the bits of `pack k u` show. -/
def Shows (k : FKind) (u : UF) : Cls → Prop
  | .nan => Sem.FloatSpec.unpack k (Sem.FloatSpec.pack k u) = .notANumber
  | .inf => ∃ s, Sem.FloatSpec.unpack k (Sem.FloatSpec.pack k u) = .infinity s
  | .zero => ∃ s, Sem.FloatSpec.unpack k (Sem.FloatSpec.pack k u) = .zero s
  | .fin => ∃ s m e h, Sem.FloatSpec.unpack k (Sem.FloatSpec.pack k u) = .finite s m e h

theorem admits_zero {l : Lane} {u : UF} (h : Admits l u) (hz : IsZero u) : l.z = true := by
  rcases l with ⟨c, n, t⟩
  cases c <;> cases u <;> simp_all [Admits, IsZero, Lane.z]

theorem admits_negfin {l : Lane} {u : UF} (h : Admits l u) (hn : NegFin u) :
    l.cls = .fin ∧ l.neg = true := by
  rcases l with ⟨c, n, t⟩
  match u, hn with
  | .finite .negative _ _ _, _ => cases c <;> simp_all [Admits]

theorem shows_nan {k : FKind} {u : UF} (h : Shows k u .nan) : u = .notANumber := by
  simp only [Shows, unpack_pack] at h; exact pack_nan h

theorem shows_inf_ne {k : FKind} {u : UF} (h : Shows k u .inf) : u ≠ .notANumber := by
  intro e; subst e
  obtain ⟨s, hs⟩ := h
  rw [unpack_pack, unpack_pack_nan] at hs
  cases hs

/-- **birth, refused.** When `birth` refuses a NaN result, no IEEE execution of the operation on
operand values the lanes stand for has NaN bits. -/
theorem birth_impossible {k : FKind} {o : BOp} {os : List Lane} {us : List UF} {u : UF}
    (hadm : AdmitsAll os us) (hu : ieee (fmt k) o us = some u)
    (hb : birth o os .nan = none) : ¬ Shows k u .nan := by
  intro hs
  have hn := shows_nan hs
  subst hn
  unfold ieee at hu
  split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hu
  · -- fadd
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    exact fin0_ne_nan (add_fin0 (admits_fin0 ha) (admits_fin0 hb')) hu
  · -- fsub
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    exact fin0_ne_nan (sub_fin0 (admits_fin0 ha) (admits_fin0 hb')) hu
  · -- fmul
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    exact fin0_ne_nan (mul_fin0 (admits_fin0 ha) (admits_fin0 hb')) hu
  · -- fdiv
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    have ⟨za, zb⟩ := div_nan (admits_fin0 ha) (admits_fin0 hb') hu
    simp [birth, admits_zero ha za, admits_zero hb' zb] at hb
  · -- frem
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    have zb := rem_nan (admits_fin0 ha) (admits_fin0 hb') hu
    simp [birth, admits_zero hb' zb] at hb
  · -- fptrunc
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    exact fin0_ne_nan (roundTo_fin0 (admits_fin0 ha)) hu
  · -- sqrt
    rename_i a
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    have ⟨c, n⟩ := admits_negfin ha (sqrt_nan (admits_fin0 ha) hu)
    simp [birth, c, n] at hb
  · -- fma
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain ⟨lc, _, rfl, hc, hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    exact fin0_ne_nan (fma_fin0 (admits_fin0 ha) (admits_fin0 hb') (admits_fin0 hc)) hu

/-- **birth, cause.** A cause `birth` names holds of every IEEE execution of the operation on
operand values the lanes stand for whose bits show the result's class: "0/0" divides zeros,
"remainder by zero" has a zero divisor, "square root of a negative" a negative finite operand,
and "overflow" a zero or finite IEEE value, whose bits are infinite only because its exponent is
too large for the format. ("division by zero" says that the divisor's lane is zero after the
flush, `Lane.z`.) -/
theorem birth_cause {k : FKind} {o : BOp} {os : List Lane} {us : List UF} {u : UF} {r : Cls}
    {c : String} (hadm : AdmitsAll os us) (hu : ieee (fmt k) o us = some u)
    (hs : Shows k u r) (hb : birth o os r = some c) :
    (c = "0/0" → ∃ a b, us = [a, b] ∧ IsZero a ∧ IsZero b) ∧
    (c = "remainder by zero" → ∃ a b, us = [a, b] ∧ IsZero b) ∧
    (c = "square root of a negative" → ∃ a, us = [a] ∧ NegFin a) ∧
    (c = "overflow" → Fin0 u) := by
  unfold ieee at hu
  split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hu <;> subst hu
  · -- fadd
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    have f := add_fin0 (f := fmt k) (admits_fin0 ha) (admits_fin0 hb')
    cases r <;> simp [birth] at hb <;> subst hb <;> simp [f]
  · -- fsub
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    have f := sub_fin0 (f := fmt k) (admits_fin0 ha) (admits_fin0 hb')
    cases r <;> simp [birth] at hb <;> subst hb <;> simp [f]
  · -- fmul
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    have f := mul_fin0 (f := fmt k) (admits_fin0 ha) (admits_fin0 hb')
    cases r <;> simp [birth] at hb <;> subst hb <;> simp [f]
  · -- fdiv
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    cases r <;> simp only [birth] at hb
    · split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
      subst hb
      have := div_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs)
      simp only [true_implies]
      exact ⟨⟨_, _, rfl, this⟩, by simp, by simp, by simp⟩
    · split at hb <;> simp only [Option.some.injEq] at hb <;> subst hb
      · simp
      · rename_i hz
        have := div_fin0 (f := fmt k) (admits_fin0 ha) (admits_fin0 hb')
          (fun h => by simp [admits_zero hb' h] at hz)
        simp [this]
    all_goals (simp only [Option.some.injEq] at hb; subst hb; simp)
  · -- frem
    rename_i a b
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    cases r <;> simp only [birth] at hb
    · split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
      subst hb
      have := rem_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs)
      exact ⟨by simp, fun _ => ⟨_, _, rfl, this⟩, by simp, by simp⟩
    · simp only [Option.some.injEq] at hb; subst hb
      by_cases hz : IsZero b
      · exfalso
        have fa := admits_fin0 ha
        match a, b, hz, fa with
        | .zero _, .zero _, _, _ => exact shows_inf_ne hs rfl
        | .finite .., .zero _, _, _ => exact shows_inf_ne hs rfl
      · simp [rem_fin0 (admits_fin0 ha) (admits_fin0 hb') hz]
    all_goals (simp only [Option.some.injEq] at hb; subst hb; simp)
  · -- fptrunc
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    have f := roundTo_fin0 (f := fmt k) (admits_fin0 ha)
    cases r <;> simp [birth] at hb <;> subst hb <;> simp [f]
  · -- sqrt
    rename_i a
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    cases r <;> simp only [birth] at hb
    · split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
      subst hb
      simp [sqrt_nan (admits_fin0 ha) (shows_nan hs)]
    · simp only [Option.some.injEq] at hb; subst hb
      by_cases hn : NegFin a
      · exfalso
        match a, hn with
        | .finite .negative _ _ _, _ => exact shows_inf_ne hs rfl
      · simp [sqrt_fin0 (admits_fin0 ha) hn]
    all_goals (simp only [Option.some.injEq] at hb; subst hb; simp)
  · -- fma
    obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
    obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
    obtain ⟨lc, _, rfl, hc, hadm⟩ := admitsAll_cons hadm
    obtain rfl := admitsAll_nil hadm
    have f := fma_fin0 (f := fmt k) (admits_fin0 ha) (admits_fin0 hb') (admits_fin0 hc)
    cases r <;> simp [birth] at hb <;> subst hb <;> simp [f]

theorem birthExt_core_agrees (o : BOp) (os : List Lane) (r : Cls) :
    birthExt (.core o) os r false = birth o os r := rfl

/-! ## Soundness theorems for `ExtBOp` / `birthExt` -/

/-- The unit positive finite unpacked float `1` (`1 * 2^0`), nonzero and finite in every format. -/
private def oneUF : UF := .finite .positive 1 0 (by decide)

private theorem oneUF_fin0 : Fin0 oneUF := trivial

private theorem oneUF_not_zero : ¬ IsZero oneUF := by simp [oneUF, IsZero]

/-- IEEE unpacked-float model for the IEEE-specified extended operations in `ExtBOp`:
* `.core o`: delegates to `ieee`;
* `.divide` / `.fdivFast`: IEEE division `div f a b` (`air.divide.*` / fast-math `fdiv`);
* `.rsqrt`: IEEE reciprocal square root `1 / sqrt(a)`;
* `.convert false`: float-to-float rounding conversion `roundTo f a` (`air.convert.f.*.f.*`). -/
def ieeeExt (f : Float.Model.Format) : ExtBOp → List UF → Option UF
  | .core o, us => ieee f o us
  | .divide, [a, b] => some (div f a b)
  | .fdivFast, [a, b] => some (div f a b)
  | .rsqrt, [a] => some (div f oneUF (sqrt f a))
  | .convert false, [a] => some (roundTo f a)
  | _, _ => none

/-- For core `BOp`s, `birthExt` refuses an observation if and only if `birth` does, regardless of
whether `ftzTag` is enabled. -/
theorem birthExt_core_none_iff (o : BOp) (os : List Lane) (r : Cls) (ftzTag : Bool) :
    birthExt (.core o) os r ftzTag = none ↔ birth o os r = none := by
  cases ftzTag
  · rfl
  · cases o <;> cases r <;> cases os with
    | nil => simp [birthExt, birth]
    | cons a l1 =>
      cases l1 with
      | nil => simp [birthExt, birth]
      | cons b l2 =>
        cases l2 with
        | nil =>
          simp only [birthExt, birth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          try (split <;> simp)
        | cons c l3 => simp [birthExt, birth]

/-- **Extended birth, refused.** When `birthExt` refuses a NaN result for any IEEE-modelled
`ExtBOp` (core op with or without `ftzTag`, `divide`, `fdivFast`, `rsqrt`, or float-to-float
`convert`), no IEEE execution on operand values admitted by the lanes has NaN bits. -/
theorem birthExt_impossible {k : FKind} {o : ExtBOp} {os : List Lane} {us : List UF} {u : UF}
    {ftzTag : Bool} (hadm : AdmitsAll os us) (hu : ieeeExt (fmt k) o us = some u)
    (hb : birthExt o os .nan ftzTag = none) : ¬ Shows k u .nan := by
  cases o with
  | core bo =>
    have hb0 : birth bo os .nan = none := (birthExt_core_none_iff bo os .nan ftzTag).mp hb
    exact birth_impossible hadm hu hb0
  | divide =>
    match us, hu with
    | [a, b], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu
      intro hs
      have hn := shows_nan hs
      rw [hn] at hu
      obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
      obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
      obtain rfl := admitsAll_nil hadm
      have ⟨za, zb⟩ := div_nan (admits_fin0 ha) (admits_fin0 hb') hu
      simp [birthExt, admits_zero ha za, admits_zero hb' zb] at hb
  | fdivFast =>
    match us, hu with
    | [a, b], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu
      intro hs
      have hn := shows_nan hs
      rw [hn] at hu
      obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
      obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
      obtain rfl := admitsAll_nil hadm
      have ⟨za, zb⟩ := div_nan (admits_fin0 ha) (admits_fin0 hb') hu
      simp [birthExt, admits_zero ha za, admits_zero hb' zb] at hb
  | rsqrt =>
    match us, hu with
    | [a], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu
      intro hs
      have hn := shows_nan hs
      rw [hn] at hu
      obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
      obtain rfl := admitsAll_nil hadm
      have hfa := admits_fin0 ha
      by_cases hneg : NegFin a
      · have ⟨c, n⟩ := admits_negfin ha hneg
        simp [birthExt, c, n] at hb
      · have hsfin : Fin0 (sqrt (fmt k) a) := sqrt_fin0 hfa hneg
        have ⟨z1, _⟩ := div_nan oneUF_fin0 hsfin hu
        exact oneUF_not_zero z1
  | convert fromInt =>
    cases fromInt with
    | true => simp [ieeeExt] at hu
    | false =>
      match us, hu with
      | [a], hu =>
        simp only [ieeeExt, Option.some.injEq] at hu
        intro hs
        have hn := shows_nan hs
        rw [hn] at hu
        obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
        obtain rfl := admitsAll_nil hadm
        exact fin0_ne_nan (roundTo_fin0 (admits_fin0 ha)) hu
  | logOp | expOp | domainOp => simp [ieeeExt] at hu

/-- **Integer-to-float conversion (`air.convert.f.*.{s,u}.*`), refused.** An integer-to-float
conversion never produces NaN bits in IEEE arithmetic, matching `birthExt (.convert true) [l] .nan = none`. -/
theorem birthExt_convert_int_impossible (k : FKind) (n : Int) (l : Lane) (ftzTag : Bool) :
    birthExt (.convert true) [l] .nan ftzTag = none ∧ ¬ Shows k (ofInt (fmt k) n) .nan := by
  refine ⟨rfl, fun hs => ?_⟩
  exact fin0_ne_nan (ofInt_fin0 (fmt k) n) (shows_nan hs)

private theorem birth_no_ext_tags {bo : BOp} {os : List Lane} {r : Cls} {c : String}
    (hb : birth bo os r = some c) :
    c ≠ "0/0 (FTZ)" ∧ c ≠ "remainder by zero (FTZ)" ∧
    c ≠ "rsqrt of a negative" ∧ c ≠ "overflow (fast-math)" := by
  unfold birth at hb
  split at hb
  all_goals try split at hb
  all_goals cases hb
  all_goals try split
  all_goals simp

/-- **Extended birth, cause.** Every cause named by `birthExt` for an IEEE-modelled `ExtBOp`
holds of every IEEE execution showing the observed result class (including FTZ-tagged variants,
`air.divide`, `fdiv fast`, `air.rsqrt`, and `air.convert`). For `rsqrt`, an infinite result
classified as `"overflow"` is either a finite IEEE value whose exponent overflows `pack` (`Fin0 u`)
or a sub-format operand whose `sqrt` underflowed to zero. -/
theorem birthExt_cause {k : FKind} {o : ExtBOp} {os : List Lane} {us : List UF} {u : UF} {r : Cls}
    {c : String} {ftzTag : Bool} (hadm : AdmitsAll os us) (hu : ieeeExt (fmt k) o us = some u)
    (hs : Shows k u r) (hb : birthExt o os r ftzTag = some c) :
    ((c = "0/0" ∨ c = "0/0 (FTZ)") → ∃ a b, us = [a, b] ∧ IsZero a ∧ IsZero b) ∧
    ((c = "remainder by zero" ∨ c = "remainder by zero (FTZ)") → ∃ a b, us = [a, b] ∧ IsZero b) ∧
    ((c = "square root of a negative" ∨ c = "rsqrt of a negative") → ∃ a, us = [a] ∧ NegFin a) ∧
    ((c = "overflow" ∨ c = "overflow (fast-math)") →
      Fin0 u ∨ (o = .rsqrt ∧ ∃ a, us = [a] ∧ IsZero (sqrt (fmt k) a))) := by
  cases o with
  | core bo =>
    cases ftzTag with
    | false =>
      have hb0 : birth bo os r = some c := hb
      have bc := birth_cause hadm hu hs hb0
      have nt := birth_no_ext_tags hb0
      refine ⟨fun h => h.elim bc.1 (fun e => absurd e nt.1),
              fun h => h.elim bc.2.1 (fun e => absurd e nt.2.1),
              fun h => h.elim bc.2.2.1 (fun e => absurd e nt.2.2.1),
              fun h => h.elim (fun e => Or.inl (bc.2.2.2 e)) (fun e => absurd e nt.2.2.2)⟩
    | true =>
      cases bo with
      | fdiv =>
        match us, hu with
        | [a, b], hu =>
          simp only [ieeeExt, ieee, Option.some.injEq] at hu
          subst hu
          obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
          obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
          obtain rfl := admitsAll_nil hadm
          cases r <;> simp only [birthExt, birth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
          · split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
            subst hb
            have hd := div_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs)
            refine ⟨fun _ => ⟨_, _, rfl, hd⟩, ?_, ?_, ?_⟩ <;> (split <;> simp)
          · split at hb <;> simp only [Option.some.injEq] at hb <;> subst hb
            · refine ⟨?_, ?_, ?_, ?_⟩ <;> (split <;> simp)
            · rename_i hz
              have hf := div_fin0 (f := fmt k) (admits_fin0 ha) (admits_fin0 hb')
                (fun h => by simp [admits_zero hb' h] at hz)
              simp [hf]
          all_goals (simp only [Option.some.injEq] at hb; subst hb; simp)
      | frem =>
        match us, hu with
        | [a, b], hu =>
          simp only [ieeeExt, ieee, Option.some.injEq] at hu
          subst hu
          obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
          obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
          obtain rfl := admitsAll_nil hadm
          cases r <;> simp only [birthExt, birth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
          · split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
            subst hb
            have hr := rem_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs)
            refine ⟨?_, fun _ => ⟨_, _, rfl, hr⟩, ?_, ?_⟩ <;> (split <;> simp)
          · simp only [Option.some.injEq] at hb; subst hb
            by_cases hz : IsZero b
            · exfalso
              have fa := admits_fin0 ha
              match a, b, hz, fa with
              | .zero _, .zero _, _, _ => exact shows_inf_ne hs rfl
              | .finite .., .zero _, _, _ => exact shows_inf_ne hs rfl
            · simp [rem_fin0 (admits_fin0 ha) (admits_fin0 hb') hz]
          all_goals (simp only [Option.some.injEq] at hb; subst hb; simp)
      | itofp | other => simp [ieeeExt, ieee] at hu
      | fadd | fsub | fmul | fptrunc | sqrt | fma =>
        simp only [birthExt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
        have bc := birth_cause hadm hu hs hb
        have nt := birth_no_ext_tags hb
        refine ⟨fun h => h.elim bc.1 (fun e => absurd e nt.1),
                fun h => h.elim bc.2.1 (fun e => absurd e nt.2.1),
                fun h => h.elim bc.2.2.1 (fun e => absurd e nt.2.2.1),
                fun h => h.elim (fun e => Or.inl (bc.2.2.2 e)) (fun e => absurd e nt.2.2.2)⟩
  | divide =>
    match us, hu with
    | [a, b], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu
      subst hu
      obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
      obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
      obtain rfl := admitsAll_nil hadm
      cases r <;> simp only [birthExt] at hb
      · split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
        subst hb
        have hd := div_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs)
        refine ⟨fun _ => ⟨_, _, rfl, hd⟩, ?_, ?_, ?_⟩ <;> (split <;> simp)
      · split at hb <;> simp only [Option.some.injEq] at hb <;> subst hb
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> (split <;> simp)
        · rename_i hz
          have hf := div_fin0 (f := fmt k) (admits_fin0 ha) (admits_fin0 hb')
            (fun h => by simp [admits_zero hb' h] at hz)
          simp [hf]
      all_goals (simp only [Option.some.injEq] at hb; subst hb; simp)
  | fdivFast =>
    match us, hu with
    | [a, b], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu
      subst hu
      obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
      obtain ⟨lb, _, rfl, hb', hadm⟩ := admitsAll_cons hadm
      obtain rfl := admitsAll_nil hadm
      cases r <;> simp only [birthExt] at hb
      · split at hb
        · simp only [Option.some.injEq] at hb; subst hb
          have hd := div_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs)
          refine ⟨fun _ => ⟨_, _, rfl, hd⟩, ?_, ?_, ?_⟩ <;> (split <;> simp)
        · split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
          subst hb; simp
      · split at hb <;> simp only [Option.some.injEq] at hb <;> subst hb
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> (split <;> simp)
        · rename_i hz
          have hf := div_fin0 (f := fmt k) (admits_fin0 ha) (admits_fin0 hb')
            (fun h => by simp [admits_zero hb' h] at hz)
          simp [hf]
      all_goals (simp only [Option.some.injEq] at hb; subst hb; simp)
  | rsqrt =>
    match us, hu with
    | [a], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu
      subst hu
      obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
      obtain rfl := admitsAll_nil hadm
      cases r <;> simp only [birthExt] at hb
      · split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
        subst hb
        have hneg : NegFin a := by
          by_cases hn : NegFin a
          · exact hn
          · exfalso
            have hsfin := sqrt_fin0 (f := fmt k) (admits_fin0 ha) hn
            exact oneUF_not_zero (div_nan oneUF_fin0 hsfin (shows_nan hs)).1
        simp [hneg]
      · split at hb <;> simp only [Option.some.injEq] at hb <;> subst hb
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> (split <;> simp)
        · rename_i hz
          have hnz : ¬ IsZero a := fun h => by simp [admits_zero ha h] at hz
          have hfa := admits_fin0 ha
          by_cases hneg : NegFin a
          · exfalso
            match a, hneg with
            | .finite .negative m e hm, _ =>
              have hsnan : sqrt (fmt k) (.finite .negative m e hm) = .notANumber := rfl
              have hdnan : div (fmt k) oneUF .notANumber = .notANumber := by simp [oneUF, div]
              rw [hsnan, hdnan] at hs
              exact shows_inf_ne hs rfl
          · by_cases hsz : IsZero (sqrt (fmt k) a)
            · refine ⟨by simp, by simp, by simp, fun _ => Or.inr ⟨rfl, a, rfl, hsz⟩⟩
            · have hsfin := sqrt_fin0 (f := fmt k) hfa hneg
              simp [div_fin0 oneUF_fin0 hsfin hsz]
      all_goals (simp only [Option.some.injEq] at hb; subst hb; simp)
  | convert fromInt =>
    cases fromInt with
    | true => simp [ieeeExt] at hu
    | false =>
      match us, hu with
      | [a], hu =>
        simp only [ieeeExt, Option.some.injEq] at hu
        subst hu
        obtain ⟨la, _, rfl, ha, hadm⟩ := admitsAll_cons hadm
        obtain rfl := admitsAll_nil hadm
        have hf := roundTo_fin0 (f := fmt k) (admits_fin0 ha)
        cases r <;> simp [birthExt] at hb <;> subst hb <;> simp [hf]
  | logOp | expOp | domainOp => simp [ieeeExt] at hu

/-- **Extended birth, transcendental & fast-math domain classification.** -/
theorem birthExt_domain_cause (a b : Lane) (os : List Lane) (ftzTag : Bool) :
    (birthExt .logOp [a] .nan ftzTag = none ↔ ¬ (a.cls = .fin ∧ a.neg = true)) ∧
    (∀ c, birthExt .logOp [a] .nan ftzTag = some c → c = "log of a negative" ∧ a.cls = .fin ∧ a.neg = true) ∧
    (∀ c, birthExt .logOp [a] .inf ftzTag = some c →
      ((c = "log of zero" ∨ c = "log of zero (FTZ)") ↔ a.z = true)) ∧
    (birthExt .fdivFast [a, b] .nan ftzTag = some "fast-math reciprocal overflow" ↔
      a.z = true ∧ b.z = false) ∧
    birthExt .expOp [a] .inf ftzTag = some "overflow" ∧
    birthExt .domainOp os .nan ftzTag = some "domain error" := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [birthExt]
  · intro c hc; simp only [birthExt] at hc; split at hc <;> simp_all
  · intro c hc; simp only [birthExt] at hc; split at hc <;> cases hc
    · split <;> simp_all
    · simp_all
  · simp only [birthExt]
    by_cases ha : a.z = true <;> by_cases hb : b.z = true <;> simp [ha, hb]
    split <;> simp

end AIRLean.Nan
