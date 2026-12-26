import AIRLean.Nan.BirthDefs
import AIRLean.Nan.Ieee
import AIRLean.Sem.FloatProof

/-!
# What made a NaN or Inf at an instruction

Soundness theorems for `birth` and `birthExt` against `AIRLean.Nan.Ieee` / `FloatSpec`:
`lane_cls`, `birthExt_core_agrees`, `birthExt_core_none_iff`, `birthExt_impossible`,
`birth_impossible`, `birthExt_convert_int_impossible`, `birthExt_cause`, `birth_cause`,
and `birthExt_domain_cause`.
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)
open AIRLean.Sem.FloatSpec (UF fmt fmaU remU roundTo)
open Float.Model.UnpackedFloat

theorem lane_cls (k : Option FKind) (b : UInt64) :
    ((lane k b).cls = .nan ↔ Sem.FloatSpec.unpack .double b = .notANumber) ∧
    ((lane k b).cls = .inf ↔ ∃ s, Sem.FloatSpec.unpack .double b = .infinity s) ∧
    ((lane k b).cls = .zero ↔ ∃ s, Sem.FloatSpec.unpack .double b = .zero s) := by
  rcases Sem.FloatProof.classify (Sem.FloatProof.fits .double) b b.toNat_lt with
    ⟨h, n, i, z⟩ | ⟨h, n, i, z⟩ | ⟨h, n, i, z, -⟩ | ⟨m, e, hm, h, n, i, z, -⟩ <;>
    simp [lane, h, n, i, z]

def Admits (l : Lane) (u : UF) : Prop :=
  match l.cls, u with
  | .zero, .zero _ => True
  | .fin, .finite s .. => (s = .negative) = (l.neg = true)
  | .fin, .zero _ => l.tiny = true
  | _, _ => False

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
  cases os; rfl; exact h.elim

theorem admits_fin0 {l : Lane} {u : UF} (h : Admits l u) : Fin0 u := by
  rcases l with ⟨c, n, t⟩; cases c <;> cases u <;> simp_all [Admits, Fin0]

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

def Shows (k : FKind) (u : UF) : Cls → Prop
  | .nan => Sem.FloatSpec.unpack k (Sem.FloatSpec.pack k u) = .notANumber
  | .inf => ∃ s, Sem.FloatSpec.unpack k (Sem.FloatSpec.pack k u) = .infinity s
  | .zero => ∃ s, Sem.FloatSpec.unpack k (Sem.FloatSpec.pack k u) = .zero s
  | .fin => ∃ s m e h, Sem.FloatSpec.unpack k (Sem.FloatSpec.pack k u) = .finite s m e h

theorem admits_zero {l : Lane} {u : UF} (h : Admits l u) (hz : IsZero u) : l.z = true := by
  rcases l with ⟨c, n, t⟩; cases c <;> cases u <;> simp_all [Admits, IsZero, Lane.z]

theorem admits_negfin {l : Lane} {u : UF} (h : Admits l u) (hn : NegFin u) :
    l.cls = .fin ∧ l.neg = true := by
  rcases l with ⟨c, n, t⟩; match u, hn with | .finite .negative .., _ => cases c <;> simp_all [Admits]

theorem shows_nan {k : FKind} {u : UF} (h : Shows k u .nan) : u = .notANumber := by
  simp only [Shows, unpack_pack] at h; exact pack_nan h

theorem shows_inf_ne {k : FKind} {u : UF} (h : Shows k u .inf) : u ≠ .notANumber := by
  rintro rfl; obtain ⟨_, hs⟩ := h; rw [unpack_pack, unpack_pack_nan] at hs; cases hs

private theorem admitsAll_1 {os : List Lane} {a : UF} (h : AdmitsAll os [a]) :
    ∃ la, os = [la] ∧ Admits la a := by
  obtain ⟨la, _, rfl, ha, h⟩ := admitsAll_cons h; obtain rfl := admitsAll_nil h; exact ⟨la, rfl, ha⟩

private theorem admitsAll_2 {os : List Lane} {a b : UF} (h : AdmitsAll os [a, b]) :
    ∃ la lb, os = [la, lb] ∧ Admits la a ∧ Admits lb b := by
  obtain ⟨la, _, rfl, ha, h⟩ := admitsAll_cons h; obtain ⟨lb, rfl, hb⟩ := admitsAll_1 h; exact ⟨la, lb, rfl, ha, hb⟩

private theorem admitsAll_3 {os : List Lane} {a b c : UF} (h : AdmitsAll os [a, b, c]) :
    ∃ la lb lc, os = [la, lb, lc] ∧ Admits la a ∧ Admits lb b ∧ Admits lc c := by
  obtain ⟨la, _, rfl, ha, h⟩ := admitsAll_cons h; obtain ⟨lb, lc, rfl, hb, hc⟩ := admitsAll_2 h; exact ⟨la, lb, lc, rfl, ha, hb, hc⟩

theorem birthExt_core_agrees (o : BOp) (os : List Lane) (r : Cls) :
    birthExt (.core o) os r false = birth o os r := rfl

private def oneUF : UF := .finite .positive 1 0 (by decide)
private theorem oneUF_fin0 : Fin0 oneUF := trivial
private theorem oneUF_not_zero : ¬ IsZero oneUF := by simp [oneUF, IsZero]

def ieeeExt (f : Float.Model.Format) : ExtBOp → List UF → Option UF
  | .core o, us => ieee f o us
  | .divide, [a, b] | .fdivFast, [a, b] => some (div f a b)
  | .rsqrt, [a] => some (div f oneUF (sqrt f a))
  | .convert false, [a] => some (roundTo f a)
  | _, _ => none

theorem birthExt_core_none_iff (o : BOp) (os : List Lane) (r : Cls) (ftzTag : Bool) :
    birthExt (.core o) os r ftzTag = none ↔ birth o os r = none := by
  cases ftzTag
  · rfl
  · rcases os with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> cases o <;> cases r <;>
      simp [birthExt, birth, divCause] <;> try (split <;> simp)

private theorem div_impossible {k : FKind} {os : List Lane} {a b u : UF}
    (hadm : AdmitsAll os [a, b]) (hu : div (fmt k) a b = u)
    (hnone : ∀ la lb, os = [la, lb] → la.z = true → lb.z = true → False) : ¬ Shows k u .nan := fun hs => by
  rw [shows_nan hs] at hu; obtain ⟨la, lb, rfl, ha, hb⟩ := admitsAll_2 hadm
  have ⟨za, zb⟩ := div_nan (admits_fin0 ha) (admits_fin0 hb) hu
  exact hnone la lb rfl (admits_zero ha za) (admits_zero hb zb)

theorem birthExt_impossible {k : FKind} {o : ExtBOp} {os : List Lane} {us : List UF} {u : UF}
    {ftzTag : Bool} (hadm : AdmitsAll os us) (hu : ieeeExt (fmt k) o us = some u)
    (hb : birthExt o os .nan ftzTag = none) : ¬ Shows k u .nan := by
  cases o with
  | core bo =>
    have hb0 := (birthExt_core_none_iff bo os .nan ftzTag).mp hb
    simp only [ieeeExt] at hu; unfold ieee at hu; split at hu <;> cases hu
    · obtain ⟨_, _, rfl, ha, hb'⟩ := admitsAll_2 hadm; exact fun hs => fin0_ne_nan (add_fin0 (admits_fin0 ha) (admits_fin0 hb')) (shows_nan hs)
    · obtain ⟨_, _, rfl, ha, hb'⟩ := admitsAll_2 hadm; exact fun hs => fin0_ne_nan (sub_fin0 (admits_fin0 ha) (admits_fin0 hb')) (shows_nan hs)
    · obtain ⟨_, _, rfl, ha, hb'⟩ := admitsAll_2 hadm; exact fun hs => fin0_ne_nan (mul_fin0 (admits_fin0 ha) (admits_fin0 hb')) (shows_nan hs)
    · exact div_impossible hadm rfl fun _ _ heq za zb => by simp [heq, birth, za, zb] at hb0
    · intro hs; obtain ⟨_, _, rfl, ha, hb'⟩ := admitsAll_2 hadm
      simp [birth, admits_zero hb' (rem_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs))] at hb0
    · obtain ⟨_, rfl, ha⟩ := admitsAll_1 hadm; exact fun hs => fin0_ne_nan (roundTo_fin0 (admits_fin0 ha)) (shows_nan hs)
    · intro hs; obtain ⟨_, rfl, ha⟩ := admitsAll_1 hadm
      have ⟨c, n⟩ := admits_negfin ha (sqrt_nan (admits_fin0 ha) (shows_nan hs)); simp [birth, c, n] at hb0
    · obtain ⟨_, _, _, rfl, ha, hb', hc⟩ := admitsAll_3 hadm
      exact fun hs => fin0_ne_nan (fma_fin0 (admits_fin0 ha) (admits_fin0 hb') (admits_fin0 hc)) (shows_nan hs)
  | divide | fdivFast =>
    match us, hu with
    | [a, b], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu
      exact div_impossible hadm hu fun _ _ heq za zb => by simp [heq, birthExt, divCause, za, zb] at hb
  | rsqrt =>
    match us, hu with
    | [a], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu; intro hs
      obtain ⟨_, rfl, ha⟩ := admitsAll_1 hadm
      by_cases hneg : NegFin a
      · have ⟨c, n⟩ := admits_negfin ha hneg; simp [birthExt, c, n] at hb
      · exact oneUF_not_zero (div_nan oneUF_fin0 (sqrt_fin0 (admits_fin0 ha) hneg) (shows_nan hs ▸ hu)).1
  | convert fromInt =>
    cases fromInt with
    | true => simp [ieeeExt] at hu
    | false =>
      match us, hu with
      | [a], hu =>
        simp only [ieeeExt, Option.some.injEq] at hu; obtain ⟨_, rfl, ha⟩ := admitsAll_1 hadm
        exact fun hs => fin0_ne_nan (roundTo_fin0 (admits_fin0 ha)) (shows_nan hs ▸ hu)
  | logOp | expOp | domainOp => simp [ieeeExt] at hu

theorem birth_impossible {k : FKind} {o : BOp} {os : List Lane} {us : List UF} {u : UF}
    (hadm : AdmitsAll os us) (hu : ieee (fmt k) o us = some u)
    (hb : birth o os .nan = none) : ¬ Shows k u .nan :=
  birthExt_impossible (o := .core o) (ftzTag := false) hadm hu hb

theorem birthExt_convert_int_impossible (k : FKind) (n : Int) (l : Lane) (ftzTag : Bool) :
    birthExt (.convert true) [l] .nan ftzTag = none ∧ ¬ Shows k (ofInt (fmt k) n) .nan :=
  ⟨rfl, fun hs => fin0_ne_nan (ofInt_fin0 (fmt k) n) (shows_nan hs)⟩

private abbrev BirthCause (o : ExtBOp) (k : FKind) (us : List UF) (u : UF) (c : String) : Prop :=
  ((c = "0/0" ∨ c = "0/0 (FTZ)") → ∃ a b, us = [a, b] ∧ IsZero a ∧ IsZero b) ∧
  ((c = "remainder by zero" ∨ c = "remainder by zero (FTZ)") → ∃ a b, us = [a, b] ∧ IsZero b) ∧
  ((c = "square root of a negative" ∨ c = "rsqrt of a negative") → ∃ a, us = [a] ∧ NegFin a) ∧
  ((c = "overflow" ∨ c = "overflow (fast-math)") →
    Fin0 u ∨ (o = .rsqrt ∧ ∃ a, us = [a] ∧ IsZero (sqrt (fmt k) a)))

private theorem div_ext_cause {k : FKind} {o : ExtBOp} {la lb : Lane} {a b : UF} {r : Cls} {c : String}
    (ha : Admits la a) (hb' : Admits lb b) (hs : Shows k (div (fmt k) a b) r)
    (hnan : r = .nan → (la.z = true ∧ lb.z = true ∧ (c = "0/0" ∨ c = "0/0 (FTZ)")) ∨
      c = "fast-math reciprocal overflow")
    (hinf : r = .inf → (lb.z = true ∧ (c = "division by zero" ∨ c = "division by zero (FTZ)")) ∨
      (lb.z = false ∧ (c = "overflow" ∨ c = "overflow (fast-math)")))
    (hother : r ≠ .nan → r ≠ .inf → c = "") : BirthCause o k [a, b] (div (fmt k) a b) c := by
  cases r
  · rcases hnan rfl with ⟨_, _, rfl | rfl⟩ | rfl
    · exact ⟨fun _ => ⟨a, b, rfl, div_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs)⟩, by simp, by simp, by simp⟩
    · exact ⟨fun _ => ⟨a, b, rfl, div_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs)⟩, by simp, by simp, by simp⟩
    · simp [BirthCause]
  · rcases hinf rfl with ⟨_, rfl | rfl⟩ | ⟨hz, rfl | rfl⟩ <;>
      first | (simp [BirthCause]; done) | exact ⟨by simp, by simp, by simp, fun _ => .inl (div_fin0 (admits_fin0 ha) (admits_fin0 hb') fun h => by simp [admits_zero hb' h] at hz)⟩
  all_goals (rw [hother (by decide) (by decide)]; simp [BirthCause])

private theorem rem_ext_cause {k : FKind} {o : ExtBOp} {la lb : Lane} {a b : UF} {r : Cls} {c : String}
    (ha : Admits la a) (hb' : Admits lb b) (hs : Shows k (remU (fmt k) a b) r)
    (hnan : r = .nan → c = "remainder by zero" ∨ c = "remainder by zero (FTZ)")
    (hinf : r = .inf → c = "overflow")
    (hother : r ≠ .nan → r ≠ .inf → c = "") : BirthCause o k [a, b] (remU (fmt k) a b) c := by
  cases r
  · rcases hnan rfl with rfl | rfl <;>
      exact ⟨by simp, fun _ => ⟨a, b, rfl, rem_nan (admits_fin0 ha) (admits_fin0 hb') (shows_nan hs)⟩, by simp, by simp⟩
  · rw [hinf rfl]
    have hf : Fin0 (remU (fmt k) a b) := by
      by_cases hz : IsZero b
      · exfalso; have fa := admits_fin0 ha
        match a, b, hz, fa with | .zero _, .zero _, _, _ | .finite .., .zero _, _, _ => exact shows_inf_ne hs rfl
      · exact rem_fin0 (admits_fin0 ha) (admits_fin0 hb') hz
    simp [BirthCause, hf]
  all_goals (rw [hother (by decide) (by decide)]; simp [BirthCause])

private theorem fin0_ext_cause {k : FKind} {o : ExtBOp} {us : List UF} {u : UF} {r : Cls} {c : String}
    (hf : Fin0 u) (hb : (match r with | .nan => none | .inf => some "overflow" | _ => some "") = some c) :
    BirthCause o k us u c := by
  cases r <;> simp at hb <;> subst hb <;> simp [BirthCause, hf]

theorem birthExt_cause {k : FKind} {o : ExtBOp} {os : List Lane} {us : List UF} {u : UF} {r : Cls}
    {c : String} {ftzTag : Bool} (hadm : AdmitsAll os us) (hu : ieeeExt (fmt k) o us = some u)
    (hs : Shows k u r) (hb : birthExt o os r ftzTag = some c) :
    ((c = "0/0" ∨ c = "0/0 (FTZ)") → ∃ a b, us = [a, b] ∧ IsZero a ∧ IsZero b) ∧
    ((c = "remainder by zero" ∨ c = "remainder by zero (FTZ)") → ∃ a b, us = [a, b] ∧ IsZero b) ∧
    ((c = "square root of a negative" ∨ c = "rsqrt of a negative") → ∃ a, us = [a] ∧ NegFin a) ∧
    ((c = "overflow" ∨ c = "overflow (fast-math)") →
      Fin0 u ∨ (o = .rsqrt ∧ ∃ a, us = [a] ∧ IsZero (sqrt (fmt k) a))) := by
  have div_of : ∀ {o : ExtBOp} {la lb : Lane} {a b : UF} {fast : Bool},
      Admits la a → Admits lb b → Shows k (div (fmt k) a b) r →
      (if r == .nan || r == .inf then divCause la lb r fast else some "") = some c →
      BirthCause o k [a, b] (div (fmt k) a b) c := fun {o la lb a b fast} ha hb' hs hd =>
    div_ext_cause ha hb' hs
      (fun hr => by subst hr; simp only [divCause, ftzCause, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hd; repeat' (first | cases hd | split at hd) <;> cases la.ftzZero <;> cases lb.ftzZero <;> simp_all)
      (fun hr => by subst hr; simp only [divCause, ftzCause, beq_self_eq_true, Bool.or_true, ↓reduceIte] at hd; repeat' (first | cases hd | split at hd) <;> cases lb.z <;> cases lb.ftzZero <;> cases fast <;> simp_all)
      (fun h1 h2 => by cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | (simp at hd; exact hd))
  cases o with
  | core bo =>
    simp only [ieeeExt] at hu; unfold ieee at hu; split at hu <;> cases hu
    · obtain ⟨_, _, rfl, ha, hb'⟩ := admitsAll_2 hadm
      exact fin0_ext_cause (r := r) (add_fin0 (admits_fin0 ha) (admits_fin0 hb')) (by cases ftzTag <;> cases r <;> simpa [birthExt, birth] using hb)
    · obtain ⟨_, _, rfl, ha, hb'⟩ := admitsAll_2 hadm
      exact fin0_ext_cause (r := r) (sub_fin0 (admits_fin0 ha) (admits_fin0 hb')) (by cases ftzTag <;> cases r <;> simpa [birthExt, birth] using hb)
    · obtain ⟨_, _, rfl, ha, hb'⟩ := admitsAll_2 hadm
      exact fin0_ext_cause (r := r) (mul_fin0 (admits_fin0 ha) (admits_fin0 hb')) (by cases ftzTag <;> cases r <;> simpa [birthExt, birth] using hb)
    · obtain ⟨la, lb, rfl, ha, hb'⟩ := admitsAll_2 hadm
      refine div_ext_cause ha hb' hs ?_ ?_ ?_
      · intro hr; subst hr; cases ftzTag <;> simp only [birthExt, birth, divCause, ftzCause] at hb <;>
          (repeat' (first | cases hb | split at hb)) <;> cases la.ftzZero <;> cases lb.ftzZero <;> simp_all
      · intro hr; subst hr; cases ftzTag <;> simp only [birthExt, birth, divCause, ftzCause] at hb <;>
          (repeat' (first | cases hb | split at hb)) <;> cases lb.z <;> cases lb.ftzZero <;> simp_all
      · intro h1 h2; cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | (cases ftzTag <;> simpa [birthExt, birth, eq_comm] using hb)
    · obtain ⟨la, lb, rfl, ha, hb'⟩ := admitsAll_2 hadm
      refine rem_ext_cause ha hb' hs ?_ ?_ ?_
      · intro hr; subst hr; cases ftzTag <;> simp only [birthExt, birth, ftzCause] at hb <;>
          (repeat' (first | cases hb | split at hb)) <;> cases lb.ftzZero <;> simp_all
      · intro hr; subst hr; cases ftzTag <;> simpa [birthExt, birth, eq_comm] using hb
      · intro h1 h2; cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | (cases ftzTag <;> simpa [birthExt, birth, eq_comm] using hb)
    · obtain ⟨_, rfl, ha⟩ := admitsAll_1 hadm
      exact fin0_ext_cause (r := r) (roundTo_fin0 (admits_fin0 ha)) (by cases ftzTag <;> cases r <;> simpa [birthExt, birth] using hb)
    · rename_i a; obtain ⟨la, rfl, ha⟩ := admitsAll_1 hadm
      have hb' : birth .sqrt [la] r = some c := by cases ftzTag <;> exact hb
      cases r <;> simp only [birth] at hb'
      · by_cases h : (la.cls == Cls.fin && la.neg) = true <;> simp [h] at hb'; subst hb'; simp [sqrt_nan (admits_fin0 ha) (shows_nan hs)]
      · cases hb'; by_cases hn : NegFin a
        · match a, hn with | .finite .negative .., _ => exact absurd rfl (shows_inf_ne hs)
        · simp [sqrt_fin0 (admits_fin0 ha) hn]
      all_goals (cases hb'; simp)
    · obtain ⟨_, _, _, rfl, ha, hb', hc⟩ := admitsAll_3 hadm
      exact fin0_ext_cause (r := r) (fma_fin0 (admits_fin0 ha) (admits_fin0 hb') (admits_fin0 hc))
        (by cases ftzTag <;> cases r <;> simpa [birthExt, birth] using hb)
  | divide =>
    match us, hu with
    | [a, b], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu; subst hu
      obtain ⟨la, lb, rfl, ha, hb'⟩ := admitsAll_2 hadm
      exact div_of (fast := false) ha hb' hs (by cases r <;> simpa [birthExt] using hb)
  | fdivFast =>
    match us, hu with
    | [a, b], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu; subst hu
      obtain ⟨la, lb, rfl, ha, hb'⟩ := admitsAll_2 hadm
      exact div_of (fast := true) ha hb' hs (by cases r <;> simpa [birthExt] using hb)
  | rsqrt =>
    match us, hu with
    | [a], hu =>
      simp only [ieeeExt, Option.some.injEq] at hu; subst hu; obtain ⟨la, rfl, ha⟩ := admitsAll_1 hadm
      cases r <;> simp only [birthExt, ftzCause] at hb
      · split at hb <;> cases hb
        have hneg : NegFin a := Classical.byContradiction fun hn =>
          oneUF_not_zero (div_nan oneUF_fin0 (sqrt_fin0 (admits_fin0 ha) hn) (shows_nan hs)).1
        simp [hneg]
      · split at hb <;> cases hb
        · split <;> simp
        · by_cases hneg : NegFin a
          · match a, hneg with
            | .finite .negative m e hm, _ => exact absurd (by simp [oneUF, sqrt, div] : div (fmt k) oneUF (sqrt (fmt k) (.finite .negative m e hm)) = .notANumber) (shows_inf_ne hs)
          · by_cases hsz : IsZero (sqrt (fmt k) a)
            · exact ⟨by simp, by simp, by simp, fun _ => .inr ⟨rfl, a, rfl, hsz⟩⟩
            · simp [div_fin0 oneUF_fin0 (sqrt_fin0 (admits_fin0 ha) hneg) hsz]
      all_goals (cases hb; simp)
  | convert fromInt =>
    cases fromInt with
    | true => simp [ieeeExt] at hu
    | false =>
      match us, hu with
      | [a], hu =>
        simp only [ieeeExt, Option.some.injEq] at hu; subst hu; obtain ⟨_, rfl, ha⟩ := admitsAll_1 hadm
        exact fin0_ext_cause (r := r) (roundTo_fin0 (admits_fin0 ha)) (by cases r <;> simpa [birthExt] using hb)
  | logOp | expOp | domainOp => simp [ieeeExt] at hu

theorem birth_cause {k : FKind} {o : BOp} {os : List Lane} {us : List UF} {u : UF} {r : Cls}
    {c : String} (hadm : AdmitsAll os us) (hu : ieee (fmt k) o us = some u)
    (hs : Shows k u r) (hb : birth o os r = some c) :
    (c = "0/0" → ∃ a b, us = [a, b] ∧ IsZero a ∧ IsZero b) ∧
    (c = "remainder by zero" → ∃ a b, us = [a, b] ∧ IsZero b) ∧
    (c = "square root of a negative" → ∃ a, us = [a] ∧ NegFin a) ∧
    (c = "overflow" → Fin0 u) := by
  have ⟨h1, h2, h3, h4⟩ := birthExt_cause (o := .core o) (ftzTag := false) hadm hu hs hb
  exact ⟨fun h => h1 (.inl h), fun h => h2 (.inl h), fun h => h3 (.inl h),
    fun h => (h4 (.inl h)).elim id fun ⟨he, _⟩ => by cases he⟩

theorem birthExt_domain_cause (a b : Lane) (os : List Lane) (ftzTag : Bool) :
    (birthExt .logOp [a] .nan ftzTag = none ↔ ¬ (a.cls = .fin ∧ a.neg = true)) ∧
    (∀ c, birthExt .logOp [a] .nan ftzTag = some c → c = "log of a negative" ∧ a.cls = .fin ∧ a.neg = true) ∧
    (∀ c, birthExt .logOp [a] .inf ftzTag = some c →
      ((c = "log of zero" ∨ c = "log of zero (FTZ)") ↔ a.z = true)) ∧
    (birthExt .fdivFast [a, b] .nan ftzTag = some "fast-math reciprocal overflow" ↔
      a.z = true ∧ b.z = false) ∧
    birthExt .expOp [a] .inf ftzTag = some "overflow" ∧
    birthExt .domainOp os .nan ftzTag = some "domain error" := by
  refine ⟨by simp [birthExt], fun c hc => by simp only [birthExt] at hc; split at hc <;> simp_all,
    fun c hc => by simp only [birthExt, ftzCause] at hc; split at hc <;> cases hc <;> first | (split <;> simp_all) | simp_all,
    ?_, rfl, rfl⟩
  simp only [birthExt, divCause, ftzCause]
  by_cases ha : a.z = true <;> by_cases hb : b.z = true <;> simp [ha, hb]
  split <;> simp

end AIRLean.Nan
